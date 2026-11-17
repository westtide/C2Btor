# SPDX-License-Identifier: BSD-4-Clause
# SPDX-FileCopyrightText: 2026 C2BTOR contributors

"""Linux subprocess supervision with verified descendant cleanup.

A dedicated subreaper owns each command. Its parent-death handler cleans up
even when the verifier is SIGKILLed. The verifier is a fallback subreaper if
the dedicated supervisor itself dies. No subsequent command starts until all
owned processes have exited and all adopted zombies have been reaped.
"""
import argparse
import ctypes
from dataclasses import dataclass
import json
import os
from pathlib import Path
import platform
import resource
import signal
import subprocess
import sys
import time


CLEANUP_SECONDS = 5.0
_LIBC = ctypes.CDLL(None, use_errno=True)
_LIBC.syscall.restype = ctypes.c_long


class CleanupError(RuntimeError):
    pass


def _prctl(option, value):
    if _LIBC.prctl(option, value, 0, 0, 0) != 0:
        error = ctypes.get_errno()
        raise OSError(error, os.strerror(error))


def _pidfd(pid):
    if hasattr(os, 'pidfd_open'):
        return os.pidfd_open(pid)
    if platform.machine() != 'x86_64':
        raise CleanupError('pidfd supervision requires Linux x86_64')
    fd = _LIBC.syscall(ctypes.c_long(434), ctypes.c_long(pid), ctypes.c_long(0))
    if fd < 0:
        error = ctypes.get_errno()
        raise OSError(error, os.strerror(error))
    return fd


def _send(fd, sig):
    if hasattr(signal, 'pidfd_send_signal'):
        signal.pidfd_send_signal(fd, sig)
        return
    result = _LIBC.syscall(ctypes.c_long(424), ctypes.c_long(fd), ctypes.c_long(sig),
                           ctypes.c_void_p(), ctypes.c_long(0))
    if result < 0:
        error = ctypes.get_errno()
        raise OSError(error, os.strerror(error))


def _snapshot():
    records = {}
    for entry in os.scandir('/proc'):
        if not entry.name.isdecimal():
            continue
        try:
            fields = (Path(entry.path) / 'stat').read_text().rsplit(') ', 1)[1].split()
            records[int(entry.name)] = (int(fields[1]), int(fields[19]), fields[0],
                                        int(fields[21]) * os.sysconf('SC_PAGE_SIZE'))
        except (OSError, IndexError, ValueError):
            continue
    return records


class _Children:
    def __init__(self):
        self.root = os.getpid()
        self.baseline = {(pid, data[1]) for pid, data in _snapshot().items() if data[0] == self.root}
        self.owned = {}
        self.peak_rss = 0

    def observe(self):
        snapshot = _snapshot()
        owned = {pid for pid, data in snapshot.items()
                 if data[0] == self.root and (pid, data[1]) not in self.baseline}
        owned.update(pid for (pid, start) in self.owned
                     if pid in snapshot and snapshot[pid][1] == start)
        while True:
            expanded = owned | {pid for pid, data in snapshot.items() if data[0] in owned}
            if expanded == owned:
                break
            owned = expanded
        live = {}
        for pid in owned:
            data = snapshot.get(pid)
            if data is None:
                continue
            key = (pid, data[1])
            if key not in self.owned:
                try:
                    fd = _pidfd(pid)
                except ProcessLookupError:
                    continue
                # A pidfd is retained for the entire stage; PID reuse cannot
                # redirect subsequent cleanup signals to another process.
                fresh = _snapshot().get(pid)
                if fresh is None or fresh[1] != data[1]:
                    os.close(fd)
                    continue
                self.owned[key] = fd
            live[key] = data
        self.peak_rss = max(self.peak_rss, sum(data[3] for data in live.values()))
        return live

    def cleanup(self, process=None):
        old_mask = signal.pthread_sigmask(signal.SIG_BLOCK,
                                          {signal.SIGALRM, signal.SIGTERM, signal.SIGINT})
        started = time.monotonic()
        terminated = set()
        try:
            while True:
                live = self.observe()
                if time.monotonic() - started >= 0.2:
                    # Freeze before killing, so a still-running parent cannot
                    # keep forking while its descendants are being collected.
                    signals = (signal.SIGSTOP, signal.SIGKILL)
                else:
                    signals = (signal.SIGTERM,)
                for sig in signals:
                    for key in live:
                        if sig == signal.SIGTERM and key in terminated:
                            continue
                        try:
                            _send(self.owned[key], sig)
                        except ProcessLookupError:
                            pass
                        if sig == signal.SIGTERM:
                            terminated.add(key)
                if process is not None:
                    process.poll()  # Preserve the main command's return code.
                for pid, start in live:
                    if process is not None and pid == process.pid:
                        continue
                    try:
                        os.waitpid(pid, os.WNOHANG)
                    except ChildProcessError:
                        pass  # It is not adopted yet, or was already reaped.
                remaining = self.observe()
                if not remaining and (process is None or process.returncode is not None):
                    return dict(cleanup_verified=True, live_pids=[], zombie_pids=[],
                                remaining_rss_bytes=0, peak_tree_rss_bytes=self.peak_rss,
                                observed_pids=sorted({pid for pid, _ in self.owned}),
                                cleanup_s=round(time.monotonic() - started, 6))
                if time.monotonic() - started >= CLEANUP_SECONDS:
                    raise CleanupError('subprocess cleanup not complete: ' +
                                       repr([(pid, data[2]) for (pid, _), data in remaining.items()]))
                time.sleep(0.02)
        finally:
            for fd in self.owned.values():
                os.close(fd)
            signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)


def _write_json(path, value):
    with Path(path).open('x') as stream:
        json.dump(value, stream, indent=2)
        stream.write('\n')


@dataclass
class OwnedResult:
    returncode: int
    timed_out: bool
    wall_s: float
    stdout_path: Path
    stderr_path: Path
    audit_path: Path
    memory_exceeded: bool = False

    def tail(self, kind, size=4000):
        path = self.stdout_path if kind == 'stdout' else self.stderr_path
        with path.open('rb') as stream:
            stream.seek(0, os.SEEK_END)
            stream.seek(max(0, stream.tell() - size))
            return stream.read().decode(errors='replace')


def run_owned(command, directory, timeout, *, cwd=None, memory_bytes=None):
    """Run one isolated command and return only after verified memory release."""
    if timeout <= 0:
        raise TimeoutError('no time remains for command')
    if memory_bytes is not None and memory_bytes <= 0:
        raise ValueError('memory limit must be positive')
    _prctl(36, 1)  # PR_SET_CHILD_SUBREAPER: fallback if the supervisor dies.
    probe = _pidfd(os.getpid())
    os.close(probe)
    children = _Children()
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=False)
    audit = directory / 'cleanup.json'
    stdout, stderr = directory / 'stdout.log', directory / 'stderr.log'
    working_directory = str(Path(cwd or Path.cwd()).resolve())
    arguments = [sys.executable, str(Path(__file__).resolve()),
                 '--parent', str(os.getpid()), '--timeout', str(timeout),
                 '--audit', str(audit), '--cwd', working_directory]
    if memory_bytes is not None:
        arguments += ['--memory-bytes', str(memory_bytes)]
    arguments += ['--', *map(str, command)]
    _write_json(directory / 'command.json', dict(command=list(map(str, command)),
                                                timeout_s=timeout, memory_limit_bytes=memory_bytes,
                                                cwd=working_directory))
    with stdout.open('xb') as out, stderr.open('xb') as err:
        # Defer interruption until Popen is assigned and its finally handler
        # is installed. This closes the spawn-to-cleanup ownership gap.
        old_mask = signal.pthread_sigmask(signal.SIG_BLOCK,
                                          {signal.SIGALRM, signal.SIGTERM, signal.SIGINT})
        process = None
        try:
            process = subprocess.Popen(arguments, stdout=out, stderr=err, start_new_session=True)
            signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)
            process.wait(timeout=timeout + 2 * CLEANUP_SECONDS + 2)
        finally:
            signal.pthread_sigmask(signal.SIG_BLOCK,
                                   {signal.SIGALRM, signal.SIGTERM, signal.SIGINT})
            try:
                parent_cleanup = children.cleanup(process)
                parent_cleanup.update(supervisor_pid=process.pid if process else None,
                                      supervisor_reaped=process is not None,
                                      supervisor_returncode=process.returncode if process else None)
                _write_json(directory / 'parent-cleanup.json', parent_cleanup)
            finally:
                signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)
    if process.returncode != 0 or not audit.is_file():
        raise CleanupError('supervisor failed; native descendants were cleaned: ' + str(directory))
    record = json.loads(audit.read_text())
    if (not record.get('cleanup_verified') or record.get('live_pids') != [] or
            record.get('zombie_pids') != [] or record.get('remaining_rss_bytes') != 0):
        raise CleanupError('supervisor did not verify cleanup: ' + str(directory))
    return OwnedResult(record['returncode'], record['timed_out'], record['wall_s'],
                       stdout, stderr, audit, record['memory_exceeded'])


def _supervise(args):
    def interrupted(signum, frame):
        raise KeyboardInterrupt

    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    _prctl(36, 1)
    _prctl(1, signal.SIGTERM)  # PR_SET_PDEATHSIG
    if os.getppid() != args.parent:
        return 125
    children = _Children()
    started = time.monotonic()
    process = None
    timed_out = False
    memory_exceeded = False
    stopped = False
    error = None
    try:
        signal.pthread_sigmask(signal.SIG_UNBLOCK,
                               {signal.SIGALRM, signal.SIGTERM, signal.SIGINT})
        command = args.command[1:] if args.command[:1] == ['--'] else args.command
        def native_limits():
            # This supervisor is single-threaded. The native command and its
            # descendants inherit a kernel-enforced address-space hard limit.
            _, inherited_hard = resource.getrlimit(resource.RLIMIT_AS)
            maximum = (args.memory_bytes if inherited_hard == resource.RLIM_INFINITY else
                       min(args.memory_bytes, inherited_hard))
            resource.setrlimit(resource.RLIMIT_AS, (maximum, maximum))

        process = subprocess.Popen(command, cwd=args.cwd, start_new_session=True,
                                   preexec_fn=native_limits if args.memory_bytes else None)
        while True:
            live = children.observe()
            if args.memory_bytes and sum(data[3] for data in live.values()) > args.memory_bytes:
                memory_exceeded = True
                break
            if time.monotonic() - started >= args.timeout:
                timed_out = True
                break
            if process.poll() is not None:
                break
            time.sleep(0.02)
    except KeyboardInterrupt:
        stopped = True
    except OSError as exception:
        error = str(exception)
    finally:
        elapsed = time.monotonic() - started
        old_mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGTERM, signal.SIGINT})
        try:
            cleanup = children.cleanup(process)
            cleanup.update(returncode=process.returncode if process is not None else 127,
                           timed_out=timed_out, memory_exceeded=memory_exceeded,
                           memory_limit_bytes=args.memory_bytes, interrupted=stopped, error=error,
                           wall_s=round(elapsed, 6), parent_death_cleanup=True,
                           supervisor_pid=os.getpid())
            _write_json(args.audit, cleanup)
        finally:
            signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)
    return 0


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--parent', type=int, required=True)
    parser.add_argument('--timeout', type=float, required=True)
    parser.add_argument('--memory-bytes', type=int)
    parser.add_argument('--audit', required=True)
    parser.add_argument('--cwd', required=True)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    sys.exit(_supervise(parser.parse_args()))
