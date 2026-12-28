#!/usr/bin/env python3
"""Replay every project module in its own process after building all targets."""
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]

def main():
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    target = 128 * 1024**2
    if soft != resource.RLIM_INFINITY and soft < target:
        resource.setrlimit(resource.RLIMIT_STACK,
                           (target if hard == resource.RLIM_INFINITY else min(target, hard), hard))
    os.environ['LEAN_NUM_THREADS'] = '1'
    paths = subprocess.check_output(['git', 'ls-files', '-z', '*.lean'], cwd=ROOT, text=True)
    modules = [path[:-5].replace('/', '.') for path in paths.split('\0') if path]
    if not modules:
        raise RuntimeError('no Lean modules found')
    modules.sort(key=lambda name: name != 'EL.Certificate')
    failed = []
    for name in modules:
        # Ordinary matching treats EL as a prefix and replays all children
        # concurrently. --fresh selects the exact root and checks its imports too.
        cmd = ['leanchecker', '--verbose']
        if name == 'EL':
            cmd.append('--fresh')
        cmd.append(name)
        print('$ ' + ' '.join(cmd), flush=True)
        start = time.monotonic()
        proc = subprocess.run(cmd, cwd=ROOT)
        print(f'{name} exit {proc.returncode}, {time.monotonic()-start:.3f} s', flush=True)
        if proc.returncode:
            failed.append(name)
    print(f'Replayed {len(modules)} modules. Failures: {failed}')
    return int(bool(failed))

if __name__ == '__main__':
    sys.exit(main())
