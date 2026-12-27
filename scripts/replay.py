#!/usr/bin/env python3
"""Optional Linux replay of the project proof modules after lake build."""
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
    modules = ['EL.' + path.stem for path in sorted((ROOT/'EL').glob('*.lean'))]
    modules.sort(key=lambda name: name != 'EL.Certificate')
    failed = []
    for name in modules:
        print('$ leanchecker -v ' + name, flush=True)
        start = time.monotonic()
        proc = subprocess.run(['leanchecker', '-v', name], cwd=ROOT)
        print(f'{name} exit {proc.returncode}, {time.monotonic()-start:.3f} s', flush=True)
        if proc.returncode:
            failed.append(name)
    print('Replay failures:', failed)
    return int(bool(failed))

if __name__ == '__main__':
    sys.exit(main())
