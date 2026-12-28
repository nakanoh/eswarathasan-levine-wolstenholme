#!/usr/bin/env python3
"""Build the project and check the kernel's dependency reports for all public theorems."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys
import os
import time

ROOT = Path(__file__).resolve().parents[1]
LOG = ROOT / '.lake' / 'audit_log.txt'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
VERSION = '4.36.0'
REV = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
NEEDED = {'EL.' + name for name in (
    'lower gap iff_seven iff_seven_ncard exact_set minimum_seven certificate sound '
    'prime2124679 wolstenholme2124679 cubic2124679 c2124679 negative2124679 '
    'half_zero2124679 digits2124679 z2124679 q2124679 no_lift2124679 '
    'exact2124679 explicit2124679 card2124679 finite2124679 ncard2124679 '
    'maximum2124679 no_four_digits valuations2124679'
).split()}
lines = []

def emit(s):
    print(s, flush=True)
    lines.append(s)

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def run(*cmd):
    emit('$ ' + ' '.join(cmd))
    start = time.monotonic()
    proc = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    out = proc.stdout
    emit(out.rstrip())
    emit(f'exit {proc.returncode}, elapsed {time.monotonic() - start:.3f} s')
    require(proc.returncode == 0, 'command failed')
    require(not re.search(r'(?i)\b(?:warning|error)(?::|\[)', out), 'diagnostic in output')
    return out

def audit():
    require((ROOT/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v' + VERSION,
            'unexpected toolchain pin')
    manifest = json.loads((ROOT/'lake-manifest.json').read_text())
    dep, = (p for p in manifest['packages'] if p['name'] == 'mathlib')
    require(dep['rev'] == REV and dep['inputRev'] == 'v' + VERSION, 'unexpected Mathlib pin')
    emit('Mathlib v' + VERSION + ' at ' + REV)
    require('version ' + VERSION + ',' in run('lean', '--version'), 'unexpected Lean version')
    sources = []
    for root, folders, filenames in os.walk(ROOT):
        folders[:] = [f for f in folders if f not in ('.lake', '.git')]
        sources.extend(Path(root) / x for x in filenames if x.endswith('.lean'))
    sources.sort()
    # Reject forbidden identifiers even in comments and strings.
    bad = re.compile(r"(?<![\w'])(?:s[o]rry|ad[m]it|native[_]decide|implemented_by|un[s]afe|ax[i]oms?)(?![\w'])")
    expected = set()
    for path in sources:
        rel = path.relative_to(ROOT)
        data = path.read_bytes()
        emit(f'{hashlib.sha256(data).hexdigest()}  {rel}')
        txt = data.decode('utf-8')
        scanned = re.sub(r'^#print axioms (?=EL\.)', '', txt, flags=re.M)
        if rel == Path("Challenge.lean"):
            scanned = re.sub(r"^  sorry$", "", scanned, flags=re.M)
        hits = [(i, m.group()) for i, ln in enumerate(scanned.splitlines(), 1)
                for m in bad.finditer(ln)]
        require(not hits, f'prohibited identifier in {rel} {hits}')
        if rel.parent == Path("EL"):
            expected.update('EL.' + m for m in re.findall(r'^theorem\s+(\S+)', txt, re.M))
    expected.update(json.loads((ROOT/'comparator.json').read_text())['theorem_names'])
    require(NEEDED <= expected, f'missing main declarations {NEEDED - expected}')
    emit(f'{len(sources)} Lean files, 0 prohibited identifiers')
    run('lake', '--wfail', 'build')
    run('lake', '--wfail', 'build', 'Challenge', 'Audit')
    out = run('lake', 'env', 'lean', 'Audit.lean')
    records = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", out)
    seen = set()
    union = set()
    for name, raw in records:
        deps = {item.strip() for item in raw.split(',') if item.strip()}
        require(not (deps - ALLOWED), f'additional dependencies on {name} {deps - ALLOWED}')
        require(name not in seen, f'duplicate report {name}')
        seen.add(name)
        union.update(deps)
    require(seen == expected, f'coverage mismatch {seen ^ expected}')
    emit(f'PASS {len(seen)} public theorems checked, 0 extra dependencies')
    emit('Union = ' + ', '.join(sorted(union)))

if __name__ == '__main__':
    try:
        audit()
    except Exception as exc:
        emit(f'FAIL {exc}')
        sys.exit(1)
    finally:
        LOG.parent.mkdir(exist_ok=True)
        LOG.write_text('\n'.join(lines) + '\n', encoding='utf-8')
