#!/usr/bin/env python3
"""Rebuild every checkpoint and cross-check with direct modular inverses."""
from pathlib import Path
import argparse
from math import isqrt

P, C, BLOCK = 2_124_679, 812_187, 2048
HALF, MOD = (P - 1) // 2, P**4
OUT = Path(__file__).resolve().parents[1] / 'EL' / 'Certificate.lean'
HEADER = """module

public import EL.Scan

@[expose] public section

/- Each lemma verifies a contiguous chunk by kernel reduction.
   Checkpoints are input data, validated by the preceding chunk. -/
namespace EL

set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem checkpoint0 : Checked 2124679 812187 0 ⟨0, 1, 0, 1⟩ :=
  Checked.start

"""

def check(ok, item):
    if not ok:
        raise ValueError(f'failed at {item}')

def reproduce():
    check(all(P % j for j in range(2, isqrt(P)+1)), 'prime')
    parts = [HEADER]
    n, d, u, v = 0, 1, 0, 1
    last = prefix = paired = 0
    for i in range(1, HALF + 1):
        w = i * (P - i)
        n, d = (i*n+d) % P, (i*d) % P
        u, v = (w*u+P*v) % MOD, (w*v) % MOD
        # Separate calculation using the actual modular inverses, without registers.
        left = pow(i, -1, MOD)
        prefix = (prefix + left) % P
        paired = (paired + left + pow(P-i, -1, MOD)) % MOD
        check(prefix not in (0, P-C) and (prefix*d) % P == n and d != 0, i)
        check((paired*v) % MOD == u and v % P != 0, i)
        if i % BLOCK == 0 or i == HALF:
            name = 'theorem certificate' if i == HALF else f'private theorem checkpoint{i}'
            parts.append(f"""{name} :
    Checked {P} {C} {i} ⟨{n}, {d}, {u}, {v}⟩ :=
  walk_sound {i-last} checkpoint{last} (by decide +kernel)

""")
            last = i
    check(paired == C*P**3, 'leading coefficient')
    print(f'p={P}, midpoint={last}, chunks={len(parts)-1}, last={HALF % BLOCK}')
    print(f'H_(p-1) mod p^4 = {paired}, c={C}, -c mod p={P-C}')
    print(f'final (N,D,U,V) = {(n, d, u, v)}')
    print('positive half-interval hits for both residues = 0')
    return ''.join(parts) + 'end EL\n'

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='regenerate the Lean certificate')
    opts = parser.parse_args()
    data = reproduce().encode()
    if opts.write:
        OUT.write_bytes(data)
    check(OUT.read_bytes() == data, 'Lean certificate bytes')
    print('PASS all checkpoint declarations match')
