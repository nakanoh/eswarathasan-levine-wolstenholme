[日本語 README](README.ja.md)

# Wolstenholme primes and indices of harmonic numbers with divisible numerators

**The Eswarathasan–Levine finiteness conjecture for all primes remains open.** For Wolstenholme primes, this project proves that the minimum cardinality is 7, establishes a dichotomy for the cardinality, and characterizes equality. It also determines the entire set for $p=2{,}124{,}679$. We make no claims about novelty or computational results for other primes.

The project uses Lean 4.36.0 and Mathlib v4.36.0 and is licensed under Apache-2.0.

## Definitions and main theorems

`EL/Basic.lean` includes [the definition at the pinned commit](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean) together with its namespace. Mathlib's `harmonic` defines $H_n=\sum_{i=1}^n 1/i$ as a rational number. `EL.J` abbreviates the following definition.

```lean
def harmonicNumDivisibleSet (p : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num}
```

$W(p)$ means that $p$ is prime and $p^3\mid\operatorname{num}(H_{p-1})$. Under $W(p)$, the denominator of $C=H_{p-1}/p^3$ is coprime to $p$, so we can define $c=C\bmod p$ with $0\le c<p$.

$$
Z=\{0\le a<p:H_a\equiv0\pmod p\},\qquad
Q=\{0\le a<p:H_a\equiv-c\pmod p\},\qquad
z=|Z|,\quad q=|Q|.
$$

`EL.mem_Z_residue` and `EL.mem_Q_residue` relate the finite sets in the implementation to these congruences. We include $0$ in $Z$ and exclude it from $J_p$. To cover infinite sets, the lower bound and the dichotomy use `Set.encard`, which takes values in the extended natural numbers. The characterization of equality also has a `Set.ncard` version.

| Statement | Lean declaration |
|---|---|
| $7\leq\lvert J_p\rvert$ whenever $W(p)$ holds | `EL.lower` |
| The set has either 7 elements or at least 11, including the possibility of an infinite set in the latter case | `EL.gap` |
| The set has 7 elements if and only if $z=2$ and $q=0$ | `EL.iff_seven`, `EL.iff_seven_ncard` |
| An explicit formula for the set in terms of $p$ in the equality case | `EL.classification` |
| The minimum over all primes satisfying $W(p)$ is attained and equals 7 | `EL.minimum_seven` |
| For the specified value of $p$, primality of $p$ and divisibility of the numerator by $p^3$ | `EL.prime2124679`, `EL.cubic2124679` |
| The only zero in the first half of the interval is 0. The second residue never occurs in the full interval | `EL.half_zero2124679`, `EL.no_lift2124679` |
| The explicit set, its cardinality, finiteness, and largest element | `EL.explicit2124679`, `EL.card2124679`, `EL.finite2124679`, `EL.maximum2124679` |
| The 7 valuations and exclusion of all indices with 4 or more digits | `EL.valuations2124679`, `EL.no_four_digits` |

## Computational results

For $p=2{,}124{,}679$ we have $c=812{,}187$, $-c\bmod p=1{,}312{,}492$, $Z=\{0,p-1\}$, and $Q=\varnothing$. Thus $z=2$ and $q=0$.

| Number of base-$p$ digits | Index | Decimal representation | $v_p(H_n)$ |
|---:|---|---:|---:|
| 1 | $p-1$ | 2,124,678 | 3 |
| 2 | $p^2-p$ | 4,514,258,728,362 | 2 |
| 2 | $p^2-1$ | 4,514,260,853,040 | 2 |
| 3 | $p^3-p^2$ | 9,591,350,720,717,445,798 | 1 |
| 3 | $p^3-p^2+p-1$ | 9,591,350,720,719,570,476 | 1 |
| 3 | $p^3-p$ | 9,591,355,234,976,174,160 | 1 |
| 3 | $p^3-1$ | 9,591,355,234,978,298,838 | 1 |

The valuations use Mathlib's `padicValRat`. The last row gives the largest element. The proof excludes every $n\ge p^3$.

## Proof outline

1. For a positive integer $k$, `EL.Div` proves that $p^k$ divides the numerator of $x$ in lowest terms if and only if $p$ does not divide the denominator of $x/p^k$. We write `Reg` for this condition on the denominator.
2. In `EL.Blocks` we pair $i$ with $p-i$ for $1\le i<p$. The difference between the products of the denominators is $(mp+i)(mp+p-i)-i(p-i)=m(m+1)p^2$. The numerator of the sum of the reciprocals in the shifted pair is $(2m+1)p$, so the sum for the shifted pair differs from $2m+1$ times the original sum by a multiple of $p^3$. We sum over all pairs and use the invertibility of 2.
3. For $0\le a<p$, the difference $H_{mp+a}-H_m/p-H_a$ is a multiple of $p$. When $a$ is $0$ or $p-1$, the difference $H_{mp+a}-H_m/p$ is a multiple of $p^3$. Here a rational number is a multiple of $p^k$ if dividing it by $p^k$ gives a result satisfying `Reg`.
4. `EL.Digits` derives the parent–child relation on $J_p$. Lifting a 2-digit endpoint to a 3-digit index requires the final digit to lie in $Z$. For the 4 resulting 3-digit endpoints, $H_n/p\equiv C\pmod p$, so $Q$ determines whether another digit can be appended. The number of digits satisfying this common residue condition is $q$.
5. `EL.Tree` counts the 7 required indices. A single interior point of $Z$ adds 1 index with 1 digit, 1 with 2 digits, and 2 with 3 digits. A single digit in $Q$ adds 4 indices with 4 digits. Conversely, when $z=2$ and $q=0$, there are no 4-digit indices. Removing the last digit of any index gives either 0 or another element of $J_p$. Strong induction therefore rules out all longer indices as well.
6. `EL.Orders` determines the valuations at each level using the fact that $q=0$ implies that $C$ is nonzero modulo $p$.

### Counting digits in the lifting condition

Let $b,d\in\{0,p-1\}$ and set $m=(p-1)p+b$ and $n=mp+d$. Then $m$ has 2 digits and $n$ has 3. By `EL.two_digit_coefficient` and `EL.lift_two_to_three` we obtain

$$
\frac{H_m}{p^2}\equiv\frac{H_n}{p}\equiv C\pmod p
$$

The theorems `EL.mem_Q_two` and `EL.mem_Q_three` show that testing either coefficient gives the same set $Q$. This coefficient determines whether a child exists when we append 1 more digit to the 3-digit index $n$. For every $a<p$, `EL.fourth_rule` states that $np+a\in J_p$ if and only if $a\in Q$. All 4 of the 3-digit elements remain even when $q=0$.

## Certificate and computational cost

In `EL.Scan`, `walk` updates the numerator and denominator separately to avoid computing an inverse at every digit. Let $(N,D)$ represent $H_i$ modulo $p$, and let $(U,V)$ represent $H_i+H_{p-1}-H_{p-1-i}$ modulo $p^4$. Both pairs start at $(0,1)$. With $w=i(p-i)$, the updates are

$$
(N',D')=(iN+D,iD)\bmod p,\qquad
(U',V')=(wU+pV,wV)\bmod p^4
$$

For every nonempty prefix, the checker tests $N'\ne0$ and $(N'+cD')\bmod p\ne0$. At the end of each block it compares all 4 values. `EL.walk_sound` relates the check to the inductive specification, and `EL.sound` relates the specification to the rational numbers.

- Since $1{,}062{,}339=518\times 2{,}048+1{,}475$, there are 519 blocks in total. Each block is checked using Lean's `decide +kernel`.
- At the midpoint, $p-1-i=i$, so $U/V$ represents the full sum $H_{p-1}$. Since $V$ is invertible modulo $p$ and $Vcp^3\equiv U\pmod{p^4}$, it follows that $H_{p-1}\equiv cp^3\pmod{p^4}$.
- `EL.reflect` proves $H_a\equiv H_{p-1-a}\pmod p$. This extends the result for the first half of the interval to all digits.
- `scripts/reproduce.py` also runs a cross-check by computing each reciprocal directly and compares the certificate byte for byte. The Lean proofs make no assumptions based on Python output.

The first run of the certificate alone took 35.315 seconds, with a peak RSS of 538,704 KiB. This measurement excludes the time to compile the whole project. See `audit_log.txt` for the build time with the final configuration.

## Reproduction and audit

In an environment with UTF-8 support, install elan and Python 3.10 or later, then run the following commands in the extracted directory.

```bash
lake exe cache get
lake build
python3 scripts/audit.py
python3 scripts/reproduce.py
```

`scripts/audit.py` checks the versions, forbidden identifiers, build results, and `#print axioms` output for all public theorems. It updates `audit_log.txt`. The only permitted axiom dependencies are `propext`, `Classical.choice`, and `Quot.sound`. The audit also covers each private certificate lemma through the dependencies of the final theorems. You can regenerate the certificate with `scripts/reproduce.py --write`. After regenerating it, rerun the build and audit.

The project pins its dependencies in `lean-toolchain` and `lake-manifest.json`. For verification we used a local Lake configuration pointing to local copies of Mathlib and its dependencies. The comparison of the Mathlib source tree and configuration files with the official release is recorded in `verification.txt`. The distribution uses the standard Git settings for fetching dependencies and excludes the local configuration and prebuilt files. It includes a CI definition. No remote runs or publication took place during verification.

## Verification results

After removing the project's build outputs, we ran `lake build`. The counts of errors and warnings were both 0. `lake --wfail build` also succeeded. The 19 Lean files contained 0 forbidden identifiers, and the axiom dependencies of all 94 public theorems were within the permitted set.

As an additional check, we rechecked the compiled proofs using `leanchecker`, which ships with Lean. In this environment, the combined run of `leanchecker -v EL` stopped with exit code 139. When checked individually, all 17 modules containing proofs passed with exit code 0. `EL.lean` contains only imports. The cause of the failure in the combined run remains unknown. To reproduce the individual checks on Linux, run the following command after building.

```bash
lake env python3 scripts/replay.py
```

## References

- [The relevant file in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean) gives the set definition and the scope of the conjecture.
- [Definition of harmonic numbers in Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Harmonic/Defs.lean).
- D. W. Boyd, [A p-adic Study of the Partial Sums of the Harmonic Series](https://doi.org/10.1080/10586458.1994.10504298), Experimental Mathematics 3 (1994), 287–302.
- L. Carofiglio, G. Cherubini, A. Gambini, [On Eswarathasan–Levine and Boyd’s Conjectures for Harmonic Numbers](https://doi.org/10.1017/S0004972725100154), Bulletin of the Australian Mathematical Society 113 (2026), 15–25.
