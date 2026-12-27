/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace EswarathasanLevineConjecture

/-- Indices $n \ge 1$ whose $n$-th harmonic sum $H_n$ has reduced numerator divisible by $p$.
The bound $1 \le n$ rules out $n = 0$, where `harmonic 0 = 0` has numerator $0$. -/
def harmonicNumDivisibleSet (p : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num}

end EswarathasanLevineConjecture

namespace EL

/-- The localization of the integers at p, expressed by a denominator test. -/
def Reg (p : ℕ) (x : ℚ) : Prop := ¬ p ∣ x.den

variable {p : ℕ} [hp : Fact p.Prime] {x y : ℚ}

theorem Reg.add (hx : Reg p x) (hy : Reg p y) : Reg p (x + y) :=
  fun h => hp.out.not_dvd_mul hx hy (h.trans (Rat.add_den_dvd x y))

theorem Reg.sub (hx : Reg p x) (hy : Reg p y) : Reg p (x - y) :=
  fun h => hp.out.not_dvd_mul hx hy (h.trans (Rat.sub_den_dvd x y))

theorem Reg.mul (hx : Reg p x) (hy : Reg p y) : Reg p (x * y) :=
  fun h => hp.out.not_dvd_mul hx hy (h.trans (Rat.mul_den_dvd x y))

omit hp in
theorem Reg.neg (hx : Reg p x) : Reg p (-x) := by
  simpa only [Reg, Rat.neg_den] using hx

theorem reg_nat (p n : ℕ) [h : Fact p.Prime] : Reg p (n : ℚ) := by
  simpa only [Reg, Rat.den_natCast] using h.out.not_dvd_one

theorem reg_int (p : ℕ) (n : ℤ) [h : Fact p.Prime] : Reg p (n : ℚ) := by
  simpa only [Reg, Rat.den_intCast] using h.out.not_dvd_one

theorem reg_zero (p : ℕ) [Fact p.Prime] : Reg p 0 := by
  simpa using reg_nat p 0

theorem reg_one (p : ℕ) [Fact p.Prime] : Reg p 1 := by
  simpa using reg_nat p 1

omit hp in
theorem Reg.inv_nat {i : ℕ} (hi : ¬ p ∣ i) : Reg p (i : ℚ)⁻¹ := by
  have h : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hi (h ▸ dvd_zero p))
  simpa only [Reg, Rat.den_inv_of_ne_zero h, Rat.num_natCast, Int.natAbs_natCast] using hi

end EL
