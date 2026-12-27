module

public import EL.Div
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace EL

/-- At positive order, the denominator of the reduced fraction is prime to p.
The two adjacent tests therefore determine the exact rational valuation. -/
theorem val_of_reg {p : ℕ} [hp : Fact p.Prime] {x : ℚ} {k : ℕ} (hk : 0 < k)
    (h : Reg p (x / (p : ℚ) ^ k)) (hn : ¬ Reg p (x / (p : ℚ) ^ (k + 1))) :
    padicValRat p x = (k : ℤ) := by
  rw [reg_div_pow_iff _ _ hk, ← Int.natCast_pow, Int.natCast_dvd] at h
  rw [reg_div_pow_iff _ _ (Nat.succ_pos k), ← Int.natCast_pow, Int.natCast_dvd] at hn
  have hx : x.num.natAbs ≠ 0 := fun e => hn (e.symm ▸ dvd_zero _)
  have hd : ¬ p ∣ x.den := fun e =>
    Nat.not_coprime_of_dvd_of_dvd hp.out.one_lt ((dvd_pow_self p hk.ne').trans h) e x.reduced
  rw [Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one hx] at h hn
  have hm : multiplicity p x.num.natAbs = k := by omega
  rw [padicValRat_def, padicValInt, hm, multiplicity_eq_zero_of_not_dvd hd]
  simp

end EL
