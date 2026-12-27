module

public import EL.Digits

@[expose] public section

namespace EL

/-- Rewrite the mixed-radix form in ordinary polynomial notation. -/
theorem seven_formula {p : ℕ} (hp : 3 ≤ p) :
    seven p = {p - 1, p^2 - p, p^2 - 1, p^3 - p^2, p^3 - p^2 + p - 1, p^3 - p, p^3 - 1} := by
  have hp2 : p ≤ p^2 := by
    simpa only [pow_two, one_mul] using Nat.mul_le_mul_right p (show 1 ≤ p by omega)
  have hp3 : p^2 ≤ p^3 := by
    rw [show p^3 = p^2*p by ring]
    simpa using Nat.mul_le_mul_left (p^2) (show 1 ≤ p by omega)
  have h1 : (p - 1)*p = p^2 - p := by rw [Nat.sub_mul, one_mul, pow_two]
  have h3 : (p^2 - p)*p = p^3 - p^2 := by rw [Nat.sub_mul, ← pow_succ, ← pow_two]
  have h4 : (p^2 - 1)*p = p^3 - p := by rw [Nat.sub_mul, one_mul, ← pow_succ]
  simp only [seven, Nat.add_zero, h1, show p^2 - p + (p - 1) = p^2 - 1 by omega, h3, h4,
    show p^3 - p^2 + (p - 1) = p^3 - p^2 + p - 1 by omega,
    show p^3 - p + (p - 1) = p^3 - 1 by omega]

theorem iff_seven_ncard {p : ℕ} (h : Wolstenholme p) :
    (J p).ncard = 7 ↔ z p = 2 ∧ q p = 0 := by
  rw [← iff_seven h]
  constructor
  · intro he
    have hf := Set.finite_of_ncard_ne_zero (show (J p).ncard ≠ 0 by omega)
    rw [← hf.cast_ncard_eq, he]
    rfl
  · intro he
    rw [Set.ncard_def, he]
    rfl

theorem classification {p : ℕ} (h : Wolstenholme p) (hz : z p = 2) (hq : q p = 0) :
    J p = {p - 1, p^2 - p, p^2 - 1, p^3 - p^2, p^3 - p^2 + p - 1, p^3 - p, p^3 - 1} :=
  (exact_set h hz hq).trans (seven_formula h.three_le)

end EL
