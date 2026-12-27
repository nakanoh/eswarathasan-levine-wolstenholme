module

public import EL.Digits

@[expose] public section

/-!
# The same lift test at two successive precisions

After two digits, divide by p². After the next endpoint digit, divide
by p. Both operations give the same residue, which controls every
possible fourth digit.
-/

namespace EL
variable {p a b d : ℕ} [Fact p.Prime]

theorem two_digit_coefficient (h : Wolstenholme p) (hb : b = 0 ∨ b = p - 1) :
    Reg p ((harmonic ((p - 1) * p + b) / (p : ℚ)^2 - coefficient p) / (p : ℚ)) := by
  convert second_order h hb using 1
  unfold coefficient
  ring

theorem lift_two_to_three (h : Wolstenholme p) (hb : b = 0 ∨ b = p - 1)
    (hd : d = 0 ∨ d = p - 1) :
    let m := (p - 1) * p + b
    Reg p ((harmonic (m * p + d) / (p : ℚ) - harmonic m / (p : ℚ)^2) / (p : ℚ)) := by
  dsimp only
  convert (third_order h hb hd).sub (two_digit_coefficient h hb) using 1
  ring

theorem mem_Q_two (h : Wolstenholme p) (hb : b = 0 ∨ b = p - 1) (ha : a < p) :
    a ∈ Q p ↔ Reg p ((harmonic a + harmonic ((p - 1) * p + b) / (p : ℚ)^2) / (p : ℚ)) := by
  rw [mem_Q, and_iff_right ha]
  symm
  apply Reg.transfer
  rw [← sub_div, add_sub_add_left_eq_sub]
  exact two_digit_coefficient h hb

theorem mem_Q_three (h : Wolstenholme p) (hb : b = 0 ∨ b = p - 1)
    (hd : d = 0 ∨ d = p - 1) (ha : a < p) :
    let m := (p - 1) * p + b
    a ∈ Q p ↔ Reg p ((harmonic a + harmonic (m * p + d) / (p : ℚ)) / (p : ℚ)) := by
  dsimp only
  rw [mem_Q_two h hb ha]
  symm
  apply Reg.transfer
  rw [← sub_div, add_sub_add_left_eq_sub]
  exact lift_two_to_three h hb hd

end EL
