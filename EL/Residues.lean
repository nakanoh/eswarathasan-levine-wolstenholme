module

public import EL.Digits
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace EL

/-- Reduction at p. This is used only for rationals with denominator prime to p. -/
def residue (p : ℕ) (x : ℚ) : ZMod p := (x.num : ZMod p) * (x.den : ZMod p)⁻¹

/-- Canonical representative of the coefficient used for the final lift. -/
def c (p : ℕ) : ℕ := (residue p (coefficient p)).val

variable {p a : ℕ} [hp : Fact p.Prime] {x : ℚ}

/-- Cross multiplication is valid on the localization. -/
theorem residue_iff (hx : Reg p x) (t : ℤ) :
    Reg p ((x - (t : ℚ)) / (p : ℚ)) ↔ residue p x = (t : ZMod p) := by
  have hu : IsUnit (x.den : ZMod p) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hp.out.coprime_iff_not_dvd.mpr hx).symm
  have e : (x.den : ℚ) * ((x - (t : ℚ)) / (p : ℚ)) =
      ((↑(x.num - t * (x.den : ℤ)) : ℚ) / (p : ℚ)) := by
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  rw [← Reg.unit_mul hx, e, reg_div_iff, Rat.num_intCast,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, sub_eq_zero, residue]
  constructor
  · intro h
    rw [h, mul_assoc, ZMod.mul_inv_of_unit _ hu, mul_one]
  · intro h
    rw [← h, mul_assoc, ZMod.inv_mul_of_unit _ hu, mul_one]

theorem residue_zero_iff (hx : Reg p x) :
    Reg p (x / (p : ℚ)) ↔ residue p x = 0 := by
  simpa using residue_iff hx 0

theorem c_lt (p : ℕ) [Fact p.Prime] : c p < p := ZMod.val_lt _

theorem coeff_congr (h : Wolstenholme p) :
    Reg p ((coefficient p - (c p : ℚ)) / (p : ℚ)) := by
  have r := residue_iff h.reg (c p : ℤ)
  rw [Int.cast_natCast, Int.cast_natCast] at r
  exact r.mpr (ZMod.natCast_zmod_val _).symm

theorem coeff_eq (h : Wolstenholme p) {t : ℕ} (ht : t < p)
    (he : Reg p ((coefficient p - (t : ℚ)) / (p : ℚ))) : c p = t := by
  have r := residue_iff h.reg (t : ℤ)
  rw [Int.cast_natCast, Int.cast_natCast] at r
  rw [c, r.mp he, ZMod.val_natCast_of_lt ht]

theorem mem_Z_residue (ha : a < p) : a ∈ Z p ↔ residue p (harmonic a) = 0 := by
  rw [mem_Z, and_iff_right ha, residue_zero_iff (digit_reg ha)]

theorem mem_Q_shift (h : Wolstenholme p) (ha : a < p) :
    a ∈ Q p ↔ Reg p ((harmonic a + (c p : ℚ)) / (p : ℚ)) := by
  rw [mem_Q, and_iff_right ha]
  apply Reg.transfer
  rw [← sub_div, add_sub_add_left_eq_sub]
  exact coeff_congr h

theorem mem_Q_residue (h : Wolstenholme p) (ha : a < p) :
    a ∈ Q p ↔ residue p (harmonic a) = -(c p : ZMod p) := by
  rw [mem_Q_shift h ha]
  simpa using residue_iff (digit_reg ha) (-(c p : ℤ))

end EL
