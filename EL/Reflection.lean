module

public import EL.Div

@[expose] public section

/-!
# Reflection of the digit test

At distance i from either end, the two new reciprocals add to
p / (i (p - i)). This preserves the residue of the difference of
the two prefixes, including when the sum is translated by c.
-/

namespace EL

variable {p : ℕ} [Fact p.Prime]

private theorem pair_div {i : ℕ} (hi : 0 < i) (hip : i < p) :
    Reg p (((i : ℚ)⁻¹ + (↑(p - i) : ℚ)⁻¹) / (p : ℚ)) := by
  have hu := Reg.inv_nat (Nat.not_dvd_of_pos_of_lt hi hip)
  have hv := Reg.inv_nat (Nat.not_dvd_of_pos_of_lt (show 0 < p - i by omega)
    (show p - i < p by omega))
  have hi' : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
  have hj' : (↑(p - i) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  convert hu.mul hv using 1
  rw [div_eq_iff (primeQ p)]
  field_simp
  rw [Nat.cast_sub hip.le]
  ring

/-- The two complementary digit prefixes have the same residue modulo p. -/
theorem reflect {a : ℕ} (hw : Reg p (harmonic (p - 1) / (p : ℚ) ^ 3))
    (ha : a < p) : Reg p ((harmonic a - harmonic (p - 1 - a)) / (p : ℚ)) := by
  induction a with
  | zero =>
    simpa only [harmonic_zero, zero_sub, Nat.sub_zero, neg_div, pow_one] using
      hw.downPow.downPow.neg
  | succ i ih =>
    have hd : p - 1 - i = p - 1 - (i + 1) + 1 := by omega
    have hs : p - 1 - (i + 1) + 1 = p - (i + 1) := by omega
    have h := (ih (by omega)).add (pair_div (Nat.succ_pos i) ha)
    rw [hd, harmonic_succ, hs] at h
    rw [harmonic_succ]
    convert h using 1
    ring

/-- A half-interval scan suffices to find all zeros at both target residues. -/
theorem extend_half {c : ℕ} (hw : Reg p (harmonic (p - 1) / (p : ℚ) ^ 3)) (hc : ¬ p ∣ c)
    (hh : ∀ a, 1 ≤ a → a ≤ (p - 1) / 2 →
      ¬ Reg p (harmonic a / (p : ℚ)) ∧ ¬ Reg p ((harmonic a + (c : ℚ)) / (p : ℚ))) :
    ∀ a < p, (Reg p (harmonic a / (p : ℚ)) ↔ a = 0 ∨ a = p - 1) ∧
      ¬ Reg p ((harmonic a + (c : ℚ)) / (p : ℚ)) := by
  intro a ha
  let b := min a (p - 1 - a)
  have he : Reg p ((harmonic a - harmonic b) / (p : ℚ)) := by
    unfold b
    rcases le_total a (p - 1 - a) with h|h
    · rw [min_eq_left h, sub_self, zero_div]
      exact reg_zero p
    · rw [min_eq_right h]
      exact reflect hw ha
  have het : Reg p ((harmonic a + (c : ℚ)) / (p : ℚ) -
      (harmonic b + (c : ℚ)) / (p : ℚ)) := by
    rw [← sub_div, add_sub_add_right_eq_sub]
    exact he
  rw [sub_div] at he
  rw [he.transfer, het.transfer]
  by_cases hb : b = 0
  · have h₀ : a = 0 ∨ a = p - 1 := by omega
    rw [hb, harmonic_zero, zero_div, zero_add]
    exact ⟨iff_of_true (reg_zero p) h₀, fun h => hc ((reg_nat_div c).mp h)⟩
  · obtain ⟨hn, ht⟩ := hh b (by omega) (by omega)
    exact ⟨iff_of_false hn (by omega), ht⟩

end EL
