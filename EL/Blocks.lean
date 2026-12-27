module

public import EL.Basic

@[expose] public section

/-!
Harmonic blocks for primes with cubic divisibility. Pairing opposite
residues makes the correction to a translated full block cubic in p.
-/

namespace EL

variable {p : ℕ} [Fact p.Prime]

private theorem pair_identity {P m x y : ℚ} (hP : P ≠ 0) (hxy : x + y = P)
    (hx : x ≠ 0) (hy : y ≠ 0) (ha : m * P + x ≠ 0) (hb : m * P + y ≠ 0) :
    ((m * P + x)⁻¹ + (m * P + y)⁻¹ - (2 * m + 1) * (x⁻¹ + y⁻¹)) / P ^ 3 =
      -((2 * m + 1) * m * (m + 1)) *
        ((m * P + x)⁻¹ * (m * P + y)⁻¹) * (x⁻¹ * y⁻¹) := by
  have hsum : (m * P + x) + (m * P + y) = (2 * m + 1) * P := by
    rw [← hxy]; ring
  have hprod : x * y - (m * P + x) * (m * P + y) = -(m * (m + 1)) * P ^ 2 := by
    rw [← hxy]; ring
  rw [inv_add_inv ha hb, inv_add_inv hx hy, hsum, hxy, div_eq_mul_inv _ (x*y),
    div_eq_mul_inv _ ((m * P + x) * (m * P + y)), ← mul_assoc _ P _, ← mul_sub,
    inv_sub_inv' (mul_ne_zero ha hb) (mul_ne_zero hx hy), hprod, mul_inv, mul_inv,
    div_eq_iff (pow_ne_zero 3 hP)]
  ring

omit [Fact p.Prime] in
private theorem off_multiple {i : ℕ} (m : ℕ) (hi : 0 < i) (hip : i < p) :
    ¬p ∣ m * p + i := by
  rw [← Nat.dvd_add_iff_right (Nat.dvd_mul_left p m)]
  exact Nat.not_dvd_of_pos_of_lt hi hip

private theorem pair_reg (m i : ℕ) (hi : 0 < i) (hip : i < p) :
    Reg p (((↑(m * p + i) : ℚ)⁻¹ + (↑(m * p + (p - i)) : ℚ)⁻¹ -
       (2 * (m : ℚ) + 1) * ((i : ℚ)⁻¹ + (↑(p - i) : ℚ)⁻¹)) / (p : ℚ) ^ 3) := by
  have hj : 0 < p - i := by omega
  have hjp : p - i < p := by omega
  have hi' : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
  have hj' : (↑(p - i) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have ha : (m : ℚ) * p + i ≠ 0 := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.cast_ne_zero]; omega
  have hb : (m : ℚ) * p + ↑(p - i) ≠ 0 := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.cast_ne_zero]; omega
  have hP : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hxy : (i : ℚ) + ↑(p - i) = p := by rw [← Nat.cast_add, Nat.add_sub_of_le hip.le]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, pair_identity hP hxy hi' hj' ha hb,
    ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
  have h₂ : Reg p 2 := by simpa only [Nat.cast_two] using reg_nat p 2
  have hm := reg_nat p m
  have hone := reg_one p
  exact ((((((h₂.mul hm).add hone).mul hm).mul (hm.add hone)).neg).mul
    ((Reg.inv_nat (off_multiple m hi hip)).mul (Reg.inv_nat (off_multiple m hj hjp)))).mul
    ((Reg.inv_nat (Nat.not_dvd_of_pos_of_lt hi hip)).mul
      (Reg.inv_nat (Nat.not_dvd_of_pos_of_lt hj hjp)))

/-- Sum of the first and last k terms of the p-1 units after b. -/
private def ends (p b k : ℕ) : ℚ :=
  harmonic (b + k) - harmonic b + harmonic (b + (p - 1)) - harmonic (b + (p - 1 - k))

omit [Fact p.Prime] in
private theorem ends_succ (b k : ℕ) (hk : k + 1 < p) :
    ends p b (k + 1) = ends p b k +
      ((↑(b + (k + 1)) : ℚ)⁻¹ + (↑(b + (p - (k + 1))) : ℚ)⁻¹) := by
  have hlast : b + (p - 1 - k) = b + (p - 1 - (k + 1)) + 1 := by omega
  have hindex : b + (p - 1 - (k + 1)) + 1 = b + (p - (k + 1)) := by omega
  unfold ends
  rw [hlast, ← Nat.add_assoc b k 1, harmonic_succ, harmonic_succ, hindex, Nat.add_assoc b k 1]
  ring

private theorem paired_sum (m k : ℕ) (hk : k < p) :
    Reg p ((ends p (m * p) k - (2 * (m : ℚ) + 1) * ends p 0 k) / (p : ℚ) ^ 3) := by
  induction k with
  | zero => simpa [ends] using reg_zero p
  | succ k ih =>
    have h := (ih (by omega)).add (pair_reg m (k+1) (by omega) hk)
    rw [ends_succ _ _ hk, ends_succ _ _ hk, Nat.zero_add, Nat.zero_add]
    convert h using 1
    ring

private theorem full_block (hw : Reg p (harmonic (p - 1) / (p : ℚ) ^ 3))
    (hp : 3 ≤ p) (m : ℕ) :
    Reg p ((harmonic (m * p + (p - 1)) - harmonic (m * p)) / (p : ℚ) ^ 3) := by
  have h := paired_sum (p := p) m (p - 1) (by omega)
  simp only [ends, Nat.sub_self, Nat.add_zero, Nat.zero_add, harmonic_zero] at h
  have h₂ : Reg p 2 := by simpa only [Nat.cast_two] using reg_nat p 2
  have hinv : Reg p (2:ℚ)⁻¹ := by
    have hnd : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa only [Nat.cast_two] using (Reg.inv_nat hnd)
  have hall := (hinv.mul h).add (((h₂.mul (reg_nat p m)).add (reg_one p)).mul hw)
  convert hall using 1
  ring

private theorem complete (hw : Reg p (harmonic (p - 1) / (p : ℚ) ^ 3))
    (hp : 3 ≤ p) (m : ℕ) :
    Reg p ((harmonic (m * p) - harmonic m / (p : ℚ)) / (p : ℚ) ^ 3) := by
  induction m with
  | zero => simpa using reg_zero p
  | succ m ih =>
    have h := ih.add (full_block hw hp m)
    have hindex : (m + 1) * p = m * p + (p - 1) + 1 := by rw [Nat.succ_mul]; omega
    rw [hindex, harmonic_succ, harmonic_succ, ← hindex, Nat.cast_mul, mul_inv]
    convert h using 1
    ring

/-- Appending 0 or p-1 preserves the parent divided by p modulo p³. -/
theorem edge (hw : Reg p (harmonic (p - 1) / (p : ℚ) ^ 3))
    (hp : 3 ≤ p) (m a : ℕ) (ha : a = 0 ∨ a = p - 1) :
    Reg p ((harmonic (m * p + a) - harmonic m / (p : ℚ)) / (p : ℚ) ^ 3) := by
  rcases ha with rfl | rfl
  · exact complete hw hp m
  · convert (complete hw hp m).add (full_block hw hp m) using 1
    ring

private theorem unit_shift (m i : ℕ) (hi : 0 < i) (hip : i < p) :
    Reg p (((↑(m * p + i) : ℚ)⁻¹ - (i : ℚ)⁻¹) / (p : ℚ)) := by
  have hP : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hi' : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
  have hm : (↑(m * p + i) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [inv_sub_inv' hm hi']
  have h := ((Reg.inv_nat (off_multiple m hi hip)).mul (reg_nat p m).neg).mul
    (Reg.inv_nat (Nat.not_dvd_of_pos_of_lt hi hip))
  convert h using 1
  rw [div_eq_iff hP, Nat.cast_add, Nat.cast_mul]
  ring

/-- Reduction for an arbitrary appended base-p digit. -/
theorem shift (hw : Reg p (harmonic (p - 1) / (p : ℚ) ^ 3))
    (hp : 3 ≤ p) (m a : ℕ) (ha : a < p) :
    Reg p ((harmonic (m * p + a) - harmonic m / (p : ℚ) - harmonic a) / (p : ℚ)) := by
  induction a with
  | zero =>
    rw [harmonic_zero, sub_zero, Nat.add_zero]
    have hP : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hr := reg_nat p p
    convert (complete hw hp m).mul (hr.mul hr) using 1
    rw [← mul_div_right_comm, div_eq_div_iff hP (pow_ne_zero 3 hP)]
    ring
  | succ a ih =>
    rw [← Nat.add_assoc, harmonic_succ, harmonic_succ, Nat.add_assoc]
    convert (ih (by omega)).add (unit_shift m (a+1) (by omega) ha) using 1
    ring

end EL
