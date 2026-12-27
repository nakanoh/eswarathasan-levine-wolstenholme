module

public import EL.Basic

@[expose] public section

namespace EL
variable {p : ℕ} [hp : Fact p.Prime] {x y : ℚ}

theorem primeQ (p : ℕ) [h : Fact p.Prime] : (p : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr h.out.ne_zero

/-- A positive power divides the reduced numerator exactly when the quotient is integral at p. -/
theorem reg_div_pow_iff (x : ℚ) (k : ℕ) (hk : 0 < k) :
    Reg p (x / (p : ℚ) ^ k) ↔ (p : ℤ) ^ k ∣ x.num := by
  have hp0 := primeQ p
  constructor
  · intro hr
    let y := x / (p : ℚ) ^ k
    have hy : y * (p : ℚ) ^ k = x := div_mul_cancel₀ x (pow_ne_zero k hp0)
    have h : x.num * (y.den : ℤ) = (p : ℤ) ^ k * (y.num * x.den) := by
      apply (Int.cast_injective (α := ℚ))
      push_cast
      rw [← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num]
      calc
        _ = (y * (p : ℚ) ^ k * x.den) * y.den := by rw [hy]
        _ = _ := by ring
    rw [← Int.natCast_pow, Int.natCast_dvd]
    apply ((hp.out.coprime_iff_not_dvd.mpr (show ¬ p ∣ y.den from hr)).pow_left k).dvd_of_dvd_mul_right
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] using
      (show p ^ k ∣ (x.num * (y.den : ℤ)).natAbs by
        rw [h, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        exact dvd_mul_right _ _)
  · intro h
    have hd : ¬ p ∣ x.den := by
      have h' : (p : ℤ) ∣ x.num := (dvd_pow_self _ hk.ne').trans h
      intro hd
      exact Nat.not_coprime_of_dvd_of_dvd hp.out.one_lt (Int.natCast_dvd.mp h') hd x.reduced
    obtain ⟨u, hu⟩ := h
    have hu' : (x.num : ℚ) = (p : ℚ) ^ k * u := by exact_mod_cast hu
    rw [← Rat.num_div_den x, hu', div_right_comm, mul_div_cancel_left₀ _ (pow_ne_zero _ hp0),
        div_eq_mul_inv]
    exact (reg_int p u).mul (Reg.inv_nat hd)

theorem reg_div_iff (x : ℚ) : Reg p (x / (p : ℚ)) ↔ (p : ℤ) ∣ x.num := by
  simpa using reg_div_pow_iff (p := p) x 1 (by decide)

theorem reg_nat_div (n : ℕ) : Reg p ((n : ℚ) / (p : ℚ)) ↔ p ∣ n := by
  rw [reg_div_iff, Rat.num_natCast, Int.natCast_dvd_natCast]

theorem Reg.down (h : Reg p (x / (p : ℚ))) : Reg p x := by
  simpa only [div_mul_cancel₀ _ (primeQ p)] using h.mul (reg_nat p p)

theorem Reg.downPow {k : ℕ} (h : Reg p (x / (p : ℚ) ^ (k+1))) :
    Reg p (x / (p : ℚ) ^ k) := by
  rw [pow_succ, ← div_div] at h
  exact h.down

theorem Reg.transfer (h : Reg p (x - y)) : Reg p x ↔ Reg p y := by
  constructor
  · intro hx
    simpa using hx.sub h
  · intro hy
    simpa using h.add hy

theorem Reg.unit_mul {n : ℕ} (hn : ¬ p ∣ n) :
    Reg p ((n : ℚ) * x) ↔ Reg p x := by
  constructor
  · intro h
    have h0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun e => hn (e ▸ dvd_zero p))
    simpa only [inv_mul_cancel_left₀ h0] using (Reg.inv_nat hn).mul h
  · exact (reg_nat p n).mul

end EL
