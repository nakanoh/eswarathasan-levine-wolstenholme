module

public import EL.Digits
public import EL.Sound
public import EL.Reflection

@[expose] public section

/-!
# Closing the finite computation

At the midpoint the paired sum equals the full harmonic number. A congruence
on the two final registers determines its normalized coefficient modulo p.
-/

namespace EL

variable {p t i : ℕ} [hp : Fact p.Prime] {s : Mark}

/-- The scalar congruence verified on the last two registers yields a
fourth-power congruence for the full harmonic number. -/
theorem read_coefficient (h : Checked p t i s) (hi : p - 1 = i + i)
    (he : s.v * t * p ^ 3 ≡ s.u [MOD p ^ 4]) :
    Reg p ((coefficient p - (t : ℚ)) / (p : ℚ)) := by
  have hp0 := hp.out.pos
  obtain ⟨_, hv, herr⟩ := sound h (by omega)
  rw [show p - 1 - i = i by omega, add_comm (harmonic i), add_sub_cancel_right] at herr
  obtain ⟨k, hk⟩ := he.dvd
  have e : (s.u : ℚ) - (s.v : ℚ) * (t : ℚ) * (p : ℚ)^3 = (p : ℚ)^4 * (k : ℚ) := by
    exact_mod_cast hk
  have hr : Reg p (((s.u : ℚ) - (s.v : ℚ) * (t : ℚ) * (p : ℚ)^3) / (p : ℚ)^4) := by
    rw [e, mul_div_cancel_left₀ _ (pow_ne_zero _ (primeQ p))]
    exact reg_int p k
  apply (Reg.unit_mul hv).mp
  convert herr.add hr using 1
  unfold coefficient
  have h0 := primeQ p
  field_simp
  ring

theorem read_wolstenholme (hr : Reg p ((coefficient p - (t : ℚ)) / (p : ℚ))) :
    Wolstenholme p := by
  have hw : Reg p (coefficient p) := by
    simpa only [sub_add_cancel] using hr.down.add (reg_nat p t)
  exact ⟨hp.out, (reg_div_pow_iff _ 3 (by decide)).mp hw⟩

theorem read_digits (h : Checked p t i s) (hi : p - 1 = i + i) (ht : ¬ p ∣ t)
    (hr : Reg p ((coefficient p - (t : ℚ)) / (p : ℚ))) :
    Z p = {0, p - 1} ∧ Q p = ∅ := by
  have hp0 := hp.out.pos
  have hh := (sound h (by omega)).1
  have hfull := extend_half (read_wolstenholme hr).reg ht
    (fun a ha hb => hh a ha (by omega))
  constructor
  · ext a
    rw [mem_Z, Finset.mem_insert, Finset.mem_singleton]
    by_cases ha : a < p
    · rw [and_iff_right ha]
      exact (hfull a ha).1
    · simp only [ha, false_and, false_iff]
      omega
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha, hx⟩ := mem_Q.mp ha
    apply (hfull a ha).2
    convert hx.sub hr using 1
    ring

end EL
