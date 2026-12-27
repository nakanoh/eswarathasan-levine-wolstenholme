module

public import EL.Div
public import EL.Scan

@[expose] public section

/-!
# Correctness of the simultaneous harmonic scan

The prefix sum uses modulus p. The sum over reflected pairs uses p⁴.
All arithmetic reductions are justified by rational identities.
-/

namespace EL
variable {p : ℕ} [hp : Fact p.Prime]

private structure Tracks (p m n d : ℕ) (x : ℚ) : Prop where
  regular : Reg p x
  error : Reg p (((d : ℚ) * x - n) / (m : ℚ))

private theorem mod_error (n m : ℕ) (hm : m ≠ 0) :
    Reg p (((n : ℚ) - ↑(n % m)) / (m : ℚ)) := by
  have h : (↑(n % m) : ℚ) + m * ↑(n / m) = n := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  convert reg_nat p (n / m) using 1
  rw [div_eq_iff (Nat.cast_ne_zero.mpr hm), sub_eq_iff_eq_add]
  exact h.symm.trans (by ring)

private theorem Tracks.advance {m n d : ℕ} {x y : ℚ}
    (h : Tracks p m n d x) (hm : m ≠ 0) (a b : ℕ)
    (hy : Reg p y) (heq : (a : ℚ) * y = b) :
    Tracks p m ((a * n + b * d) % m) ((a * d) % m) (x + y) := by
  have hxy := h.regular.add hy
  refine ⟨hxy, ?_⟩
  have hs := ((reg_nat p a).mul h.error).add (mod_error (p := p) (a*n+b*d) m hm)
  convert hs.sub ((mod_error (p := p) (a*d) m hm).mul hxy) using 1
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ← heq]
  ring

private theorem Tracks.start (p m : ℕ) [Fact p.Prime] : Tracks p m 0 1 0 := by
  refine ⟨reg_zero p, ?_⟩
  simpa using reg_zero p

private def reflected (p i : ℕ) : ℚ :=
  harmonic i + harmonic (p - 1) - harmonic (p - 1 - i)

omit hp in
private theorem reflected_step (i : ℕ) (hi : i + 1 < p) :
    reflected p (i+1) = reflected p i +
      ((↑(i+1) : ℚ)⁻¹ + (↑(p - (i+1)) : ℚ)⁻¹) := by
  have hidx : p - 1 - i = p - 1 - (i + 1) + 1 := by omega
  have hsub : p - 1 - (i + 1) + 1 = p - (i + 1) := by omega
  unfold reflected
  rw [hidx, harmonic_succ, harmonic_succ, hsub]
  ring

private theorem advance_reflected {i : ℕ} {s : Mark}
    (h : Tracks p (p^4) s.u s.v (reflected p i))
    (hv : ¬ p ∣ s.v) (hi : i + 1 < p) :
    let t := nextMark p (i+1) s
    (¬ p ∣ t.v) ∧ Tracks p (p^4) t.u t.v (reflected p (i+1)) := by
  have hl := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hi
  have hr : ¬p ∣ p - (i+1) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hw := hp.out.not_dvd_mul hl hr
  constructor
  · exact fun hf => (hp.out.not_dvd_mul hw hv)
      ((Nat.dvd_mod_iff (dvd_pow_self p (show 4 ≠ 0 by decide))).mp hf)
  · rw [reflected_step _ hi]
    apply h.advance (pow_ne_zero _ hp.out.ne_zero) ((i+1) * (p-(i+1))) p
      ((Reg.inv_nat hl).add (Reg.inv_nat hr))
    have ha : (↑(i+1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb : (↑(p-(i+1)) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_mul, inv_add_inv ha hb, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (mul_ne_zero ha hb), ← Nat.cast_add, Nat.add_sub_of_le hi.le]

private theorem Tracks.avoids {n d : ℕ} {x : ℚ} (h : Tracks p p n d x) (c : ℕ)
    (hc : (n + c*d) % p ≠ 0) : ¬Reg p ((x + c) / (p : ℚ)) := by
  intro hx
  apply hc
  apply Nat.dvd_iff_mod_eq_zero.mp
  apply (reg_nat_div _).mp
  convert ((reg_nat p d).mul hx).sub h.error using 1
  rw [Nat.cast_add, Nat.cast_mul]
  ring

private def Avoids (p c i : ℕ) : Prop :=
  ∀ a, 1 ≤ a → a ≤ i → ¬ Reg p (harmonic a / (p:ℚ)) ∧
    ¬ Reg p ((harmonic a + (c:ℚ)) / (p:ℚ))

private theorem advance_prefix {i c : ℕ} {s : Mark} (hi : i + 1 < p)
    (h : Tracks p p s.n s.d (harmonic i)) (hgood : good p c (nextMark p (i+1) s)) :
    let t := nextMark p (i+1) s
    Tracks p p t.n t.d (harmonic (i+1)) ∧
      ¬ Reg p (harmonic (i+1) / (p : ℚ)) ∧
      ¬ Reg p ((harmonic (i+1) + (c:ℚ)) / (p:ℚ)) := by
  let t := nextMark p (i+1) s
  have hn := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hi
  have ha : (↑(i+1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht : Tracks p p t.n t.d (harmonic (i+1)) := by
    have hstep := h.advance hp.out.ne_zero (i+1) 1 (Reg.inv_nat hn)
      (by rw [mul_inv_cancel₀ ha, Nat.cast_one])
    rw [harmonic_succ]
    simpa only [one_mul, t, nextMark, Nat.succ_eq_add_one] using hstep
  refine ⟨ht, ?_, ht.avoids c hgood.2⟩
  have hzero : (t.n + 0*t.d) % p ≠ 0 := by
    simpa only [t, nextMark, zero_mul, add_zero, Nat.mod_mod] using hgood.1
  simpa using ht.avoids 0 hzero

private theorem invariants {c i : ℕ} {s : Mark} (h : Checked p c i s) (hi : i < p) :
    Avoids p c i ∧ Tracks p p s.n s.d (harmonic i) ∧
      ¬ p ∣ s.v ∧ Tracks p (p^4) s.u s.v (reflected p i) := by
  induction h with
  | start =>
    refine ⟨fun a h₁ h₂ => by omega, ?_, hp.out.not_dvd_one, ?_⟩
    · exact Tracks.start p p
    · simpa only [reflected, Nat.sub_zero, harmonic_zero, zero_add, sub_self]
        using Tracks.start p (p^4)
  | @step i s _ hgood ih =>
    obtain ⟨havoids, ht, hv, hu⟩ := ih (by omega)
    obtain ⟨ht', hg⟩ := advance_prefix hi ht hgood
    obtain ⟨hv', hu'⟩ := advance_reflected hu hv hi
    refine ⟨?_, ht', hv', hu'⟩
    intro a h₁ h₂
    rcases Nat.eq_or_lt_of_le h₂ with rfl | hlt
    · exact hg
    · exact havoids a h₁ (by omega)

/-- Every certified prefix avoids both forbidden residues, and the final
    reflected numerator agrees with its rational sum modulo p⁴. -/
theorem sound {c i : ℕ} {s : Mark} (h : Checked p c i s) (hi : i < p) :
    (∀ a, 1 ≤ a → a ≤ i → ¬ Reg p (harmonic a / (p:ℚ)) ∧
      ¬ Reg p ((harmonic a + (c:ℚ))/(p:ℚ))) ∧ ¬ p ∣ s.v ∧
    Reg p (((s.v:ℚ) * (harmonic i + harmonic (p-1) - harmonic (p-1-i)) - s.u) / (p:ℚ)^4) := by
  obtain ⟨hz, _, hv, hu⟩ := invariants h hi
  refine ⟨hz, hv, ?_⟩
  simpa only [Nat.cast_pow, reflected] using hu.error

end EL
