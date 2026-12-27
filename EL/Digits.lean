module

public import EL.Blocks
public import EL.Div
public import EL.Tree

@[expose] public section

/-!
# The digit description of J

This file starts from the cubic divisibility of the reduced numerator.
The normalized harmonic number is kept as a rational until the final residue test.
-/

namespace EL

abbrev J := EswarathasanLevineConjecture.harmonicNumDivisibleSet

def Wolstenholme (p : ℕ) : Prop :=
  p.Prime ∧ (p : ℤ) ^ 3 ∣ (harmonic (p - 1)).num

def coefficient (p : ℕ) : ℚ := harmonic (p - 1) / (p : ℚ) ^ 3

def Z (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter fun a => (p : ℤ) ∣ (harmonic a).num

/-- Digits at which the harmonic residue is the negative normalized coefficient. -/
def Q (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter fun a => (p : ℤ) ∣ (harmonic a + coefficient p).num

def z (p : ℕ) := (Z p).card
def q (p : ℕ) := (Q p).card

variable {p a b d m : ℕ}

theorem Wolstenholme.three_le (h : Wolstenholme p) : 3 ≤ p := by
  have h₂ := h.1.two_le
  by_contra! hlt
  have h' : p = 2 := by omega
  subst p
  have he : harmonic (2 - 1) = 1 := by norm_num [harmonic]
  have hf := h.2
  rw [he] at hf
  exact (by decide : ¬ (2 : ℤ) ^ 3 ∣ (1 : ℚ).num) hf

section
variable [hp : Fact p.Prime]

theorem Wolstenholme.reg (h : Wolstenholme p) : Reg p (coefficient p) :=
  (reg_div_pow_iff _ 3 (by decide)).mpr h.2

theorem mem_J : a ∈ J p ↔ 1 ≤ a ∧ Reg p (harmonic a / (p : ℚ)) := by
  rw [reg_div_iff]
  rfl

theorem mem_Z : a ∈ Z p ↔ a < p ∧ Reg p (harmonic a / (p : ℚ)) := by
  rw [Z, Finset.mem_filter, Finset.mem_range, reg_div_iff]

theorem mem_Q : a ∈ Q p ↔ a < p ∧ Reg p ((harmonic a + coefficient p) / (p : ℚ)) := by
  rw [Q, Finset.mem_filter, Finset.mem_range, reg_div_iff]

theorem digit_reg (ha : a < p) : Reg p (harmonic a) := by
  induction a with
  | zero => exact reg_zero p
  | succ a ih =>
    rw [harmonic_succ]
    exact (ih (by omega)).add (Reg.inv_nat (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) ha))

theorem parent_rule (h : Wolstenholme p) (n : ℕ) (hn : n ∈ J p) :
    n / p = 0 ∨ n / p ∈ J p := by
  by_cases e : n / p = 0
  · exact .inl e
  refine .inr (mem_J.mpr ⟨Nat.one_le_iff_ne_zero.mpr e, ?_⟩)
  have ha := Nat.mod_lt n hp.out.pos
  have hs := (shift h.reg h.three_le (n/p) _ ha).down
  rw [Nat.mul_comm (n/p), Nat.div_add_mod] at hs
  have hr := (mem_J.mp hn).2.down
  convert (hr.sub (digit_reg ha)).sub hs using 1
  ring

/-- A child of a positive parent depends only on the residue of the parent's
harmonic number divided by p. -/
theorem digit_rule (h : Wolstenholme p) (hm : 0 < m) (ha : a < p) (x : ℚ)
    (hx : Reg p ((harmonic m / (p : ℚ) - x) / (p : ℚ))) :
    m * p + a ∈ J p ↔ Reg p ((harmonic a + x) / (p : ℚ)) := by
  have hm' := Nat.mul_pos hm hp.out.pos
  rw [mem_J, and_iff_right (by omega : 1 ≤ m * p + a)]
  apply Reg.transfer
  convert (shift h.reg h.three_le m a ha).add hx using 1
  ring

theorem second_order (h : Wolstenholme p) (hb : b = 0 ∨ b = p - 1) :
    Reg p ((harmonic ((p - 1) * p + b) - harmonic (p - 1) / (p : ℚ)) / (p : ℚ)^3) :=
  edge h.reg h.three_le _ _ hb

theorem second_reg (h : Wolstenholme p) (hb : b = 0 ∨ b = p - 1) :
    Reg p (harmonic ((p - 1) * p + b) / (p : ℚ)^2) := by
  convert (second_order h hb).downPow.add h.reg using 1
  unfold coefficient
  ring

/-- The four possible three-digit endpoints all carry the same residue after division by p. -/
theorem third_order (h : Wolstenholme p) (hb : b = 0 ∨ b = p - 1)
    (hd : d = 0 ∨ d = p - 1) :
    Reg p ((harmonic (((p - 1) * p + b) * p + d) / (p : ℚ) - coefficient p) / (p : ℚ)) := by
  have he := edge h.reg h.three_le ((p - 1) * p + b) d hd
  convert he.downPow.add (second_order h hb) using 1
  unfold coefficient
  ring

theorem fourth_rule (h : Wolstenholme p) (hb : b = 0 ∨ b = p - 1)
    (hd : d = 0 ∨ d = p - 1) (ha : a < p) :
    (((p - 1) * p + b) * p + d) * p + a ∈ J p ↔ a ∈ Q p := by
  have hp3 := h.three_le
  have h1 := Nat.mul_pos (show 0 < p-1 by omega) hp.out.pos
  have h2 := Nat.mul_pos (show 0 < (p-1)*p+b by omega) hp.out.pos
  rw [mem_Q, and_iff_right ha]
  exact digit_rule h (by omega) ha _ (third_order h hb hd)

theorem harmonic_tree (h : Wolstenholme p) : Tree p (J p) (Z p) (Q p) := by
  have hp3 := h.three_le
  have hr : Reg p (harmonic (p - 1) / (p : ℚ) ^ 3) := h.reg
  refine ⟨hp3, fun _ ha => (mem_Z.mp ha).1, fun _ ha => (mem_Q.mp ha).1,
    mem_Z.mpr ⟨hp.out.pos, ?_⟩, mem_Z.mpr ⟨by omega, ?_⟩,
    parent_rule h, ?_, ?_, ?_, fun _ hb _ hd _ ha => fourth_rule h hb hd ha⟩
  · simpa using reg_zero p
  · simpa only [pow_one] using hr.downPow.downPow
  · intro a ha
    rw [mem_J, mem_Z, and_iff_right ha, Nat.one_le_iff_ne_zero]
  · intro a ha
    have hx : Reg p ((harmonic (p-1) / (p:ℚ) - 0) / (p:ℚ)) := by
      simpa only [sub_zero, div_div, pow_two] using hr.downPow
    simpa only [mem_Z, and_iff_right ha, add_zero] using
      digit_rule h (by omega : 0 < p-1) ha 0 hx
  · intro b hb a ha
    have h1 := Nat.mul_pos (show 0 < p-1 by omega) hp.out.pos
    have hx : Reg p ((harmonic ((p-1)*p+b) / (p:ℚ) - 0) / (p:ℚ)) := by
      simpa only [sub_zero, div_div, pow_two] using second_reg h hb
    simpa only [mem_Z, and_iff_right ha, add_zero] using
      digit_rule h (by omega : 0 < (p-1)*p+b) ha 0 hx

end

theorem seven_subset (h : Wolstenholme p) : seven p ⊆ J p := by
  have : Fact p.Prime := ⟨h.1⟩
  exact (harmonic_tree h).seven_subset

theorem lower (h : Wolstenholme p) : 7 ≤ (J p).encard := by
  have : Fact p.Prime := ⟨h.1⟩
  exact (harmonic_tree h).lower

theorem gap (h : Wolstenholme p) : (J p).encard = 7 ∨ 11 ≤ (J p).encard := by
  have : Fact p.Prime := ⟨h.1⟩
  exact (harmonic_tree h).gap

theorem iff_seven (h : Wolstenholme p) : (J p).encard = 7 ↔ z p = 2 ∧ q p = 0 := by
  have : Fact p.Prime := ⟨h.1⟩
  exact (harmonic_tree h).iff_seven

theorem exact_set (h : Wolstenholme p) (hz : z p = 2) (hq : q p = 0) :
    J p = seven p := by
  have : Fact p.Prime := ⟨h.1⟩
  exact (harmonic_tree h).exact_set hz hq

end EL
