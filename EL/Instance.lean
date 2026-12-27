module

public import EL.Reduction
public import EL.Residues
public import EL.Certificate
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace EL

set_option Elab.async false

theorem prime2124679 : Nat.Prime 2124679 := by norm_num

local instance : Fact (Nat.Prime 2124679) := ⟨prime2124679⟩

/-- The accumulated fraction verifies the leading coefficient modulo p⁴. -/
theorem leading2124679 :
    Reg 2124679 ((coefficient 2124679 - ((812187 : ℕ) : ℚ)) / ((2124679 : ℕ) : ℚ)) :=
  read_coefficient certificate (by decide) (by rfl)

theorem wolstenholme2124679 : Wolstenholme 2124679 :=
  read_wolstenholme leading2124679

theorem cubic2124679 : (2124679 : ℤ)^3 ∣ (harmonic (2124679 - 1)).num :=
  wolstenholme2124679.2

theorem c2124679 : c 2124679 = 812187 :=
  coeff_eq wolstenholme2124679 (by decide) leading2124679

theorem negative2124679 : (-(c 2124679 : ZMod 2124679)).val = 1312492 := by
  have hc : c 2124679 = 812187 := c2124679
  have hn : NeZero (c 2124679 : ZMod 2124679) := by
    constructor
    rw [Ne, ZMod.natCast_eq_zero_iff, hc]
    decide
  rw [ZMod.val_neg_of_ne_zero, ZMod.val_natCast_of_lt (c_lt 2124679), hc]

theorem digits2124679 : Z 2124679 = {0, 2124679 - 1} ∧ Q 2124679 = ∅ :=
  read_digits certificate (by decide) (by decide) leading2124679

theorem z2124679 : z 2124679 = 2 :=
  (congrArg Finset.card digits2124679.1).trans (Finset.card_pair (by decide))

theorem q2124679 : q 2124679 = 0 :=
  Finset.card_eq_zero.mpr digits2124679.2

private theorem avoid_both {p a : ℕ} [Fact p.Prime] (h : Wolstenholme p)
    (hd : Z p = {0, p - 1} ∧ Q p = ∅) (ha : a < p) :
    (residue p (harmonic a) = 0 ↔ a = 0 ∨ a = p - 1) ∧
      residue p (harmonic a) ≠ -(c p : ZMod p) := by
  rw [← mem_Z_residue ha, Ne, ← mem_Q_residue h ha, hd.1, hd.2]
  simp

private theorem half_avoid {p a m : ℕ} [Fact p.Prime] (h : Wolstenholme p)
    (hd : Z p = {0, p - 1} ∧ Q p = ∅) (hm : m < p - 1) (ha : a ≤ m) :
    (residue p (harmonic a) = 0 ↔ a = 0) ∧
      residue p (harmonic a) ≠ -(c p : ZMod p) := by
  obtain ⟨hz, hq⟩ := avoid_both (a := a) h hd (by omega)
  exact ⟨hz.trans (by omega), hq⟩

private theorem avoid_number {p a t : ℕ} [Fact p.Prime] (h : Wolstenholme p)
    (hd : Z p = {0, p - 1} ∧ Q p = ∅) (ht : (-(c p : ZMod p)).val = t)
    (ha : a < p) : (residue p (harmonic a)).val ≠ t :=
  fun e => (avoid_both h hd ha).2 (ZMod.val_injective p (e.trans ht.symm))

theorem half_zero2124679 {a : ℕ} (ha : a ≤ 1062339) :
    residue 2124679 (harmonic a) = 0 ↔ a = 0 :=
  (half_avoid (m := 1062339) wolstenholme2124679 digits2124679 (by decide) ha).1

/-- Both residues are avoided at every nonempty prefix in the half interval. -/
theorem half2124679 : ∀ a, 1 ≤ a → a ≤ 1062339 →
    residue 2124679 (harmonic a) ≠ 0 ∧ residue 2124679 (harmonic a) ≠ -(c 2124679 : ZMod 2124679) := by
  intro a h₁ h₂
  have hr := half_avoid (m := 1062339) wolstenholme2124679 digits2124679 (by decide) h₂
  exact ⟨fun he => (Nat.ne_of_gt h₁) (hr.1.mp he), hr.2⟩

theorem no_lift2124679 {a : ℕ} (ha : a < 2124679) : (residue 2124679 (harmonic a)).val ≠ 1312492 :=
  avoid_number wolstenholme2124679 digits2124679 negative2124679 ha

end EL
