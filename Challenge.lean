module

public import EL.Basic
public import Mathlib.Data.Set.Card

/-! Statements for independent comparison. -/
@[expose] public section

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

namespace Palomar

theorem minimum_seven :
    IsLeast {k : ENat | ∃ p, Wolstenholme p ∧ (J p).encard = k} 7 := by
  sorry

theorem explicit2124679 : EswarathasanLevineConjecture.harmonicNumDivisibleSet 2124679 =
    {2124678, 4514258728362, 4514260853040, 9591350720717445798, 9591350720719570476,
      9591355234976174160, 9591355234978298838} := by
  sorry

theorem card2124679 : (J 2124679).encard = 7 := by
  sorry

theorem maximum2124679 : IsGreatest (J 2124679) 9591355234978298838 := by
  sorry

theorem gap {p : ℕ} (h : Wolstenholme p) : (J p).encard = 7 ∨ 11 ≤ (J p).encard := by
  sorry

theorem iff_seven {p : ℕ} (h : Wolstenholme p) : (J p).encard = 7 ↔ z p = 2 ∧ q p = 0 := by
  sorry

end Palomar
end EL
