module

public import EL

/-! Proofs of the comparison statements from the verified library. -/
@[expose] public section

namespace EL

namespace Palomar

theorem minimum_seven :
    IsLeast {k : ENat | ∃ p, Wolstenholme p ∧ (J p).encard = k} 7 := by
  exact EL.minimum_seven

theorem explicit2124679 : EswarathasanLevineConjecture.harmonicNumDivisibleSet 2124679 =
    {2124678, 4514258728362, 4514260853040, 9591350720717445798, 9591350720719570476,
      9591355234976174160, 9591355234978298838} := by
  exact EL.explicit2124679

theorem card2124679 : (J 2124679).encard = 7 := by
  exact EL.card2124679

theorem maximum2124679 : IsGreatest (J 2124679) 9591355234978298838 := by
  exact EL.maximum2124679

theorem gap {p : ℕ} (h : Wolstenholme p) : (J p).encard = 7 ∨ 11 ≤ (J p).encard := by
  exact EL.gap h

theorem iff_seven {p : ℕ} (h : Wolstenholme p) : (J p).encard = 7 ↔ z p = 2 ∧ q p = 0 := by
  exact EL.iff_seven h

end Palomar
end EL
