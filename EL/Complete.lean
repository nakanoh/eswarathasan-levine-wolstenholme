module

public import EL.Formula
public import EL.Instance
public import EL.Orders

@[expose] public section

namespace EL

local instance : Fact (Nat.Prime 2124679) := ⟨prime2124679⟩

theorem exact2124679 :
    J 2124679 = {2124679 - 1, 2124679^2 - 2124679, 2124679^2 - 1,
      2124679^3 - 2124679^2, 2124679^3 - 2124679^2 + 2124679 - 1, 2124679^3 - 2124679, 2124679^3 - 1} :=
  classification wolstenholme2124679 z2124679 q2124679

theorem explicit2124679 : EswarathasanLevineConjecture.harmonicNumDivisibleSet 2124679 =
    {2124678, 4514258728362, 4514260853040, 9591350720717445798, 9591350720719570476,
      9591355234976174160, 9591355234978298838} := by
  exact exact2124679

theorem card2124679 : (J 2124679).encard = 7 :=
  (iff_seven wolstenholme2124679).mpr ⟨z2124679, q2124679⟩

theorem finite2124679 : (J 2124679).Finite :=
  Set.finite_of_encard_eq_coe (k := 7) card2124679

theorem ncard2124679 : (J 2124679).ncard = 7 :=
  (iff_seven_ncard wolstenholme2124679).mpr ⟨z2124679, q2124679⟩

theorem maximum2124679 : IsGreatest (J 2124679) 9591355234978298838 := by
  change IsGreatest (EswarathasanLevineConjecture.harmonicNumDivisibleSet 2124679) _
  rw [explicit2124679]
  constructor
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  · intro n hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem no_four_digits {n : ℕ} (hn : 2124679^3 ≤ n) : n ∉ J 2124679 := by
  intro h
  exact (show 9591355234978298838 < 2124679^3 by decide).not_ge
    (hn.trans (maximum2124679.2 h))

/-- Compare only the natural indices before transporting a valuation.
This avoids reducing the rational sum at a multi-quintillion index. -/
private theorem reindex_val {p n m : ℕ} {k : ℤ}
    (v : padicValRat p (harmonic n) = k) (e : n = m) :
    padicValRat p (harmonic m) = k := e ▸ v

theorem valuations2124679 :
    padicValRat 2124679 (harmonic (2124679 - 1)) = 3 ∧
    padicValRat 2124679 (harmonic (2124679^2 - 2124679)) = 2 ∧
    padicValRat 2124679 (harmonic (2124679^2 - 1)) = 2 ∧
    padicValRat 2124679 (harmonic (2124679^3 - 2124679^2)) = 1 ∧
    padicValRat 2124679 (harmonic (2124679^3 - 2124679^2 + 2124679 - 1)) = 1 ∧
    padicValRat 2124679 (harmonic (2124679^3 - 2124679)) = 1 ∧
    padicValRat 2124679 (harmonic (2124679^3 - 1)) = 1 := by
  have h : Wolstenholme 2124679 := wolstenholme2124679
  have hq : q 2124679 = 0 := q2124679
  have hz : (0 : ℕ) = 0 ∨ 0 = 2124679 - 1 := .inl rfl
  have hr : 2124679 - 1 = 0 ∨ 2124679 - 1 = 2124679 - 1 := .inr rfl
  exact ⟨val_first h hq,
    reindex_val (val_second h hq hz) (by decide +kernel),
    reindex_val (val_second h hq hr) (by decide +kernel),
    reindex_val (val_third h hq hz hz) (by decide +kernel),
    reindex_val (val_third h hq hz hr) (by decide +kernel),
    reindex_val (val_third h hq hr hz) (by decide +kernel),
    reindex_val (val_third h hq hr hr) (by decide +kernel)⟩

/-- The lower bound is attained, even when all cardinalities are taken in ℕ∞. -/
theorem minimum_seven :
    IsLeast {k : ENat | ∃ p, Wolstenholme p ∧ (J p).encard = k} 7 := by
  refine ⟨⟨2124679, wolstenholme2124679, card2124679⟩, ?_⟩
  rintro _ ⟨p, h, rfl⟩
  exact lower h

end EL
