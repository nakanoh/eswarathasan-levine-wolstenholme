module

public import EL.Digits
public import EL.Valuation

@[expose] public section

namespace EL

variable {p b d : ℕ} [hp : Fact p.Prime]

/-- If there is no lifting digit, even digit zero fails. -/
theorem coefficient_nonzero (hq : q p = 0) : ¬ Reg p (coefficient p / (p : ℚ)) := by
  intro hc
  have hm : 0 ∈ Q p := mem_Q.mpr ⟨hp.out.pos, by simpa using hc⟩
  exact (Finset.card_pos.mpr ⟨0, hm⟩).ne' hq

theorem val_first (h : Wolstenholme p) (hq : q p = 0) :
    padicValRat p (harmonic (p - 1)) = 3 := by
  apply val_of_reg (k := 3) (by decide) h.reg
  rw [pow_succ, ← div_div]
  exact coefficient_nonzero hq

theorem val_second (h : Wolstenholme p) (hq : q p = 0) (hb : b = 0 ∨ b = p - 1) :
    padicValRat p (harmonic ((p - 1) * p + b)) = 2 := by
  apply val_of_reg (k := 2) (by decide) (second_reg h hb)
  intro ht
  apply coefficient_nonzero hq
  convert ht.sub (second_order h hb) using 1
  unfold coefficient
  ring

theorem val_third (h : Wolstenholme p) (hq : q p = 0) (hb : b = 0 ∨ b = p - 1)
    (hd : d = 0 ∨ d = p - 1) :
    padicValRat p (harmonic (((p - 1) * p + b) * p + d)) = 1 := by
  have he := third_order h hb hd
  apply val_of_reg (k := 1) (by decide)
  · rw [pow_one]
    simpa only [sub_add_cancel] using he.down.add h.reg
  · intro ht
    apply coefficient_nonzero hq
    convert ht.sub he using 1
    ring

end EL
