module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.List.Chain

@[expose] public section

/-!
# Counting the first four levels of the harmonic tree

The only inputs here are digit rules and closure under deleting a final digit.
All counts use extended natural numbers, so no finiteness hypothesis is needed.
-/

namespace EL

/-- The digit rules needed for the minimum and the gap. -/
structure Tree (p : ℕ) (J : Set ℕ) (Z Q : Finset ℕ) : Prop where
  hp : 3 ≤ p
  zlt : ∀ a ∈ Z, a < p
  qlt : ∀ a ∈ Q, a < p
  left : 0 ∈ Z
  right : p - 1 ∈ Z
  parent : ∀ n ∈ J, n / p = 0 ∨ n / p ∈ J
  first : ∀ a < p, a ∈ J ↔ a ≠ 0 ∧ a ∈ Z
  second : ∀ a < p, (p - 1) * p + a ∈ J ↔ a ∈ Z
  third : ∀ b, (b = 0 ∨ b = p - 1) → ∀ a < p, ((p - 1) * p + b) * p + a ∈ J ↔ a ∈ Z
  fourth : ∀ b, (b = 0 ∨ b = p - 1) → ∀ d, (d = 0 ∨ d = p - 1) → ∀ a < p,
    (((p - 1) * p + b) * p + d) * p + a ∈ J ↔ a ∈ Q

/-- The first three levels obtained from the two endpoint digits. -/
def seven (p : ℕ) : Set ℕ :=
  {p - 1, (p - 1) * p + 0, (p - 1) * p + (p - 1),
    ((p - 1) * p + 0) * p + 0, ((p - 1) * p + 0) * p + (p - 1),
    ((p - 1) * p + (p - 1)) * p + 0, ((p - 1) * p + (p - 1)) * p + (p - 1)}

variable {p : ℕ} {J : Set ℕ} {Z Q : Finset ℕ}

private theorem next_lt {x y a : ℕ} (h : x < y) (ha : a < p) :
    x * p + a < y * p := by
  have ht := Nat.mul_le_mul_right p h
  rw [Nat.succ_mul] at ht
  omega

private theorem separators (hp : 3 ≤ p) :
    let r := p - 1
    let u := r * p + 0
    let v := r * p + r
    let x := u * p + 0
    let y := v * p + 0
    r < u ∧ v < x ∧ x + r < y ∧ y + r < x * p := by
  dsimp
  have hr : p - 1 < p := by omega
  have h₁ : p - 1 < (p - 1) * p := by
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < p by omega) (show 0 < p - 1 by omega)
  have h₂ := next_lt h₁ hr
  have h₃ := next_lt (show (p - 1) * p < (p - 1) * p + (p - 1) by omega) hr
  have h₄ := next_lt h₂ hr
  omega

theorem seven_encard (hp : 3 ≤ p) : (seven p).encard = 7 := by
  let r := p - 1
  let u := r * p + 0
  let v := r * p + r
  let x := u * p + 0
  let y := v * p + 0
  let L := [r, u, v, x, x + r, y, y + r]
  have e : seven p = (L.toFinset : Set ℕ) := by
    ext i
    simp [L, r, u, v, x, y, seven]
  obtain ⟨h₁,h₂,h₃,_⟩ := separators hp
  have hs : L.IsChain (· < ·) := by
    simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨h₁, Nat.add_lt_add_left (show 0 < r by unfold r; omega) _, h₂,
      by omega, h₃, by omega⟩
  rw [e, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hs.pairwise.nodup]
  rfl

theorem Tree.seven_subset (h : Tree p J Z Q) : seven p ⊆ J := by
  have hp := h.hp
  have f := (h.first _ (h.zlt _ h.right)).mpr ⟨by omega, h.right⟩
  have s := fun a (ha : a ∈ Z) => (h.second a (h.zlt _ ha)).mpr ha
  have t := fun b (hb : b = 0 ∨ b = p - 1) a (ha : a ∈ Z) =>
    (h.third b hb a (h.zlt _ ha)).mpr ha
  intro i hi
  simp only [seven, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact f
  · exact s _ h.left
  · exact s _ h.right
  · exact t _ (.inl rfl) _ h.left
  · exact t _ (.inl rfl) _ h.right
  · exact t _ (.inr rfl) _ h.left
  · exact t _ (.inr rfl) _ h.right

theorem Tree.lower (h : Tree p J Z Q) : 7 ≤ J.encard := by
  rw [← seven_encard h.hp]
  exact Set.encard_le_encard h.seven_subset

private theorem eleven {L : List ℕ} (hl : L.length = 11) (hc : L.IsChain (· < ·))
    (hj : ∀ i ∈ L, i ∈ J) : 11 ≤ J.encard := by
  have e : (L.toFinset : Set ℕ) ⊆ J := fun i hi => hj i (List.mem_toFinset.mp hi)
  have h := Set.encard_le_encard e
  rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hc.pairwise.nodup, hl] at h
  exact h

/-- An interior zero gives one extra index at level one, one at level two
and two at level three. -/
theorem Tree.interior (h : Tree p J Z Q) {a : ℕ} (ha : a ∈ Z)
    (ha₀ : a ≠ 0) (har : a ≠ p - 1) : 11 ≤ J.encard := by
  let r := p - 1
  let u := r * p + 0
  let v := r * p + r
  let x := u * p + 0
  let y := v * p + 0
  have hp := h.hp
  have hap := h.zlt _ ha
  have h₀ : 0 < a := by omega
  have h₁ : a < r := by omega
  obtain ⟨h₂,h₃,h₄,_⟩ := separators hp
  apply eleven (L := [a, r, u, u + a, v, x, x + a, x + r, y, y + a, y + r]) rfl
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨h₁, h₂, by omega, by omega, h₃, by omega, by omega, h₄, by omega, by omega⟩
  · have f := (h.first _ (h.zlt _ h.right)).mpr ⟨by omega, h.right⟩
    have s := fun i (hi : i ∈ Z) => (h.second i (h.zlt _ hi)).mpr hi
    have t := fun b (hb : b = 0 ∨ b = p - 1) i (hi : i ∈ Z) =>
      (h.third b hb i (h.zlt _ hi)).mpr hi
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(h.first _ hap).mpr ⟨ha₀, ha⟩, f, s _ h.left, s _ ha, s _ h.right,
      t _ (.inl rfl) _ h.left, t _ (.inl rfl) _ ha, t _ (.inl rfl) _ h.right,
      t _ (.inr rfl) _ h.left, t _ (.inr rfl) _ ha, t _ (.inr rfl) _ h.right⟩

/-- A single successful final digit supplies four distinct level-four indices. -/
theorem Tree.lift (h : Tree p J Z Q) {a : ℕ} (ha : a ∈ Q) : 11 ≤ J.encard := by
  let r := p - 1
  let u := r * p + 0
  let v := r * p + r
  let x := u * p + 0
  let y := v * p + 0
  have hp := h.hp
  have hpp : 0 < p := by omega
  obtain ⟨h₁,h₂,h₃,h₄⟩ := separators hp
  have hx : x < x + r := by omega
  have hy : y < y + r := by omega
  have strict := fun i j (hij : i < j) => Nat.add_lt_add_right
    (Nat.mul_lt_mul_of_pos_right hij hpp) a
  apply eleven (L := [r, u, v, x, x + r, y, y + r,
    x * p + a, (x + r) * p + a, y * p + a, (y + r) * p + a]) rfl
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨h₁, by omega, h₂, hx, h₃, hy, lt_of_lt_of_le h₄ (Nat.le_add_right _ _),
      strict _ _ hx, strict _ _ h₃, strict _ _ hy⟩
  · have f := (h.first _ (h.zlt _ h.right)).mpr ⟨by omega, h.right⟩
    have s := fun i (hi : i ∈ Z) => (h.second i (h.zlt _ hi)).mpr hi
    have t := fun b (hb : b = 0 ∨ b = p - 1) i (hi : i ∈ Z) =>
      (h.third b hb i (h.zlt _ hi)).mpr hi
    have w := fun b (hb : b = 0 ∨ b = p - 1) d (hd : d = 0 ∨ d = p - 1) =>
      (h.fourth b hb d hd a (h.qlt _ ha)).mpr ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨f, s _ h.left, s _ h.right,
      t _ (.inl rfl) _ h.left, t _ (.inl rfl) _ h.right,
      t _ (.inr rfl) _ h.left, t _ (.inr rfl) _ h.right,
      w _ (.inl rfl) _ (.inl rfl), w _ (.inl rfl) _ (.inr rfl),
      w _ (.inr rfl) _ (.inl rfl), w _ (.inr rfl) _ (.inr rfl)⟩

private theorem Tree.endpoints (h : Tree p J Z Q) : ({0, p - 1} : Finset ℕ) ⊆ Z := by
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact h.left
  · exact h.right

private theorem endpoints_card (hp : 3 ≤ p) : ({0, p - 1} : Finset ℕ).card = 2 := by
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega)]
  rfl

private theorem Tree.not_small (h : Tree p J Z Q) (he : ¬(Z.card = 2 ∧ Q.card = 0)) :
    11 ≤ J.encard := by
  by_cases hz : Z.card = 2
  · have hq : 0 < Q.card := Nat.pos_of_ne_zero fun e => he ⟨hz, e⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hq
    exact h.lift ha
  · have hle := Finset.card_le_card h.endpoints
    have hlt : ({0, p - 1} : Finset ℕ).card < Z.card :=
      lt_of_le_of_ne hle fun e => hz (e.symm.trans (endpoints_card h.hp))
    obtain ⟨a, ha, hex⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hex
    exact h.interior ha hex.1 hex.2

/-- The parent rule excludes all later levels once the fourth level is empty. -/
theorem Tree.exact_set (h : Tree p J Z Q) (hz : Z.card = 2) (hq : Q.card = 0) :
    J = seven p := by
  have hp := h.hp
  have e : ({0, p - 1} : Finset ℕ) = Z :=
    Finset.eq_of_subset_of_card_le h.endpoints (by rw [hz, endpoints_card hp])
  have ends : ∀ i ∈ Z, i = 0 ∨ i = p - 1 := by
    rw [← e]
    simp
  have dead := fun b (hb : b = 0 ∨ b = p - 1) d (hd : d = 0 ∨ d = p - 1) a (ha : a < p)
      (hi : (((p - 1) * p + b) * p + d) * p + a ∈ J) =>
    (Finset.card_pos.mpr ⟨a, (h.fourth b hb d hd a ha).mp hi⟩).ne' hq
  refine Set.Subset.antisymm ?_ h.seven_subset
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact ((h.first _ (by omega)).mp hn).1 rfl
    have hd : n / p = 0 ∨ n / p ∈ seven p :=
      (h.parent n hn).imp_right (ih _ (Nat.div_lt_self (by omega) (by omega)))
    have decomp : n = (n / p) * p + n % p := by
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod n p).symm
    have ha := Nat.mod_lt n (show 0 < p by omega)
    rw [decomp] at hn ⊢
    simp only [seven, Set.mem_insert_iff, Set.mem_singleton_iff] at hd ⊢
    rcases hd with hq₀ | hq₁ | hq₂ | hq₃ | hq₄ | hq₅ | hq₆ | hq₇
    · rw [hq₀, Nat.zero_mul, Nat.zero_add] at hn ⊢
      obtain ⟨hnz, hz'⟩ := (h.first _ ha).mp hn
      exact .inl ((ends _ hz').resolve_left hnz)
    · rw [hq₁] at hn ⊢
      rcases ends _ ((h.second _ ha).mp hn) with he|he
      · rw [he]; exact .inr (.inl rfl)
      · rw [he]; exact .inr (.inr (.inl rfl))
    · rw [hq₂] at hn ⊢
      rcases ends _ ((h.third _ (.inl rfl) _ ha).mp hn) with he|he
      · rw [he]; exact .inr (.inr (.inr (.inl rfl)))
      · rw [he]; exact .inr (.inr (.inr (.inr (.inl rfl))))
    · rw [hq₃] at hn ⊢
      rcases ends _ ((h.third _ (.inr rfl) _ ha).mp hn) with he|he
      · rw [he]; exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
      · rw [he]; exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
    · rw [hq₄] at hn
      exact (dead _ (.inl rfl) _ (.inl rfl) _ ha hn).elim
    · rw [hq₅] at hn
      exact (dead _ (.inl rfl) _ (.inr rfl) _ ha hn).elim
    · rw [hq₆] at hn
      exact (dead _ (.inr rfl) _ (.inl rfl) _ ha hn).elim
    · rw [hq₇] at hn
      exact (dead _ (.inr rfl) _ (.inr rfl) _ ha hn).elim

theorem Tree.iff_seven (h : Tree p J Z Q) : J.encard = 7 ↔ Z.card = 2 ∧ Q.card = 0 := by
  constructor
  · intro he
    by_contra hg
    have hl := h.not_small hg
    rw [he] at hl
    exact (by decide : ¬(11 : ENat) ≤ 7) hl
  · rintro ⟨hz, hq⟩
    rw [h.exact_set hz hq, seven_encard h.hp]

theorem Tree.gap (h : Tree p J Z Q) : J.encard = 7 ∨ 11 ≤ J.encard := by
  by_cases he : Z.card = 2 ∧ Q.card = 0
  · exact .inl (h.iff_seven.mpr he)
  · exact .inr (h.not_small he)

end EL
