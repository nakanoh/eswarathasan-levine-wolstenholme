module

public import Init

@[expose] public section

namespace EL

/-- Prefix and reflected-pair sums represented by numerators and denominators. -/
structure Mark where
  n : Nat
  d : Nat
  u : Nat
  v : Nat

def nextMark (p i : Nat) (s : Mark) : Mark :=
  ⟨(i * s.n + s.d) % p, (i * s.d) % p,
   (i * (p - i) * s.u + p * s.v) % (p ^ 4),
   (i * (p - i) * s.v) % (p ^ 4)⟩

def good (p c : Nat) (s : Mark) : Prop :=
  s.n ≠ 0 ∧ (s.n + c * s.d) % p ≠ 0

/-- A certificate of both nonvanishing conditions at every nonempty prefix. -/
inductive Checked (p c : Nat) : Nat → Mark → Prop where
  | start : Checked p c 0 ⟨0, 1, 0, 1⟩
  | step {i : Nat} {s : Mark} : Checked p c i s → good p c (nextMark p (i+1) s) →
      Checked p c (i+1) (nextMark p (i+1) s)

/-- Use the primitive natural-number operations so the kernel can reduce a
    whole chunk. Both accumulators for the full sum use modulus p^4. -/
def walk (p c P : Nat) (t : Mark) (k : Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec
    (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Bool)
    (fun _ n d u v =>
      Nat.beq n t.n && Nat.beq d t.d && Nat.beq u t.u && Nat.beq v t.v)
    (fun _ go i n d u v =>
      let j := Nat.add i 1
      let w := Nat.mul j (Nat.sub p j)
      let a := Nat.mod (Nat.add (Nat.mul j n) d) p
      let b := Nat.mod (Nat.mul j d) p
      bif Nat.beq a 0 then false else
      bif Nat.beq (Nat.mod (Nat.add a (Nat.mul c b)) p) 0 then false else
      go j a b (Nat.mod (Nat.add (Nat.mul w u) (Nat.mul p v)) P)
        (Nat.mod (Nat.mul w v) P)) k

/-- A chunk connects two explicit checkpoints without assuming either the
    supplied endpoint or any of the intermediate nonvanishing facts. -/
theorem walk_sound {p c : Nat} (k : Nat) {t : Mark} {i : Nat} {s : Mark}
    (hs : Checked p c i s)
    (h : walk p c (p ^ 4) t k i s.n s.d s.u s.v = true) :
    Checked p c (i+k) t := by
  induction k generalizing i s with
  | zero =>
    change (Nat.beq s.n t.n && Nat.beq s.d t.d && Nat.beq s.u t.u && Nat.beq s.v t.v) = true at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with ⟨⟨⟨hn, hd⟩, hu⟩, hv⟩
    have st : s = t := by cases s; cases t; simp_all
    exact st ▸ hs
  | succ k ih =>
    let r := nextMark p (i+1) s
    change (bif Nat.beq r.n 0 then false else
      bif Nat.beq ((r.n + c * r.d) % p) 0 then false else
        walk p c (p ^ 4) t k (i+1) r.n r.d r.u r.v) = true at h
    by_cases hn : r.n = 0
    · simp [hn] at h
    by_cases hd : (r.n + c * r.d) % p = 0
    · simp [hd] at h
    have hr : Checked p c (i+1) r := hs.step ⟨hn, hd⟩
    rw [← Nat.add_assoc, Nat.add_right_comm]
    exact ih hr (by simpa [hn, hd] using h)
end EL
