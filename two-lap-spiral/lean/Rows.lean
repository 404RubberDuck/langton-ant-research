import Sides

/-! Building an expanding polygon from finitely checked rows.
No dependency on results of Hao Ke or imfinn. -/

namespace Twin
open Ant Corner

/-- A section in every drawing, with initial and final poses and
an affine update count. The list identities are pointwise in z. -/
structure Section (p r : Nat → Pose) (u : Nat → Word) (a b : Nat) : Prop where
  finish : ∀ n, stop (p n) (u n) = r n
  histories : ∀ n z, history z (p (n+1)) (u (n+1)) = history (f z) (p n) (u n)
  count : ∀ n, (u n).length = a + b*n

/-- Joining successive sections preserves the histories in time order
and adds the two affine formulas for the number of updates. -/
theorem Section.join {p r s : Nat → Pose} {u v : Nat → Word} {a b c d : Nat}
    (A : Section p r u a b) (B : Section r s v c d) :
    Section p s (fun n => u n ++ v n) (a+c) (b+d) := by
  constructor
  · intro n
    rw [stop_join,A.finish,B.finish]
  · intro n z
    rw [history_join,history_join,A.finish,A.finish,A.histories,B.histories]
  · intro n
    rw [List.length_append,A.count,B.count,Nat.add_mul]
    omega

structure Row where
  q : Quarter
  p : Pose
  corner : Word
  v : Word
  m : Nat

namespace Row

def entry (r : Row) (n : Nat) := moved r.q n r.p
def word (r : Row) (n : Nat) := r.corner ++ copies r.v (r.m+n)
def mid (r : Row) := stop r.p r.corner
def check (r : Row) (p' : Pose) (a : Nat) : Bool :=
  decide (0 < r.m) &&
  screens (safe r.q) r.p r.corner &&
  decide (stop r.mid r.v = slide (along r.q) r.mid) &&
  screens (safe r.q) r.mid r.v &&
  screens (safe (nextQ r.q)) (slide (scale (r.m-1) (along r.q)) r.mid) r.v &&
  decide (slide (scale r.m (along r.q)) r.mid = p') &&
  decide (r.corner.length + r.m*r.v.length = a)

structure Fits (r : Row) (p' : Pose) (a : Nat) : Prop where
  fixed : screens (safe r.q) r.p r.corner = true
  lane : Lane r.q r.mid r.v r.m
  endpoint : slide (scale r.m (along r.q)) r.mid = p'
  size : r.corner.length + r.m*r.v.length = a

variable {r : Row} {p' : Pose} {a : Nat}

/-- A finite computation checks every hypothesis on the corner and the
two placements of one copy, including the endpoint and length. -/
theorem checked (h : r.check p' a = true) : r.Fits p' a := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨pos,c⟩,s⟩,n⟩,f⟩,e⟩,u⟩ := h
  exact ⟨c,⟨pos,s,n,f⟩,e,u⟩

private theorem reach (q : Quarter) (p : Pose) (m n : Nat) :
    slide (drift q n) (slide (scale (m+n) (along q)) p) =
    moved (nextQ q) n (slide (scale m (along q)) p) := by
  cases q <;> simp [drift,scale,along,minus,shift,nextQ,slide,moved,plus] <;> omega

/-- Any row meeting the tests satisfies the matching identity and
its exit and length formulas for every n. -/
theorem Fits.sectionOf (h : r.Fits p' a) :
    Section r.entry (fun n => moved (nextQ r.q) n p') r.word a r.v.length := by
  constructor
  · intro n
    rw [entry,moved,word,stop_join,stop_slide,stop_slide,← mid,stop_copies h.lane.step,
      reach,h.endpoint]
  · intro n z
    rw [word,word,history_join,history_join]
    have first (i) : stop (r.entry i) r.corner = moved r.q i r.mid := stop_slide ..
    rw [first,first,entry,entry,fixed_echo h.fixed,h.lane.echo]
  · intro n
    rw [word,List.length_append,copies_length,Nat.add_mul,← Nat.add_assoc,h.size,
      Nat.mul_comm n]

/-- For all 0 ≤ j < |row n| the pre-turn site in the drawing
lies on the designated side, at distance at least 2n + 3. -/
theorem Fits.bound (h : r.Fits p' a) (n j : Nat) (lt : j < (r.word n).length) :
    side r.q n (stop (r.entry n) ((r.word n).take j)).1 := by
  have rule (z : Cell) (u : history z (r.entry n) (r.word n) ≠ []) : side r.q n z := by
    rw [word,history_join] at u
    by_cases e : history z (r.entry n) r.corner = []
    · rw [e,List.nil_append,entry,moved,stop_slide] at u
      exact h.lane.side_bound _ _ _ u
    · exact fixed_side h.fixed e
  exact rule _ (reads _ _ _ lt)

end Row

#print axioms Section.join
#print axioms Row.checked
#print axioms Row.Fits.sectionOf
#print axioms Row.Fits.bound
end Twin
