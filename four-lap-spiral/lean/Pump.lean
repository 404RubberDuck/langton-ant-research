import Corner.Slide

/-!
Transfer of a finite execution to an infinite family of drawings. The
input ant, board, pose, and a(t) are those of the original problem via Challenge
and Corner.Walk. No dependency on theorems of Hao Ke or imfinn.
-/

namespace Twin
open Ant Corner

/-- Check pre-turn sites, omitting the terminal position. -/
def screens (test : Board) (p : Pose) : Word → Bool
  | [] => true
  | b :: w => test p.1 && screens test (advance p b) w

/-- Every occupied pre-turn site in a screened drawing passes the test. -/
theorem screened {test : Board} {p : Pose} {w : Word} {z : Cell}
    (s : screens test p w = true) (u : history z p w ≠ []) : test z = true := by
  induction w generalizing p with
  | nil => exact (u rfl).elim
  | cons b w ih =>
    rw [screens, Bool.and_eq_true] at s
    by_cases e : p.1 = z
    · exact e ▸ s.1
    · rw [history, if_neg e] at u
      exact ih s.2 u

/-- The position at offset j < |w| contributes to its own visit list. -/
theorem reads (p : Pose) (w : Word) (j : Nat) (h : j < w.length) :
    history (stop p (w.take j)).1 p w ≠ [] := by
  induction w generalizing p j with
  | nil => simp at h
  | cons b w ih =>
    cases j with
    | zero => simp [history,stop]
    | succ j =>
      simp only [List.take_succ_cons, stop, history]
      split
      · simp
      · exact ih _ j (Nat.lt_of_succ_lt_succ h)

/-- c is the initial coloring of this part and d the final coloring.
H marks sites not needed for the comparison along g. -/
structure Carries (g : Cell → Cell) (H : Board) (p : Pose) (w : Word)
    (c d : Board) : Prop where
  legal : Legal p w c d
  avoids : ∀ z, H z = true → history z p w = []
  agrees : ∀ z, H (g z) = false → d z = c (g z)

/-- Given the histories U'(z)=U(g z), and g(H) ⊆ H, a correct segment
from c to d extends by the new segment from d, with the same invariants. -/
theorem Carries.next {g : Cell → Cell} {H c d : Board} {p q : Pose} {u v : Word}
    (e : Carries g H p u c d) (closed : ∀ z, H z = true → H (g z) = true)
    (matchup : ∀ z, history z q v = history (g z) p u) :
    ∃ k, Carries g H q v d k := by
  refine ⟨fun z => if H (g z) then d z else d (g z), ?_, ?_, ?_⟩
  · intro z
    rw [matchup]
    cases hz : H (g z) with
    | true =>
      rw [e.avoids _ hz]
      simp [hz, accepts]
    | false =>
      rw [e.agrees z hz]
      simpa only [hz, Bool.false_eq_true, if_false] using e.legal (g z)
  · intro z hz
    rw [matchup, e.avoids _ (closed _ hz)]
  · intro z hz
    simp [hz]

/-- A drawing may have a different word at every iteration n.
Coordinates are relative to physical(offset), and g is any site map. -/
structure Drawing where
  offset : Cell
  g : Cell → Cell
  start : Nat → Pose
  word : Nat → Word
  time : Nat → Nat
  zero : time 0 = 0
  setup : slide offset (start 0) = origin
  join : ∀ n, stop (start n) (word n) = start (n+1)
  clock : ∀ n, time n + (word n).length = time (n+1)
  echo : ∀ n z, history z (start (n+1)) (word (n+1)) =
    history (g z) (start n) (word n)

def translated (o : Cell) (s : State) : Board := fun z => colors s (plus o z)

private theorem move {o : Cell} {p : Pose} {w : Word} {s : State} {d : Board}
    (ok : Legal p w (translated o s) d) :
    Legal (slide o p) w (colors s) (fun z => d (minus o z)) := by
  intro z
  rw [history_slide]
  simpa [translated,plus,minus] using ok (minus o z)

variable {D : Drawing} {B : Finset Cell} {H d : Board}

/-- The initial certificate is a single finite execution plus a
forward-invariant excluded set and comparison of two colorings. -/
structure Base (D : Drawing) (B : Finset Cell) (H d : Board) : Prop where
  closed : ∀ z, H z = true → H (D.g z) = true
  first : Carries D.g H (D.start 0) (D.word 0) (translated D.offset (run B 0)) d

/-- The actual ant S_t at each t = time n starts a legal copy of word n. -/
theorem Base.stage (h : Base D B H d) (n : Nat) :
    pose (run B (D.time n)) = slide D.offset (D.start n) ∧
    ∃ k, Carries D.g H (D.start n) (D.word n)
      (translated D.offset (run B (D.time n))) k := by
  induction n with
  | zero =>
    rw [D.zero, D.setup]
    exact ⟨initial_pose B, d, h.first⟩
  | succ n ih =>
    obtain ⟨loc,k,e⟩ := ih
    have runit := execute loc (move e.legal)
    have loc' := runit.finish
    rw [D.clock,stop_slide,D.join] at loc'
    have col' : translated D.offset (run B (D.time (n+1))) = k := by
      funext z
      rw [← D.clock, translated, runit.board]
      simp [plus,minus]
    rw [col']
    exact ⟨loc', e.next h.closed (D.echo n)⟩

/-- For every n and every pre-turn offset j of word n the claimed pose
(including heading) and a(time n + j) hold for the ordinary run from B. -/
theorem Base.atStep (h : Base D B H d) (n j : Nat) (lt : j < (D.word n).length) :
    pose (run B (D.time n + j)) = slide D.offset (stop (D.start n) ((D.word n).take j)) ∧
    ((D.word n).map letter)[j]? = some (turn (run B (D.time n + j))) := by
  obtain ⟨loc,k,e⟩ := h.stage n
  have v := (execute loc (move e.legal)).visits j lt
  rw [stop_slide] at v
  exact v

#print axioms screened
#print axioms reads
#print axioms Carries.next
#print axioms Base.stage
#print axioms Base.atStep

end Twin
