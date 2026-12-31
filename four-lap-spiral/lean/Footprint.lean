import Geometry
import Rows

/-!
The positions visited in the next group are the inverse image,
under the partner map, of the positions visited in this group.
-/

namespace Quad
open Ant Corner Twin Third

def occurs (o : Cell) (B : Finset Cell) (a b : Nat) (z : Cell) : Prop :=
  ∃ t, a ≤ t ∧ t < b ∧ point B t = physical (plus o z)

private theorem was_read (p : Pose) (w : Word) (z : Cell) (h : history z p w ≠ []) :
    ∃ j < w.length, (stop p (w.take j)).1 = z := by
  induction w generalizing p with
  | nil => contradiction
  | cons b w ih =>
    by_cases e : p.1 = z
    · exact ⟨0, by simp, by simpa [stop] using e⟩
    rw [history,if_neg e] at h
    obtain ⟨j,l,g⟩ := ih _ h
    exact ⟨j+1, by simpa using l, by simpa [stop] using g⟩

variable {D : Drawing} {B : Finset Cell} {H d : Corner.Board}

/-- The physical site corresponding to z occurs before some turn during
group n exactly when the group's visit list at z is nonempty. -/
theorem occurs_iff (cert : Base D B H d) (n : Nat) (z : Cell) :
    occurs D.offset B (D.time n) (D.time (n+1)) z ↔
      history z (D.start n) (D.word n) ≠ [] := by
  rw [occurs, ← D.clock]
  have atPos (j : Nat) (lt : j < (D.word n).length) :
      point B (D.time n+j) = physical (plus D.offset (stop (D.start n) ((D.word n).take j)).1) := by
    have e := congrArg (fun p : Pose => physical p.1) (cert.atStep n j lt).1
    simpa only [pose,from_paper,slide,point] using e
  constructor
  · rintro ⟨t,lo,hi,e⟩
    have lt : t-D.time n < (D.word n).length := by omega
    have r := atPos _ lt
    rw [Nat.add_sub_of_le lo, e] at r
    simp only [physical,plus,Prod.mk.injEq] at r
    have a : z = (stop (D.start n) ((D.word n).take (t-D.time n))).1 := by
      ext <;> omega
    rw [a]
    exact reads _ _ _ lt
  · intro hit
    obtain ⟨j,lt,e⟩ := was_read _ _ _ hit
    exact ⟨D.time n+j, by omega, by omega, by rw [atPos j lt, e]⟩

/-- Exact support pullback between successive half-open time intervals. -/
theorem occurs_next (cert : Base D B H d) (n : Nat) (z : Cell) :
    occurs D.offset B (D.time (n+1)) (D.time (n+2)) z ↔
    occurs D.offset B (D.time n) (D.time (n+1)) (D.g z) := by
  rw [occurs_iff cert, occurs_iff cert, D.echo]

#print axioms occurs_iff
#print axioms occurs_next
end Quad
