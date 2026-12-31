import Rows

/-!
The fifth row of each circuit is a fixed-length connector.
It stays in the northeast quarter throughout the expansion.
-/

namespace Threefold
open Ant Corner Quarter Twin

structure Cap where
  p : Pose
  w : Word

namespace Cap

def entry (r : Cap) (n : Nat) := moved ne n r.p
def word (r : Cap) (_ : Nat) := r.w

def test (r : Cap) (p' : Pose) (a : Nat) : Bool :=
  screens (safe ne) r.p r.w &&
  decide (stop r.p r.w = p') &&
  decide (r.w.length = a)

structure Fits (r : Cap) (p' : Pose) (a : Nat) : Prop where
  fixed : screens (safe ne) r.p r.w = true
  endpoint : stop r.p r.w = p'
  size : r.w.length = a

variable {r : Cap} {p' : Pose} {a : Nat}

/-- At group zero the finite test certifies that the connector
has length a, ends in p' and stays in the northeast quadrant. -/
theorem checked (h : r.test p' a = true) : r.Fits p' a := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

/-- In group n every pre-turn site of the fixed connector lies
at least 2n+3 above the horizontal center line in physical coordinates. -/
theorem Fits.bound (h : r.Fits p' a) (n j : Nat) (lt : j < (r.word n).length) :
    side ne n (stop (r.entry n) ((r.word n).take j)).1 :=
  fixed_side h.fixed (reads _ _ _ lt)

/-- The connector has the same length in every group. Its endpoint
in group n is p'+(2n,2n) and its turn lists satisfy Section.histories. -/
theorem Fits.sectionOf (h : r.Fits p' a) :
    Section r.entry (fun n => moved ne n p') r.word a 0 := by
  constructor
  · intro n
    rw [entry,word,moved,stop_slide,h.endpoint,moved]
  · exact fixed_echo h.fixed
  · intro n
    simpa only [word, Nat.zero_mul,Nat.add_zero] using h.size

#print axioms checked
#print axioms Fits.bound
#print axioms Fits.sectionOf
end Cap
end Threefold
