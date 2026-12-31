import TriReplayC

/-!
The first three circuits supply the base case for every later group.
The theorem actual identifies every position, heading and turn of the
ordinary ant defined in Challenge.lean.
-/

namespace Threefold
open Ant Corner Twin

set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

/-- Starting from board0, all 68720 updates of group zero use the
required colors, miss H and leave board15 everywhere on ℤ². -/
theorem replay : Verified excluded (r0.entry 0) board0 board15 (triple 0) :=
  ((((replay0.join replay1 (section0.finish 0)).join (replay2.join replay3 (section2.finish 0)) ((section0.join section1).finish 0)).join replay4 (((section0.join section1).join (section2.join section3)).finish 0)).join ((((replay5.join replay6 (section5.finish 0)).join (replay7.join replay8 (section7.finish 0)) ((section5.join section6).finish 0)).join replay9 (((section5.join section6).join (section7.join section8)).finish 0)).join (((replay10.join replay11 (section10.finish 0)).join (replay12.join replay13 (section12.finish 0)) ((section10.join section11).finish 0)).join replay14 (((section10.join section11).join (section12.join section13)).finish 0)) ((((section5.join section6).join (section7.join section8)).join section9).finish 0)) ((((section0.join section1).join (section2.join section3)).join section4).finish 0))

/-- The explicit finite set B₀ in physical coordinates. -/
def seed : Finset Cell := seedAt center board0

/-- For every centered z the actual starting paint at physical
z + (−300,−239) agrees with the input mask, zero outside the window. -/
theorem seed_eq : translated center (run seed 0) = bit board0 :=
  seedAt_eq center board0

/-- Group zero supplies the complete infinite induction hypotheses. -/
theorem certified : Base drawing seed (bit excluded) (bit board15) := by
  refine ⟨closed comparisons, ?_⟩
  change Carries f (bit excluded) (r0.entry 0) (triple 0)
    (translated center (run seed 0)) (bit board15)
  rw [seed_eq]
  refine ⟨replay.legal,?_,agreement comparisons⟩
  intro z e
  by_contra v
  rw [(replay.bounds z v).2] at e
  contradiction

attribute [local irreducible] seed

/-- For every n and every update j in group n, the true position,
heading and a(t_n+j) are the ones in checks/words.txt. The pose
function converts physical positions back to Corner coordinates. -/
theorem actual (n j : Nat) (lt : j < (triple n).length) :
    pose (run seed (ticks n + j)) = slide center (stop (r0.entry n) ((triple n).take j)) ∧
    ((triple n).map letter)[j]? = some (turn (run seed (ticks n+j))) :=
  certified.atStep n j lt

/-- At t_n = 192 n² + 68528 n the ordinary ant is at (2n,2n)
facing north, starting with the exhibited finite black set. -/
theorem mark (n : Nat) :
    (run seed (ticks n)).pos = (2*(n:ℤ),2*(n:ℤ)) ∧
    (run seed (ticks n)).heading = 0 := by
  have loc : pose (run seed (ticks n)) = slide center (r0.entry n) := (certified.stage n).1
  have pos := congrArg (fun s : Pose => physical s.1) loc
  have dir := congrArg (fun s : Pose => s.2) loc
  constructor
  · simp only [pose,from_paper] at pos
    rw [pos]
    simp [physical,slide,plus,center,Row.entry,r0,moved,drift,scale,shift]
    constructor <;> omega
  · change e (run seed (ticks n)).heading = (0,1) at dir
    exact (show ∀ i : Fin 4, e i = (0,1) → i = 0 by decide +kernel) _ dir

#print axioms replay
#print axioms seed_eq
#print axioms certified
#print axioms actual
#print axioms mark
end Threefold
