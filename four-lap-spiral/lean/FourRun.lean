import Assembly
import Agreement
import QLRow0
import QLRow1
import QLRow2
import QLRow3
import QLRow4
import QLRow5
import QLRow6
import QLRow7
import QLRow8
import QLRow9
import QLRow10
import QLRow11
import QLRow12
import QLRow13
import QLRow14
import QLRow15

/-!
The sixteen rows in checks/words.txt specify the proposed turns.
Theorem actual proves that the ordinary ant makes them all. Theorem mark
uses the physical coordinates of Challenge.lean.
-/

namespace Quad
open Ant Corner Twin Third

set_option maxRecDepth 150000
set_option maxHeartbeats 40000000

def lapA (k : Nat) : Word :=
  (r0.word k ++ r1.word k) ++ (r2.word k ++ r3.word k)

def lapB (k : Nat) : Word :=
  (r4.word k ++ r5.word k) ++ (r6.word k ++ r7.word k)

def lapC (k : Nat) : Word :=
  (r8.word k ++ r9.word k) ++ (r10.word k ++ r11.word k)

def lapD (k : Nat) : Word :=
  (r12.word k ++ r13.word k) ++ (r14.word k ++ r15.word k)

def quad (k : Nat) : Word := (lapA k ++ lapB k) ++ (lapC k ++ lapD k)

/-- Lap 1 starts at row 0. It has 113422 + 128k steps and one net revolution. -/
theorem partA : Part holes g0 g4 r0.entry r4.entry lapA 113422 128 1 :=
  ((packRow fit0 section0 legal0 (by decide +kernel) (by decide +kernel)).join
    (packRow fit1 section1 legal1 (by decide +kernel) (by decide +kernel))).join
    ((packRow fit2 section2 legal2 (by decide +kernel) (by decide +kernel)).join
      (packRow fit3 section3 legal3 (by decide +kernel) (by decide +kernel)))

/-- Lap 2 starts at row 4. It has 129364 + 128k steps and one net revolution. -/
theorem partB : Part holes g4 g8 r4.entry r8.entry lapB 129364 128 1 :=
  ((packRow fit4 section4 legal4 (by decide +kernel) (by decide +kernel)).join
    (packRow fit5 section5 legal5 (by decide +kernel) (by decide +kernel))).join
    ((packRow fit6 section6 legal6 (by decide +kernel) (by decide +kernel)).join
      (packRow fit7 section7 legal7 (by decide +kernel) (by decide +kernel)))

/-- Lap 3 starts at row 8. It has 112698 + 128k steps and one net revolution. -/
theorem partC : Part holes g8 g12 r8.entry r12.entry lapC 112698 128 1 :=
  ((packRow fit8 section8 legal8 (by decide +kernel) (by decide +kernel)).join
    (packRow fit9 section9 legal9 (by decide +kernel) (by decide +kernel))).join
    ((packRow fit10 section10 legal10 (by decide +kernel) (by decide +kernel)).join
      (packRow fit11 section11 legal11 (by decide +kernel) (by decide +kernel)))

/-- Lap 4 starts at row 12. It has 129684 + 128k steps and one net revolution. -/
theorem partD : Part holes g12 g16 r12.entry (fun k => r0.entry (k+1)) lapD 129684 128 1 :=
  ((packRow fit12 section12 legal12 (by decide +kernel) (by decide +kernel)).join
    (packRow fit13 section13 legal13 (by decide +kernel) (by decide +kernel))).join
    ((packRow fit14 section14 legal14 (by decide +kernel) (by decide +kernel)).join
      (packRow fit15 section15 legal15 (by decide +kernel) (by decide +kernel)))

/-- In group k the 16 rows give a word of length 485168+512k
with four net crossings of the western cut. At k=0 it maps
the input mask to g16 while missing the entire excluded set. -/
theorem whole : Part holes g0 g16 r0.entry (fun k => r0.entry (k+1)) quad 485168 512 4 :=
  (partA.join partB).join (partC.join partD)

def ticks (k : Nat) := 256*k^2 + 484912*k

/-- The cumulative group times are t_k = 256 k² + 484912 k. -/
theorem tick_add (k : Nat) : ticks k + (quad k).length = ticks (k+1) := by
  rw [whole.geom.count]
  unfold ticks
  ring

/-- (585,-3296) in physical coordinates. -/
def center : Cell := (577,-3256)

def drawing : Drawing where
  offset := center
  g := f
  start := r0.entry
  word := quad
  time := ticks
  zero := by decide +kernel
  setup := by decide +kernel
  join := whole.geom.finish
  clock := tick_add
  echo := whole.geom.histories

/-- All black cells at time zero in the actual grid. -/
def seed : Finset Cell := seedAt center g0

/-- Its centered board equals g0 at every site, including outside
the window. -/
theorem seed_eq : translated center (run seed 0) = bit g0 :=
  seedAt_eq center g0

/-- This finite board realizes the entire growing drawing. -/
theorem certified : Base drawing seed (bit holes) (bit g16) :=
  beginRun (D := drawing) whole.replay agreement.1 agreement.2

attribute [local irreducible] seed

/-- For every k and step j in group k, the actual ant follows
the stated pose and executes the j-th turn of quad k. -/
theorem actual (k j : Nat) (lt : j < (quad k).length) :
    pose (run seed (ticks k+j)) = slide center (stop (r0.entry k) ((quad k).take j)) ∧
    ((quad k).map letter)[j]? = some (turn (run seed (ticks k+j))) :=
  certified.atStep k j lt

/-- At time 256 k² + 484912 k the ant faces north at (−2k,2k). -/
theorem mark (k : Nat) :
    (run seed (ticks k)).pos = (-2*(k:ℤ),2*(k:ℤ)) ∧
    (run seed (ticks k)).heading = 0 := by
  have loc : pose (run seed (ticks k)) = slide center (r0.entry k) := (certified.stage k).1
  have pos := congrArg (fun s : Pose => physical s.1) loc
  have dir := congrArg (fun s : Pose => s.2) loc
  constructor
  · simp only [pose,from_paper] at pos
    rw [pos]
    simp [physical,slide,plus,center,Row.entry,r0,moved,drift,scale,shift]
    constructor <;> omega
  · change e (run seed (ticks k)).heading = (0,1) at dir
    exact (show ∀ i : Fin 4, e i = (0,1) → i = 0 by decide +kernel) _ dir

#print axioms partA
#print axioms partB
#print axioms partC
#print axioms partD
#print axioms whole
#print axioms tick_add
#print axioms seed_eq
#print axioms certified
#print axioms actual
#print axioms mark

end Quad
