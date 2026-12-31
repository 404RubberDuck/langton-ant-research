import TriTable
import TriMasks

/-!
Group zero, circuit 1. Check all the turns and the resulting board.
-/
namespace Threefold

set_option maxRecDepth 50000
set_option maxHeartbeats 38000000
set_option Elab.async false

/-- The excluded set is closed and the two boards agree wherever required. -/
theorem comparisons : compareAll board0 board15 excluded = true := by decide +kernel
#print axioms comparisons

/-- Group zero, row 0. Each pre-turn square has the prescribed
color and avoids H. Board 1 is the exact resulting board. -/
theorem replay0 : Verified excluded (r0.entry 0) board0 board1 (r0.word 0) :=
  validated (by decide +kernel)

#print axioms replay0

/-- Group zero, row 1. Each pre-turn square has the prescribed
color and avoids H. Board 2 is the exact resulting board. -/
theorem replay1 : Verified excluded (r1.entry 0) board1 board2 (r1.word 0) :=
  validated (by decide +kernel)

#print axioms replay1

/-- Group zero, row 2. Each pre-turn square has the prescribed
color and avoids H. Board 3 is the exact resulting board. -/
theorem replay2 : Verified excluded (r2.entry 0) board2 board3 (r2.word 0) :=
  validated (by decide +kernel)

#print axioms replay2

/-- Group zero, row 3. Each pre-turn square has the prescribed
color and avoids H. Board 4 is the exact resulting board. -/
theorem replay3 : Verified excluded (r3.entry 0) board3 board4 (r3.word 0) :=
  validated (by decide +kernel)

#print axioms replay3

/-- Group zero, row 4. Each pre-turn square has the prescribed
color and avoids H. Board 5 is the exact resulting board. -/
theorem replay4 : Verified excluded (r4.entry 0) board4 board5 (r4.word 0) :=
  validated (by decide +kernel)

#print axioms replay4

end Threefold
