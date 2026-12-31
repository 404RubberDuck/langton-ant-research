import TriReplayA

/-!
Group zero, circuit 2. Check all the turns and the resulting board.
-/
namespace Threefold

set_option maxRecDepth 50000
set_option maxHeartbeats 38000000
set_option Elab.async false

/-- Group zero, row 5. Each pre-turn square has the prescribed
color and avoids H. Board 6 is the exact resulting board. -/
theorem replay5 : Verified excluded (r5.entry 0) board5 board6 (r5.word 0) :=
  validated (by decide +kernel)

#print axioms replay5

/-- Group zero, row 6. Each pre-turn square has the prescribed
color and avoids H. Board 7 is the exact resulting board. -/
theorem replay6 : Verified excluded (r6.entry 0) board6 board7 (r6.word 0) :=
  validated (by decide +kernel)

#print axioms replay6

/-- Group zero, row 7. Each pre-turn square has the prescribed
color and avoids H. Board 8 is the exact resulting board. -/
theorem replay7 : Verified excluded (r7.entry 0) board7 board8 (r7.word 0) :=
  validated (by decide +kernel)

#print axioms replay7

/-- Group zero, row 8. Each pre-turn square has the prescribed
color and avoids H. Board 9 is the exact resulting board. -/
theorem replay8 : Verified excluded (r8.entry 0) board8 board9 (r8.word 0) :=
  validated (by decide +kernel)

#print axioms replay8

/-- Group zero, row 9. Each pre-turn square has the prescribed
color and avoids H. Board 10 is the exact resulting board. -/
theorem replay9 : Verified excluded (r9.entry 0) board9 board10 (r9.word 0) :=
  validated (by decide +kernel)

#print axioms replay9

end Threefold
