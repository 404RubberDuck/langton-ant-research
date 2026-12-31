import TriReplayB

/-!
Group zero, circuit 3. Check all the turns and the resulting board.
-/
namespace Threefold

set_option maxRecDepth 50000
set_option maxHeartbeats 38000000
set_option Elab.async false

/-- Group zero, row 10. Each pre-turn square has the prescribed
color and avoids H. Board 11 is the exact resulting board. -/
theorem replay10 : Verified excluded (r10.entry 0) board10 board11 (r10.word 0) :=
  validated (by decide +kernel)

#print axioms replay10

/-- Group zero, row 11. Each pre-turn square has the prescribed
color and avoids H. Board 12 is the exact resulting board. -/
theorem replay11 : Verified excluded (r11.entry 0) board11 board12 (r11.word 0) :=
  validated (by decide +kernel)

#print axioms replay11

/-- Group zero, row 12. Each pre-turn square has the prescribed
color and avoids H. Board 13 is the exact resulting board. -/
theorem replay12 : Verified excluded (r12.entry 0) board12 board13 (r12.word 0) :=
  validated (by decide +kernel)

#print axioms replay12

/-- Group zero, row 13. Each pre-turn square has the prescribed
color and avoids H. Board 14 is the exact resulting board. -/
theorem replay13 : Verified excluded (r13.entry 0) board13 board14 (r13.word 0) :=
  validated (by decide +kernel)

#print axioms replay13

/-- Group zero, row 14. Each pre-turn square has the prescribed
color and avoids H. Board 15 is the exact resulting board. -/
theorem replay14 : Verified excluded (r14.entry 0) board14 board15 (r14.word 0) :=
  validated (by decide +kernel)

#print axioms replay14

end Threefold
