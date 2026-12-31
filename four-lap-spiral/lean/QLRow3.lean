import QLRow2
import QLGrid1
namespace Quad
open Ant Corner Twin Corner.Quarter
set_option maxRecDepth 150000
set_option maxHeartbeats 40000000
/-- The quadrant, length and endpoint checks for row 3. -/
theorem fit3 : r3.Fits r4.p 5659 := Row.checked (by decide +kernel)

/-- For each k, row 3 has the stated endpoints, the history
identity at all sites, and exactly 5659 + 32k updates. -/
theorem section3 : Section r3.entry r4.entry r3.word 5659 32 := by
  rw [← laneSize]
  exact fit3.sectionOf

#print axioms fit3
#print axioms section3
def cut3u0 : List Cut := [⟨13703983,60938,220⟩, ⟨13743153,26119,220⟩, ⟨13751828,23915,220⟩, ⟨13773564,13058,220⟩, ⟨13777866,8732,220⟩, ⟨13777842,8728,220⟩, ⟨13777814,8728,220⟩, ⟨13777786,8728,220⟩, ⟨13777758,8728,220⟩, ⟨13777730,8732,220⟩, ⟨13777702,8732,220⟩, ⟨13777674,8732,220⟩, ⟨13777646,8732,220⟩, ⟨13777622,8728,220⟩, ⟨13777594,8728,220⟩, ⟨13777566,8728,220⟩, ⟨13777538,8728,220⟩, ⟨13777510,8732,220⟩, ⟨13777482,8732,220⟩, ⟨13777454,8732,220⟩, ⟨13777426,8732,220⟩, ⟨13777402,8728,220⟩, ⟨13777374,8728,220⟩, ⟨13777346,8728,220⟩, ⟨13777318,8728,220⟩, ⟨13777298,8724,159⟩]
/-- Exact ant execution of row 3, offsets 0 through 5658. -/
theorem piece3u0 : Piece holes r3.p g3 ((-48,2815),(0, 1)) g4 ((r3.word 0).drop 0) :=
  inspectedTo (is := cut3u0) (by decide +kernel)
#print axioms piece3u0
/-- Row 3 at k = 0 is legal from g3, ends with g4 and misses H. -/
theorem legal3 : Verified holes r3.p g3 g4 (r3.word 0) := by
  simpa only [List.drop_zero] using piece3u0.checked
#print axioms legal3
end Quad
