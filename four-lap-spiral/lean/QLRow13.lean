import QLRow12
import QLGrid4
namespace Quad
open Ant Corner Twin Corner.Quarter
set_option maxRecDepth 150000
set_option maxHeartbeats 40000000
/-- The quadrant, length and endpoint checks for row 13. -/
theorem fit13 : r13.Fits r14.p 6097 := Row.checked (by decide +kernel)

/-- For each k, row 13 has the stated endpoints, the history
identity at all sites, and exactly 6097 + 32k updates. -/
theorem section13 : Section r13.entry r14.entry r13.word 6097 32 := by
  rw [← laneSize]
  exact fit13.sectionOf

#print axioms fit13
#print axioms section13
def cut13u0 : List Cut := [⟨1321377,43517,220⟩, ⟨1295301,36990,220⟩, ⟨1290951,17419,220⟩, ⟨1277943,28286,220⟩, ⟨1273609,30453,220⟩, ⟨1269275,30453,220⟩, ⟨1264941,28286,220⟩, ⟨1258440,30453,220⟩, ⟨1254106,30453,220⟩, ⟨1249772,30453,220⟩, ⟨1245438,28286,220⟩, ⟨1238937,30453,220⟩, ⟨1234603,30453,220⟩, ⟨1230269,30453,220⟩, ⟨1228102,26119,220⟩, ⟨1206382,39156,220⟩, ⟨1147631,63104,220⟩, ⟨1093224,56585,220⟩, ⟨1075818,26119,220⟩, ⟨1073679,26119,220⟩, ⟨1082391,8732,220⟩, ⟨1082419,8732,220⟩, ⟨1082447,8732,220⟩, ⟨1082475,8728,220⟩, ⟨1082503,8728,220⟩, ⟨1082531,8728,220⟩, ⟨1082559,8728,220⟩, ⟨1082587,8720,157⟩]
/-- Exact ant execution of row 13, offsets 0 through 6096. -/
theorem piece13u0 : Piece holes r13.p g13 ((44,-3023),(0, -1)) g14 ((r13.word 0).drop 0) :=
  inspectedTo (is := cut13u0) (by decide +kernel)
#print axioms piece13u0
/-- Row 13 at k = 0 is legal from g13, ends with g14 and misses H. -/
theorem legal13 : Verified holes r13.p g13 g14 (r13.word 0) := by
  simpa only [List.drop_zero] using piece13u0.checked
#print axioms legal13
end Quad
