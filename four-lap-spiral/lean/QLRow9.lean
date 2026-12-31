import QLRow8
import QLGrid3
namespace Quad
open Ant Corner Twin Corner.Quarter
set_option maxRecDepth 150000
set_option maxHeartbeats 40000000
/-- The quadrant, length and endpoint checks for row 9. -/
theorem fit9 : r9.Fits r10.p 5245 := Row.checked (by decide +kernel)

/-- For each k, row 9 has the stated endpoints, the history
identity at all sites, and exactly 5245 + 32k updates. -/
theorem section9 : Section r9.entry r10.entry r9.word 5245 32 := by
  rw [← laneSize]
  exact fit9.sectionOf

#print axioms fit9
#print axioms section9
def cut9u0 : List Cut := [⟨1243000,60938,220⟩, ⟨1238649,26119,220⟩, ⟨1232178,23915,220⟩, ⟨1221299,13058,220⟩, ⟨1221323,8732,220⟩, ⟨1221351,8728,220⟩, ⟨1221379,8728,220⟩, ⟨1221407,8728,220⟩, ⟨1221435,8728,220⟩, ⟨1221459,8732,220⟩, ⟨1221487,8732,220⟩, ⟨1221515,8732,220⟩, ⟨1221543,8732,220⟩, ⟨1221571,8728,220⟩, ⟨1212899,21782,220⟩, ⟨1219450,15232,220⟩, ⟨1175962,52220,220⟩, ⟨1173819,10881,220⟩, ⟨1134653,39167,220⟩, ⟨1132506,26119,220⟩, ⟨1141222,8728,220⟩, ⟨1141250,8728,220⟩, ⟨1141278,8728,220⟩, ⟨1141306,8724,185⟩]
/-- Exact ant execution of row 9, offsets 0 through 5244. -/
theorem piece9u0 : Piece holes r9.p g9 ((15,-2996),(0, -1)) g10 ((r9.word 0).drop 0) :=
  inspectedTo (is := cut9u0) (by decide +kernel)
#print axioms piece9u0
/-- Row 9 at k = 0 is legal from g9, ends with g10 and misses H. -/
theorem legal9 : Verified holes r9.p g9 g10 (r9.word 0) := by
  simpa only [List.drop_zero] using piece9u0.checked
#print axioms legal9
end Quad
