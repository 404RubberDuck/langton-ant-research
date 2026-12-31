import QLRow0
import QLGrid1
namespace Quad
open Ant Corner Twin Corner.Quarter
set_option maxRecDepth 150000
set_option maxHeartbeats 40000000
/-- The quadrant, length and endpoint checks for row 1. -/
theorem fit1 : r1.Fits r2.p 6019 := Row.checked (by decide +kernel)

/-- For each k, row 1 has the stated endpoints, the history
identity at all sites, and exactly 6019 + 32k updates. -/
theorem section1 : Section r1.entry r2.entry r1.word 6019 32 := by
  rw [← laneSize]
  exact fit1.sectionOf

#print axioms fit1
#print axioms section1
def cut1u0 : List Cut := [⟨1029721,45688,220⟩, ⟨1038433,8732,220⟩, ⟨1038461,8732,220⟩, ⟨1038489,8728,220⟩, ⟨1038517,8728,220⟩, ⟨1038545,8728,220⟩, ⟨1038573,8728,220⟩, ⟨1038597,8732,220⟩, ⟨1038625,8732,220⟩, ⟨1038653,8732,220⟩, ⟨1038681,8732,220⟩, ⟨1038709,8728,220⟩, ⟨1038737,8728,220⟩, ⟨1038765,8728,220⟩, ⟨1038793,8728,220⟩, ⟨1038817,8732,220⟩, ⟨1038845,8732,220⟩, ⟨1038873,8732,220⟩, ⟨1038901,8732,220⟩, ⟨1038929,8728,220⟩, ⟨1038957,8728,220⟩, ⟨1038985,8728,220⟩, ⟨1039013,8728,220⟩, ⟨1039037,8732,220⟩, ⟨1039065,8732,220⟩, ⟨1039093,8732,220⟩, ⟨1039121,8732,220⟩, ⟨1039149,8712,79⟩]
/-- Exact ant execution of row 1, offsets 0 through 6018. -/
theorem piece1u0 : Piece holes r1.p g1 ((118,-3043),(0, -1)) g2 ((r1.word 0).drop 0) :=
  inspectedTo (is := cut1u0) (by decide +kernel)
#print axioms piece1u0
/-- Row 1 at k = 0 is legal from g1, ends with g2 and misses H. -/
theorem legal1 : Verified holes r1.p g1 g2 (r1.word 0) := by
  simpa only [List.drop_zero] using piece1u0.checked
#print axioms legal1
end Quad
