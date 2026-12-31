import QLRow10
import QLGrid3
namespace Quad
open Ant Corner Twin Corner.Quarter
set_option maxRecDepth 150000
set_option maxHeartbeats 40000000
/-- The quadrant, length and endpoint checks for row 11. -/
theorem fit11 : r11.Fits r12.p 4991 := Row.checked (by decide +kernel)

/-- For each k, row 11 has the stated endpoints, the history
identity at all sites, and exactly 4991 + 32k updates. -/
theorem section11 : Section r11.entry r12.entry r11.word 4991 32 := by
  rw [← laneSize]
  exact fit11.sectionOf

#print axioms fit11
#print axioms section11
def cut11u0 : List Cut := [⟨13643027,43517,220⟩, ⟨13675630,36990,220⟩, ⟨13699551,17419,220⟩, ⟨13701692,26119,220⟩, ⟨13710363,8728,220⟩, ⟨13710335,8728,220⟩, ⟨13710307,8728,220⟩, ⟨13710279,8728,220⟩, ⟨13710251,8732,220⟩, ⟨13710223,8732,220⟩, ⟨13710195,8732,220⟩, ⟨13710167,8732,220⟩, ⟨13710143,8728,220⟩, ⟨13710115,8728,220⟩, ⟨13710087,8728,220⟩, ⟨13710059,8728,220⟩, ⟨13710031,8732,220⟩, ⟨13710003,8732,220⟩, ⟨13709975,8732,220⟩, ⟨13709947,8732,220⟩, ⟨13709923,8728,220⟩, ⟨13709895,8728,220⟩, ⟨13709875,8720,151⟩]
/-- Exact ant execution of row 11, offsets 0 through 4990. -/
theorem piece11u0 : Piece holes r11.p g11 ((-15,2784),(0, 1)) g12 ((r11.word 0).drop 0) :=
  inspectedTo (is := cut11u0) (by decide +kernel)
#print axioms piece11u0
/-- Row 11 at k = 0 is legal from g11, ends with g12 and misses H. -/
theorem legal11 : Verified holes r11.p g11 g12 (r11.word 0) := by
  simpa only [List.drop_zero] using piece11u0.checked
#print axioms legal11
end Quad
