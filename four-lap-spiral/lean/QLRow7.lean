import QLRow6
import QLGrid2
namespace Quad
open Ant Corner Twin Corner.Quarter
set_option maxRecDepth 150000
set_option maxHeartbeats 40000000
/-- The quadrant, length and endpoint checks for row 7. -/
theorem fit7 : r7.Fits r8.p 6403 := Row.checked (by decide +kernel)

/-- For each k, row 7 has the stated endpoints, the history
identity at all sites, and exactly 6403 + 32k updates. -/
theorem section7 : Section r7.entry r8.entry r7.word 6403 32 := by
  rw [← laneSize]
  exact fit7.sectionOf

#print axioms fit7
#print axioms section7
def cut7u0 : List Cut := [⟨13858494,45688,220⟩, ⟨13886738,8732,220⟩, ⟨13886710,8732,220⟩, ⟨13886686,8728,220⟩, ⟨13886658,8728,220⟩, ⟨13886630,8728,220⟩, ⟨13886602,8728,220⟩, ⟨13886574,8732,220⟩, ⟨13886546,8732,220⟩, ⟨13886518,8732,220⟩, ⟨13886490,8732,220⟩, ⟨13886466,8728,220⟩, ⟨13886438,8728,220⟩, ⟨13886410,8728,220⟩, ⟨13886382,8728,220⟩, ⟨13886354,8732,220⟩, ⟨13886326,8732,220⟩, ⟨13886298,8732,220⟩, ⟨13886270,8732,220⟩, ⟨13886246,8728,220⟩, ⟨13886218,8728,220⟩, ⟨13886190,8728,220⟩, ⟨13886162,8728,220⟩, ⟨13886134,8732,220⟩, ⟨13886106,8732,220⟩, ⟨13886078,8732,220⟩, ⟨13886050,8732,220⟩, ⟨13886026,8728,220⟩, ⟨13885998,8728,220⟩, ⟨13885994,6531,23⟩]
/-- Exact ant execution of row 7, offsets 0 through 6402. -/
theorem piece7u0 : Piece holes r7.p g7 ((-152,2865),(0, 1)) g8 ((r7.word 0).drop 0) :=
  inspectedTo (is := cut7u0) (by decide +kernel)
#print axioms piece7u0
/-- Row 7 at k = 0 is legal from g7, ends with g8 and misses H. -/
theorem legal7 : Verified holes r7.p g7 g8 (r7.word 0) := by
  simpa only [List.drop_zero] using piece7u0.checked
#print axioms legal7
end Quad
