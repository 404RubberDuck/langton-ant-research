import Growth
import Crossing

/-!
Main result for the ordinary ant defined in Challenge.lean, with the black squares
specified by Twin.seed in Replay. Time counts individual ant updates.
-/
namespace Twin
open Third

/-- Pair n starts after 128n² + 25720n updates at (−2n,2n), heading
north. Its two laps each take 128 more steps than in the preceding pair.
The theorem actual in Radius.lean identifies every turn on both laps. -/
theorem lap_times (n : ℕ) :
    point seed (ticks n) = (-2*(n:ℤ),2*(n:ℤ)) ∧
    (Ant.run seed (ticks n)).heading = 0 ∧
    (firstCircuit n).length = 12526 + 128*n ∧
    (secondCircuit n).length = 13322 + 128*n := by
  exact ⟨(mark n).1, (mark n).2,
    ((section0.join section1).join (section2.join section3)).count n,
    ((section4.join section5).join (section6.join section7)).count n⟩

/-- For this finite B₀, p₀ = (0,0) and h₀ = north. The trajectory escapes
and winds unboundedly, has no eventual translating period, and satisfies
R(t)/√t → 1/√32 and R(t)/t → 0, where R(t) = max_{j ≤ t} ‖p_j‖∞. -/
theorem slower_spiral :
    Spiral seed ∧ ¬ Highway seed ∧
    RootLimit seed (1 / Real.sqrt 32) ∧ LinearLimit seed 0 :=
  ⟨spiral, no_highway, root_limit, linear_limit⟩

#print axioms lap_times
#print axioms slower_spiral
#print axioms actual
#print axioms offsets
#print axioms crosses
end Twin
