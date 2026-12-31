import QLGrid4

/-!
A finite bit calculation compares the initial and final boards everywhere.
-/
namespace Quad
open Ant Twin Corner

set_option maxRecDepth 150000
set_option maxHeartbeats 40000000

/-- H is f-invariant in the forward direction. The final color at z
agrees with the starting color at f(z) whenever f(z) is outside H. -/
theorem agreement :
    (∀ z, bit holes z = true → bit holes (f z) = true) ∧
    (∀ z, bit holes (f z) = false → bit g16 z = bit g0 (f z)) :=
  comparison (by decide +kernel)

#print axioms agreement
end Quad
