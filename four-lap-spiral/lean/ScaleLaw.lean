import Pace
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
For a quadratic sequence of group times, convert the bounds
on distance into limits as a function of time.
-/

namespace Quad
open Ant Corner Third Filter Topology

private theorem root_large :
    Tendsto (fun u : Nat => Real.sqrt u) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually (eventually_ge_atTop (k^2))]
    with u hu
  exact Real.le_sqrt_of_sq_le hu

/-- Suppose t_k = A k² + L k with A≥1. For t in the kth group,
√t / √A differs from k by at most the fixed constant 1+L. -/
theorem reference {A L k u : Nat} (pos : 0 < A)
    (lo : A*k^2+L*k ≤ u) (hi : u < A*(k+1)^2+L*(k+1)) :
    (k:ℝ) ≤ Real.sqrt u / Real.sqrt A ∧
    Real.sqrt u / Real.sqrt A ≤ (k:ℝ)+1+L := by
  have z : 0 < (A:ℝ) := by exact_mod_cast pos
  have l : k^2*A ≤ u := by rw [Nat.mul_comm]; omega
  have r : u ≤ (k+1+L)^2*A := by
    have w : L*(k+1) ≤ L*(k+1)*A := Nat.le_mul_of_pos_right _ pos
    nlinarith
  rw [← Real.sqrt_div (by positivity)]
  constructor
  · apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ z).mpr
    exact_mod_cast l
  · apply (Real.sqrt_le_left (by positivity)).mpr
    apply (div_le_iff₀ z).mpr
    exact_mod_cast r

/-- Under the stated quadratic clock, every quantity between the
current and record radii of the ant, divided by √t, tends to 2/√A.
This does not presume any relationship between A and the winding. -/
theorem scale_law {B : Finset Cell} {o : Cell} {laps A L : Nat} {t : Nat → Nat}
    (a : Orbit B o t laps) (pos : 0 < A) (timing : ∀ k, t k = A*k^2+L*k)
    (r : Nat → Nat) (lo : ∀ u, rad (point B u) ≤ r u) (hi : ∀ u, r u ≤ record B u) :
    Tendsto (fun u => (r u : ℝ) / Real.sqrt u) atTop (𝓝 (2 / Real.sqrt A)) := by
  obtain ⟨M,bound⟩ := a.annulus
  have gap (u : Nat) :
      2 * (Real.sqrt u / Real.sqrt A) - (M + 2*(1+(L:ℝ))) ≤ r u ∧
      (r u:ℝ) ≤ 2 * (Real.sqrt u / Real.sqrt A) + M := by
    obtain ⟨k,x,y⟩ := a.locate u
    have s := bound k u x y
    have l : 2*(k:ℝ) ≤ (r u:ℝ)+M := by
      exact_mod_cast (show 2*k ≤ r u+M from s.1.trans (Nat.add_le_add_right (lo u) M))
    have h : (r u:ℝ) ≤ 2*(k:ℝ)+M := by exact_mod_cast (hi u).trans s.2
    rw [timing] at x y
    obtain ⟨p,q⟩ := reference pos x y
    constructor <;> linarith
  have small (x : ℝ) : Tendsto (fun u : Nat => x / Real.sqrt u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop root_large
  have left := (tendsto_const_nhds (x := 2 / Real.sqrt A)).sub (small (M + 2*(1+(L:ℝ))))
  have right := (tendsto_const_nhds (x := 2 / Real.sqrt A)).add (small M)
  rw [sub_zero] at left
  rw [add_zero] at right
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' left right
  · filter_upwards [eventually_gt_atTop 0] with u hu
    have p : 0 < Real.sqrt (u:ℝ) := by positivity
    have s := div_le_div_of_nonneg_right (gap u).1 p.le
    rw [sub_div,mul_div_assoc,div_right_comm (Real.sqrt u),div_self p.ne',←mul_div_assoc,mul_one] at s
    exact s
  · filter_upwards [eventually_gt_atTop 0] with u hu
    have p : 0 < Real.sqrt (u:ℝ) := by positivity
    have s := div_le_div_of_nonneg_right (gap u).2 p.le
    rw [add_div,mul_div_assoc,div_right_comm (Real.sqrt u),div_self p.ne',←mul_div_assoc,mul_one] at s
    exact s

#print axioms reference
#print axioms scale_law
end Quad
