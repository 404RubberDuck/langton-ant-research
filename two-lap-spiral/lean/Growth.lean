import Radius
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The radius of the double spiral over the full orbit.
No use of results of Hao Ke or imfinn. -/

open Filter Topology

namespace Third

def LinearLimit (B : Board) (r : ℝ) : Prop :=
  Tendsto (fun t : Nat => (radius B t : ℝ) / t) atTop (𝓝 r)

def RootLimit (B : Board) (r : ℝ) : Prop :=
  Tendsto (fun t : Nat => (radius B t : ℝ) / Real.sqrt t) atTop (𝓝 r)

end Third

namespace Twin
open Third

attribute [local irreducible] seed

/-- Throughout the actual run, R(t) differs from √(t/32) by at
most a constant in either direction. -/
theorem error_bound (t : Nat) :
    Real.sqrt t / Real.sqrt 32 - 204 ≤ (radius seed t : ℝ) ∧
    (radius seed t : ℝ) ≤ Real.sqrt t / Real.sqrt 32 + 446 := by
  obtain ⟨n,a,b⟩ := locate t
  obtain ⟨lo,hi⟩ := sandwich a b
  have rlo : 2*(n:ℝ) ≤ radius seed t := by exact_mod_cast lo
  have rhi : (radius seed t:ℝ) ≤ 2*(n:ℝ)+446 := by exact_mod_cast hi
  unfold ticks at a b
  have x : 128*(n:ℝ)^2+25720*n ≤ t := by exact_mod_cast a
  have y : (t:ℝ) < 128*((n:ℝ)+1)^2+25720*((n:ℝ)+1) := by exact_mod_cast b
  have z : (0:ℝ) ≤ n := by positivity
  rw [← Real.sqrt_div (by positivity)]
  have u : Real.sqrt (t/32) ≤ 2*(n:ℝ)+204 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith
  have v : 2*(n:ℝ) ≤ Real.sqrt (t/32) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  constructor <;> linarith

private theorem unbounded_sqrt :
    Tendsto (fun t : Nat => Real.sqrt t) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually (eventually_ge_atTop (k^2))]
    with t ht
  exact Real.le_sqrt_of_sq_le ht

/-- The finite set seed has R(t)/√t → 1/√32 along all natural times. -/
theorem root_limit : RootLimit seed (1 / Real.sqrt 32) := by
  have small (k : ℝ) : Tendsto (fun t : Nat => k / Real.sqrt t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop unbounded_sqrt
  have lo := (tendsto_const_nhds (x := 1 / Real.sqrt 32)).sub (small 204)
  have hi := (tendsto_const_nhds (x := 1 / Real.sqrt 32)).add (small 446)
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have p : 0 < Real.sqrt (t : ℝ) := by positivity
    have a := div_le_div_of_nonneg_right (error_bound t).1 p.le
    rw [sub_div,div_right_comm,div_self p.ne'] at a
    exact a
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have p : 0 < Real.sqrt (t : ℝ) := by positivity
    have b := div_le_div_of_nonneg_right (error_bound t).2 p.le
    rw [add_div,div_right_comm,div_self p.ne'] at b
    exact b

/-- The same actual orbit has R(t)/t → 0. -/
theorem linear_limit : LinearLimit seed 0 := by
  have a := root_limit
  unfold RootLimit at a
  have b := a.div_atTop unbounded_sqrt
  simpa only [div_div,Real.mul_self_sqrt (Nat.cast_nonneg _)] using b

#print axioms error_bound
#print axioms root_limit
#print axioms linear_limit
end Twin
