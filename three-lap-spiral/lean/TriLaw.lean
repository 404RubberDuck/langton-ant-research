import TriWind
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
The triple spiral. Theorems lap_times and revolutions give the lap lengths
and show that each lap winds once around the same interior face.
Theorem shared_squares locates both meetings in every group.
Theorem three_circuit_spiral gives escape, winding, exclusion of highways
and both square-root limits for the ant of Challenge.lean.
-/

open Filter Topology
namespace Threefold
open Third
attribute [local irreducible] seed

/-- Group n starts at (2n,2n) facing north after 192n² + 68528n updates.
Its three circuits each gain 128 steps per expansion. TriRun.actual
identifies these turns with the ordinary run from seed. -/
theorem lap_times (n : ℕ) :
    point seed (ticks n) = (2*(n:ℤ),2*(n:ℤ)) ∧
    (Ant.run seed (ticks n)).heading = 0 ∧
    triple n = lapA n ++ (lapB n ++ lapC n) ∧
    (lapA n).length = 24910 + 128*n ∧
    (lapB n).length = 21272 + 128*n ∧
    (lapC n).length = 22538 + 128*n := by
  exact ⟨(mark n).1, (mark n).2, rfl,
    (((section0.join section1).join (section2.join section3)).join section4).count n,
    (((section5.join section6).join (section7.join section8)).join section9).count n,
    (((section10.join section11).join (section12.join section13)).join section14).count n⟩

#print axioms lap_times

/-- Count crossings of the ray running west from (−299.5,−238.5).
Each of the three laps has net count +1, starting with group zero. -/
theorem revolutions (n : ℕ) :
    let a := ticks n
    let b := a + (lapA n).length
    let c := b + (lapB n).length
    let w := winding (-300,-239)
    w b = w a + 1 ∧ w c = w b + 1 ∧ w (ticks (n+1)) = w c + 1 := by
  have inside : Interior (-300,-239) n := by unfold Interior; dsimp only; omega
  obtain ⟨a,b,c⟩ := lap_scores inside
  have e : ticks (n+1) = ticks n + (lapA n).length + (lapB n).length + (lapC n).length := by
    rw [← tick_add, (lap_times n).2.2.1, List.length_append, List.length_append]
    omega
  rw [e]
  exact ⟨a.net,b.net,c.net⟩

#print axioms revolutions

section Bend
open Corner Twin
set_option maxRecDepth 45000
set_option maxHeartbeats 18000000

/-- After k steps of a lap starting at time t, the ant enters (x,y)
from the north. It leaves to the east for d = 1 or west for d = −1. -/
def passage (t k : ℕ) (x y d : ℤ) : Prop :=
  point seed (t+(k-1)) = (x,y+1) ∧ point seed (t+k) = (x,y) ∧
  point seed (t+(k+1)) = (x+d,y)

private theorem atBend {t n : ℕ} {r : Row} {u v w : Word}
    (h : Track3 t (r.entry n) (((r.word n ++ u) ++ v) ++ w))
    (q : r.q = Quarter.ne) (k : ℕ) (x y d : ℤ)
    (c : k+1 ≤ r.corner.length ∧
      world (stop r.p (r.corner.take (k-1))).1 = (x,y+1) ∧
      world (stop r.p (r.corner.take k)).1 = (x,y) ∧
      world (stop r.p (r.corner.take (k+1))).1 = (x+d,y)) :
    passage t k (x+2*n) (y+2*n) d := by
  rw [Row.word, List.append_assoc, List.append_assoc, List.append_assoc] at h
  have lands (i : ℕ) (a b : ℤ) (l : i ≤ r.corner.length)
      (pos : world (stop r.p (r.corner.take i)).1 = (a,b)) :
      point seed (t+i) = (a+2*n,b+2*n) := by
    have z := h i (by rw [List.length_append]; omega)
    rw [List.take_append_of_le_length l,Row.entry,moved,stop_slide] at z
    rw [z]
    simp only [world,physical,plus,center,slide,drift,scale,q,shift,Prod.mk.injEq] at pos ⊢
    omega
  obtain ⟨l,a,b,e⟩ := c
  unfold passage
  rw [lands _ _ _ (by omega) a, lands _ _ _ (by omega) b, lands _ _ _ l e]
  simp [add_comm,add_left_comm,add_assoc]

/-- In every group n, the second lap meets both of the others at the
upper right. At each site the ant arrives twice heading south and
takes opposite turns. Coordinates are in the original grid. -/
theorem shared_squares (n : ℕ) :
    let a := ticks n
    let b := a + (lapA n).length
    let c := b + (lapB n).length
    passage a 146 (-13+2*n) (9+2*n) 1 ∧
    passage b 160 (-13+2*n) (9+2*n) (-1) ∧
    passage b 1504 (-167+2*n) (25+2*n) 1 ∧
    passage c 1504 (-167+2*n) (25+2*n) (-1) := by
  obtain ⟨a,b,c⟩ := lap_tracks n
  unfold lapA at a
  unfold lapB at b
  unfold lapC at c
  exact ⟨atBend a rfl 146 (-13) 9 1 (by decide +kernel),
         atBend b rfl 160 (-13) 9 (-1) (by decide +kernel),
         atBend b rfl 1504 (-167) 25 1 (by decide +kernel),
         atBend c rfl 1504 (-167) 25 (-1) (by decide +kernel)⟩

#print axioms shared_squares
end Bend

/-- For group n the reference √(t/48) lies between 2n and 2n+360. -/
theorem reference {n t : Nat} (a : ticks n ≤ t) (b : t < ticks (n+1)) :
    2*(n:ℝ) ≤ Real.sqrt t / Real.sqrt 48 ∧
    Real.sqrt t / Real.sqrt 48 ≤ 2*(n:ℝ)+360 := by
  unfold ticks at a b
  have x : 192*(n:ℝ)^2+68528*n ≤ t := by exact_mod_cast a
  have y : (t:ℝ) < 192*((n:ℝ)+1)^2+68528*((n:ℝ)+1) := by exact_mod_cast b
  have z : (0:ℝ) ≤ n := by positivity
  rw [← Real.sqrt_div (by positivity)]
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith
  · apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith

/-- Between current radius |p_t|∞ and maximum radius R(t) we have
uniform error bounds relative to √(t/48) at all late times. -/
theorem deviations {t : Nat} (ht : ticks 200 ≤ t) :
    Real.sqrt t / Real.sqrt 48 - 660 ≤ (rad (point seed t) : ℝ) ∧
    (radius seed t : ℝ) ≤ Real.sqrt t / Real.sqrt 48 + 732 := by
  obtain ⟨n,a,b⟩ := locate t
  have k : 200 < n + 1 := strict_ticks.lt_iff_lt.mp (by omega)
  have lo : 2*(n:ℝ) ≤ (rad (point seed t):ℝ) + 300 := by
    exact_mod_cast (late (by omega : 200 ≤ n) a).1
  have hi : (radius seed t:ℝ) ≤ 2*(n:ℝ)+732 := by exact_mod_cast (sandwich a b).2
  obtain ⟨u,v⟩ := reference a b
  constructor <;> linarith

private theorem unbounded_sqrt :
    Tendsto (fun t : Nat => Real.sqrt t) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually (eventually_ge_atTop (k^2))]
    with t ht
  exact Real.le_sqrt_of_sq_le ht

private theorem squeeze (r : Nat → Nat) (lo : ∀ t, rad (point seed t) ≤ r t)
    (hi : ∀ t, r t ≤ radius seed t) :
    Tendsto (fun t => (r t : ℝ) / Real.sqrt t) atTop (𝓝 (1 / Real.sqrt 48)) := by
  have small (k : ℝ) : Tendsto (fun t : Nat => k / Real.sqrt t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop unbounded_sqrt
  have left := (tendsto_const_nhds (x := 1 / Real.sqrt 48)).sub (small 660)
  have right := (tendsto_const_nhds (x := 1 / Real.sqrt 48)).add (small 732)
  rw [sub_zero] at left
  rw [add_zero] at right
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' left right
  · filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (ticks 200)] with t ht k
    have p : 0 < Real.sqrt (t : ℝ) := by positivity
    have a := div_le_div_of_nonneg_right
      ((deviations k).1.trans (Nat.cast_le.mpr (lo t))) p.le
    rw [sub_div,div_right_comm,div_self p.ne'] at a
    exact a
  · filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (ticks 200)] with t ht k
    have p : 0 < Real.sqrt (t : ℝ) := by positivity
    have b := div_le_div_of_nonneg_right
      ((Nat.cast_le.mpr (hi t)).trans (deviations k).2) p.le
    rw [add_div,div_right_comm,div_self p.ne'] at b
    exact b

/-- Along the ordinary ant run from B₀, R(t)/√t → 1/√48. -/
theorem root_limit :
    Tendsto (fun t => (radius seed t : ℝ) / Real.sqrt t) atTop (𝓝 (1 / Real.sqrt 48)) :=
  squeeze (radius seed) (fun _ => radius_ge seed le_rfl) (fun _ => le_rfl)

/-- Along the same finite-start orbit, even |p_t|∞/√t → 1/√48. -/
theorem point_limit :
    Tendsto (fun t => (rad (point seed t) : ℝ) / Real.sqrt t)
      atTop (𝓝 (1 / Real.sqrt 48)) :=
  squeeze (fun t => rad (point seed t)) (fun _ => le_rfl) (fun _ => radius_ge seed le_rfl)

/-- The exhibited finite initial black set in TriRun gives an
escaping spiral, excludes every eventual translating period, and has
the new square-root growth rate for both radius conventions. -/
theorem three_circuit_spiral :
    Spiral seed ∧ ¬ Highway seed ∧
    Tendsto (fun t => (radius seed t : ℝ) / Real.sqrt t) atTop (𝓝 (1 / Real.sqrt 48)) ∧
    Tendsto (fun t => (rad (point seed t) : ℝ) / Real.sqrt t)
      atTop (𝓝 (1 / Real.sqrt 48)) :=
  ⟨spiral,no_highway,root_limit,point_limit⟩

#print axioms reference
#print axioms deviations
#print axioms root_limit
#print axioms point_limit
#print axioms three_circuit_spiral
end Threefold
