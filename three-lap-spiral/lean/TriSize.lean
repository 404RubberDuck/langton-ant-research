import TriRun
import Geometry

/-!
For the actual ant, bound the maximum distance from the starting
square at every time, including times between complete laps.
-/

namespace Threefold
open Ant Corner Third Twin

attribute [local irreducible] seed

def world (z : Cell) := physical (plus center z)

/-- The physical point p_(t_n) for the actual finite seed. -/
theorem endpoint (n : Nat) : point seed (ticks n) = (2*(n:ℤ),2*(n:ℤ)) := (mark n).1

/-- The time of each new group is strictly larger than the last. -/
theorem strict_ticks : StrictMono ticks := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [← tick_add,combined.count]
  omega

/-- Every t lies between t_n inclusive and t_(n+1) exclusive for some n. -/
theorem locate (t : Nat) : ∃ n, ticks n ≤ t ∧ t < ticks (n+1) := by
  induction t with
  | zero => exact ⟨0, by decide +kernel⟩
  | succ t ih =>
    obtain ⟨n,a,b⟩ := ih
    by_cases c : t+1 < ticks (n+1)
    · exact ⟨n,by omega,c⟩
    · have := strict_ticks (show n+1 < n+1+1 by omega)
      exact ⟨n+1,by omega,by omega⟩

private theorem map_growth (z : Cell) :
    rad (world z) ≤ rad (world (f z)) + 2 := by
  simp only [rad,world,physical,plus,center,f,shrink]
  split_ifs <;> omega

/-- Every site read in group n has physical radius at most 732+2n. -/
theorem read_radius (n : Nat) (z : Cell)
    (hit : history z (r0.entry n) (triple n) ≠ []) : rad (world z) ≤ 732+2*n := by
  induction n generalizing z with
  | zero =>
    have b := (replay.bounds z hit).1
    simp only [inside,decide_eq_true_eq] at b
    simp only [rad,world,physical,plus,center]
    omega
  | succ n ih =>
    rw [combined.histories] at hit
    have b := ih _ hit
    have g := map_growth z
    omega

/-- For every t_n ≤ t < t_(n+1), the actual position is a site of
the nth triple with the prescribed offset along its word. -/
theorem position_at {n t : Nat} (lo : ticks n ≤ t) (hi : t < ticks (n+1)) :
    ∃ j < (triple n).length, t = ticks n+j ∧
      point seed t = world (stop (r0.entry n) ((triple n).take j)).1 := by
  rw [← tick_add] at hi
  have lt : t - ticks n < (triple n).length := by omega
  refine ⟨t-ticks n,lt,by omega,?_⟩
  have a := congrArg (fun s : Pose => physical s.1) (actual _ _ lt).1
  simp only [pose,from_paper,Nat.add_sub_of_le lo] at a
  exact a

/-- The full running maximum R(t) obeys 2n ≤ R(t) ≤ 2n+732 at all
times t_n ≤ t < t_(n+1), with no restriction to a subsequence. -/
theorem sandwich {n t : Nat} (lo : ticks n ≤ t) (hi : t < ticks (n+1)) :
    2*n ≤ radius seed t ∧ radius seed t ≤ 2*n + 732 := by
  constructor
  · have a := radius_ge seed lo
    rw [endpoint n,rad] at a
    omega
  · apply radius_le
    intro s hs
    obtain ⟨k,a,b⟩ := locate s
    have m : k < n+1 := strict_ticks.lt_iff_lt.mp (by omega)
    obtain ⟨j,lt,_,loc⟩ := position_at a b
    rw [loc]
    have h := read_radius k _ (reads _ _ _ lt)
    omega

/-- No eventual translation of the positions, of any period or
nonzero displacement, is possible from this finite set. -/
theorem no_highway : ¬ Highway seed := by
  intro H
  obtain ⟨c,k,_,u⟩ := highway_linear H
  let n := c+k+1
  have a := u (ticks n)
  rw [endpoint n] at a
  have eq : rad (2*(n:ℤ),2*(n:ℤ)) = 2*n := by unfold rad; omega
  rw [eq,ticks] at a
  have b := Nat.mul_le_mul_right (2*n) (show c ≤ n by unfold n; omega)
  rw [Nat.mul_left_comm n 2 n,← sq] at b
  unfold n at *
  omega

#print axioms endpoint
#print axioms strict_ticks
#print axioms locate
#print axioms read_radius
#print axioms position_at
#print axioms sandwich
#print axioms no_highway
end Threefold
