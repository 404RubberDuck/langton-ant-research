import Geometry
import Replay

/-! The running maximum for the ordinary ant in Challenge.lean. No use
of theorems of Hao Ke or imfinn. -/

namespace Third
open Ant

/-- R(t) includes both p₀ and p_t. -/
def radius (B : Board) : Nat → Nat
  | 0 => rad (point B 0)
  | t+1 => max (radius B t) (rad (point B (t+1)))

/-- Every position through t contributes to R(t). -/
theorem radius_ge {s t : Nat} (B : Board) (e : s ≤ t) : rad (point B s) ≤ radius B t := by
  induction t with
  | zero =>
    have : s = 0 := by omega
    subst s
    exact Nat.le_refl _
  | succ t ih =>
    rw [radius]
    by_cases a : s = t+1
    · subst s; exact le_max_right ..
    · exact Nat.le_trans (ih (by omega)) (le_max_left ..)

/-- An upper bound on every position through t bounds R(t). -/
theorem radius_le {B : Board} {t k : Nat} (h : ∀ s ≤ t, rad (point B s) ≤ k) :
    radius B t ≤ k := by
  induction t with
  | zero => exact h _ (Nat.le_refl _)
  | succ t ih =>
    rw [radius]
    exact max_le (ih (fun s l => h s (by omega))) (h _ (Nat.le_refl _))

end Third

namespace Twin
open Ant Corner Third

attribute [local irreducible] seed

def world (z : Cell) := physical (plus center z)

/-- The pose in the actual run at t_n is ((−2n,2n),N), giving the
position used for the lower bound on R(t). -/
theorem mark (n : Nat) :
    point seed (ticks n) = (-2*(n:ℤ),2*(n:ℤ)) ∧ (run seed (ticks n)).heading = 0 := by
  have loc : pose (run seed (ticks n)) = slide center (r0.entry n) := (certified.stage n).1
  have pos := congrArg (fun s : Pose => physical s.1) loc
  have dir := congrArg (fun s : Pose => s.2) loc
  constructor
  · simp only [pose,from_paper] at pos
    rw [point,pos]
    simp [physical,slide,plus,center,Row.entry,r0,moved,drift,scale,shift]
    constructor <;> omega
  · change e (run seed (ticks n)).heading = (0,1) at dir
    exact (show ∀ i : Fin 4, e i = (0,1) → i = 0 by decide +kernel) _ dir

/-- Every turn letter and pose for all pairs of the actual orbit. -/
theorem actual (n j : Nat) (lt : j < (pair n).length) :
    pose (run seed (ticks n + j)) = slide center (stop (r0.entry n) ((pair n).take j)) ∧
    ((pair n).map letter)[j]? = some (turn (run seed (ticks n+j))) :=
  certified.atStep n j lt

/-- The time of each new pair is strictly larger than the last. -/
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

/-- Every site read in pair n has physical radius at most 446+2n. -/
theorem read_radius (n : Nat) (z : Cell)
    (hit : history z (r0.entry n) (pair n) ≠ []) : rad (world z) ≤ 446+2*n := by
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
the nth pair with the prescribed offset along its word. -/
theorem position_at {n t : Nat} (lo : ticks n ≤ t) (hi : t < ticks (n+1)) :
    ∃ j < (pair n).length, t = ticks n+j ∧
      point seed t = world (stop (r0.entry n) ((pair n).take j)).1 := by
  rw [← tick_add] at hi
  have lt : t - ticks n < (pair n).length := by omega
  refine ⟨t-ticks n,lt,by omega,?_⟩
  have a := congrArg (fun s : Pose => physical s.1) (actual _ _ lt).1
  simp only [pose,from_paper,Nat.add_sub_of_le lo] at a
  exact a

/-- The full running maximum R(t) obeys 2n ≤ R(t) ≤ 2n+446 at all
times t_n ≤ t < t_(n+1), with no restriction to a subsequence. -/
theorem sandwich {n t : Nat} (lo : ticks n ≤ t) (hi : t < ticks (n+1)) :
    2*n ≤ radius seed t ∧ radius seed t ≤ 2*n + 446 := by
  constructor
  · have a := radius_ge seed lo
    rw [(mark n).1,rad] at a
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
  rw [(mark n).1] at a
  have eq : rad (-2*(n:ℤ),2*(n:ℤ)) = 2*n := by unfold rad; omega
  rw [eq,ticks] at a
  have b := Nat.mul_le_mul_right (2*n) (show c ≤ n by unfold n; omega)
  rw [Nat.mul_left_comm n 2 n,← sq] at b
  unfold n at *
  omega

#print axioms Third.radius_ge
#print axioms Third.radius_le
#print axioms mark
#print axioms actual
#print axioms strict_ticks
#print axioms locate
#print axioms read_radius
#print axioms position_at
#print axioms sandwich
#print axioms no_highway
end Twin
