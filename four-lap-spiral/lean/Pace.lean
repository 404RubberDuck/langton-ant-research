import Walls
import Winding

/-!
Bound the distance from the starting square throughout every group.
-/
namespace Quad
open Ant Corner Third

/-- R(t) including p₀ and p_t. -/
def record (B : Finset Cell) : Nat → Nat
  | 0 => rad (point B 0)
  | t+1 => max (record B t) (rad (point B (t+1)))

/-- R(t) dominates the current infinity norm. -/
theorem current_le (B : Finset Cell) (t : Nat) : rad (point B t) ≤ record B t := by
  cases t <;> simp [record]

private theorem max_le {B : Finset Cell} {t M : Nat}
    (h : ∀ j ≤ t, rad (point B j) ≤ M) : record B t ≤ M := by
  induction t with
  | zero => exact h 0 le_rfl
  | succ t ih =>
    rw [record]
    exact _root_.max_le (ih fun j e => h j (by omega)) (h _ le_rfl)

/-- The spiral begins at step zero. Endpoints are in the closed
sector from north through northwest about the fixed face center SW
of physical o. Each closed group has an attained box. -/
structure Orbit (B : Finset Cell) (o : Cell) (t : Nat → Nat) (laps : Nat) : Prop where
  zero : t 0 = 0
  strict : StrictMono t
  sector : ∀ k, (rel (physical o) B (t k)).1 < 0 ∧
                  -(rel (physical o) B (t k)).1 ≤ (rel (physical o) B (t k)).2
  count : ∀ k, Score (physical o) B k (t k) (t (k+1) - t k) laps
  edges : ∃ w e s n : ℤ, ∀ k : Nat,
    Box (footprint o B (t k) (t (k+1))) (w-2*k) (e+2*k) (s-2*k) (n+2*k)

variable {B : Finset Cell} {o : Cell} {t : Nat → Nat} {laps : Nat}

/-- Every time belongs to a half-open group. -/
theorem Orbit.locate (a : Orbit B o t laps) (u : Nat) : ∃ k, t k ≤ u ∧ u < t (k+1) := by
  induction u with
  | zero =>
    have := a.strict (Nat.zero_lt_succ 0)
    rw [a.zero] at this
    exact ⟨0, a.zero.le, this⟩
  | succ u ih =>
    obtain ⟨k,p,q⟩ := ih
    by_cases e : u+1 < t (k+1)
    · exact ⟨k,by omega,e⟩
    · have : t (k+1) < t (k+1+1) := a.strict (Nat.lt_succ_self (k+1))
      exact ⟨k+1,by omega,by omega⟩

/-- The signed count about the chosen center is exactly k times
the lap count at the kth endpoint. -/
theorem Orbit.windAt (a : Orbit B o t laps) (k : Nat) :
    turns (physical o) B (t k) = ((k*laps : Nat) : ℤ) := by
  induction k with
  | zero => simp [a.zero,turns]
  | succ k ih =>
    have e := (a.count k).net
    rw [Nat.add_sub_of_le (a.strict (Nat.lt_succ_self k)).le,ih] at e
    simpa [Nat.succ_mul] using e

/-- The winding count never leaves the interval set by the group
endpoints, even on a partial lap. -/
theorem Orbit.range (a : Orbit B o t laps) {k u : Nat} (lo : t k ≤ u) (hi : u ≤ t (k+1)) :
    ((k*laps : Nat) : ℤ) ≤ turns (physical o) B u ∧
    turns (physical o) B u ≤ (((k+1)*laps : Nat) : ℤ) := by
  have h := (a.count k).rangeAt (u-t k) (by omega)
  rw [Nat.add_sub_of_le lo, a.windAt] at h
  simpa [Nat.succ_mul] using h

private theorem triangle (c p : Cell) : rad (minus c p) ≤ rad p + rad c := by
  apply _root_.max_le
  · exact (Int.natAbs_sub_le _ _).trans
      (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (Int.natAbs_sub_le _ _).trans
      (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))

private theorem to_box {c v l h : ℤ} {k i : Nat} (a : i ≤ k)
    (lo : l-2*i ≤ v-c) (hi : v-c ≤ h+2*i) :
    v.natAbs ≤ 2*k + c.natAbs + l.natAbs + h.natAbs := by omega

/-- For all times in any group, the physical point norm and record
radius are within one fixed additive constant of 2k. -/
theorem Orbit.annulus (a : Orbit B o t laps) :
    ∃ M : Nat, ∀ k u : Nat, t k ≤ u → u < t (k+1) →
      2*k ≤ rad (point B u) + M ∧ record B u ≤ 2*k + M := by
  obtain ⟨w,e,s,n,boxes⟩ := a.edges
  refine ⟨rad (physical o) + w.natAbs + e.natAbs + s.natAbs + n.natAbs, ?_⟩
  intro k u lo hi
  constructor
  · have h := (a.count k).away (u-t k) (by omega)
    rw [Nat.add_sub_of_le lo] at h
    have := h.trans (triangle (physical o) (point B u))
    omega
  · apply max_le
    intro j lj
    obtain ⟨i,p,q⟩ := a.locate j
    have r : i ≤ k := Nat.lt_succ_iff.mp (a.strict.lt_iff_lt.mp (lt_of_le_of_lt (p.trans lj) hi))
    let z := rel (physical o) B j
    have mem : footprint o B (t i) (t (i+1)) z := by
      refine ⟨j,p,q.le,?_⟩
      ext <;> simp only [z,rel,minus,physical,plus] <;> omega
    have h := (boxes i).bound _ mem
    have x := to_box (c := (physical o).1) (v := (point B j).1) r h.1 h.2.1
    have y := to_box (c := (physical o).2) (v := (point B j).2) r h.2.2.1 h.2.2.2
    unfold rad
    apply _root_.max_le
    · apply x.trans
      omega
    · apply y.trans
      omega

#print axioms current_le
#print axioms Orbit.locate
#print axioms Orbit.windAt
#print axioms Orbit.range
#print axioms Orbit.annulus
end Quad
