import TriScores

/-!
Each lap winds once about an interior face. Once n ≥ 200 this
includes the face centered at (1/2,1/2).
The bound accounts for fluctuations between group boundaries.
-/

namespace Threefold
open Ant Corner Third Twin
attribute [local irreducible] seed
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000

/-- The ordinary orbit traces each triple from the first update of the
triple through its final position. -/
theorem traces (n : Nat) : Track3 (ticks n) (r0.entry n) (triple n) := by
  intro j u
  rcases lt_or_eq_of_le u with lt | eq
  · have a := congrArg (fun s : Pose => physical s.1) (actual _ _ lt).1
    simp only [pose,from_paper] at a
    exact a
  · rw [eq,List.take_length,combined.finish,tick_add]
    have a := congrArg (fun s : Pose => physical s.1) (certified.stage (n+1)).1
    simp only [pose,from_paper] at a
    exact a

def lapA (n : ℕ) := ((r0.word n ++ r1.word n) ++ (r2.word n ++ r3.word n)) ++ r4.word n
def lapB (n : ℕ) := ((r5.word n ++ r6.word n) ++ (r7.word n ++ r8.word n)) ++ r9.word n
def lapC (n : ℕ) := ((r10.word n ++ r11.word n) ++ (r12.word n ++ r13.word n)) ++ r14.word n

/-- The three successive parts of the orbit are the prescribed lap words. -/
theorem lap_tracks (n : ℕ) :
    let a := ticks n
    let b := a + (lapA n).length
    let c := b + (lapB n).length
    Track3 a (r0.entry n) (lapA n) ∧
    Track3 b (r5.entry n) (lapB n) ∧
    Track3 c (r10.entry n) (lapC n) := by
  have ab := (((section0.join section1).join (section2.join section3)).join section4).finish n
  have bc := (((section5.join section6).join (section7.join section8)).join section9).finish n
  obtain ⟨a,rest⟩ := splitTrack (u := lapA n) (v := lapB n ++ lapC n) (traces n) ab
  obtain ⟨b,c⟩ := splitTrack rest bc
  exact ⟨a,b,c⟩

/-- Each lap contributes one net revolution about each interior face,
including in the very first group. -/
theorem lap_scores {o : Cell} {n : ℕ} (hn : Interior o n) :
    let a := ticks n
    let b := a + (lapA n).length
    let c := b + (lapB n).length
    Score3 o n a (lapA n).length 1 ∧ Score3 o n b (lapB n).length 1 ∧
    Score3 o n c (lapC n).length 1 := by
  have rateA : Rate3 o n (r0.entry n) (lapA n) 1 :=
    (((ordinary_rates fit0 hn (by decide +kernel) (by decide +kernel)).join
      (ordinary_rates fit1 hn (by decide +kernel) (by decide +kernel)) (section0.finish n)).join
      ((ordinary_rates fit2 hn (by decide +kernel) (by decide +kernel)).join
      (ordinary_rates fit3 hn (by decide +kernel) (by decide +kernel)) (section2.finish n))
      ((section0.join section1).finish n)).join
      (connector_rates fit4 hn) (((section0.join section1).join (section2.join section3)).finish n)
  have rateB : Rate3 o n (r5.entry n) (lapB n) 1 :=
    (((ordinary_rates fit5 hn (by decide +kernel) (by decide +kernel)).join
      (ordinary_rates fit6 hn (by decide +kernel) (by decide +kernel)) (section5.finish n)).join
      ((ordinary_rates fit7 hn (by decide +kernel) (by decide +kernel)).join
      (ordinary_rates fit8 hn (by decide +kernel) (by decide +kernel)) (section7.finish n))
      ((section5.join section6).finish n)).join
      (connector_rates fit9 hn) (((section5.join section6).join (section7.join section8)).finish n)
  have rateC : Rate3 o n (r10.entry n) (lapC n) 1 :=
    (((ordinary_rates fit10 hn (by decide +kernel) (by decide +kernel)).join
      (ordinary_rates fit11 hn (by decide +kernel) (by decide +kernel)) (section10.finish n)).join
      ((ordinary_rates fit12 hn (by decide +kernel) (by decide +kernel)).join
      (ordinary_rates fit13 hn (by decide +kernel) (by decide +kernel)) (section12.finish n))
      ((section10.join section11).finish n)).join
      (connector_rates fit14 hn) (((section10.join section11).join (section12.join section13)).finish n)
  obtain ⟨a,b,c⟩ := lap_tracks n
  exact ⟨rateA _ a,rateB _ b,rateC _ c⟩

/-- When n ≥ 200 the face centered at (1/2,1/2) is also interior.
The actual ant makes three net revolutions about it. -/
theorem three {n : Nat} (hn : 200 ≤ n) :
    Score3 (0,0) n (ticks n) (triple n).length 3 := by
  have inside : Interior (0,0) n := by unfold Interior; dsimp only; omega
  obtain ⟨a,b,c⟩ := lap_scores inside
  change Score3 (0,0) n (ticks n) (lapA n ++ (lapB n ++ lapC n)).length 3
  rw [List.length_append,List.length_append]
  exact a.join (b.join c)

#print axioms lap_tracks
#print axioms lap_scores

/-- The signed winding about (1/2,1/2) at each late group boundary. -/
theorem count_turns {n : Nat} (hn : 200 ≤ n) :
    wind seed (ticks n) = wind seed (ticks 200) + 3*((n:ℤ)-200) := by
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ i hi ih =>
    have e := (three hi).net
    rw [tick_add,winding_zero,winding_zero] at e
    omega

/-- For any late group number k, all later positions are at radius at
least 2k−300 and their signed counts are at least the count at t_k. -/
theorem late {k t : Nat} (hk : 200 ≤ k) (ht : ticks k ≤ t) :
    2*k ≤ rad (point seed t)+300 ∧ wind seed (ticks k) ≤ wind seed t := by
  obtain ⟨n,lo,hi⟩ := locate t
  have e : k < n+1 := strict_ticks.lt_iff_lt.mp (by omega)
  have hn : 200 ≤ n := by omega
  have a := three hn
  rw [← tick_add] at hi
  have dist := a.away (t-ticks n) (by omega)
  have sum := a.floorAt (t-ticks n) (by omega)
  rw [Nat.add_sub_of_le lo] at dist sum
  rw [winding_zero,winding_zero,count_turns hn] at sum
  rw [count_turns hk]
  omega

/-- For the exhibited finite B₀, p_t escapes every bounded region and
its signed winding tends to positive infinity. -/
theorem spiral : Spiral seed := by
  constructor
  · intro m
    refine ⟨ticks (m+300),?_⟩
    intro t ht
    have := (late (by omega : 200 ≤ m+300) ht).1
    omega
  · left
    intro m
    let k := m+200+(wind seed (ticks 200)).natAbs
    have hk : 200 ≤ k := by unfold k; omega
    refine ⟨ticks k,?_⟩
    intro t ht
    have := (late hk ht).2
    rw [count_turns hk] at this
    unfold k at this
    omega

#print axioms traces
#print axioms three
#print axioms count_turns
#print axioms late
#print axioms spiral

end Threefold
