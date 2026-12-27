import Circuit

/-! The two circuits are a spiral in Third.Spiral. The initial set
is given in Replay and the definition of winding in Geometry. No use
of results of Hao Ke or imfinn. -/

namespace Twin
open Ant Corner Third
attribute [local irreducible] seed

/-- The ordinary orbit traces each pair from the first update of the
pair through its final position. -/
theorem traces (n : Nat) : Tracks (ticks n) (r0.entry n) (pair n) := by
  intro j u
  rcases lt_or_eq_of_le u with lt | eq
  · have a := congrArg (fun s : Pose => physical s.1) (actual _ _ lt).1
    simp only [pose,from_paper] at a
    exact a
  · rw [eq,List.take_length,combined.finish,tick_add]
    have a := congrArg (fun s : Pose => physical s.1) (certified.stage (n+1)).1
    simp only [pose,from_paper] at a
    exact a

/-- Each of the two circuits in a late pair adds one net
counterclockwise revolution, retaining the within-pair bounds. -/
theorem circuits {n : Nat} (hn : 200 ≤ n) :
    Rates n (r0.entry n) (firstCircuit n) 1 ∧
    Rates n (r4.entry n) (secondCircuit n) 1 := by
  constructor
  · exact
    (((fit0.rates hn (by decide +kernel) (by decide +kernel)).join
        (fit1.rates hn (by decide +kernel) (by decide +kernel)) (section0.finish n)).join
      ((fit2.rates hn (by decide +kernel) (by decide +kernel)).join
        (fit3.rates hn (by decide +kernel) (by decide +kernel)) (section2.finish n))
      ((section0.join section1).finish n))
  · exact
    (((fit4.rates hn (by decide +kernel) (by decide +kernel)).join
        (fit5.rates hn (by decide +kernel) (by decide +kernel)) (section4.finish n)).join
      ((fit6.rates hn (by decide +kernel) (by decide +kernel)).join
        (fit7.rates hn (by decide +kernel) (by decide +kernel)) (section6.finish n))
      ((section4.join section5).finish n))

/-- The winding count increases by exactly two per pair once n ≥ 200.
It never drops below the count at the beginning of that pair. -/
theorem two {n : Nat} (hn : 200 ≤ n) : Score n (ticks n) (pair n).length 2 := by
  obtain ⟨a,b⟩ := circuits hn
  exact (a.join b (((section0.join section1).join (section2.join section3)).finish n))
    _ (traces n)

/-- The signed winding about (1/2,1/2) at each late pair boundary. -/
theorem count_turns {n : Nat} (hn : 200 ≤ n) :
    wind seed (ticks n) = wind seed (ticks 200) + 2*((n:ℤ)-200) := by
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ i hi ih =>
    have e := (two hi).net
    rw [tick_add] at e
    omega

/-- For any late pair number k, all later positions are at radius at
least 2k−260 and their signed counts are at least the count at t_k. -/
theorem late {k t : Nat} (hk : 200 ≤ k) (ht : ticks k ≤ t) :
    2*k ≤ rad (point seed t)+260 ∧ wind seed (ticks k) ≤ wind seed t := by
  obtain ⟨n,lo,hi⟩ := locate t
  have e : k < n+1 := strict_ticks.lt_iff_lt.mp (by omega)
  have hn : 200 ≤ n := by omega
  have a := two hn
  rw [← tick_add] at hi
  have dist := a.away (t-ticks n) (by omega)
  have sum := a.floorAt (t-ticks n) (by omega)
  rw [Nat.add_sub_of_le lo] at dist sum
  rw [count_turns hn] at sum
  rw [count_turns hk]
  omega

/-- For the exhibited finite B₀, p_t escapes every bounded region and
its signed winding tends to positive infinity. -/
theorem spiral : Spiral seed := by
  constructor
  · intro m
    refine ⟨ticks (m+260),?_⟩
    intro t ht
    have := (late (by omega : 200 ≤ m+260) ht).1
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
#print axioms circuits
#print axioms two
#print axioms count_turns
#print axioms late
#print axioms spiral

end Twin
