import Twin
import Single

/-!
Consequences of the double spiral for the classification proposed by
blueprint202609 in §§1–2, 3.6, 4.1 and 5.2 of this revision.

https://github.com/blueprint202609/langton-ant-19/blob/672bd0f72cbb617dd7e74e202886397d6bf7c8c0/classification/CLASSIFICATION.ja.md

The main theorem in Twin.lean is independent of this file. The argument
against A uses an elapsed-time bound proved in Single.lean. It does not
assume the implication from A to B in the draft. For W′ we test just a
necessary special case. No use of results of Hao Ke or imfinn.
-/
namespace Twin
open Ant Third Filter Topology
open Corner (Word letter slide stop)
open Single (Division SpiralForm atTime spells endpoint update)

attribute [local irreducible] seed

/-- (H) From some time T, the turns repeat the 104-letter word of
Challenge.lean, allowing every phase of that word. -/
def Standard104 (B : Board) : Prop :=
  ∃ T r : ℕ, r < 104 ∧ ∀ j : ℕ,
    Ant.w[(r+j)%104]? = some (turn (run B (T+j)))

/-- (S) A subdivision into growing V walls with a single net revolution
and two units of outward motion per wall per lap. -/
def SingleWinding (B : Board) : Prop := ∃ s : Division, SpiralForm B s

/-- A (§2.1). Exactly one of (H) and (S) for each finite initial black set. -/
def ClassificationA : Prop := ∀ B : Board,
  (Standard104 B ∨ SingleWinding B) ∧ ¬ (Standard104 B ∧ SingleWinding B)

/-- B (§4.1). The running maximum R(t) through step t grows at one
of the two specified rates on every finite initial board. -/
def GrowthB : Prop := ∀ B : Board, LinearLimit B (1/52) ∨ RootLimit B (1/4)

/-- A necessary special case of W′ (§2.1, crossing defined in §3.6).
In an alternating four-wall layout satisfying Form, consecutive laps
eventually stop exchanging inside and outside at the northwest corner. -/
def NoSwap : Prop :=
  ∀ (B : Board) (S : Layout), Form B S → ∃ N, ∀ n ≥ N, ¬ swapped S n

private def word104 : Word := Ant.w.map (fun c => c == 'L')

private def shift104 (d : Fin 4) : Cell := (stop ((0,0),e d) word104).1

set_option maxRecDepth 8192 in
private theorem block104 : word104.length = 104 ∧ word104.map letter = Ant.w ∧
    ∀ d : Fin 4, shift104 d ≠ (0,0) ∧
      stop ((0,0),e d) word104 = slide (shift104 d) ((0,0),e d) := by
  decide +kernel

/-- An actual repetition of the 104 letters translates the path by the
same nonzero vector at every phase, without assuming the board translates. -/
theorem standard_translates {B : Board} (h : Standard104 B) : Highway B := by
  obtain ⟨T,r,hr,h⟩ := h
  obtain ⟨len,letters,displacement⟩ := block104
  let u := T + (104-r)
  have turns (j : ℕ) : Ant.w[j%104]? = some (turn (run B (u+j))) := by
    have x := h (104-r+j)
    rw [show (r+(104-r+j))%104 = j%104 by omega,← Nat.add_assoc] at x
    exact x
  have reads : spells B u word104 := by
    intro j hj
    rw [letters]
    have x := turns j
    rw [Nat.mod_eq_of_lt (show j < 104 by omega)] at x
    exact x
  let d := (run B u).heading
  let v := shift104 d
  have initial : atTime B (u+104) = slide v (atTime B u) := by
    have ep := endpoint reads
    rw [len] at ep
    have atOrigin : atTime B u = slide (point B u) ((0,0),e d) := by
      simp [atTime,slide,Corner.plus,d]
    rw [ep,atOrigin,Corner.stop_slide,(displacement d).2,Corner.slide_order]
  have same (j : ℕ) : atTime B (u+j+104) = slide v (atTime B (u+j)) := by
    induction j with
    | zero => exact initial
    | succ j ih =>
      have eq : turn (run B (u+j+104)) = turn (run B (u+j)) := by
        have l := turns (j+104)
        rw [show (j+104)%104 = j%104 by omega,← Nat.add_assoc] at l
        exact Option.some.inj (l.symm.trans (turns j))
      obtain ⟨b,hb⟩ : ∃ b, turn (run B (u+j)) = letter b :=
        ⟨_,(Corner.one_step (run B (u+j)) rfl).1⟩
      rw [show u+j.succ+104 = u+j+104+1 by omega, show u+j.succ = u+j+1 by omega,
          update (eq.trans hb),update hb,ih,Corner.advance_slide]
  refine ⟨u,104,by decide,v,(displacement d).1,fun t ht => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  have out := congrArg Prod.fst (same j)
  simpa only [atTime,slide,Corner.plus] using out

/-- On this particular finite board neither proposed alternative occurs. -/
theorem neither : ¬ Standard104 seed ∧ ¬ SingleWinding seed := by
  refine ⟨fun h => no_highway (standard_translates h),?_⟩
  rintro ⟨s,h⟩
  exact Single.no_walls s h.toWalls

/-- The double spiral is a counterexample to the classification in §2.1. -/
theorem refutes_A : ¬ ClassificationA := by
  intro h
  exact (h seed).1.elim neither.1 neither.2

/-- The two limits for seed are 0 and 1/√32. Neither is the proposed value. -/
theorem refutes_B : ¬ GrowthB := by
  intro h
  rcases h seed with a | b
  · have e : (0:ℝ) = 1/52 := tendsto_nhds_unique linear_limit a
    norm_num at e
  · have e : 1 / Real.sqrt 32 = (1:ℝ)/4 := tendsto_nhds_unique root_limit b
    have k : Real.sqrt 32 = 4 := by
      have u := (div_eq_div_iff (by positivity : Real.sqrt 32 ≠ 0) (by norm_num : (4:ℝ) ≠ 0)).mp e
      linarith
    have l := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 32)
    rw [k] at l
    norm_num at l

/-- Counterexample to the indicated special case of W′, quantified
over finite starts and four-wall alternating decompositions. -/
theorem refutes_noSwap : ¬ NoSwap := by
  intro h
  obtain ⟨N,a⟩ := h seed layout form
  exact a N (Nat.le_refl _) (crosses N)

#print axioms standard_translates
#print axioms neither
#print axioms refutes_A
#print axioms refutes_B
#print axioms refutes_noSwap
end Twin
