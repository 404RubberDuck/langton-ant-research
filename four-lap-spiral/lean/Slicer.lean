import Raster

/-!
Check an interval of moves using only the bits it can change.
The simulation takes place on the entire plane.
-/

namespace Quad
open Twin Ant Corner

structure Verified (h : Nat) (p : Pose) (m c : Nat) (w : Word) : Prop where
  legal : Legal p w (bit m) (bit c)
  avoids : ∀ z, bit h z = true → history z p w = []

private theorem accepts_join {i j k : Bool} {u v : Word}
    (a : accepts i j u) (b : accepts j k v) : accepts i k (u ++ v) := by
  induction u generalizing i with
  | nil => rw [accepts] at a; subst i; exact b
  | cons t u ih =>
    rw [accepts] at a
    exact ⟨a.1,ih a.2⟩

/-- The ordinary ant can concatenate consecutive legal segments on
the same board while avoiding the same set H. -/
theorem Verified.join {h : Nat} {p q : Pose} {m l c : Nat} {u v : Word}
    (a : Verified h p m l u) (b : Verified h q l c v) (e : stop p u = q) :
    Verified h p m c (u ++ v) := by
  constructor
  · intro z
    rw [history_join,e]
    exact accepts_join (a.legal z) (b.legal z)
  · intro z hz
    rw [history_join,e,a.avoids z hz,b.avoids z hz,List.nil_append]

/-- Simulate the word in one interval of the linearized rectangle.
b and h are the slices. d records XOR changes within the interval. -/
def runPart (lo n b h : Nat) (p : Pose) (d : Nat) : Word → Option (Pose × Nat)
  | [] => some (p,d)
  | t :: u =>
    let i := index p.1
    let j := i-lo
    if inside p.1 && decide (lo ≤ i) && decide (i < lo+n) &&
        !h.testBit j && ((b.testBit j ^^ d.testBit j) == t) then
      runPart lo n b h (advance p t) (d ^^^ (1 <<< j)) u
    else none

/-- Every accepted batch of turns from the specified pose and bits
is a legal execution with its exact endpoint and exact final board. -/
theorem runPart_ok {lo n m h : Nat} {p q : Pose} {d e : Nat} {w : Word}
    (ok : runPart lo n (slice m lo n) (slice h lo n) p d w = some (q,e)) :
    stop p w = q ∧ Verified h p (patch m lo d) (patch m lo e) w := by
  induction w generalizing p d with
  | nil =>
    simp only [runPart, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨rfl,fun _ => by simp [history, accepts], fun _ _ => rfl⟩
  | cons t w ih =>
    rw [runPart] at ok
    split at ok
    · rename_i chk
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at chk
      obtain ⟨⟨⟨⟨a,l⟩,r⟩,miss⟩,read⟩ := chk
      rw [slice_at a lo n h l r] at miss
      rw [patch_at a lo n m d l r] at read
      obtain ⟨step,v⟩ := ih ok
      refine ⟨step, (legal_cons ..).mpr ⟨read,?_⟩, ?_⟩
      · rw [←patch_flip a lo m d l]
        exact v.legal
      · intro z hz
        have ne : p.1 ≠ z := by rintro rfl; simp [miss] at hz
        rw [history, if_neg ne]
        exact v.avoids z hz
    · contradiction

structure Cut where
  lo : Nat
  n : Nat
  len : Nat

/-- Proposed cuts need not be trusted. Test all turns and both boundaries. -/
def inspect (h c : Nat) (p : Pose) (m : Nat) (w : Word) : List Cut → Bool
  | [] => w.isEmpty && decide (m = c)
  | i::is =>
    match runPart i.lo i.n (slice m i.lo i.n) (slice h i.lo i.n) p 0 (w.take i.len) with
    | none => false
    | some (q,d) => inspect h c q (patch m i.lo d) (w.drop i.len) is

/-- Successful inspection of a word certifies every turn, the final
state of all squares and avoidance of H for that whole word. -/
theorem inspected {h c : Nat} {p : Pose} {m : Nat} {w : Word} {is : List Cut}
    (ok : inspect h c p m w is = true) : Verified h p m c w := by
  induction is generalizing p m w with
  | nil =>
    cases w with
    | nil =>
      simp [inspect] at ok
      subst c
      exact ⟨fun _ => by simp [history,accepts], fun _ _ => rfl⟩
    | cons => simp [inspect] at ok
  | cons i is ih =>
    rw [inspect] at ok
    split at ok
    · contradiction
    · rename_i q d run
      obtain ⟨finish,v⟩ := runPart_ok run
      have b := v.join (ih ok) finish
      simpa [patch] using b

#print axioms Verified.join
#print axioms runPart_ok
#print axioms inspected
end Quad
