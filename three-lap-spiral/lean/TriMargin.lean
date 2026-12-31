import TriBoard

/-!
Compare the resulting board with the expansion of the starting board.
Each test acts on one row of 864 bits. The margin test makes the comparison
valid outside the window as well.
-/

namespace Threefold
open Twin
open Ant Corner

def slice (m i : Nat) := (m >>> (864*i)) % 2^864
def trim (m i : Nat) :=
  if 2 ≤ i ∧ i < 718 then (((slice m i >>> 2) % 2^860) <<< 2) else 0
def pull (bound i : Nat) := if i < bound then i+2 else i-2
def widen (r : Nat) := ((r >>> 2) % 2^432) ||| ((r >>> 430) <<< 432)
def back (m i : Nat) := widen (slice m (pull 360 i))

def rowTest (b c h i : Nat) : Bool :=
  decide (slice b i = trim b i) &&
  decide ((slice h i &&& back h i) = slice h i) &&
  decide (((slice c i ^^^ back b i) ||| back h i) = back h i)
def compareAll (b c h : Nat) := (List.range 720).all (rowTest b c h)

private theorem limits {z : Cell} (u : inside z = true) : line z < 720 ∧ col z < 864 := by
  simp only [inside,decide_eq_true_eq] at u
  simp only [line,col]
  omega

private theorem pulled {z : Cell} (u : inside z = true) :
    inside (f z) = true ∧ line (f z) = pull 360 (line z) ∧ col (f z) = pull 432 (col z) := by
  simp only [inside,decide_eq_true_eq] at u
  simp only [inside,f,line,col,pull,shrink,decide_eq_true_eq]
  split_ifs <;> omega

private theorem slice_at (m : Nat) {z : Cell} (u : inside z = true) :
    (slice m (line z)).testBit (col z) = bit m z := by
  simp only [slice,bit,index,u,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    decide_eq_true (limits u).2,Bool.true_and]

private theorem widen_at (r j : Nat) : (widen r).testBit j = r.testBit (pull 432 j) := by
  rw [widen,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  by_cases h : j < 432
  · simp [h,show ¬j ≥ 432 by omega,pull,Nat.add_comm]
  · simp [h,show j ≥ 432 by omega,pull,show 430 + (j-432) = j-2 by omega]

private theorem back_at (m : Nat) {z : Cell} (u : inside z = true) :
    (back m (line z)).testBit (col z) = bit m (f z) := by
  obtain ⟨v,a,b⟩ := pulled u
  rw [back,widen_at,← a,← b,slice_at _ v]

private theorem rows_ok {b c h : Nat} (ok : compareAll b c h = true)
    {z : Cell} (u : inside z = true) :
    slice b (line z) = trim b (line z) ∧
    (slice h (line z) &&& back h (line z)) = slice h (line z) ∧
    ((slice c (line z) ^^^ back b (line z)) ||| back h (line z)) = back h (line z) := by
  have p := List.all_eq_true.mp ok (line z) (List.mem_range.mpr (limits u).1)
  simpa only [rowTest,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using p

private theorem margin {b c h : Nat} (ok : compareAll b c h = true)
    {z : Cell} (g : bit b z = true) :
    2 ≤ line z ∧ line z < 718 ∧ 2 ≤ col z ∧ col z < 862 := by
  have u := (Bool.and_eq_true _ _ |>.mp g).1
  rw [← slice_at b u,(rows_ok ok u).1,trim] at g
  split at g
  · simp only [Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Bool.and_eq_true,
      decide_eq_true_eq] at g
    omega
  · simp at g

private theorem misses {b c h : Nat} (ok : compareAll b c h = true)
    {z : Cell} (u : inside z = false) : bit b (f z) = false := by
  cases g : bit b (f z) with
  | false => rfl
  | true =>
    have m := margin ok g
    simp only [inside,decide_eq_false_iff_not] at u
    simp only [line,col,f,shrink] at m
    split_ifs at m <;> omega

/-- A passing comparison implies f(H) ⊆ H in the whole plane. -/
theorem closed {b c h : Nat} (ok : compareAll b c h = true) :
    ∀ z, bit h z = true → bit h (f z) = true := by
  intro z hz
  have u := (Bool.and_eq_true _ _ |>.mp hz).1
  have e := congrArg (fun m : Nat => m.testBit (col z)) (rows_ok ok u).2.1
  simpa only [Nat.testBit_and,slice_at _ u,back_at _ u,hz,Bool.true_and] using e

/-- The final color at z equals the initial one at f(z) whenever f(z)
is outside H. This includes z outside the window. -/
theorem agreement {b c h : Nat} (ok : compareAll b c h = true) :
    ∀ z, bit h (f z) = false → bit c z = bit b (f z) := by
  intro z hz
  cases u : inside z with
  | false => rw [misses ok u]; simp [bit,u]
  | true =>
    have e := congrArg (fun m : Nat => m.testBit (col z)) (rows_ok ok u).2.2
    simp only [Nat.testBit_or,Nat.testBit_xor,slice_at _ u,back_at _ u,hz,
      Bool.or_false] at e
    cases a : bit c z <;> cases d : bit b (f z) <;> simp_all

#print axioms closed
#print axioms agreement
end Threefold
