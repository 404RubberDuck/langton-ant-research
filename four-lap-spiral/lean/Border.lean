import Raster

/-!
Check the partner map on all squares, including the boundary
of the window used to encode the board.
-/
namespace Quad
open Twin Ant Corner
set_option maxRecDepth 8000

def across (mask row : Nat) : Bool :=
  decide (mask % 2^2176 = row) &&
  decide (mask >>> 2176 = mask % 2^(2176*7039))

private theorem repeat_bit {mask stride total j : Nat}
    (h : mask >>> stride = mask % 2^total) (lim : j < total) :
    mask.testBit (stride+j) = mask.testBit j := by
  have a := congrArg (fun n : Nat => n.testBit j) h
  change (mask >>> stride).testBit j = (mask % (2^total)).testBit j at a
  rw [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow] at a
  simpa [lim] using a

private theorem repeated {mask row : Nat} (h : across mask row = true)
    {j : Nat} (lj : j < 2176) (i : Nat) (li : i < 7040) :
    mask.testBit (2176*i+j) = row.testBit j := by
  simp only [across, Bool.and_eq_true, decide_eq_true_eq] at h
  induction i with
  | zero =>
    rw [←h.1, Nat.testBit_mod_two_pow]
    simp [lj]
  | succ i ih =>
    have lim : 2176*i+j < 2176*7039 := by omega
    have a := repeat_bit (total := 2176*7039) h.2 lim
    rw [show 2176*(i+1)+j = 2176+(2176*i+j) by omega, a, ih (by omega)]

private theorem less {z : Cell} (h : inside z = true) :
    col z < 2176 ∧ line z < 7040 ∧ index z < 2176*7040 := by
  simp only [inside,decide_eq_true_eq] at h
  simp only [index,line,col]
  omega

def repeatRow (r : Nat) : Nat := ((2^(2176*7040)-1) / (2^2176-1))*r
def west := repeatRow (2^1088-1)
def south : Nat := 2^(2176*3520)-1
def central := repeatRow ((2^2172-1) <<< 2)
def middle : Nat := (2^(2176*7036)-1) <<< 4352

attribute [local irreducible] west central
def select (selector l r : Nat) := (selector &&& l) ||| (r ^^^ (selector &&& r))
def backX (m : Nat) := select west (m >>> 2) (m <<< 2)
def back (m : Nat) := select south (backX m >>> 4352) (backX m <<< 4352)

private theorem select_test (m l r t : Nat) :
    (select m l r).testBit t = if m.testBit t then l.testBit t else r.testBit t := by
  simp only [select,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and]
  cases m.testBit t <;> simp

private theorem backX_test (m : Nat) {z : Cell} (h : inside z = true)
    (hw : across west (2^1088-1) = true) :
    (backX m).testBit (index z) = m.testBit (index (shrink z.1,z.2)) := by
  have stop := less h
  have left : west.testBit (index z) = decide (z.1 < 0) := by
    rw [index,repeated hw stop.1 _ stop.2.1, Nat.testBit_two_pow_sub_one]
    simp [col]
  rw [backX,select_test,left]
  simp only [Nat.testBit_shiftRight, Nat.testBit_shiftLeft, decide_eq_true_eq, shrink]
  simp only [inside,decide_eq_true_eq] at h
  split
  · apply congrArg (_root_.Nat.testBit _)
    simp [index,col,line]
    omega
  · rename_i e
    have lo : index z ≥ 2 := by simp [index,col,line]; omega
    rw [show decide (index z ≥ 2) = true by simp [lo], Bool.true_and]
    apply congrArg (_root_.Nat.testBit _)
    simp [index,col,line]
    omega

/-- On the rectangle, testing back(m) at z compares against the color
of f(z) on the actual board. -/
theorem back_test (m : Nat) {z : Cell} (h : inside z = true)
    (hw : across west (2^1088-1) = true) :
    (back m).testBit (index z) = bit m (f z) := by
  have b : -1088 ≤ z.1 ∧ z.1 < 1088 ∧ -3520 ≤ z.2 ∧ z.2 < 3520 := of_decide_eq_true h
  have southZ : south.testBit (index z) = decide (z.2 < 0) := by
    rw [south, Nat.testBit_two_pow_sub_one]
    simp [index,col,line]; omega
  have hm : inside (z.1,shrink z.2) = true := by simp [inside,shrink];split <;> omega
  have hf : inside (f z) = true := by simp [inside,f,shrink];split_ifs <;> omega
  rw [bit,hf,Bool.true_and,back,select_test,southZ]
  rw [show m.testBit (index (f z)) = (backX m).testBit (index (z.1,shrink z.2)) from
    (backX_test m hm hw).symm]
  simp only [Nat.testBit_shiftRight,Nat.testBit_shiftLeft,decide_eq_true_eq,shrink]
  split
  · apply congrArg (_root_.Nat.testBit _)
    simp [index,col,line]
    omega
  · rename_i e
    have lo : index z ≥ 4352 := by simp [index,col,line]; omega
    rw [show decide (index z ≥ 4352) = true by simp [lo],Bool.true_and]
    apply congrArg (_root_.Nat.testBit _)
    simp [index,col,line]
    omega

def checkMasks (b e h : Nat) : Bool :=
  across west (2^1088-1) &&
  across central ((2^2172-1) <<< 2) &&
  decide (b &&& (central &&& middle) = b) &&
  decide (h &&& back h = h) &&
  decide (((e ^^^ back b) ||| back h) = back h)

private theorem margin {m : Nat}
    (hc : across central ((2^2172-1) <<< 2) = true)
    (trim : m &&& (central &&& middle) = m)
    {z : Cell} (out : inside z = false) : bit m (f z) = false := by
  cases h : inside (f z) with
  | false => simp [bit,h]
  | true =>
    have bound := less h
    let i := index (f z)
    have t := congrArg (fun v : Nat => v.testBit i) trim
    have eq : central.testBit i =
        (((2:Nat)^2172-1) <<< 2).testBit (col (f z)) :=
      repeated hc bound.1 _ bound.2.1
    change (m &&& (central &&& middle)).testBit i = m.testBit i at t
    simp only [Nat.testBit_and,eq,middle,Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] at t
    suffices m.testBit i = false by simp [bit,h,i] at this ⊢; exact this
    cases e : m.testBit i with
    | false => rfl
    | true =>
      rw [e] at t
      simp only [Bool.and_eq_true,decide_eq_true_eq] at t
      simp only [inside, decide_eq_false_iff_not] at out
      simp only [i,index,col,line,f,shrink] at t
      split_ifs at t <;> omega

/-- The two whole-grid consequences needed to pump from the starting
board b and the board e at the end of group zero. H is forward
invariant under f. For f(z) outside H, e(z)=b(f(z)). -/
theorem comparison {b e h : Nat} (ok : checkMasks b e h = true) :
    (∀ z, bit h z = true → bit h (f z) = true) ∧
    (∀ z, bit h (f z) = false → bit e z = bit b (f z)) := by
  simp only [checkMasks,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hw,hc⟩,trim⟩,stable⟩,same⟩ := ok
  constructor
  · intro z hz
    rw [bit,Bool.and_eq_true] at hz
    have t := congrArg (fun n : Nat => n.testBit (index z)) stable
    change (h &&& back h).testBit (index z) = h.testBit (index z) at t
    simpa [Nat.testBit_and,hz.2,back_test h hz.1 hw] using t
  · intro z hz
    cases a : inside z with
    | false => rw [margin hc trim a]; simp [bit,a]
    | true =>
      have t := congrArg (fun n : Nat => n.testBit (index z)) same
      change ((e ^^^ back b) ||| back h).testBit (index z) = (back h).testBit (index z) at t
      rw [Nat.testBit_or,Nat.testBit_xor,back_test b a hw,back_test h a hw,hz] at t
      rw [bit,a,Bool.true_and]
      simpa using t

#print axioms back_test
#print axioms comparison
end Quad
