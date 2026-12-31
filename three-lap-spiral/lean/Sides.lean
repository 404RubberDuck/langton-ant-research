import Pump

/-!
A row has a fixed corner followed by a growing straight portion.
The latter is made of copies of a single word with fixed displacement.
We compare ordered lists at every site, before asking for any colors.
No results of Hao Ke or imfinn are used.
-/
namespace Twin
open Ant Corner Corner.Quarter

def scale (n : Nat) (d : Cell) : Cell := ((n:ℤ)*d.1,(n:ℤ)*d.2)
def drift (q : Quarter) (n : Nat) := scale n (shift q)
def along (q : Quarter) := minus (shift q) (shift (nextQ q))
def moved (q : Quarter) (n : Nat) (p : Pose) := slide (drift q n) p

def safe (q : Quarter) (z : Cell) : Bool :=
  match q with
  | nw => decide (z.1 ≤ -4 ∧ 3 ≤ z.2)
  | sw => decide (z.1 ≤ -4 ∧ z.2 ≤ -4)
  | se => decide (3 ≤ z.1 ∧ z.2 ≤ -4)
  | ne => decide (3 ≤ z.1 ∧ 3 ≤ z.2)

def side (q : Quarter) (n : Nat) (z : Cell) : Prop :=
  match q with
  | nw => z.1 ≤ -4 - 2*(n:ℤ)
  | sw => z.2 ≤ -4 - 2*(n:ℤ)
  | se => 3 + 2*(n:ℤ) ≤ z.1
  | ne => 3 + 2*(n:ℤ) ≤ z.2

private theorem safe_quarter {q : Quarter} {z : Cell} (h : safe q z = true) :
    quarter z = q := by
  cases q <;> simp [safe,quarter] at * <;> split_ifs <;> first | rfl | omega

private theorem safe_partner {q : Quarter} {z : Cell} (h : safe q (f z) = true) :
    quarter z = q := by
  cases q <;> simp [safe,quarter,f,shrink] at * <;> split_ifs at * <;> first | rfl | omega

private theorem side_quarter {q : Quarter} {n : Nat} {z : Cell} (h : side q n z) :
    quarter z = q ∨ quarter z = nextQ q := by
  cases q <;> simp [side,quarter,nextQ] at * <;> split_ifs <;> simp <;> omega

private theorem side_partner {q : Quarter} {n : Nat} {z : Cell} (h : side q n (f z)) :
    quarter z = q ∨ quarter z = nextQ q := by
  cases q <;> simp [side,quarter,nextQ,f,shrink] at * <;> split_ifs at * <;> simp <;> omega

private theorem shift_safe {q : Quarter} {n : Nat} {z : Cell}
    (h : safe q (minus (drift q n) z) = true) : safe q z = true := by
  cases q <;> simp [safe,drift,scale,shift,minus] at * <;> omega

private theorem to_side {q : Quarter} {n : Nat} {z : Cell}
    (h : safe q (minus (drift q n) z) = true) : side q n z := by
  cases q <;> simp [safe,drift,scale,shift,minus,side] at * <;> omega

private theorem extend_side {q : Quarter} {n : Nat} {z : Cell}
    (h : side q n (minus (along q) z)) : side q n z := by
  cases q <;> simpa [along,shift,minus,nextQ,side] using h

/-- The corner in row n+1 starts at the translated pose in row n. -/
theorem moved_succ (q : Quarter) (n : Nat) (p : Pose) :
    moved q (n+1) p = slide (shift q) (moved q n p) := by
  simp [moved,drift,scale,slide,plus,Int.add_mul,
    Int.one_mul,Int.add_assoc]

/-- The pre-turn positions of a translated fixed piece stay on its side. -/
theorem fixed_side {p : Pose} {w : Word} {q : Quarter}
    (ok : screens (safe q) p w = true) {z : Cell} {n : Nat}
    (hit : history z (moved q n p) w ≠ []) : side q n z := by
  rw [moved, history_slide] at hit
  exact to_side (screened ok hit)

private theorem fixed_quarter {p : Pose} {w : Word} {q : Quarter}
    (ok : screens (safe q) p w = true) {z : Cell} {n : Nat}
    (hit : history z (moved q n p) w ≠ []) : quarter z = q := by
  rw [moved, history_slide] at hit
  exact safe_quarter (shift_safe (n:=n) (screened ok hit))

/-- The ordered pre-turn list at z on a fixed corner in n+1 is exactly
the one at f(z) in n. In other quarters both are empty. -/
theorem fixed_echo {p : Pose} {w : Word} {q : Quarter}
    (ok : screens (safe q) p w = true) (n : Nat) (z : Cell) :
    history z (moved q (n+1) p) w = history (f z) (moved q n p) w := by
  by_cases h : quarter z = q
  · rw [moved_succ, history_slide, partner z, h]
  · have a : history z (moved q (n+1) p) w = [] := by
      by_contra e
      exact h (fixed_quarter ok e)
    have b : history (f z) (moved q n p) w = [] := by
      by_contra e
      rw [moved, history_slide] at e
      exact h (safe_partner (shift_safe (n:=n) (screened ok e)))
    rw [a,b]

def copies (v : Word) : Nat → Word
  | 0 => []
  | k+1 => v ++ copies v k

/-- The number of updates in k full copies of v. -/
theorem copies_length (v : Word) (k : Nat) : (copies v k).length = k*v.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp [copies,ih,Nat.succ_mul,Nat.add_comm]

private theorem last_copy (v : Word) (k : Nat) : copies v (k+1) = copies v k ++ v := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies, ih, ← List.append_assoc, ← copies, ih]

/-- After k copies with displacement d the pose has translated by k d. -/
theorem stop_copies {v : Word} {p : Pose} {d : Cell}
    (move : stop p v = slide d p) (k : Nat) :
    stop p (copies v k) = slide (scale k d) p := by
  induction k with
  | zero => simp [copies,stop,slide,plus,scale]
  | succ k ih =>
    rw [copies,stop_join,move,stop_slide,ih]
    simp [slide,scale,plus,Int.add_mul,
      Int.one_mul,Int.add_assoc]

/-- A lane begins in q, ends in nextQ q, and gains one copy per n.
Only one copy needs to be drawn in both its extreme positions. -/
structure Lane (q : Quarter) (p : Pose) (v : Word) (m : Nat) : Prop where
  pos : 0 < m
  step : stop p v = slide (along q) p
  near : screens (safe q) p v = true
  far : screens (safe (nextQ q)) (slide (scale (m-1) (along q)) p) v = true

variable {q : Quarter} {p : Pose} {v : Word} {m : Nat}

/-- All pre-turn positions along the lane remain on its common side. -/
theorem Lane.side_bound (l : Lane q p v m) (n k : Nat) (z : Cell)
    (hit : history z (moved q n p) (copies v k) ≠ []) : side q n z := by
  induction k generalizing z with
  | zero => exact (hit rfl).elim
  | succ k ih =>
    rw [copies, history_join] at hit
    by_cases e : history z (moved q n p) v = []
    · rw [e,List.nil_append,moved,stop_slide,l.step,slide_order,history_slide] at hit
      exact extend_side (ih _ hit)
    · exact fixed_side l.near e

private theorem far_pos (q : Quarter) (p : Pose) (m n : Nat) (h : 0 < m) :
    slide (drift q (n+1)) (slide (scale (m+n) (along q)) p) =
      moved (nextQ q) (n+1) (slide (scale (m-1) (along q)) p) := by
  cases q <;> simp [moved,scale,slide,plus,drift,along,shift,nextQ,minus] <;>
    omega

private theorem after_near (q : Quarter) (p : Pose) (n : Nat) :
    slide (drift q (n+1)) (slide (along q) p) =
      slide (shift (nextQ q)) (moved q n p) := by
  cases q <;> simp [moved,scale,slide,plus,drift,along,shift,nextQ,minus] <;>
    constructor <;> omega

/-- The ordered list at z on the entire longer lane equals the previous
list at f(z). The unmatched copy switches ends according to z's quarter. -/
theorem Lane.echo (l : Lane q p v m) (n : Nat) (z : Cell) :
    history z (moved q (n+1) p) (copies v (m+(n+1))) =
    history (f z) (moved q n p) (copies v (m+n)) := by
  rw [← Nat.add_assoc]
  by_cases a : quarter z = q
  · rw [last_copy, history_join]
    have empty : history z (stop (moved q (n+1) p) (copies v (m+n))) v = [] := by
      rw [moved,stop_slide,stop_copies l.step,far_pos _ _ _ _ l.pos]
      by_contra e
      have h := a.symm.trans (fixed_quarter l.far e)
      cases q <;> contradiction
    rw [empty,List.append_nil,moved_succ,history_slide,partner z,a]
  by_cases b : quarter z = nextQ q
  · have empty : history z (moved q (n+1) p) v = [] := by
      by_contra e
      exact a (fixed_quarter l.near e)
    rw [copies,history_join,empty,List.nil_append,moved,stop_slide,l.step,
      after_near,history_slide,partner z,b]
  have neither : ¬(quarter z = q ∨ quarter z = nextQ q) := by simp [a,b]
  have empty : history z (moved q (n+1) p) (copies v (m+n+1)) = [] := by
    by_contra e
    exact neither (side_quarter (l.side_bound _ _ _ e))
  rw [empty]
  symm
  by_contra e
  exact neither (side_partner (l.side_bound _ _ _ e))

#print axioms moved_succ
#print axioms fixed_side
#print axioms fixed_echo
#print axioms copies_length
#print axioms stop_copies
#print axioms Lane.side_bound
#print axioms Lane.echo
end Twin
