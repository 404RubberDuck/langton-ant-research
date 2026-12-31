import Footprint

/-!
Count signed crossings of the westward ray from the grid intersection
just southwest of c. Each west side contributes one. The other sides
contribute zero. The bounds hold at intermediate steps as well.
-/
namespace Quad
open Ant Corner Corner.Quarter Twin Third

def rel (c : Cell) (B : Finset Cell) (t : Nat) := minus c (point B t)

/-- A west ray step at (−1/2,−1/2) relative to c. On unit steps,
down contributes one and up contributes negative one. -/
def crossW (p q : Cell) : ℤ :=
  if p.1 < 0 then (if q.2 < 0 then 1 else 0) - (if p.2 < 0 then 1 else 0) else 0

def turns (c : Cell) (B : Finset Cell) : Nat → ℤ
  | 0 => 0
  | t+1 => turns c B t + crossW (rel c B t) (rel c B (t+1))

def gain : Quarter → Nat
  | nw => 1
  | _ => 0

def charge : Quarter → Cell → ℤ
  | nw, z => if z.2 < 0 then 1 else 0
  | _, _ => 0

variable {c : Cell} {B : Finset Cell}

private theorem change {q : Quarter} {t n : Nat} (h : side q n (rel c B t)) :
    turns c B (t+1) =
    turns c B t + charge q (rel c B (t+1)) - charge q (rel c B t) := by
  let i := (step (run B t)).heading
  have y : (rel c B (t+1)).2 = (rel c B t).2+(e i).2 := by
    change (point B t).2+(e i).2-c.2 = (point B t).2-c.2+(e i).2
    omega
  have d : ∀ j : Fin 4, (e j).2 ≤ 1 ∧ -1 ≤ (e j).2 := by decide +kernel
  have dy := d i
  rw [turns]
  cases q <;> simp only [side,crossW,charge] at * <;> split_ifs <;> omega

private theorem first {q : Quarter} {p : Pose} (n : Nat)
    (h : safe q p.1 = true) : charge q (moved q n p).1 = 0 := by
  cases q <;> try rfl
  simp [safe,moved,slide,plus,scale,drift,shift,charge] at *
  omega

private theorem last {q : Quarter} {p : Pose} (n : Nat)
    (h : safe (nextQ q) p.1 = true) :
    charge q (moved (nextQ q) n p).1 = (gain q : ℤ) := by
  cases q <;> try rfl
  simp [safe,moved,slide,plus,scale,drift,shift,charge,gain,nextQ] at *
  omega

/-- g net revolutions by signed crossings, prefixes between 0 and g,
and relative pre-turn radius at least 2n+3. -/
structure Score (c : Cell) (B : Finset Cell) (n a k g : Nat) : Prop where
  net : turns c B (a+k) = turns c B a + g
  rangeAt : ∀ j ≤ k, turns c B a ≤ turns c B (a+j) ∧ turns c B (a+j) ≤ turns c B a + g
  away : ∀ j < k, 2*n+3 ≤ rad (rel c B (a+j))

/-- Scores compose on adjacent time intervals of the actual orbit. -/
theorem Score.join {n a k l g h : Nat} (s : Score c B n a k g) (r : Score c B n (a+k) l h) :
    Score c B n a (k+l) (g+h) := by
  constructor
  · rw [← Nat.add_assoc,r.net,s.net]; omega
  · intro j u
    by_cases b : j ≤ k
    · have := s.rangeAt j b
      omega
    · have e := r.rangeAt (j-k) (by omega)
      rw [show a+k+(j-k) = a+j by omega,s.net] at e
      omega
  · intro j u
    by_cases b : j < k
    · exact s.away j b
    · have e := r.away (j-k) (by omega)
      rw [show a+k+(j-k) = a+j by omega] at e
      exact e

def Track (c : Cell) (B : Finset Cell) (a : Nat) (p : Pose) (w : Word) : Prop :=
  ∀ j ≤ w.length, rel c B (a+j) = (stop p (w.take j)).1

def Rate (c : Cell) (B : Finset Cell) (n : Nat) (p : Pose) (u : Word) (g : Nat) : Prop :=
  ∀ a, Track c B a p u → Score c B n a u.length g

/-- Split an actual trace at the common pose of adjacent words. -/
theorem Track.split {t : Nat} {p q : Pose} {u v : Word}
    (path : Track c B t p (u ++ v)) (e : stop p u = q) :
    Track c B t p u ∧ Track c B (t+u.length) q v := by
  constructor
  · intro j l
    have z := path j (by rw [List.length_append]; omega)
    rw [List.take_append_of_le_length l] at z
    exact z
  · intro j l
    have z := path (u.length+j) (by rw [List.length_append]; omega)
    rw [List.take_append, stop_join, e] at z
    rw [Nat.add_assoc]
    exact z

/-- Joining two traced words adds the net counts. -/
theorem Rate.join {n : Nat} {p q : Pose} {u v : Word} {g h : Nat}
    (a : Rate c B n p u g) (b : Rate c B n q v h) (e : stop p u = q) :
    Rate c B n p (u ++ v) (g+h) := by
  intro t path
  rw [List.length_append]
  obtain ⟨firstPart, secondPart⟩ := path.split e
  exact (a _ firstPart).join (b _ secondPart)

/-- A row of the expanding drawing contributes exactly one for the
west side and zero otherwise, with bounds for every prefix. -/
theorem row_rate {r : Row} {p' : Pose} {l : Nat} {n : Nat}
    (h : r.Fits p' l) (a : safe r.q r.p.1 = true) (b : safe (nextQ r.q) p'.1 = true) :
    Rate c B n (r.entry n) (r.word n) (gain r.q) := by
  intro t path
  have sides (j : Nat) (lt : j < (r.word n).length) : side r.q n (rel c B (t+j)) := by
    rw [path j (by omega)]
    exact h.bound _ _ lt
  have sum (j : Nat) (lt : j ≤ (r.word n).length) :
      turns c B (t+j) = turns c B t + charge r.q (rel c B (t+j)) := by
    induction j with
    | zero =>
      rw [path 0 lt,List.take_zero,stop,Row.entry,first (p := r.p) n a,Int.add_zero,Nat.add_zero]
    | succ j ih =>
      rw [← Nat.add_assoc,change (sides j lt),ih (by omega)]
      omega
  constructor
  · rw [sum _ (Nat.le_refl _), path _ (Nat.le_refl _), List.take_length,
      h.sectionOf.finish,last (p := p') n b]
  · intro j lt
    rw [sum _ lt]
    cases r.q <;> simp [charge,gain]
    split_ifs <;> omega
  · intro j lt
    have s := sides j lt
    cases e : r.q <;> rw [e] at s <;> simp only [side,rad] at * <;> omega

/-- Every group in a certified drawing is actually traced, endpoints
included, relative to its fixed physical offset. -/
theorem track {D : Drawing} {H d : Corner.Board} (cert : Base D B H d) (n : Nat) :
    Track (physical D.offset) B (D.time n) (D.start n) (D.word n) := by
  intro j u
  have v : pose (run B (D.time n+j)) = slide D.offset (stop (D.start n) ((D.word n).take j)) := by
    rcases lt_or_eq_of_le u with lt | eq
    · exact (cert.atStep _ _ lt).1
    · rw [eq,List.take_length,D.join,D.clock]
      exact (cert.stage (n+1)).1
  have a := congrArg (fun s : Pose => physical s.1) v
  simp only [pose,from_paper,slide] at a
  simp only [rel,point,a,minus,physical,plus,Prod.ext_iff]
  omega

#print axioms Score.join
#print axioms Track.split
#print axioms Rate.join
#print axioms row_rate
#print axioms track
end Quad
