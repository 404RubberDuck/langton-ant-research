import Radius

/-!
Signed winding of the actual path about (1/2,1/2), measured by
crossings of the west ray. On the west side it telescopes, and on
each other side it is constant. No Ke or imfinn results.
-/
namespace Twin
open Ant Corner Corner.Quarter Third

attribute [local irreducible] seed

def Tracks (a : Nat) (p : Pose) (w : Word) : Prop :=
  ∀ j ≤ w.length, point seed (a+j) = world (stop p (w.take j)).1

def gain : Quarter → Nat
  | nw => 1
  | _ => 0

def charge : Quarter → Cell → ℤ
  | nw, z => if z.2 ≤ 0 then 1 else 0
  | _, _ => 0

def region : Quarter → Cell → Prop
  | nw, z => z.1 ≤ 0
  | sw, z => z.2 < 0
  | se, z => 0 < z.1
  | ne, z => 1 < z.2

/-- Actual step p_t → p_(t+1) changes the second coordinate by at
most one and preserves the first if the second changes. -/
theorem unit_step (B : Third.Board) (t : Nat) :
    let p := point B t
    let z := point B (t+1)
    z.2 ≤ p.2 + 1 ∧ p.2 ≤ z.2 + 1 ∧ (z.1 = p.1 ∨ z.2 = p.2) := by
  have dir : ∀ i : Fin 4, (e i).2 ≤ 1 ∧ -1 ≤ (e i).2 ∧
    ((e i).1 = 0 ∨ (e i).2 = 0) := by decide +kernel
  let i := (step (run B t)).heading
  have u : point B (t+1) =
      ((point B t).1+(e i).1,(point B t).2+(e i).2) := rfl
  rw [u]
  have := dir i
  dsimp only
  omega

private theorem local_change {q : Quarter} {t : Nat} (h : region q (point seed t)) :
    wind seed (t+1) = wind seed t + charge q (point seed (t+1)) - charge q (point seed t) := by
  have b := unit_step seed t
  dsimp only at b
  rw [wind]
  cases q <;> simp only [region,crossing,charge] at * <;> split_ifs <;> omega

private theorem side_bound {q : Quarter} {n : Nat} {z : Cell}
    (hn : 200 ≤ n) (b : side q n z) :
    region q (world z) ∧ 2*n ≤ rad (world z)+260 := by
  cases q <;> simp only [world,plus,center,physical,rad,region,side] at * <;> omega

private theorem start_charge {q : Quarter} {n : Nat} {p : Pose}
    (hn : 200 ≤ n) (h : safe q p.1 = true) :
    charge q (world (moved q n p).1) = 0 := by
  cases q <;> try rfl
  simp [safe,world,moved,slide,plus,scale,drift,shift,physical,center,charge] at *
  omega

private theorem end_charge {q : Quarter} {n : Nat} {p : Pose}
    (hn : 200 ≤ n) (h : safe (nextQ q) p.1 = true) :
    charge q (world (moved (nextQ q) n p).1) = (gain q : ℤ) := by
  cases q <;> try rfl
  simp [safe,world,moved,slide,plus,scale,drift,shift,physical,center,charge,gain,nextQ] at *
  omega

/-- Over k steps starting at a the net winding is g, it never drops
below the starting count, and every pre-turn radius is at least 2n−260. -/
structure Score (n a k g : Nat) : Prop where
  net : wind seed (a+k) = wind seed a + g
  floorAt : ∀ j ≤ k, wind seed a ≤ wind seed (a+j)
  away : ∀ j < k, 2*n ≤ rad (point seed (a+j))+260

/-- Successive portions of an actual orbit add their signed windings
and preserve their common lower bounds. -/
theorem Score.join {n a k l g h : Nat} (s : Score n a k g) (r : Score n (a+k) l h) :
    Score n a (k+l) (g+h) := by
  constructor
  · rw [← Nat.add_assoc,r.net,s.net]; omega
  · intro j u
    by_cases b : j ≤ k
    · exact s.floorAt j b
    · have e := r.floorAt (j-k) (by omega)
      rw [show a+k+(j-k) = a+j by omega,s.net] at e
      omega
  · intro j u
    by_cases b : j < k
    · exact s.away j b
    · have e := r.away (j-k) (by omega)
      rw [show a+k+(j-k) = a+j by omega] at e
      exact e

def Rates (n : Nat) (p : Pose) (u : Word) (g : Nat) : Prop :=
  ∀ a, Tracks a p u → Score n a u.length g

/-- A trace of u followed by v has the sum of their windings when
the last pose of u is the first pose of v. -/
theorem Rates.join {n : Nat} {p q : Pose} {u v : Word} {g h : Nat}
    (a : Rates n p u g) (b : Rates n q v h) (e : stop p u = q) :
    Rates n p (u ++ v) (g+h) := by
  intro t path
  rw [List.length_append]
  apply Score.join
  · apply a
    intro j l
    have z := path j (by rw [List.length_append]; omega)
    rw [List.take_append_of_le_length l] at z
    exact z
  · apply b
    intro j l
    have z := path (u.length+j) (by rw [List.length_append]; omega)
    rw [List.take_append, stop_join, e] at z
    rw [Nat.add_assoc]
    exact z

/-- A row at n ≥ 200 contributes one crossing if it follows the
west side and zero otherwise. Signed counts and radius bounds
hold between the endpoints as well. -/
theorem Row.Fits.rates {r : Row} {p' : Pose} {l : Nat}
    (h : r.Fits p' l) {n : Nat} (hn : 200 ≤ n)
    (a : safe r.q r.p.1 = true) (b : safe (nextQ r.q) p'.1 = true) :
    Rates n (r.entry n) (r.word n) (gain r.q) := by
  intro t path
  have sides (j : Nat) (lt : j < (r.word n).length) :
      region r.q (point seed (t+j)) ∧ 2*n ≤ rad (point seed (t+j))+260 := by
    rw [path j (by omega)]
    exact side_bound hn (h.bound _ _ lt)
  have sum (j : Nat) (lt : j ≤ (r.word n).length) :
      wind seed (t+j) = wind seed t + charge r.q (point seed (t+j)) := by
    induction j with
    | zero =>
      rw [path 0 lt,List.take_zero,stop,entry,start_charge hn a,Int.add_zero,Nat.add_zero]
    | succ j ih =>
      rw [← Nat.add_assoc,local_change (sides j lt).1,ih (by omega)]
      omega
  constructor
  · rw [sum _ (Nat.le_refl _), path _ (Nat.le_refl _), List.take_length,
      h.sectionOf.finish,end_charge hn b]
  · intro j lt
    rw [sum _ lt]
    cases r.q <;> simp [charge]
    split <;> omega
  · exact fun j lt => (sides j lt).2

#print axioms unit_step
#print axioms Score.join
#print axioms Rates.join
#print axioms Row.Fits.rates

end Twin
