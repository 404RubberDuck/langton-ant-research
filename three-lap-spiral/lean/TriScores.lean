import TriSize

/-!
Count signed crossings of a westward ray. Along the west side the
changes telescope. The other sides contribute zero.
-/

namespace Threefold
open Ant Corner Corner.Quarter Third Twin

attribute [local irreducible] seed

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

#print axioms unit_step

def Track3 (a : Nat) (p : Pose) (w : Word) : Prop :=
  ∀ j ≤ w.length, point seed (a+j) = world (stop p (w.take j)).1

/-- Split a trace at a known intermediate pose, keeping the actual times. -/
theorem splitTrack {t : ℕ} {p q : Pose} {u v : Word}
    (h : Track3 t p (u ++ v)) (e : stop p u = q) :
    Track3 t p u ∧ Track3 (t + u.length) q v := by
  constructor
  · intro j l
    have z := h j (by rw [List.length_append]; omega)
    rw [List.take_append_of_le_length l] at z
    exact z
  · intro j l
    have z := h (u.length+j) (by rw [List.length_append]; omega)
    rw [List.take_append, stop_join, e] at z
    rw [Nat.add_assoc]
    exact z

#print axioms splitTrack

/-- The reference point is the center of the face with southwest vertex o.
This rectangle stays between all four sides throughout group n. -/
def Interior (o : Cell) (n : ℕ) : Prop :=
  -300-2*(n:ℤ) ≤ o.1 ∧ o.1 ≤ -300+2*n ∧
  -239-2*(n:ℤ) ≤ o.2 ∧ o.2 ≤ -239+2*n

def relative (o z : Cell) : Cell := (z.1-o.1, z.2-o.2)

/-- Signed crossings of the west ray from o + (1/2,1/2). -/
def winding (o : Cell) : ℕ → ℤ
  | 0 => 0
  | t+1 => winding o t +
      crossing (relative o (point seed t)) (relative o (point seed (t+1)))

/-- At o = (0,0) this agrees with the winding convention in Geometry. -/
theorem winding_zero (t : ℕ) : winding (0,0) t = wind seed t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [winding,wind,ih]; simp [relative]

#print axioms winding_zero

private theorem local_change {o : Cell} {q : Quarter} {t : Nat} (h : region q (relative o (point seed t))) :
    winding o (t+1) = winding o t + charge q (relative o (point seed (t+1))) - charge q (relative o (point seed t)) := by
  have b := unit_step seed t
  dsimp only at b
  rw [winding]
  cases q <;> simp only [region,crossing,charge,relative] at * <;> split_ifs <;> omega

private theorem side_bound {q : Quarter} {n : Nat} {z : Cell}
    {o : Cell} (hn : Interior o n) (b : side q n z) :
    region q (relative o (world z)) ∧ 2*n ≤ rad (world z)+300 := by
  cases q <;> simp only [Interior,relative,world,plus,center,physical,rad,region,side] at * <;> omega

private theorem start_charge {q : Quarter} {n : Nat} {p : Pose}
    {o : Cell} (hn : Interior o n) (h : safe q p.1 = true) :
    charge q (relative o (world (moved q n p).1)) = 0 := by
  cases q <;> try rfl
  simp [Interior,relative,safe,world,moved,slide,plus,scale,drift,shift,physical,center,charge] at *
  omega

private theorem end_charge {q : Quarter} {n : Nat} {p : Pose}
    {o : Cell} (hn : Interior o n) (h : safe (nextQ q) p.1 = true) :
    charge q (relative o (world (moved (nextQ q) n p).1)) = (gain q : ℤ) := by
  cases q <;> try rfl
  simp [Interior,relative,safe,world,moved,slide,plus,scale,drift,shift,physical,center,charge,gain,nextQ] at *
  omega

/-- Over k steps starting at a the net winding is g, it never drops
below the starting count, and every pre-turn radius is at least 2n−300. -/
structure Score3 (o : Cell) (n a k g : Nat) : Prop where
  net : winding o (a+k) = winding o a + g
  floorAt : ∀ j ≤ k, winding o a ≤ winding o (a+j)
  away : ∀ j < k, 2*n ≤ rad (point seed (a+j))+300

/-- Successive portions of an actual orbit add their signed windings
and preserve their common lower bounds. -/
theorem Score3.join {o : Cell} {n a k l g h : Nat} (s : Score3 o n a k g) (r : Score3 o n (a+k) l h) :
    Score3 o n a (k+l) (g+h) := by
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

def Rate3 (o : Cell) (n : Nat) (p : Pose) (u : Word) (g : Nat) : Prop :=
  ∀ a, Track3 a p u → Score3 o n a u.length g

/-- A trace of u followed by v has the sum of their windings when
the last pose of u is the first pose of v. -/
theorem Rate3.join {o : Cell} {n : Nat} {p q : Pose} {u v : Word} {g h : Nat}
    (a : Rate3 o n p u g) (b : Rate3 o n q v h) (e : stop p u = q) :
    Rate3 o n p (u ++ v) (g+h) := by
  intro t path
  rw [List.length_append]
  obtain ⟨left,right⟩ := splitTrack path e
  exact (a _ left).join (b _ right)

/-- A row contributes one net crossing of an interior ray on the
west side and zero otherwise. Signed counts and radius bounds
hold between the endpoints as well. -/
theorem ordinary_rates {r : Row} {p' : Pose} {l : Nat}
    (h : r.Fits p' l) {n : Nat} {o : Cell} (hn : Interior o n)
    (a : safe r.q r.p.1 = true) (b : safe (nextQ r.q) p'.1 = true) :
    Rate3 o n (r.entry n) (r.word n) (gain r.q) := by
  intro t path
  have sides (j : Nat) (lt : j < (r.word n).length) :
      region r.q (relative o (point seed (t+j))) ∧ 2*n ≤ rad (point seed (t+j))+300 := by
    rw [path j (by omega)]
    exact side_bound hn (h.bound _ _ lt)
  have sum (j : Nat) (lt : j ≤ (r.word n).length) :
      winding o (t+j) = winding o t + charge r.q (relative o (point seed (t+j))) := by
    induction j with
    | zero =>
      rw [path 0 lt,List.take_zero,stop,Row.entry,start_charge hn a,Int.add_zero,Nat.add_zero]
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


/-- Each fixed connector stays above the chosen center of
winding, accumulates no signed crossings, and obeys the same radial bound. -/
theorem connector_rates {r : Cap} {p' : Pose} {l : Nat}
    (h : r.Fits p' l) {n : Nat} {o : Cell} (hn : Interior o n) :
    Rate3 o n (r.entry n) (r.word n) 0 := by
  intro t path
  have sides (j : Nat) (lt : j < (r.word n).length) :
      region ne (relative o (point seed (t+j))) ∧ 2*n ≤ rad (point seed (t+j))+300 := by
    rw [path j (by omega)]
    exact side_bound hn (h.bound _ _ lt)
  have stay (j : Nat) (lt : j ≤ (r.word n).length) :
      winding o (t+j) = winding o t := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← Nat.add_assoc, local_change (sides j lt).1, ih (by omega)]
      simp only [charge,Int.add_zero,Int.sub_zero]
  constructor
  · simpa using stay _ (Nat.le_refl _)
  · intro j lt
    rw [stay j lt]
  · exact fun j lt => (sides j lt).2

#print axioms Score3.join
#print axioms Rate3.join
#print axioms ordinary_rates
#print axioms connector_rates
end Threefold
