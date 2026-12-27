import Form
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
The single-winding alternative of §2.1 in the source cited in Classification.lean.
All observations are on Ant.run B, in physical coordinates. A candidate may
start at any time and choose its own subdivision. No use of results by
Hao Ke or imfinn.

Count time minus eight times the coordinate along the current wall.
A copy of V costs zero in this count. At a left or right corner in lap k
the count changes by +32k or −32k up to bounded error. Thus a net four
quarter turns give a bound even when opposite turns cancel.
-/
namespace Twin.Single
open Ant Third

/-- The letters read by the actual ant on [t,t+|u|). -/
def spells (B : Board) (t : ℕ) (u : Corner.Word) : Prop :=
  ∀ j < u.length, (u.map Corner.letter)[j]? = some (turn (run B (t+j)))

def atTime (B : Board) (t : ℕ) : Corner.Pose :=
  (point B t, e (run B t).heading)

/-- The direction along the wall is the direction of the displacement
of V, a quarter turn left of the ant's incoming heading. -/
inductive Dir where
  | east | north | west | south
  deriving DecidableEq

open Dir

def direction : Fin 4 → Dir
  | 0 => west
  | 1 => north
  | 2 => east
  | _ => south

def dir (B : Board) (t : ℕ) := direction (run B t).heading

def forward : Dir → Cell → ℤ
  | east, p => p.1
  | north, p => p.2
  | west, p => -p.1
  | south, p => -p.2

/-- Outward means to the right of the direction of travel. -/
def outside : Dir → Cell → ℤ
  | east, p => -p.2
  | north, p => p.1
  | west, p => p.2
  | south, p => -p.1

def height (B : Board) (t : ℕ) := outside (dir B t) (point B t)

def ccw : Dir → Dir
  | east => north
  | north => west
  | west => south
  | south => east

def joins (d f : Dir) : Prop := f = ccw d ∨ d = ccw f ∨ d = f

def bend (d f : Dir) : ℤ :=
  if f = ccw d then 1 else if d = ccw f then -1 else 0

/-- A proposed lap starts with a V wall and ends with the connecting
piece before the first wall of the next lap. The columns are numbered
0 to m−1, with an extra time at m to record the seam. -/
structure Division where
  m : ℕ
  time : ℕ → ℕ → ℕ
  repeats : ℕ → ℕ → ℕ
  piece : ℕ → ℕ → Corner.Word

def finish (s : Division) (k i : ℕ) := s.time k i + 32 * s.repeats k i

def change (B : Board) (s : Division) (k i : ℕ) : ℤ :=
  bend (dir B (s.time k i)) (dir B (s.time k (i+1)))

def near (C : ℕ) (x y : ℤ) : Prop := x ≤ y + C ∧ y ≤ x + C

/-- The walls used by the argument. A fixed number m of V walls
can have arbitrarily many left and right bends, with net count four.
The interposed words have bounded length, equivalently a finite choice
over the two-letter alphabet. Each wall moves outward by two per lap.
No bound on the time of entry, initial offsets or number of walls is fixed. -/
structure Walls (B : Board) (s : Division) : Prop where
  nonempty : 0 < s.m
  seam : ∀ k, s.time k s.m = s.time (k+1) 0
  wall : ∀ k i, i < s.m → spells B (s.time k i) (copies V (s.repeats k i))
  next : ∀ k i, i < s.m → s.time k (i+1) = finish s k i + (s.piece k i).length
  bounded : ∃ C, ∀ k i, i < s.m → (s.piece k i).length ≤ C
  moves : ∀ k i, i < s.m → height B (s.time (k+1) i) = height B (s.time k i) + 2
  corners : ∀ k i, i < s.m → joins (dir B (s.time k i)) (dir B (s.time k (i+1)))
  single : ∀ k, (∑ i ∈ Finset.range s.m, change B s k i) = 4

/-- Full spiral alternative (S) of §2.1. The proof below already rules
out the weaker Walls conditions, without using these extra restrictions. -/
structure SpiralForm (B : Board) (s : Division) : Prop extends Walls B s where
  connects : ∀ k i, i < s.m → spells B (finish s k i) (s.piece k i)
  grows : ∀ i, i < s.m → ∀ M, ∃ K, ∀ k ≥ K, M ≤ s.repeats k i
  genuinePieces : ∀ k i, i < s.m → genuine (s.piece k i)
  motion : ∃ C, ∀ k i, i < s.m →
    let p := point B (finish s k i)
    let q := point B (finish s (k+1) i)
    near C p.1 q.1 ∧ near C p.2 q.2

open Corner (Word letter advance slide stop stop_slide)

/-- From the actual turn a(t), compute the next physical position and heading. -/
theorem update {B : Board} {t : ℕ} {b : Bool} (hb : turn (run B t) = letter b) :
    atTime B (t+1) = advance (atTime B t) b := by
  have inject : ∀ x y, letter x = letter y → x = y := by decide +kernel
  obtain ⟨h,m,_⟩ := Corner.one_step (run B t) rfl
  rw [inject _ _ (h.symm.trans hb)] at m
  have cv (j : ℕ) : atTime B j = slide (8,-40) (Corner.pose (run B j)) := by
    exact congrArg (fun p => (p,e (run B j).heading)) (Corner.from_paper _).symm
  rw [cv, cv, run, m, Corner.advance_slide]

/-- A string of actual turns determines the final physical pose. -/
theorem endpoint {B : Board} {t : ℕ} {u : Word} (h : spells B t u) :
    atTime B (t+u.length) = stop (atTime B t) u := by
  induction u generalizing t with
  | nil => rfl
  | cons b u ih =>
    have first : turn (run B t) = letter b := by
      have a := h 0 (by simp)
      simpa using a.symm
    have tail : spells B (t+1) u := by
      intro j hj
      have a := h (j+1) (by simp [hj])
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using a
    rw [List.length_cons,show t+(u.length+1) = t+1+u.length by omega,ih tail,
        update first,stop]

private def stride : Dir → Cell
  | east => (4,0)
  | north => (0,4)
  | west => (-4,0)
  | south => (0,-4)

private theorem wall_end {B : Board} {t r : ℕ} (h : spells B t (copies V r)) :
    forward (dir B t) (point B (t+32*r)) = forward (dir B t) (point B t) + 4*r ∧
    outside (dir B t) (point B (t+32*r)) = height B t := by
  have basic : ∀ d : Fin 4, stop ((0,0),e d) V =
      slide (stride (direction d)) ((0,0),e d) := by decide +kernel
  have move : stop (atTime B t) V = slide (stride (dir B t)) (atTime B t) := by
    have fromZero : atTime B t = slide (point B t) ((0,0),e (run B t).heading) := by
      simp [atTime,slide,Corner.plus]
    rw [fromZero,stop_slide,basic,Corner.slide_order]
    rfl
  have pos := congrArg Prod.fst (endpoint h)
  rw [stop_copies move,copies_length,vSize,Nat.mul_comm r] at pos
  change point B (t+32*r) = Corner.plus (scale r (stride (dir B t))) (point B t) at pos
  rw [pos,height]
  cases dir B t <;> simp [forward,outside,Corner.plus,scale,stride] <;> omega

private theorem travel (B : Board) (t r : ℕ) :
    near r (point B t).1 (point B (t+r)).1 ∧ near r (point B t).2 (point B (t+r)).2 := by
  have unit : ∀ h : Fin 4, -1 ≤ (e h).1 ∧ (e h).1 ≤ 1 ∧ -1 ≤ (e h).2 ∧
      (e h).2 ≤ 1 := by decide +kernel
  unfold near
  induction r with
  | zero => simp
  | succ r ih =>
    let d := (step (run B (t+r))).heading
    have h : point B (t+(r+1)) =
        ((point B (t+r)).1+(e d).1,(point B (t+r)).2+(e d).2) := rfl
    rw [h]
    have := unit d
    dsimp only
    omega

private theorem finite_bound (f : ℕ → ℤ) (m : ℕ) :
    ∃ C : ℕ, ∀ i < m, near C (f i) 0 := by
  unfold near
  induction m with
  | zero => exact ⟨0,fun i hi => by omega⟩
  | succ m ih =>
    obtain ⟨b,a⟩ := ih
    refine ⟨b+(f m).natAbs,fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e | rfl
    · have := a i e
      omega
    · omega

/-- One constant bounds the length of every gap and the error in each
wall's outward coordinate, including the first wall of the next lap. -/
private theorem uniform {B : Board} {s : Division} (w : Walls B s) :
    ∃ C : ℕ, (∀ k i, i < s.m → (s.piece k i).length ≤ C) ∧
      ∀ k i, i ≤ s.m → near C (height B (s.time k i)) (2*(k:ℤ)) := by
  obtain ⟨b,base⟩ := finite_bound (fun i => height B (s.time 0 i)) s.m
  obtain ⟨c,len⟩ := w.bounded
  have all (k i : ℕ) (hi : i < s.m) : near b (height B (s.time k i)) (2*(k:ℤ)) := by
    induction k with
    | zero => simpa using base i hi
    | succ k ih =>
      rw [w.moves k i hi]
      unfold near at *
      omega
  refine ⟨b+c+2,fun k i hi => by have := len k i hi; omega,?_⟩
  intro k i hi
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · have := all k i lt
    unfold near at *
    omega
  · rw [w.seam]
    have := all (k+1) 0 w.nonempty
    unfold near at *
    omega

/-- At a left turn, forward along the old wall is outward for the new
one, and vice versa with the sign reversed. A right turn exchanges the
signs. A straight join costs only the length of the gap. -/
private theorem corner_bound {d f : Dir} {p q : Cell} {k C : ℕ}
    (j : joins d f) (a : near C (outside d p) (2*(k:ℤ)))
    (b : near C (outside f q) (2*(k:ℤ))) (x : near C p.1 q.1) (y : near C p.2 q.2) :
    forward d p - forward f q ≤ 4*(k:ℤ) * bend d f + 4*(C:ℤ) := by
  cases d <;> cases f <;> simp [joins,near,ccw,bend,forward,outside] at * <;> omega

private def score (B : Board) (t : ℕ) : ℤ :=
  (t:ℤ) - 8 * forward (dir B t) (point B t)

/-- Each V contributes 32 − 8·4 = 0. All remaining time in the
piece fits into C, and the change of axes costs at most 32k·bend + 32C. -/
private theorem one_wall {B : Board} {s : Division} (w : Walls B s) {C k i : ℕ}
    (hi : i < s.m) (len : (s.piece k i).length ≤ C)
    (a : near C (height B (s.time k i)) (2*(k:ℤ)))
    (b : near C (height B (s.time k (i+1))) (2*(k:ℤ))) :
    score B (s.time k (i+1)) ≤ score B (s.time k i) +
      32*(k:ℤ) * change B s k i + 33*(C:ℤ) := by
  obtain ⟨u,v⟩ := wall_end (w.wall k i hi)
  rw [← v] at a
  have step := travel B (finish s k i) (s.piece k i).length
  rw [← w.next k i hi] at step
  have span : near C (point B (finish s k i)).1 (point B (s.time k (i+1))).1 ∧
      near C (point B (finish s k i)).2 (point B (s.time k (i+1))).2 := by
    unfold near at step ⊢
    omega
  have turnBound := corner_bound (w.corners k i hi) a b span.1 span.2
  have dt : (s.time k (i+1):ℤ) ≤ (s.time k i:ℤ) + 32*(s.repeats k i:ℤ) + C := by
    rw [w.next k i hi,finish]
    omega
  unfold score change
  linarith only [turnBound,u,dt]

/-- The signed corner contributions sum to four for every lap. -/
private theorem lap {B : Board} {s : Division} (w : Walls B s) {C : ℕ}
    (len : ∀ k i, i < s.m → (s.piece k i).length ≤ C)
    (off : ∀ k i, i ≤ s.m → near C (height B (s.time k i)) (2*(k:ℤ))) (k : ℕ) :
    score B (s.time (k+1) 0) ≤ score B (s.time k 0) + 128*(k:ℤ) + 33*(C:ℤ)*s.m := by
  have partialSum (j : ℕ) (hj : j ≤ s.m) :
      score B (s.time k j) ≤ score B (s.time k 0) +
        32*(k:ℤ) * (∑ i ∈ Finset.range j, change B s k i) + 33*(C:ℤ)*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have step := one_wall w (Nat.lt_of_succ_le hj) (len k j hj)
        (off k j (by omega)) (off k (j+1) hj)
      rw [Finset.sum_range_succ]
      push_cast
      linarith only [ih (by omega),step]
  have rate := partialSum s.m (Nat.le_refl _)
  rw [w.seam,w.single] at rate
  linarith only [rate]

/-- Each lap advances two squares outward, but the time, after the
forward correction, grows by at most 64k² plus a linear error. -/
private theorem time_bound {B : Board} {s : Division} (w : Walls B s) :
    ∃ K : ℕ, ∀ k : ℕ, 2*(k:ℤ) ≤ height B (s.time k 0) + K ∧
      score B (s.time k 0) ≤ 64*(k:ℤ)^2 + K*(k:ℤ) + score B (s.time 0 0) := by
  obtain ⟨C,len,off⟩ := uniform w
  let K := C + 33*C*s.m
  refine ⟨K,fun k => ⟨?_,?_⟩⟩
  · have h := (off k 0 (Nat.zero_le _)).2
    unfold K
    omega
  · have big : 33*(C:ℤ)*s.m ≤ K := by
      unfold K
      push_cast
      omega
    induction k with
    | zero => simp
    | succ k ih =>
      have u := lap w len off k
      push_cast
      linarith only [ih,u,big]

private theorem projections (B : Board) (t : ℕ) :
    height B t ≤ (rad (point B t) : ℤ) ∧
    forward (dir B t) (point B t) ≤ (rad (point B t) : ℤ) := by
  unfold height
  cases dir B t <;> simp only [outside,forward,rad] <;> omega

attribute [local irreducible] seed

/-- No choice of starting time, number of walls, cuts, or corner pieces
can make the ordinary ant on seed obey the single-winding wall conditions.
Compare the start of proposed lap 4p with the actual pair n containing
that time. For p large enough, n ≥ 3p. Those pairs already cost at least
128·(3p)² steps, whereas the proposed laps allow only 64·(4p)² + O(p). -/
theorem no_walls (s : Division) : ¬ Walls seed s := by
  intro w
  obtain ⟨K,rate⟩ := time_bound w
  let a := score seed (s.time 0 0)
  let p := K + a.natAbs + 446
  let t := s.time (4*p) 0
  obtain ⟨heightLo,timeHi⟩ := rate (4*p)
  obtain ⟨n,lo,hi⟩ := locate t
  have r := (radius_ge seed (Nat.le_refl t)).trans (sandwich lo hi).2
  obtain ⟨heightHi,along⟩ := projections seed t
  have k : (K:ℤ) + 446 ≤ p := by unfold p; omega
  have c : a ≤ (p:ℤ) := by unfold p; omega
  have many : 3*(p:ℤ) ≤ n := by
    change 2*((4*p:ℕ):ℤ) ≤ height seed t + K at heightLo
    omega
  have elapsed : 128*(n:ℤ)^2 + 25720*(n:ℤ) ≤ t := by
    unfold ticks at lo
    exact_mod_cast lo
  have limit : (t:ℤ) - 8*(2*(n:ℤ)+446) ≤
      64*(4*(p:ℤ))^2 + K*(4*(p:ℤ)) + a := by
    change score seed t ≤ 64*((4*p:ℕ):ℤ)^2 + K*((4*p:ℕ):ℤ) + a at timeHi
    push_cast at timeHi
    unfold score at timeHi
    have bound : forward (dir seed t) (point seed t) ≤ 2*(n:ℤ)+446 := by omega
    linarith only [timeHi,bound]
  have p0 : (446:ℤ) ≤ p := by omega
  have sq : (3*(p:ℤ))^2 ≤ (n:ℤ)^2 := by nlinarith only [p0,many]
  have prod : (K:ℤ)*p ≤ (p:ℤ)^2 := by nlinarith only [p0,k]
  nlinarith only [elapsed,limit,p0,many,sq,prod,c]

#print axioms no_walls

end Twin.Single
