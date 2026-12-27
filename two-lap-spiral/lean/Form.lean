import Crossing

/-!
Four V walls and two alternating choices of the corner words. This is
a subclass of the form in §5.2 Theorem 12 of the draft cited in Classification.lean.
The no-crossing claim W′, if true, must hold in this subclass. Coordinates
of reads are relative to the physical center (72,−260).
No dependency on theorems of Hao Ke or imfinn.
-/
namespace Twin
open Ant Corner Corner.Quarter Third

/-- A witness that V C and C V disagree in a common position. -/
def mismatch (C : Word) (i : Nat) : Prop :=
  i < (V ++ C).length ∧ (V ++ C)[i]? ≠ (C ++ V)[i]?

/-- A right-infinite sample beginning with the last incoming V, then C,
then the outgoing V tail cannot be periodic from its start. A fortiori
a bi-infinite word V^∞ C V^∞ cannot be globally periodic. -/
def genuine (C : Word) : Prop :=
  ∀ w : Nat → Bool,
    (∀ i < (V ++ C).length,
      (V ++ C)[i]? = some (w i) ∧ (C ++ V)[i]? = some (w (i+32))) →
    (∀ i ≥ (V ++ C).length, w (i+32) = w i) →
    ¬ ∃ d : Nat, 0 < d ∧ ∀ i, w (i+d) = w i

/-- With identical V tails, a mismatch certifies a genuine corner for
every possible period, even one much longer than the corner word. -/
theorem genuine_of_mismatch {C : Word} {j : Nat} (m : mismatch C j) : genuine C := by
  rintro w part tail ⟨d,hd,u⟩
  have many (k i : Nat) : w (i+k*d) = w i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,u,ih]
  let t := (V ++ C).length
  have h : t ≤ t*d := by simpa using Nat.mul_le_mul_left t hd
  have eq := tail (j+t*d) (show t ≤ _ by omega)
  rw [show j+t*d+32 = j+32+t*d by omega,many,many] at eq
  obtain ⟨a,b⟩ := part j m.1
  exact m.2 (by rw [a,b,eq])

def circuitWord (S : Layout) (b : Bool) (n : Nat) : Word :=
  ((S b nw).word n ++ (S b sw).word n) ++ ((S b se).word n ++ (S b ne).word n)
def both (S : Layout) (n : Nat) := circuitWord S false n ++ circuitWord S true n

def nextEntry (S : Layout) (n : Nat) (b : Bool) (q : Quarter) : Pose :=
  if q = ne then (if b then (S false nw).entry (n+1) else (S true nw).entry n)
  else (S b (nextQ q)).entry n

def opposite : Quarter → Quarter
  | nw => se
  | sw => ne
  | se => nw
  | ne => sw

def close (x y : Cell) : Prop :=
  (x.1-y.1).natAbs ≤ 11 ∧ (x.2-y.2).natAbs ≤ 11

def uses (S : Layout) (n : Nat) (b : Bool) (q : Quarter) (z : Cell) :=
  history z ((S b q).entry n) ((S b q).word n) ≠ []

def circuitIndex (n : Nat) (b : Bool) := 2*n + b.toNat

/-- A four-wall, period-two subclass of the hypotheses of draft Theorem 12.
Lap 2n+b has four corner words from S b, each followed by m+n copies
of V. Thus angles have only two variants and all four exponents diverge.
The step equations give the directed displacements S,E,N,W around
the polygon in cyclic order. -/
structure Form (B : Third.Board) (S : Layout) : Prop where
  paths : ∃ t : Nat → Nat, t 0 = 0 ∧ StrictMono t ∧
    (∀ k, ∃ n, t n ≤ k ∧ k < t (n+1)) ∧
    (∀ n, t n + (both S n).length = t (n+1)) ∧
    ∀ n j, j < (both S n).length →
      pose (run B (t n+j)) = slide center (stop ((S false nw).entry n) ((both S n).take j)) ∧
      ((both S n).map letter)[j]? = some (turn (run B (t n+j)))
  labels : ∀ b q, (S b q).q = q ∧ (S b q).v = V ∧ 0 < (S b q).m
  link : ∀ n b q, stop ((S b q).entry n) ((S b q).word n) = nextEntry S n b q
  stride : ∀ b q, stop (S b q).mid V = slide (along q) (S b q).mid
  motion : ∀ n q, close ((S false q).entry n).1 ((S true q).entry n).1 ∧
    close ((S true q).entry n).1 ((S false q).entry (n+1)).1
  fresh : ∀ n ≥ 400, ∀ b q z, uses S n b q z → world z ∉ B
  memory : ∀ n k b a q r z, uses S n b q z → uses S k a r z →
    circuitIndex n b ≤ circuitIndex k a + 707 ∧ r ≠ opposite q
  corners : ∀ b q, genuine (S b q).corner

/-- At any read of a fitting row the common side condition holds for
both the corner and its wall, including repeated visits. -/
theorem Row.Fits.read_side {r : Row} {p : Pose} {l n : Nat} {z : Cell}
    (h : r.Fits p l) (u : history z (r.entry n) (r.word n) ≠ []) :
    side r.q n z := by
  rw [Row.word,history_join] at u
  by_cases e : history z (r.entry n) r.corner = []
  · rw [e,List.nil_append,Row.entry,moved,stop_slide] at u
    exact h.lane.side_bound _ _ _ u
  · exact fixed_side h.fixed e

/-- Starting with a row certified in the window, every later read is
between radii 2n−260 and 2n+446 and remains in the same half-plane. -/
theorem Row.Fits.read_zone {r : Row} {p : Pose} {l n h m c : Nat} {z : Cell}
    (fit : r.Fits p l) (base : Verified h (r.entry 0) m c (r.word 0))
    (u : history z (r.entry n) (r.word n) ≠ []) :
    side r.q n z ∧ 2*n ≤ rad (world z)+260 ∧ rad (world z) ≤ 2*n+446 := by
  have a := fit.read_side u
  refine ⟨a,?_,?_⟩
  · cases e : r.q <;> rw [e] at a <;>
      simp only [world,plus,center,physical,rad,side] at a ⊢ <;> omega
  · clear a
    induction n generalizing z with
    | zero =>
      have g := (base.bounds z u).1
      simp only [inside,decide_eq_true_eq] at g
      simp only [rad,world,physical,plus,center]
      omega
    | succ n ih =>
      rw [fit.sectionOf.histories] at u
      have g := ih u
      have e : rad (world z) ≤ rad (world (f z))+2 := by
        simp only [rad,world,physical,plus,center,f,shrink]
        split_ifs <;> omega
      omega

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- The corner word at each of the four corners in each type of lap
gives a genuine break of periodicity in the two V tails. -/
theorem genuine_all (b : Bool) (q : Quarter) : genuine (layout b q).corner := by
  cases b <;> cases q
  · apply genuine_of_mismatch (j:=15); unfold mismatch; decide +kernel
  · apply genuine_of_mismatch (j:=7); unfold mismatch; decide +kernel
  · apply genuine_of_mismatch (j:=7); unfold mismatch; decide +kernel
  · apply genuine_of_mismatch (j:=7); unfold mismatch; decide +kernel
  · apply genuine_of_mismatch (j:=7); unfold mismatch; decide +kernel
  · apply genuine_of_mismatch (j:=15); unfold mismatch; decide +kernel
  · apply genuine_of_mismatch (j:=15); unfold mismatch; decide +kernel
  · apply genuine_of_mismatch (j:=15); unfold mismatch; decide +kernel

/-- The radius and common-side bounds apply to all visits in each
part of each of the two circuits, with their corner words included. -/
theorem zones {n : Nat} {b : Bool} {q : Quarter} {z : Cell} (u : uses layout n b q z) :
    side q n z ∧ 2*n ≤ rad (world z)+260 ∧ rad (world z) ≤ 2*n+446 := by
  cases b <;> cases q
  · exact fit0.read_zone replay0 (n:=n) u
  · exact fit1.read_zone replay1 (n:=n) u
  · exact fit2.read_zone replay2 (n:=n) u
  · exact fit3.read_zone replay3 (n:=n) u
  · exact fit4.read_zone replay4 (n:=n) u
  · exact fit5.read_zone replay5 (n:=n) u
  · exact fit6.read_zone replay6 (n:=n) u
  · exact fit7.read_zone replay7 (n:=n) u

private theorem fresh_late {n : Nat} {b : Bool} {q : Quarter} {z : Cell}
    (hn : 400 ≤ n) (u : uses layout n b q z) : world z ∉ seed := by
  have a := (zones u).2.1
  have off : inside z = false := by
    simp only [inside,decide_eq_false_iff_not]
    simp only [world,rad,physical,plus,center] at a
    omega
  have g := congrFun (seedAt_eq center initialBits) z
  rw [bit,off,Bool.false_and] at g
  change decide (world z ∈ seed) = false at g
  exact of_decide_eq_false g

private theorem recent {n k : Nat} {b a : Bool} {q r : Quarter} {z : Cell}
    (u : uses layout n b q z) (v : uses layout k a r z) :
    circuitIndex n b ≤ circuitIndex k a+707 ∧ r ≠ opposite q := by
  obtain ⟨s,x,_⟩ := zones u
  obtain ⟨t,_,y⟩ := zones v
  constructor
  · cases a <;> cases b <;> simp [circuitIndex,Bool.toNat] <;> omega
  · intro e
    subst r
    cases q <;> simp only [opposite,side] at s t <;> omega

/-- The explicit finite seed admits the alternating four-wall form
with all six conditions, including the bound on prior visits. -/
theorem form : Form seed layout := by
  refine ⟨⟨ticks,by decide +kernel,strict_ticks,locate,tick_add,actual⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro b q
    cases b <;> cases q <;> decide +kernel
  · intro n b q
    cases b <;> cases q
    · exact section0.finish n
    · exact section1.finish n
    · exact section2.finish n
    · exact section3.finish n
    · exact section4.finish n
    · exact section5.finish n
    · exact section6.finish n
    · exact section7.finish n
  · intro b q
    cases b <;> cases q
    · exact fit0.lane.step
    · exact fit1.lane.step
    · exact fit2.lane.step
    · exact fit3.lane.step
    · exact fit4.lane.step
    · exact fit5.lane.step
    · exact fit6.lane.step
    · exact fit7.lane.step
  · intro n q
    cases q <;> simp only [close,layout,r0,r1,r2,r3,r4,r5,r6,r7,
      Row.entry,moved,slide,plus,drift,scale,shift] <;> omega
  · exact fun _ hn _ _ _ u => fresh_late hn u
  · exact fun _ _ _ _ _ _ _ u v => recent u v
  · exact genuine_all

#print axioms genuine_all
#print axioms zones
#print axioms form
#print axioms genuine_of_mismatch
#print axioms Row.Fits.read_side
#print axioms Row.Fits.read_zone
end Twin
