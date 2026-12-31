import Rows
import Mathlib.Data.Finset.Prod

/-!
Check a finite part of the run without imposing a boundary on the ant.
The origin of the window is physical (−300,−239). Each 864 by 720 mask
represents a coloring of the whole plane, white outside the window.
The starting configuration is a Finset in physical coordinates.
-/
namespace Threefold
open Twin
open Ant Corner

def inside (z : Cell) := decide (-432 ≤ z.1 ∧ z.1 < 432 ∧ -360 ≤ z.2 ∧ z.2 < 360)
def col (z : Cell) := (z.1+432).toNat
def line (z : Cell) := (z.2+360).toNat
def index (z : Cell) := 864*line z + col z
def bit (m : Nat) : Board := fun z => inside z && m.testBit (index z)
def toggleAt (m : Nat) (z : Cell) := m ^^^ (1 <<< index z)

def site (p : Nat × Nat) : Cell := ((p.1:ℤ)-432,(p.2:ℤ)-360)
def grid : Finset Cell := ((Finset.range 864) ×ˢ (Finset.range 720)).image site

/-- Physical initial set, with (0,0) in the drawing at physical o. -/
def seedAt (o : Cell) (m : Nat) : Finset Cell :=
  (grid.filter (fun z => bit m z = true)).image (fun z => physical (plus o z))

private theorem mem_grid (z : Cell) : z ∈ grid ↔ inside z = true := by
  simp only [grid,Finset.mem_image,Finset.mem_product,Finset.mem_range,
    inside,decide_eq_true_eq,site,Prod.ext_iff]
  constructor
  · rintro ⟨p,⟨hx,hy⟩,a,b⟩
    omega
  · intro h
    refine ⟨(col z,line z),?_⟩
    simp only [col,line]
    omega

attribute [local irreducible] grid
/-- A bit of the input is exactly the initial color of the real ant
at the translated site, for every site of the infinite plane. -/
theorem seedAt_eq (o : Cell) (m : Nat) :
    translated o (run (seedAt o m) 0) = bit m := by
  funext z
  have mem : physical (plus o z) ∈ seedAt o m ↔ bit m z = true := by
    rw [seedAt,Finset.mem_image]
    constructor
    · rintro ⟨p,hp,he⟩
      have e : p = z := by
        have g := physical_inj he
        simpa [plus, Prod.ext_iff] using g
      exact e ▸ (Finset.mem_filter.mp hp).2
    · intro h
      have i : inside z = true := (Bool.and_eq_true _ _ |>.mp h).1
      exact ⟨z,Finset.mem_filter.mpr ⟨(mem_grid z).mpr i,h⟩,rfl⟩
  simp [translated,colors,run,mem]

private theorem unique_index {z w : Cell} (hz : inside z = true) (hw : inside w = true) :
    index z = index w ↔ z = w := by
  simp only [inside, decide_eq_true_eq] at hz hw
  simp only [index,line,col,Prod.ext_iff]
  omega

/-- Toggling the bit at index(z) flips exactly the site z in ℤ². -/
theorem flip_bit (m : Nat) {z : Cell} (hz : inside z = true) :
    bit (toggleAt m z) = flip (bit m) z := by
  funext w
  cases hw : inside w with
  | true =>
    simp only [toggleAt,bit,Corner.flip,Nat.one_shiftLeft,Nat.testBit_xor,Nat.testBit_two_pow,
      unique_index hz hw,hw,Bool.true_and]
    by_cases eq : z = w <;> simp [eq]
  | false =>
    have ne : z ≠ w := fun e => by rw [← e,hz] at hw; contradiction
    simp [bit,hw,Corner.flip,ne]

/-- Segment validation, requiring both the actual colors and exclusion
of the protected sites. Final mask equality is required even off the path. -/
def validate (h : Nat) (p : Pose) (m c : Nat) : Word → Bool
  | [] => decide (m = c)
  | b::w => inside p.1 && !bit h p.1 && (bit m p.1 == b) &&
    validate h (advance p b) (toggleAt m p.1) c w

structure Verified (h : Nat) (p : Pose) (m c : Nat) (w : Word) : Prop where
  legal : Legal p w (bit m) (bit c)
  bounds : ∀ z, history z p w ≠ [] → inside z = true ∧ bit h z = false

/-- Passing validate certifies each visit and the ending board on ℤ²,
with every pre-turn position inside the window and outside H. -/
theorem validated {h : Nat} {p : Pose} {m c : Nat} {w : Word}
    (ok : validate h p m c w = true) : Verified h p m c w := by
  induction w generalizing p m with
  | nil =>
    simp only [validate,decide_eq_true_eq] at ok
    subst c
    exact ⟨fun _ => by simp [history,accepts],fun _ v => (v rfl).elim⟩
  | cons b w ih =>
    simp only [validate,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
    obtain ⟨⟨⟨a,e⟩,u⟩,t⟩ := ok
    have v := ih t
    refine ⟨(legal_cons ..).mpr ⟨u,?_⟩,?_⟩
    · rw [← flip_bit m a]
      exact v.legal
    · intro z hit
      by_cases g : p.1 = z
      · rw [← g]
        exact ⟨a,e⟩
      · rw [history,if_neg g] at hit
        exact v.bounds z hit

private theorem accepts_join {i j k : Bool} {u v : Word}
    (a : accepts i j u) (b : accepts j k v) : accepts i k (u ++ v) := by
  induction u generalizing i with
  | nil => rw [accepts] at a; subst i; exact b
  | cons t u ih =>
    rw [accepts] at a
    exact ⟨a.1,ih a.2⟩

/-- Adjacent certified segments with the same intermediate board
concatenate, preserving both the final colors and all site bounds. -/
theorem Verified.join {h : Nat} {p q : Pose} {m l c : Nat} {u v : Word}
    (a : Verified h p m l u) (b : Verified h q l c v) (e : stop p u = q) :
    Verified h p m c (u ++ v) := by
  constructor
  · intro z
    rw [history_join,e]
    exact accepts_join (a.legal z) (b.legal z)
  · intro z hit
    rw [history_join,e] at hit
    by_cases g : history z p u = []
    · rw [g,List.nil_append] at hit
      exact b.bounds _ hit
    · exact a.bounds _ g

#print axioms seedAt_eq
#print axioms flip_bit
#print axioms validated
#print axioms Verified.join
end Threefold
