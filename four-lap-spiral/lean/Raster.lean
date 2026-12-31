import Rows
import Mathlib.Data.Finset.Prod

/-!
Each mask encodes the infinite board, white outside a finite window.
The northeast square at the central grid intersection is (585, −3296).
-/
namespace Quad
open Twin
open Ant Corner

def inside (z : Cell) := decide (-1088 ≤ z.1 ∧ z.1 < 1088 ∧ -3520 ≤ z.2 ∧ z.2 < 3520)
def col (z : Cell) := (z.1+1088).toNat
def line (z : Cell) := (z.2+3520).toNat
def index (z : Cell) := 2176*line z + col z
def bit (m : Nat) : Board := fun z => inside z && m.testBit (index z)

def site (p : Nat × Nat) : Cell := ((p.1:ℤ)-1088,(p.2:ℤ)-3520)
def grid : Finset Cell := ((Finset.range 2176) ×ˢ (Finset.range 7040)).image site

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

/-- Only bits in [lo, lo+n) enter a local replay. -/
def slice (m lo n : Nat) := (m >>> lo) % (2^n)

/-- The color bit of any site in the chosen part agrees with the
corresponding bit of the whole-plane mask. -/
theorem slice_at {z : Cell} (hz : inside z = true)
    (lo n m : Nat) (a : lo ≤ index z) (b : index z < lo+n) :
    (slice m lo n).testBit (index z - lo) = bit m z := by
  simp only [slice, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, bit, hz,
    Bool.true_and, Nat.add_sub_of_le a]
  simp [show index z - lo < n by omega]

def patch (m lo change : Nat) := m ^^^ (change <<< lo)

/-- A local record of flips gives the actual board at this site. -/
theorem patch_at {z : Cell} (hz : inside z = true)
    (lo n m d : Nat) (a : lo ≤ index z) (b : index z < lo+n) :
    ((slice m lo n).testBit (index z-lo) ^^ d.testBit (index z-lo)) =
      bit (patch m lo d) z := by
  rw [slice_at hz lo n m a b]
  simp [patch, bit, hz, Nat.testBit_shiftLeft, a]

/-- Toggling the local bit toggles just the physical site z. -/
theorem patch_flip {z : Cell} (hz : inside z = true) (lo m d : Nat)
    (a : lo ≤ index z) :
    bit (patch m lo (d ^^^ (1 <<< (index z-lo)))) = flip (bit (patch m lo d)) z := by
  funext w
  by_cases h : inside w = true
  · by_cases h' : lo ≤ index w
    · have e : index z - lo = index w - lo ↔ z = w := by
        rw [←unique_index hz h]
        omega
      simp only [bit, h, Bool.true_and, patch, Nat.testBit_xor,
        Nat.testBit_shiftLeft, show decide (index w ≥ lo) = true by simp [h'], Nat.one_shiftLeft, Nat.testBit_two_pow,
        Corner.flip]
      by_cases zz : z = w
      · subst w; simp
      · simp [zz, e]
    · have ne : z ≠ w := fun e => h' (e ▸ a)
      simp [bit,h,patch,Corner.flip,ne,Nat.testBit_shiftLeft, h']
  · have ne : z ≠ w := fun e => h (e ▸ hz)
    simp [bit,h,Corner.flip,ne]

#print axioms seedAt_eq
#print axioms patch_at
#print axioms patch_flip
end Quad
