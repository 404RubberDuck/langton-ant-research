import Spiral

/-! A permanent exchange at a northwest corner. No use of results
of Hao Ke or imfinn. -/
namespace Twin
open Ant Corner Corner.Quarter Third

abbrev Layout := Bool → Quarter → Row

/-- The wall's reference point is just after its own fixed corner. -/
def anchor (r : Row) (n : Nat) := world (stop (r.entry n) r.corner).1

/-- Compare the NW passages in laps 2(n+1) and 2(n+1)+1.
The incoming north wall lies further in on the second passage,
while the outgoing west wall lies further out. -/
def swapped (S : Layout) (n : Nat) : Prop :=
  (anchor (S false ne) (n+1)).2 < (anchor (S true ne) n).2 ∧
  (anchor (S true nw) (n+1)).1 < (anchor (S false nw) (n+1)).1

def layout : Layout
  | false,nw => r0
  | false,sw => r1
  | false,se => r2
  | false,ne => r3
  | true,nw => r4
  | true,sw => r5
  | true,se => r6
  | true,ne => r7

private theorem anchor_pos (r : Row) (n : Nat) :
    anchor r n = world (plus (drift r.q n) r.mid.1) := by
  rw [anchor,Row.entry,moved,stop_slide]
  rfl

private theorem midpoints : r0.mid.1 = (-176,15) ∧ r3.mid.1 = (25,253) ∧
    r4.mid.1 = (-185,132) ∧ r7.mid.1 = (182,262) := by decide +kernel

/-- Compare the incoming north and outgoing west walls at successive
NW corners. Outward changes are −7,+9 and then +9,−7, at every n. -/
theorem offsets (n : Nat) :
    (anchor r3 (n+1)).2 - (anchor r7 n).2 = -7 ∧
    (anchor r0 (n+1)).1 - (anchor r4 (n+1)).1 = 9 ∧
    (anchor r7 n).2 - (anchor r3 n).2 = 9 ∧
    (anchor r4 n).1 - (anchor r0 (n+1)).1 = -7 := by
  obtain ⟨w,x,y,z⟩ := midpoints
  simp only [anchor_pos,w,x,y,z,world,physical,plus,center]
  simp only [drift,scale,shift,r0,r3,r4,r7]
  omega

/-- For arbitrarily late consecutive laps of the actual finite start,
the incoming north wall moves inward and the outgoing west wall outward. -/
theorem crosses (n : Nat) : swapped layout n := by
  change (anchor r3 (n+1)).2 < (anchor r7 n).2 ∧
    (anchor r4 (n+1)).1 < (anchor r0 (n+1)).1
  have := offsets n
  omega

#print axioms offsets
#print axioms crosses
end Twin
