import Footprint
import Mathlib.Data.Finset.Max

/-!
The four extrema include both endpoints. Coordinates are relative
to the square northeast of the winding center.
-/

namespace Quad
open Ant Corner Twin Third

/-- Physical positions on a closed time interval, as displacements
from physical o. -/
def footprint (o : Cell) (B : Finset Cell) (a b : Nat) (z : Cell) : Prop :=
  ∃ t, a ≤ t ∧ t ≤ b ∧ point B t = physical (plus o z)

/-- Four attained extrema. w,s use minima, e,n maxima. -/
structure Box (S : Cell → Prop) (w e s n : ℤ) : Prop where
  bound : ∀ z, S z → w ≤ z.1 ∧ z.1 ≤ e ∧ s ≤ z.2 ∧ z.2 ≤ n
  west : ∃ z, S z ∧ z.1 = w
  east : ∃ z, S z ∧ z.1 = e
  south : ∃ z, S z ∧ z.2 = s
  north : ∃ z, S z ∧ z.2 = n

/-- Any closed initial time interval of the physical ant has a box. -/
theorem finite_box (o : Cell) (B : Finset Cell) (k : Nat) :
    ∃ w e s n, Box (footprint o B 0 k) w e s n := by
  let I := Finset.range (k+1)
  have hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  let p := fun t => minus (physical o) (point B t)
  have eq (t : Nat) : point B t = physical (plus o (p t)) := by
    ext <;> simp only [physical,plus,p,minus] <;> omega
  have mem (t : Nat) (ht : t ∈ I) : footprint o B 0 k (p t) :=
    ⟨t, Nat.zero_le _, Nat.lt_succ_iff.mp (Finset.mem_range.mp ht), eq t⟩
  obtain ⟨a,ha,A⟩ := I.exists_min_image (fun t => (p t).1) hI
  obtain ⟨b,hb,D⟩ := I.exists_max_image (fun t => (p t).1) hI
  obtain ⟨c,hc,C⟩ := I.exists_min_image (fun t => (p t).2) hI
  obtain ⟨d,hd,F⟩ := I.exists_max_image (fun t => (p t).2) hI
  refine ⟨_,_,_,_,?_,⟨_,mem _ ha,rfl⟩,⟨_,mem _ hb,rfl⟩,⟨_,mem _ hc,rfl⟩,⟨_,mem _ hd,rfl⟩⟩
  rintro z ⟨t,_,h,e⟩
  have ht : t ∈ I := Finset.mem_range.mpr (by omega)
  have a : z = p t := by
    ext <;> simp only [p,e,minus,physical,plus] <;> omega
  rw [a]
  exact ⟨A t ht,D t ht,C t ht,F t ht⟩

def outward (z : Cell) : Cell :=
  (if z.1 < 0 then z.1-2 else z.1+2, if z.2 < 0 then z.2-2 else z.2+2)

private theorem back_outward (z : Cell) : f (outward z) = z := by
  simp only [f,shrink,outward,Prod.ext_iff]
  split_ifs <;> omega

/-- If the initial box straddles each cut, then the extrema of the
entire f-preimage, with any multiplicities, all move out by exactly 2. -/
theorem Box.next {S T : Cell → Prop} {w e s n : ℤ} (b : Box S w e s n)
    (across : w < 0 ∧ 0 ≤ e ∧ s < 0 ∧ 0 ≤ n) (st : ∀ z, T z ↔ S (f z)) :
    Box T (w-2) (e+2) (s-2) (n+2) := by
  have up (z : Cell) (h : S z) : T (outward z) := by rwa [st,back_outward]
  constructor
  · intro z h
    have a := b.bound _ ((st z).mp h)
    simp only [f,shrink] at a
    split_ifs at a <;> omega
  · obtain ⟨z,h,hz⟩ := b.west
    exact ⟨_,up z h, by simp [outward,hz,across.1]⟩
  · obtain ⟨z,h,hz⟩ := b.east
    exact ⟨_,up z h, by simp [outward,hz,not_lt.mpr across.2.1]⟩
  · obtain ⟨z,h,hz⟩ := b.south
    exact ⟨_,up z h, by simp [outward,hz,across.2.2.1]⟩
  · obtain ⟨z,h,hz⟩ := b.north
    exact ⟨_,up z h, by simp [outward,hz,not_lt.mpr across.2.2.2]⟩

private theorem footprint_iff {o z : Cell} {B : Finset Cell} {a b : Nat} (le : a ≤ b) :
    footprint o B a b z ↔ occurs o B a b z ∨ point B b = physical (plus o z) := by
  constructor
  · rintro ⟨t,lo,hi,e⟩
    rcases hi.eq_or_lt with rfl|l
    · exact Or.inr e
    · exact Or.inl ⟨_,lo,l,e⟩
  · rintro (⟨t,lo,hi,e⟩|e)
    · exact ⟨_,lo,hi.le,e⟩
    · exact ⟨_,le,le_rfl,e⟩

/-- Whole-group law. Include the terminal positions, assuming the
same preimage property for them and straddling in the initial group. -/
theorem expansion {B : Finset Cell} {o : Cell} {t : Nat → Nat}
    (start : t 0 = 0) (inc : StrictMono t)
    (pre : ∀ k z, occurs o B (t (k+1)) (t (k+2)) z ↔ occurs o B (t k) (t (k+1)) (f z))
    (endp : ∀ k z, point B (t (k+2)) = physical (plus o z) ↔
      point B (t (k+1)) = physical (plus o (f z)))
    (nw : ∃ z, footprint o B 0 (t 1) z ∧ z.1 < 0 ∧ 0 ≤ z.2)
    (se : ∃ z, footprint o B 0 (t 1) z ∧ 0 ≤ z.1 ∧ z.2 < 0) :
    ∃ w e s n : ℤ, ∀ k : Nat,
      Box (footprint o B (t k) (t (k+1))) (w-2*k) (e+2*k) (s-2*k) (n+2*k) := by
  obtain ⟨w,e,s,n,b⟩ := finite_box o B (t 1)
  obtain ⟨u,hu,xu,yu⟩ := nw
  obtain ⟨v,hv,xv,yv⟩ := se
  have ax := b.bound u hu
  have bx := b.bound v hv
  refine ⟨w,e,s,n,?_⟩
  intro k
  induction k with
  | zero => simpa [start] using b
  | succ k ih =>
    have pointwise (z : Cell) :
        footprint o B (t (k+1)) (t (k+2)) z ↔ footprint o B (t k) (t (k+1)) (f z) := by
      rw [footprint_iff (inc.monotone (by omega)),footprint_iff (inc.monotone (by omega)),
        pre k z, endp k z]
    have r := ih.next (by omega) pointwise
    convert r using 1 <;> omega

#print axioms finite_box
#print axioms Box.next
#print axioms expansion
end Quad
