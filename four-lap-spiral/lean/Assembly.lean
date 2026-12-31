import Segments
import Winding

/-!
Join rows while preserving their endpoints, turn lists and winding counts.
-/

namespace Quad
open Ant Twin Corner Third

/-- From position pₖ to qₖ, a word of length a + b k moving on the
specified sides with g total west crossings. Its visit lists satisfy
the pullback identity and its first instance changes mask m to l. -/
structure Part (h m l : Nat) (p q : Nat → Pose) (u : Nat → Word) (a b g : Nat) : Prop where
  geom : Section p q u a b
  replay : Verified h (p 0) m l (u 0)
  score : ∀ {c : Cell} {B : Finset Cell} (k : Nat), Rate c B k (p k) (u k) g

/-- A certified row supplies one such part, including the relative
radius and winding bounds for all prefixes at every size. -/
theorem packRow {h m l : Nat} {r : Row} {q : Nat → Pose} {f : Pose} {a b : Nat}
    (ok : r.Fits f a) (s : Section r.entry q r.word a b)
    (v : Verified h r.p m l (r.word 0))
    (e : safe r.q r.p.1 = true) (e' : safe (nextQ r.q) f.1 = true) :
    Part h m l r.entry q r.word a b (gain r.q) := by
  refine ⟨s,?_,fun {_} {_} _ => row_rate ok e e'⟩
  simpa [Row.entry,moved,drift,scale,slide,plus] using v

/-- Concatenation adds update counts and signed windings. -/
theorem Part.join {h m l j : Nat} {p q r : Nat → Pose} {u v : Nat → Word}
    {a b c d i t : Nat}
    (x : Part h m l p q u a b i) (y : Part h l j q r v c d t) :
    Part h m j p r (fun n => u n ++ v n) (a+c) (b+d) (i+t) :=
  ⟨x.geom.join y.geom, x.replay.join y.replay (x.geom.finish 0),
    fun {_} {_} k => (x.score k).join (y.score k) (x.geom.finish k)⟩

/-- A legal group zero and the two mask tests suffice for the
ordinary ant to perform all groups. No subsequent input is needed. -/
theorem beginRun {D : Drawing} {h m l : Nat}
    (a : Verified h (D.start 0) m l (D.word 0))
    (closed : ∀ z, bit h z = true → bit h (D.g z) = true)
    (agrees : ∀ z, bit h (D.g z) = false → bit l z = bit m (D.g z)) :
    Base D (seedAt D.offset m) (bit h) (bit l) := by
  refine ⟨closed, ?_⟩
  rw [seedAt_eq]
  exact ⟨a.legal,a.avoids,agrees⟩

#print axioms packRow
#print axioms Part.join
#print axioms beginRun
end Quad
