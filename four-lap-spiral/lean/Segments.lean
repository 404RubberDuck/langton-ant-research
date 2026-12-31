import Slicer

/-!
Split a long word at recorded positions, headings and boards.
Join the pieces by checking that adjacent endpoints agree.
-/
namespace Quad
open Corner Twin Ant

def inspectTo (h c : Nat) (p q : Pose) (m : Nat) (w : Word) : List Cut → Bool
  | [] => w.isEmpty && decide (m = c) && decide (p = q)
  | i::is =>
    match runPart i.lo i.n (slice m i.lo i.n) (slice h i.lo i.n) p 0 (w.take i.len) with
    | none => false
    | some (r,d) => inspectTo h c r q (patch m i.lo d) (w.drop i.len) is

structure Piece (h : Nat) (p : Pose) (m : Nat) (q : Pose) (c : Nat) (w : Word) : Prop where
  done : stop p w = q
  checked : Verified h p m c w

/-- Successful computation for a piece certifies its exact ending pose,
full-board legality, and avoidance of H. -/
theorem inspectedTo {h c : Nat} {p q : Pose} {m : Nat} {w : Word} {is : List Cut}
    (ok : inspectTo h c p q m w is = true) : Piece h p m q c w := by
  induction is generalizing p m w with
  | nil =>
    cases w with
    | nil =>
      simp [inspectTo] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨rfl,fun _ => by simp [history,accepts], fun _ _ => rfl⟩
    | cons => simp [inspectTo] at ok
  | cons i is ih =>
    rw [inspectTo] at ok
    split at ok
    · contradiction
    · rename_i r d run
      obtain ⟨finish,v⟩ := runPart_ok run
      obtain ⟨endPose,next⟩ := ih ok
      have a := congrArg (fun a => stop a (w.drop i.len)) finish
      change stop (stop p (w.take i.len)) _ = _ at a
      rw [← stop_join,List.take_append_drop] at a
      exact ⟨a.trans endPose, by simpa [patch] using v.join next finish⟩

/-- Check disjoint pieces of one row word in order and join the
resulting executions without modifying any unobserved part of the board. -/
theorem Piece.splice {h m b c : Nat} {p q : Pose} {w : Word} {i k : Nat}
    (a : Piece h p m q b ((w.drop i).take k))
    (s : Verified h q b c (w.drop (i+k))) :
    Verified h p m c (w.drop i) := by
  rw [←List.drop_drop] at s
  simpa using a.checked.join s a.done

#print axioms inspectedTo
#print axioms Piece.splice
end Quad
