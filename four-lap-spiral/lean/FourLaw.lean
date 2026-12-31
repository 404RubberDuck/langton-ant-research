import ScaleLaw
import FourRun

/-!
Each group makes four net counterclockwise revolutions. The four edges
advance by two squares per group. Both growth limits are 1/8.
-/

namespace Quad
open Ant Third Corner Twin Filter Topology

attribute [local irreducible] seed
set_option maxRecDepth 150000
set_option maxHeartbeats 5000000

/-- Successive groups occupy contiguous positive time intervals. -/
theorem strict_ticks : StrictMono ticks := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [← tick_add, whole.geom.count]
  omega

/-- Every prefix has between 0 and 4 net western crossings relative
to (584.5,−3296.5). The total is 4. All pre-turn positions have
infinity distance ≥2k+3 from (585,−3296). -/
theorem four_per_group (k : Nat) :
    Score (physical center) seed k (ticks k) (ticks (k+1) - ticks k) 4 := by
  rw [← tick_add,Nat.add_sub_cancel_left]
  exact whole.score k _ (track certified k)

/-- From group zero onward, each lap grows by 32 steps on each of four sides. -/
theorem lap_times (k : Nat) :
    quad k = (lapA k ++ lapB k) ++ (lapC k ++ lapD k) ∧
    (lapA k).length = 113422 + 128*k ∧ (lapB k).length = 129364 + 128*k ∧
    (lapC k).length = 112698 + 128*k ∧ (lapD k).length = 129684 + 128*k :=
  ⟨rfl,partA.geom.count k,partB.geom.count k,partC.geom.count k,partD.geom.count k⟩

private theorem lap_tracks (k : Nat) :
    let a := ticks k
    let b := a + (lapA k).length
    let c := b + (lapB k).length
    let d := c + (lapC k).length
    Track (physical center) seed a (r0.entry k) (lapA k) ∧
    Track (physical center) seed b (r4.entry k) (lapB k) ∧
    Track (physical center) seed c (r8.entry k) (lapC k) ∧
    Track (physical center) seed d (r12.entry k) (lapD k) := by
  have route : Track (physical center) seed (ticks k) (r0.entry k)
      ((lapA k ++ lapB k) ++ (lapC k ++ lapD k)) := track certified k
  obtain ⟨ab, cd⟩ := route.split ((partA.geom.join partB.geom).finish k)
  obtain ⟨a,b⟩ := ab.split (partA.geom.finish k)
  rw [List.length_append, ← Nat.add_assoc] at cd
  obtain ⟨c,d⟩ := cd.split (partC.geom.finish k)
  exact ⟨a,b,c,d⟩

/-- Each of the four laps contributes one net counterclockwise crossing
of the ray extending west from (584.5, −3296.5). -/
theorem revolutions (k : Nat) :
    let a := ticks k
    let b := a + (lapA k).length
    let c := b + (lapB k).length
    let d := c + (lapC k).length
    let w := turns (physical center) seed
    w b = w a + 1 ∧ w c = w b + 1 ∧ w d = w c + 1 ∧ w (ticks (k+1)) = w d + 1 := by
  obtain ⟨a,b,c,d⟩ := lap_tracks k
  have e : ticks (k+1) = ticks k + (lapA k).length + (lapB k).length +
      (lapC k).length + (lapD k).length := by
    rw [← tick_add, (lap_times k).1]
    simp only [List.length_append, Nat.add_assoc]
  rw [e]
  exact ⟨(partA.score k _ a).net, (partB.score k _ b).net,
    (partC.score k _ c).net, (partD.score k _ d).net⟩

section Meetings
open Corner.Quarter
set_option maxHeartbeats 40000000

/-- At offset i from t, the ant enters z heading d and turns left for
true or right for false. The three positions are in the original grid. -/
def passage (t i : Nat) (z d : Cell) (b : Bool) : Prop :=
  0 < i ∧ point seed (t+(i-1)) = minus d z ∧ point seed (t+i) = z ∧
    point seed (t+(i+1)) = plus (spin b d) z

/-- Two arrivals at the same square with the same heading and opposite turns. -/
def meeting (t i u j : Nat) (z d : Cell) : Prop :=
  passage t i z d true ∧ passage u j z d false

private theorem corners {a k : Nat} {r s u v : Row} {b : Nat}
    (tr : Track (physical center) seed a (r.entry k)
      ((r.word k ++ s.word k) ++ (u.word k ++ v.word k)))
    (e : stop (r.entry k) (r.word k ++ s.word k) = u.entry k)
    (len : (r.word k ++ s.word k).length = b) :
    Track (physical center) seed a (r.entry k) (r.word k) ∧
    Track (physical center) seed (a+b) (u.entry k) (u.word k) := by
  obtain ⟨rs, uv⟩ := tr.split e
  rw [len] at uv
  exact ⟨(rs.split rfl).1, (uv.split rfl).1⟩

private def cornerSite (r : Row) (i : Nat) : Cell :=
  physical (plus center (stop r.p (r.corner.take i)).1)

private theorem at_corner {a k : Nat} {r : Row}
    (tr : Track (physical center) seed a (r.entry k) (r.word k))
    (i : Nat) (z d : Cell) (b : Bool)
    (ok : 0 < i ∧ i+1 ≤ r.corner.length ∧ cornerSite r (i-1) = minus d z ∧
      cornerSite r i = z ∧ cornerSite r (i+1) = plus (spin b d) z) :
    passage a i (plus (drift r.q k) z) d b := by
  have loc (j : Nat) (lj : j ≤ r.corner.length) :
      point seed (a+j) = plus (drift r.q k) (cornerSite r j) := by
    have e := tr j (by rw [Row.word, List.length_append]; omega)
    rw [Row.word, List.take_append_of_le_length lj, Row.entry, moved, stop_slide] at e
    apply Prod.ext <;>
      simp only [rel, cornerSite, minus, slide, physical, plus, Prod.mk.injEq] at e ⊢ <;> omega
  obtain ⟨pos, bound, prev, here, afterPos⟩ := ok
  refine ⟨pos, ?_, ?_, ?_⟩
  · rw [loc (i-1) (by omega), prev]
    simp only [plus, minus, Prod.mk.injEq]
    constructor <;> omega
  · rw [loc i (by omega), here]
  · rw [loc (i+1) bound, afterPos]
    simp only [plus, Prod.mk.injEq]
    constructor <;> omega

/-- All six pairs of laps share a square in every group. Each pair
has a witness where the ant arrives with the same heading and takes
opposite turns. The witnesses shift northwest or southeast by (±2,∓2).
The offsets below count from the start of the indicated corner. -/
theorem shared_squares (k : Nat) :
    let a := ticks k
    let b := a + (lapA k).length
    let c := b + (lapB k).length
    let d := c + (lapC k).length
    let a' := a + (56994+64*k)
    let b' := b + (71454+64*k)
    let c' := c + (55218+64*k)
    let d' := d + (57682+64*k)
    meeting a 17824 b 18310 (plus (drift nw k) (-20,-2194)) (0,1) ∧
    meeting a' 7168 c' 7490 (plus (drift se k) (755,-5465)) (0,-1) ∧
    meeting a' 1650 d' 2118 (plus (drift se k) (736,-6142)) (0,-1) ∧
    meeting b 2333 c 1797 (plus (drift nw k) (418,-651)) (1,0) ∧
    meeting b' 20052 d' 20170 (plus (drift se k) (1204,-4364)) (0,-1) ∧
    meeting c 10500 d 11794 (plus (drift nw k) (403,-1727)) (0,1) := by
  obtain ⟨a,b,c,d⟩ := lap_tracks k
  unfold lapA at a
  unfold lapB at b
  unfold lapC at c
  unfold lapD at d
  obtain ⟨an,as'⟩ := corners a ((section0.join section1).finish k) ((section0.join section1).count k)
  obtain ⟨bn,bs⟩ := corners b ((section4.join section5).finish k) ((section4.join section5).count k)
  obtain ⟨cn,cs⟩ := corners c ((section8.join section9).finish k) ((section8.join section9).count k)
  obtain ⟨dn,ds⟩ := corners d ((section12.join section13).finish k) ((section12.join section13).count k)
  exact ⟨⟨at_corner an 17824 (-20,-2194) (0,1) true (by decide +kernel),
           at_corner bn 18310 (-20,-2194) (0,1) false (by decide +kernel)⟩,
         ⟨at_corner as' 7168 (755,-5465) (0,-1) true (by decide +kernel),
           at_corner cs 7490 (755,-5465) (0,-1) false (by decide +kernel)⟩,
         ⟨at_corner as' 1650 (736,-6142) (0,-1) true (by decide +kernel),
           at_corner ds 2118 (736,-6142) (0,-1) false (by decide +kernel)⟩,
         ⟨at_corner bn 2333 (418,-651) (1,0) true (by decide +kernel),
           at_corner cn 1797 (418,-651) (1,0) false (by decide +kernel)⟩,
         ⟨at_corner bs 20052 (1204,-4364) (0,-1) true (by decide +kernel),
           at_corner ds 20170 (1204,-4364) (0,-1) false (by decide +kernel)⟩,
         ⟨at_corner cn 10500 (403,-1727) (0,1) true (by decide +kernel),
           at_corner dn 11794 (403,-1727) (0,1) false (by decide +kernel)⟩⟩

#print axioms shared_squares
end Meetings

private theorem of_front {u v w x : Word} {p q : Pose} {a : Nat}
    (path : Track (physical center) seed 0 p (((u ++ v) ++ w) ++ x))
    (len : u.length = a) (e : stop p u = q) :
    rel (physical center) seed a = q.1 := by
  have b := path a (by simp only [List.length_append]; omega)
  rw [← len, Nat.zero_add, List.append_assoc, List.append_assoc, List.take_left, e] at b
  rw [← len]
  exact b

/-- In the initial group the third row begins at (703,−6339).
This witnesses both an eastern and a southern excursion. -/
theorem hit_se : rel (physical center) seed 56994 = (118,-3043) := by
  have j := section0.join section1
  have h : Track (physical center) seed 0 (r0.entry 0) (quad 0) := track certified 0
  have l : (r0.word 0 ++ r1.word 0).length = 56994 := j.count 0
  unfold quad lapA at h
  exact of_front h l (j.finish 0)

private theorem se_witness (v : Cell) (h : minus (physical center) v = (118,-3043)) :
    v = physical (plus center (118,-3043)) := by
  simp only [minus,physical,plus,center,Prod.mk.injEq] at h
  ext <;> simp only [physical,plus,center] <;> omega

private theorem se_pos (u : Nat) (h : rel (physical center) seed u = (118,-3043)) :
    point seed u = physical (plus center (118,-3043)) :=
  se_witness (point seed u) h

private theorem start_pos : point seed 0 = physical (plus center (-585,3296)) := by
  change ((0:ℤ),(0:ℤ)) = _
  norm_num [physical,plus,center]

private theorem shrink_endpoints (k : Nat) (z : Cell) :
    (-2*((k+2:Nat):ℤ),2*((k+2:Nat):ℤ)) = physical (plus center z) ↔
    (-2*((k+1:Nat):ℤ),2*((k+1:Nat):ℤ)) = physical (plus center (f z)) := by
  simp only [physical,plus,center,f,shrink,Prod.mk.injEq]
  split_ifs <;> omega

private theorem eq_pair {a b c d u v : Cell}
    (e : a = c) (f : b = d) (h : c = u ↔ d = v) : a = u ↔ b = v := by
  rw [e,f]
  exact h

private theorem at_tick (k : Nat) :
    point seed (ticks k) = (-2*(k:ℤ),2*(k:ℤ)) := (mark k).1

/-- No positive period and nonzero vector eventually translate this trajectory. -/
theorem no_highway : ¬ Highway seed := by
  intro h
  obtain ⟨c,b,_,lin⟩ := highway_linear h
  have bound := lin (ticks (c+b+1))
  rw [at_tick] at bound
  have radius (n : Nat) : rad (-2*(n:ℤ),2*(n:ℤ)) = 2*n := by
    simp [rad, Int.natAbs_mul]
  rw [radius, ticks] at bound
  nlinarith [Nat.zero_le (c*c), Nat.zero_le (b*b), Nat.zero_le (c*b)]

private theorem get_endpoints (k : Nat) (z : Cell) :
    point seed (ticks (k+2)) = physical (plus center z) ↔
    point seed (ticks (k+1)) = physical (plus center (f z)) :=
  eq_pair (at_tick (k+2)) (at_tick (k+1)) (shrink_endpoints k z)

/-- All four extrema of the closed group advance by exactly two
from one group to the next. -/
theorem four_edges :
    ∃ w e s n : ℤ, ∀ k : Nat, Box (footprint center seed (ticks k) (ticks (k+1)))
      (w-2*k) (e+2*k) (s-2*k) (n+2*k) := by
  apply expansion (o := center) (B := seed) (t := ticks) (by rfl) strict_ticks (occurs_next certified)
  · exact get_endpoints
  · exact ⟨(-585,3296), ⟨0,le_rfl,Nat.zero_le _,start_pos⟩, by decide +kernel⟩
  · exact ⟨(118,-3043), ⟨56994,Nat.zero_le _,by decide +kernel,se_pos 56994 hit_se⟩,
      by decide +kernel⟩

/-- At t_k = 256 k² + 484912 k, k from 0, the exhibited finite
board and the standard start give a spiral of four net
revolutions per two-cell expansion. -/
theorem four_laps : Orbit seed center ticks 4 := by
  refine ⟨rfl,strict_ticks,?_,four_per_group,four_edges⟩
  intro k
  simp only [rel,minus,point,(mark k).1,physical,plus,center]
  omega

/-- For the very same run both the current infinity norm and its
running maximum divided by √t tend to 1/8. -/
theorem fourth_growth :
    Tendsto (fun u => (rad (point seed u) : ℝ) / Real.sqrt u) atTop (𝓝 (1/8)) ∧
    Tendsto (fun u => (record seed u : ℝ) / Real.sqrt u) atTop (𝓝 (1/8)) := by
  have sq : Real.sqrt 256 = 16 := by
    rw [show (256:ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 16)]
  have c : (2:ℝ) / Real.sqrt (256:Nat) = 1/8 := by norm_num [sq]
  rw [← c]
  exact ⟨scale_law (L := 484912) four_laps (by decide) (fun _ => rfl) _ (fun _ => le_rfl)
      (current_le seed),
    scale_law (L := 484912) four_laps (by decide) (fun _ => rfl) _ (current_le seed)
      (fun _ => le_rfl)⟩

#print axioms lap_times
#print axioms revolutions
#print axioms no_highway
#print axioms strict_ticks
#print axioms four_per_group
#print axioms hit_se
#print axioms four_edges
#print axioms four_laps
#print axioms fourth_growth
end Quad
