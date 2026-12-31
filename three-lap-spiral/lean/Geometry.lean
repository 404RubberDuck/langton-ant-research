import Challenge

/-!
Ordinary Langton's ant, S₀ = (B, (0,0), N). We use only the
statement file of the older problem, including its definition of the actual
orbit. No dependencies on results of Hao Ke or imfinn.

Winding is measured in positive (counterclockwise) revolutions, counting
the west ray of the face center (1/2,1/2). The two possible crossings are
down (+1) and up (−1). For lattice edges the change in continuous polar
angle divided by 2π differs from this count by the change of an argument
in an interval of length one. No regularity of the winding is postulated.
-/

namespace Third
open Ant

abbrev Board := Finset Cell

def point (B : Board) (t : ℕ) : Cell := (run B t).pos

def rad (p : Cell) := max p.1.natAbs p.2.natAbs

/-- ∃ T, P > 0 and v ≠ 0 with p_(t+P) = p_t + v for every t ≥ T.
T may be zero. The board at time t need not translate. -/
def Highway (B : Board) : Prop :=
  ∃ T P : ℕ, 0 < P ∧ ∃ v : Cell, v ≠ (0,0) ∧ ∀ t ≥ T,
    point B (t+P) = ((point B t).1 + v.1, (point B t).2 + v.2)

def Escapes (B : Board) : Prop :=
  ∀ m : ℕ, ∃ T : ℕ, ∀ t ≥ T, m ≤ rad (point B t)

def crossing (p q : Cell) : ℤ :=
  if p.1 ≤ 0 ∧ q.1 = p.1 then
    if p.2 = 1 ∧ q.2 = 0 then 1 else if p.2 = 0 ∧ q.2 = 1 then -1 else 0
  else 0

def wind (B : Board) : ℕ → ℤ
  | 0 => 0
  | n+1 => wind B n + crossing (point B n) (point B (n+1))

def Winds (B : Board) : Prop :=
  (∀ m : ℕ, ∃ T : ℕ, ∀ t ≥ T, (m : ℤ) ≤ wind B t) ∨
  (∀ m : ℕ, ∃ T : ℕ, ∀ t ≥ T, wind B t ≤ -(m : ℤ))

/-- p_t leaves every bounded set and winds to +∞ or −∞. -/
def Spiral (B : Board) : Prop := Escapes B ∧ Winds B

def Linear (B : Board) : Prop :=
  ∃ c k : ℕ, 0 < c ∧ ∀ t, t ≤ c * rad (point B t) + k

private theorem bounded_prefix (f : ℕ → ℕ) (n : ℕ) :
    ∃ k, ∀ r < n, f r ≤ k := by
  induction n with
  | zero => exact ⟨0, by intro r hr; omega⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨max k (f n), ?_⟩
    intro r hr
    by_cases h : r = n
    · subst r; omega
    · have := hk r (by omega); omega

private theorem axis (q : ℕ) (x d : ℤ) (h : d ≠ 0) :
    q ≤ (x + (q : ℤ) * d).natAbs + x.natAbs := by
  rcases lt_or_gt_of_ne h with neg | pos
  · have hq := Int.mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) (Int.ofNat_nonneg q)
    rw [Int.mul_neg_one] at hq
    omega
  · have hq := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (Int.ofNat_nonneg q)
    rw [Int.mul_one] at hq
    omega

/-- For arbitrary onset T, period P > 0 and nonzero drift v,
an eventual translation of p_t implies t ≤ c ‖p_t‖∞ + k at *every* t. -/
theorem highway_linear {B : Board} (h : Highway B) : Linear B := by
  obtain ⟨T,P,hP,v,hv,h⟩ := h
  obtain ⟨k,hk⟩ := bounded_prefix (fun r => rad (point B (T+r))) P
  refine ⟨P,T+P+P*k,hP,?_⟩
  intro t
  by_cases ht : t < T
  · omega
  let r := (t-T) % P
  let q := (t-T) / P
  have hr : r < P := Nat.mod_lt _ hP
  have hdiv : t = T+r+P*q := by
    have : r+P*q = t-T := Nat.mod_add_div _ _
    omega
  let a := point B (T+r)
  have he (n : ℕ) :
      point B (T+r+P*n) = (a.1+(n:ℤ)*v.1, a.2+(n:ℤ)*v.2) := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega), ih]
      simp only [show ((n+1:ℕ):ℤ) = (n:ℤ)+1 by omega, Int.add_mul, Int.one_mul, Int.add_assoc]
  have small : rad a ≤ k := hk r hr
  have step : q ≤ rad (point B t) + k := by
    rw [hdiv,he]
    simp only [rad] at small ⊢
    by_cases vx : v.1 = 0
    · have vy : v.2 ≠ 0 := by
        intro hy
        exact hv (Prod.ext vx hy)
      have := axis q a.2 v.2 vy
      omega
    · have := axis q a.1 v.1 vx
      omega
  have hm := Nat.mul_le_mul_left P step
  rw [Nat.mul_add] at hm
  omega

/-- R(t) includes both p₀ and p_t. -/
def radius (B : Board) : Nat → Nat
  | 0 => rad (point B 0)
  | t+1 => max (radius B t) (rad (point B (t+1)))

/-- Every position through t contributes to R(t). -/
theorem radius_ge {s t : Nat} (B : Board) (e : s ≤ t) : rad (point B s) ≤ radius B t := by
  induction t with
  | zero =>
    have : s = 0 := by omega
    subst s
    exact Nat.le_refl _
  | succ t ih =>
    rw [radius]
    by_cases a : s = t+1
    · subst s; exact le_max_right ..
    · exact Nat.le_trans (ih (by omega)) (le_max_left ..)

/-- An upper bound on every position through t bounds R(t). -/
theorem radius_le {B : Board} {t k : Nat} (h : ∀ s ≤ t, rad (point B s) ≤ k) :
    radius B t ≤ k := by
  induction t with
  | zero => exact h _ (Nat.le_refl _)
  | succ t ih =>
    rw [radius]
    exact max_le (ih (fun s l => h s (by omega))) (h _ (Nat.le_refl _))

end Third

#print axioms Third.highway_linear
#print axioms Third.radius_ge
#print axioms Third.radius_le
