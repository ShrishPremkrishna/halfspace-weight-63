import Half.Profiles
import Half.ScoreData

/-! # Integer block counts and rational arithmetic for the score tests -/

namespace Halfspace.G.Counts
open Finset

def bin (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

lemma bin_eq (n k : ℕ) : bin n k = n.choose k := by
  by_cases e : k ≤ n
  · rw [bin, ite_eq_left e, Nat.choose_eq_factorial_div_factorial e]
  · rw [bin, ite_eq_right e, Nat.choose_eq_zero_of_lt (not_le.mp e)]

def isum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => isum f i + f i

lemma isum_eq (f : ℕ → ℤ) (k : ℕ) : isum f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [isum]
  | succ k ih => rw [isum, ih, sum_range_succ]

def counts (h k : ℕ) (f : ℤ → ℤ → ℤ) : ℤ :=
  isum (fun i =>
    (bin h i : ℤ) * isum (fun j =>
      let s := 2*(i:ℤ)-h
      (bin k j : ℤ) * f s (2*s+2*(j:ℤ)-k)) (k+1)) (h+1)

def mean (h k : ℕ) (f : ℤ → ℤ → ℤ) : ℚ := (counts h k f : ℚ) / 2^(h+k)

theorem mean_cast (h k : ℕ) (f : ℤ → ℤ → ℤ) (g : ℝ → ℝ → ℝ)
    (fg : ∀ s v : ℤ, (f s v : ℝ) = g s v) :
    (mean h k f : ℝ) = blockMean h k g := by
  rw [mean, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  unfold counts blockMean
  simp only [isum_eq, bin_eq, Int.cast_ofNat, Int.cast_add, Int.cast_sub,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast, fg,
    mul_sum, mul_assoc]

def M (h k : ℕ) := mean h k (fun _ v => |v|)
def U (h k : ℕ) := mean h k (fun s v => s * (if 0 < v then 1 else if v < 0 then -1 else 0))
def P (h k : ℕ) := mean h k (fun _ v => if v = 0 then 1 else 0)
def J (h k : ℕ) := mean h k (fun s v => if v = 0 then |s| else 0)

lemma cast_M (h k : ℕ) : (M h k : ℝ) = blockMean h k (fun _ v => |v|) :=
  by unfold M; exact mean_cast h k _ _ (by intro s v; simp)

lemma cast_U (h k : ℕ) : (U h k : ℝ) = blockMean h k (fun s v => s * Real.sign v) :=
  by unfold U; exact mean_cast h k _ _ (by
    intro s v
    rcases lt_trichotomy 0 v with hv|hv|hv
    · simp [hv, Real.sign_of_pos (show 0 < (v:ℝ) by exact_mod_cast hv)]
    · subst v; simp
    · simp [hv, not_lt.mpr hv.le, Real.sign_of_neg (show (v:ℝ) < 0 by exact_mod_cast hv)])

lemma cast_P (h k : ℕ) : (P h k : ℝ) = blockMean h k (fun _ v => if v = 0 then 1 else 0) :=
  by unfold P; exact mean_cast h k _ _ (by intro s v; by_cases hv : v = 0 <;> simp [hv])

lemma cast_J (h k : ℕ) : (J h k : ℝ) = blockMean h k (fun s v => if v = 0 then |s| else 0) :=
  by unfold J; exact mean_cast h k _ _ (by intro s v; by_cases hv : v = 0 <;> simp [hv])

end Halfspace.G.Counts

namespace Halfspace.G.Counts

def cross (w : ℚ) (d : ℕ) (m y c : ℚ) : Bool :=
  let x := m*c/d
  let t := y*(1-c^2/d)
  decide (0 ≤ c ∧ c^2 ≤ d ∧ (w ≤ x^2 + t ∨ (w-x^2-t)^2 ≤ 4*x^2*t))

def flatTest (w : ℚ) (k : ℕ) (c : ℚ) : Bool :=
  let p := (bin k (k/2) : ℚ) / 2^k
  decide (6 ≤ k) && cross w k (k*p) (p^2*(1-1/((k:ℚ)-1)^2)/2) c

def mixedTest (w : ℚ) (h k : ℕ) (c e : ℚ) : Bool :=
  let d : ℚ := 4*(h:ℚ)+k
  let m := M h k
  let u := U h k
  let p := P h k
  let j := J h k
  let a := j^2*d/(2*h*k)
  let b := (d*u-2*h*m)^2/(d*h*k)
  decide (1 ≤ h ∧ 2 ≤ k) &&
    ((decide (e = 0 ∧ b ≤ a) && cross w (4*h+k) m 0 c) ||
    (decide (0 < e ∧ e ≤ p^2/2 ∧ e ≤ ((k*p-2*j)/(2*(k:ℚ)-2))^2 ∧
      (h = 1 ∨ e ≤ ((h*p-j)/(2*(h:ℚ)-2))^2) ∧ e < a ∧ b ≤ a-e) &&
      cross w (4*h+k) m (e*(1-b/(a-e))) c))

def oneTest (w : ℚ) (k : ℕ) (c : ℚ) : Bool :=
  let d : ℚ := 4 + (k:ℚ)
  let m := M 1 k
  let u := U 1 k
  let p := P 1 k
  let j := J 1 k
  let t := (1-1/((k:ℚ)-1)^2)/2
  let a := j^2*d*t/k
  let g := p^2*t*(((k:ℚ)-2)/k)^2
  let b := (d*u-2*m)^2/(d*k)
  decide (4 ≤ k ∧ g < a ∧ b ≤ a-g) && cross w (4+k) m (g*(1-b/(a-g))) c

def twoTest (w : ℚ) (k : ℕ) (c : ℚ) : Bool :=
  let d : ℚ := 8 + (k:ℚ)
  let m := M 2 k
  let u := U 2 k
  let j := J 2 k
  let t := (1-1/((k:ℚ)-1)^2)/2
  let r := j - |u-4*m/d|
  decide (4 ≤ k ∧ 0 ≤ r) && cross w (8+k) m
    (min (t*((bin k (k/2) : ℚ)/2^(k+1))^2) (r^2*d/(2*k))) c

end Halfspace.G.Counts

namespace Halfspace.G.Counts

structure Task where
  target : ℚ
  pair : ℕ
  four : ℕ
  caps : ℕ → ℕ → ℕ
  witness : ℕ → ℕ → ℕ

def Task.basic (p : Task) (k : ℕ) (c : ℚ) : Bool :=
  if k = 2 then decide (c = p.pair / (1000000:ℚ))
  else if k = 4 then decide (c = p.four / (1000000:ℚ))
  else flatTest p.target k c

def Task.test (p : Task) (h k : ℕ) : Bool :=
  let c := (p.caps h k : ℚ) / 1000000
  let e := p.witness h k
  if 1000000^2*(4*h+k) ≤ p.caps h k ^ 2 then true
  else if k = 0 then decide (h%2=0) && p.basic h (c/2)
  else if h = 0 then p.basic k c
  else if h = 2 ∧ k = 2 then decide (p.caps h k = p.pair+p.four)
  else if e = 1 then decide (h = 1) && oneTest p.target k c
  else if e = 2 then decide (h = 2) && twoTest p.target k c
  else mixedTest p.target h k c (e / (10000000000:ℚ))

def Task.row (p : Task) (h : ℕ) : Bool :=
  (List.range (33-2*h)).all fun l => p.test h (2*l)

def p630 : Task := ⟨63/100,1180000,1840000,caps630,witness630⟩

end Halfspace.G.Counts
