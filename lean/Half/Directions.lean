import Half.Cube

/-! # Normalization, Bessel’s inequality and signed pairs -/

namespace Halfspace

open Real Finset

variable {n : ℕ}

theorem dot_pair (a : Fin n → ℝ) {i j : Fin n} (s s' : ℝ) :
    dot a (fun l => (if l = i then s else 0) + (if l = j then s' else 0)) = a i * s + a j * s' := by
  simp [dot, mul_add, sum_add_distrib]

theorem IsPair.dot_self {u : Fin n → ℝ} (hu : IsPair u) : dot u u = 2 := by
  obtain ⟨i, j, s, s', hij, hs, hs', rfl⟩ := hu
  rw [dot_pair]
  simp only [ite_eq_right hij, ite_eq_right hij.symm, ite_true]
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> norm_num

end Halfspace

namespace Halfspace

open Real Finset

variable {n : ℕ}

/-- `b / |b|` -/
noncomputable def hat (b : Fin n → ℝ) : Fin n → ℝ := (√(dot b b))⁻¹ • b

lemma hat_dot (b a : Fin n → ℝ) : dot (hat b) a = (√(dot b b))⁻¹ * dot b a := dot_smul_left _ _ _

lemma hat_self {b : Fin n → ℝ} (hb : b ≠ 0) : dot (hat b) (hat b) = 1 := by
  have h : 0 < dot b b := lt_of_le_of_ne (dot_self_nonneg b) fun h => hb ((dot_self_eq_zero b).1 h.symm)
  have hs := sqrt_pos.2 h
  rw [hat, dot_smul_left, dot_smul_right]
  nth_rw 3 [← mul_self_sqrt h.le]
  field_simp

lemma hat_pos {b : Fin n → ℝ} (hb : b ≠ 0) : 0 < √(dot b b) :=
  sqrt_pos.2 (lt_of_le_of_ne (dot_self_nonneg b) fun h => hb ((dot_self_eq_zero b).1 h.symm))

end Halfspace

namespace Halfspace

open Real Filter Topology Finset

lemma pair_vals {n : ℕ} {u : Fin n → ℝ} (hu : IsPair u) (x : Cube n) : lin u x = 0 ∨ lin u x = 2 ∨ lin u x = -2 := by
  obtain ⟨i, j, s, s', -, hs, hs', rfl⟩ := hu
  have : lin (fun l => (if l = i then s else 0) + (if l = j then s' else 0)) x = s * sg (x i) + s' * sg (x j) := by
    simp [lin, add_mul, sum_add_distrib]
  rw [this]
  have h1 : sg (x i) = 1 ∨ sg (x i) = -1 := by cases x i <;> simp [sg]
  have h2 : sg (x j) = 1 ∨ sg (x j) = -1 := by cases x j <;> simp [sg]
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num

lemma sign_pair {U : ℝ} (hU : U = 0 ∨ U = 2 ∨ U = -2) : Real.sign U = U / 2 := by
  rcases hU with h | h | h <;> rw [h]
  · simp
  · rw [Real.sign_of_pos (by norm_num)]; norm_num
  · rw [Real.sign_of_neg (by norm_num)]; norm_num

lemma abs_sign_le (r : ℝ) : |Real.sign r| ≤ 1 := by rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num

lemma sign_mul_self' (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

end Halfspace

namespace Halfspace

open Real Filter Finset Topology

theorem W_ge_abs {n : ℕ} (a : Fin n → ℝ) (h : ∑ i, a i ^ 2 = 1) : (Ex fun x => |lin a x|) ^ 2 ≤ W a := by
  have := W_ge a (r := 1) (fun _ => a) fun p q hpq => absurd (Subsingleton.elim p q) hpq
  simp only [univ_unique, sum_singleton, dot_self_eq, h, div_one] at this
  refine le_trans (le_of_eq ?_) this
  congr 2; funext x
  rcases lt_trichotomy (lin a x) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

end Halfspace

namespace Halfspace

open Real Finset MeasureTheory Filter Topology

variable {n : ℕ}

/-- The largest entry of a unit vector. -/
theorem exists_max (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    ∃ δ, 0 < δ ∧ (∀ i, |a i| ≤ δ) ∧ (∃ i, |a i| = δ) ∧ δ ^ 4 ≤ ∑ i, a i ^ 4 ∧ ∑ i, a i ^ 4 ≤ δ ^ 2 := by
  have hne : (univ : Finset (Fin n)).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h, sum_empty] at ha; norm_num at ha
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => |a i|) hne
  have hi' : ∀ j, |a j| ≤ |a i| := fun j => hi j (mem_univ j)
  refine ⟨|a i|, ?_, hi', ⟨i, rfl⟩, ?_, ?_⟩
  · by_contra h
    have : ∀ j, a j = 0 := fun j => abs_eq_zero.1 (le_antisymm ((hi' j).trans (not_lt.1 h)) (abs_nonneg _))
    simp [this] at ha
  · rw [← abs_pow, abs_of_nonneg (by positivity)]
    exact single_le_sum (f := fun i => a i ^ 4) (fun _ _ => by positivity) (mem_univ i)
  · calc _ ≤ ∑ j, |a i| ^ 2 * a j ^ 2 := sum_le_sum fun j _ => by
          have := pow_le_pow_left₀ (abs_nonneg _) (hi' j) 2
          rw [sq_abs (a j)] at this
          nlinarith [sq_nonneg (a j)]
      _ = _ := by rw [← mul_sum, ha, mul_one]

end Halfspace

namespace Halfspace.Y
open Real Finset

lemma pair_point {α τ r t : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ)
    (hc : r * τ ≤ α * t) (D T : ℝ) (hne : α*D + τ*T ≠ 0) :
    r * |D| + t * (Real.sign D * T + |T| * (if D = 0 then 1 else 0)) ≤
      Real.sign (α*D + τ*T) * (r*D + t*T) := by
  have h (x y : ℝ) (hx : 0 ≤ x) (hy : α*x + τ*y ≤ 0) : r*x + t*y ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ hτ
    linarith [mul_le_mul_of_nonneg_right hc hx, mul_nonpos_of_nonneg_of_nonpos ht hy]
  rcases lt_trichotomy D 0 with hd | hd | hd
  · simp only [Real.sign_of_neg hd, abs_of_neg hd, ite_eq_right hd.ne, mul_zero, add_zero]
    rcases lt_or_gt_of_ne hne with hh | hh
    · rw [Real.sign_of_neg hh]; exact le_of_eq (by ring)
    · rw [Real.sign_of_pos hh]; linarith [h (-D) (-T) (by linarith) (by linarith)]
  · subst D; simp only [abs_zero, mul_zero, Real.sign_zero, zero_mul, zero_add, ite_true, mul_one,
      sign_smul hτ, mul_left_comm (Real.sign T) t, sign_mul_self']
    exact le_rfl
  · simp only [Real.sign_of_pos hd, abs_of_pos hd, ite_eq_right hd.ne', mul_zero, add_zero]
    rcases lt_or_gt_of_ne hne with hh | hh
    · rw [Real.sign_of_neg hh]; linarith [h D T hd.le hh.le]
    · rw [Real.sign_of_pos hh]; exact le_of_eq (by ring)

end Halfspace.Y
