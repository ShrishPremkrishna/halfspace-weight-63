import Half.Directions

/-! # The sharp first-moment bound and the two-coordinate test -/

namespace Halfspace

open Real Finset

variable {n : ℕ}

theorem third_moment (v : Fin n → ℝ) (h : dot v v = 1) : Ex (fun x => |lin v x| ^ 3) ≤ 2 * Ex (fun x => |lin v x|) := by
  have h1 : ∀ x, ∑ i, (|lin v x| - |lin v (fl i x)|) ≤ 2 * |lin v x| := fun x => by
    have : ∀ i, |lin v x| - |lin v (fl i x)| ≤ 2 * (Real.sign (lin v x) * (v i * sg (x i))) := fun i => by
      rw [lin_fl]
      rcases lt_trichotomy (lin v x) 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; linarith [neg_abs_le (lin v x - 2 * (v i * sg (x i)))]
      · simp [h]; positivity
      · rw [Real.sign_of_pos h, abs_of_pos h]; linarith [le_abs_self (lin v x - 2 * (v i * sg (x i)))]
    refine (sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    rw [← mul_sum, ← mul_sum]
    change 2 * (Real.sign (lin v x) * lin v x) = _
    rcases lt_trichotomy (lin v x) 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · simp [h]
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  have h2 : Ex (fun x => lin v x ^ 2 * ∑ i, (|lin v x| - |lin v (fl i x)|)) ≤ 2 * Ex fun x => |lin v x| ^ 3 := by
    rw [← Ex_mul_left]
    refine Ex_mono fun x => (mul_le_mul_of_nonneg_left (h1 x) (sq_nonneg _)).trans (le_of_eq ?_)
    rw [← sq_abs]; ring
  have h3 : Ex (fun x => lin v x ^ 2 * ∑ i, (|lin v x| - |lin v (fl i x)|)) = 4 * Ex (fun x => |lin v x| ^ 3) - 4 * Ex fun x => |lin v x| := by
    simp only [mul_sum, Ex_sum]
    have h4 : ∀ i, Ex (fun x => lin v x ^ 2 * (|lin v x| - |lin v (fl i x)|)) = Ex fun x => |lin v x| * (lin v x ^ 2 - lin v (fl i x) ^ 2) := fun i => by
      have h5 := Ex_equiv (fl i) fun x => lin v (fl i x) ^ 2 * |lin v x|
      have h6 : ∀ x, fl i (fl i x) = x := (fl i).left_inv
      simp only [h6] at h5
      simp only [mul_sub, Ex_sub, h5]
      congr 1 <;> exact Ex_congr fun x => mul_comm _ _
    rw [sum_congr rfl fun i _ => h4 i, ← Ex_sum, ← Ex_mul_left, ← Ex_mul_left, ← Ex_sub]
    refine Ex_congr fun x => ?_
    rw [← mul_sum]
    have h5 : ∑ i, (lin v x ^ 2 - lin v (fl i x) ^ 2) = 4 * lin v x ^ 2 - 4 := by
      have h6 : ∀ i, lin v x ^ 2 - lin v (fl i x) ^ 2 = 4 * lin v x * (v i * sg (x i)) - 4 * (v i * v i) := fun i => by
        rw [lin_fl]; have := sg_mul_self (x i); linear_combination (-4 * v i ^ 2) * this
      rw [sum_congr rfl fun i _ => h6 i, sum_sub_distrib, ← mul_sum, ← mul_sum]
      change 4 * lin v x * lin v x - 4 * dot v v = _
      rw [h]; ring
    rw [h5, ← sq_abs]; ring
  linarith

/-- `E |S| (|S| - √2)² ≤ 4 (E |S| - 1 / √2)`. -/
theorem szarek_excess (v : Fin n → ℝ) (h : dot v v = 1) :
    Ex (fun x => |lin v x| * (|lin v x| - √2) ^ 2) ≤ 4 * (Ex (fun x => |lin v x|) - 1 / √2) := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have e : ∀ x, |lin v x| * (|lin v x| - √2) ^ 2 = |lin v x| ^ 3 - 2 * √2 * lin v x ^ 2 + 2 * |lin v x| := fun x => by
    rw [← sq_abs (lin v x)]; linear_combination |lin v x| * h2
  rw [Ex_congr e, Ex_add, Ex_sub, Ex_mul_left, Ex_mul_left, Ex_sq, h]
  have h3 : 4 * (1 / √2) = 2 * √2 := by field_simp; linarith
  linarith [third_moment v h]

theorem szarek (v : Fin n → ℝ) : √(dot v v) / √2 ≤ Ex (fun x => |lin v x|) := by
  rcases (dot_self_nonneg v).eq_or_lt with h | h
  · rw [← h, sqrt_zero, zero_div]; exact Ex_nonneg fun x => abs_nonneg _
  have r0 : 0 < √(dot v v) := sqrt_pos.2 h
  have h1 : dot ((√(dot v v))⁻¹ • v) ((√(dot v v))⁻¹ • v) = 1 := by
    rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, inv_pow, sq_sqrt h.le, inv_mul_cancel₀ h.ne']
  have h2 := (Ex_nonneg fun x => by positivity).trans (szarek_excess _ h1)
  simp only [lin_smul, abs_mul, abs_inv, abs_of_pos r0, Ex_mul_left] at h2
  have h3 : 1 / √2 ≤ (√(dot v v))⁻¹ * Ex fun x => |lin v x| := by linarith
  calc _ = √(dot v v) * (1 / √2) := by ring
    _ ≤ √(dot v v) * ((√(dot v v))⁻¹ * Ex fun x => |lin v x|) := mul_le_mul_of_nonneg_left h3 r0.le
    _ = _ := by field_simp

theorem abs_le_first (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ Ex fun x => |lin v x| := by
  have h1 : Ex (fun x => sg (x i) * lin v x) = v i := by
    have h2 : ∀ x : Cube n, sg (x i) = lin (Pi.single i 1) x := fun x => by simp [lin, Pi.single_apply]
    simp only [h2, Ex_lin_mul]; simp [dot, Pi.single_apply]
  rw [← h1]
  refine (abs_Ex_le _).trans (le_of_eq (Ex_congr fun x => ?_))
  rw [abs_mul, abs_sg, one_mul]

end Halfspace

namespace Halfspace.Y
open Real Finset
variable {n : ℕ} {u v : Fin n → ℝ}

lemma oriented_pair (v : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∃ u, IsPair u ∧ dot v u = |v i| + |v j| ∧ v j = |v j| * u j ∧
      ∀ x : Cube n, (if lin u (fl j x) = 0 then (1 : ℝ) else 0) =
        1 - if lin u x = 0 then 1 else 0 := by
  have orient (x : ℝ) : ∃ s, (s = 1 ∨ s = -1) ∧ x * s = |x| ∧ x = |x| * s := by
    rcases le_total 0 x with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h]; ring, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring, by rw [abs_of_nonpos h]; ring⟩
  obtain ⟨s, hs, hs1, -⟩ := orient (v i)
  obtain ⟨t, ht, ht1, ht2⟩ := orient (v j)
  let u : Fin n → ℝ := fun l => (if l = i then s else 0) + (if l = j then t else 0)
  refine ⟨u, ⟨i, j, s, t, hij, hs, ht, rfl⟩, ?_, ?_, ?_⟩
  · unfold u; rw [dot_pair, hs1, ht1]
  · simpa [u, hij.symm] using ht2
  intro x
  have lu (x : Cube n) : lin u x = s * sg (x i) + t * sg (x j) := by
    simp [u, lin, add_mul, sum_add_distrib]
  rw [lu, lu, sg_fl, sg_fl, ite_eq_right hij, ite_eq_left rfl]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> cases x i <;> cases x j <;> norm_num [sg]

lemma sign_dot (hu : IsPair u) (w : Fin n → ℝ) :
    Ex (fun x => Real.sign (lin u x) * lin w x) = dot u w / 2 := by
  have h (x : Cube n) : Real.sign (lin u x) * lin w x = lin u x * lin w x / 2 := by
    rw [sign_pair (pair_vals hu x)]; ring
  rw [Ex_congr h, Ex_div, Ex_lin_mul]

lemma pair_moment (v : Fin n → ℝ) (hv : dot v v = 1) {i j : Fin n} (hij : i ≠ j) :
    (|v i| + |v j|) / 2 + √(1 - 2 * |v i| * |v j|) / (2 * √2) ≤ Ex (fun x => |lin v x|) := by
  obtain ⟨u, hu, hq, hj, hf⟩ := oriented_pair v hij
  set w := v - |v j| • u
  have hw : dot w w = 1 - 2 * |v i| * |v j| := by
    unfold w
    rw [dot_sub_self, dot_smul_right, dot_smul_left, dot_smul_right, hu.dot_self, hq, hv]
    ring
  have hwj : w j = 0 := by simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hj, sub_self]
  have hh : Ex (fun x => |lin w x| * (if lin u x = 0 then 1 else 0)) =
      Ex (fun x => |lin w x| * (1 - if lin u x = 0 then 1 else 0)) := by
    rw [← Ex_equiv (fl j)]
    refine Ex_congr fun x => ?_
    rw [lin_fl, hwj, hf]; simp
  simp only [mul_sub, mul_one, Ex_sub] at hh
  have hpt (x : Cube n) : Real.sign (lin u x) * lin v x +
      |lin w x| * (if lin u x = 0 then 1 else 0) ≤ |lin v x| := by
    by_cases hx : lin u x = 0
    · simp [w, lin_sub, lin_smul, hx]
    rw [ite_eq_right hx, mul_zero, add_zero]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_sign_le _))
  have h := Ex_mono hpt
  rw [Ex_add, sign_dot hu, dot_comm u v, hq] at h
  have hs := szarek w
  rw [hw] at hs
  rw [show ∀ a : ℝ, a / (2 * √2) = a / √2 / 2 from fun a => by rw [div_div, mul_comm]]
  linarith

end Halfspace.Y
