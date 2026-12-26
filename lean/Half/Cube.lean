import Half.Defs

/-! # Scalar products, linear forms and finite expectations -/

namespace Halfspace

open Real Finset

variable {n : ℕ}

section dot
variable (a b c : Fin n → ℝ) (r : ℝ)

theorem dot_comm : dot a b = dot b a := sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_add_left : dot (a + b) c = dot a c + dot b c := by simp [dot, add_mul, sum_add_distrib]

theorem dot_add_right : dot a (b + c) = dot a b + dot a c := by simp [dot, mul_add, sum_add_distrib]

theorem dot_sub_left : dot (a - b) c = dot a c - dot b c := by simp [dot, sub_mul, sum_sub_distrib]

theorem dot_sub_right : dot a (b - c) = dot a b - dot a c := by simp [dot, mul_sub, sum_sub_distrib]

theorem dot_smul_left : dot (r • a) b = r * dot a b := by simp [dot, mul_sum, mul_assoc]

theorem dot_smul_right : dot a (r • b) = r * dot a b := by simp [dot, mul_sum, mul_left_comm]

theorem dot_add_self : dot (a + b) (a + b) = dot a a + 2 * dot a b + dot b b := by
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm b a]; ring

theorem dot_sub_self : dot (a - b) (a - b) = dot a a - 2 * dot a b + dot b b := by
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm b a]; ring

@[simp] theorem dot_zero_left : dot 0 a = 0 := by simp [dot]

@[simp] theorem dot_zero_right : dot a 0 = 0 := by simp [dot]

theorem dot_self_nonneg : 0 ≤ dot a a := sum_nonneg fun _ _ => mul_self_nonneg _

theorem dot_self_eq : dot a a = ∑ i, a i ^ 2 := sum_congr rfl fun _ _ => (sq _).symm

theorem dot_self_eq_zero : dot a a = 0 ↔ a = 0 := by
  rw [dot, sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _]
  simp [funext_iff]

theorem dot_cs : dot a b ^ 2 ≤ dot a a * dot b b := by
  rw [dot_self_eq, dot_self_eq]; exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem abs_dot_le : |dot a b| ≤ √(dot a a) * √(dot b b) := by
  rw [← sqrt_mul (dot_self_nonneg a), ← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (dot_cs a b)

end dot

section lin
variable (a b : Fin n → ℝ) (r : ℝ) (x : Cube n)

theorem lin_add : lin (a + b) x = lin a x + lin b x := by simp [lin, add_mul, sum_add_distrib]

theorem lin_sub : lin (a - b) x = lin a x - lin b x := by simp [lin, sub_mul, sum_sub_distrib]

theorem lin_smul : lin (r • a) x = r * lin a x := by simp [lin, mul_sum, mul_assoc]

@[simp] theorem lin_zero : lin (0 : Fin n → ℝ) x = 0 := by simp [lin]

theorem sg_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> simp [sg]

theorem sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

theorem abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]

theorem sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]

end lin

section Ex
variable (F G : Cube n → ℝ) (r : ℝ)

theorem Ex_add : Ex (fun x => F x + G x) = Ex F + Ex G := by simp [Ex, sum_add_distrib, add_div]

theorem Ex_sub : Ex (fun x => F x - G x) = Ex F - Ex G := by simp [Ex, sum_sub_distrib, sub_div]

theorem Ex_neg : Ex (fun x => -F x) = -Ex F := by simp [Ex, neg_div]

theorem Ex_mul_left : Ex (fun x => r * F x) = r * Ex F := by simp [Ex, ← mul_sum, mul_div_assoc]

theorem Ex_mul_right : Ex (fun x => F x * r) = Ex F * r := by simp [Ex, ← sum_mul, div_mul_eq_mul_div]

theorem Ex_div : Ex (fun x => F x / r) = Ex F / r := by simp only [div_eq_mul_inv, Ex_mul_right]

@[simp] theorem Ex_const : Ex (fun _ : Cube n => r) = r := by simp [Ex]

theorem Ex_sum {ι : Type*} (s : Finset ι) (F : ι → Cube n → ℝ) : Ex (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, Ex (F i) := by
  simp only [Ex]; rw [sum_comm, sum_div]

variable {F G}

theorem Ex_congr (h : ∀ x, F x = G x) : Ex F = Ex G := by rw [funext h]

theorem Ex_mono (h : ∀ x, F x ≤ G x) : Ex F ≤ Ex G := by unfold Ex; gcongr; exact h _

theorem Ex_nonneg (h : ∀ x, 0 ≤ F x) : 0 ≤ Ex F := div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

theorem abs_Ex_le (F : Cube n → ℝ) : |Ex F| ≤ Ex fun x => |F x| := by
  unfold Ex; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]; gcongr; exact abs_sum_le_sum_abs _ _

/-- The mean does not change under an involution of the cube, or any other permutation. -/
theorem Ex_equiv (e : Cube n ≃ Cube n) (F : Cube n → ℝ) : Ex (fun x => F (e x)) = Ex F := by
  unfold Ex; rw [Equiv.sum_comp e F]

end Ex

end Halfspace

namespace Halfspace

open Real Finset

variable {n : ℕ}

/-- The mean of a product is the product of the means, over any field. -/
theorem sum_prod {R : Type*} [Field R] [CharZero R] (g : Fin n → Bool → R) :
    (∑ x : Cube n, ∏ i, g i (x i)) / 2 ^ n = ∏ i, (g i true + g i false) / 2 := by
  have h := prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) g
  rw [Fintype.piFinset_univ] at h
  rw [← h, prod_div_distrib]
  simp

theorem cexp_lin (z : Fin n → ℂ) :
    (∑ x : Cube n, Complex.exp (∑ i, z i * (sg (x i) : ℂ))) / 2 ^ n = ∏ i, Complex.cosh (z i) := by
  have h := sum_prod (R := ℂ) (n := n) fun i b => Complex.exp (z i * (sg b : ℂ))
  simp only [← Complex.exp_sum] at h
  rw [h]
  refine prod_congr rfl fun i _ => ?_
  rw [Complex.cosh]; simp [sg]

theorem Ex_cos (b : Fin n → ℝ) (c : ℝ) : Ex (fun x => cos (lin b x + c)) = cos c * ∏ i, cos (b i) := by
  have h := congrArg (fun z => (Complex.exp (c * Complex.I) * z).re) (cexp_lin fun i => (b i : ℂ) * Complex.I)
  simp only [Complex.cosh_mul_I, mul_div_assoc', mul_sum] at h
  have e1 : ∀ x : Cube n, Complex.exp (c * Complex.I) * Complex.exp (∑ i, (b i : ℂ) * Complex.I * (sg (x i) : ℂ))
      = Complex.exp (((lin b x + c : ℝ) : ℂ) * Complex.I) := fun x => by
    rw [← Complex.exp_add]; congr 1; simp only [lin]; push_cast; rw [add_mul, sum_mul, add_comm]; congr 1
    exact sum_congr rfl fun i _ => by ring
  simp only [e1] at h
  rw [show (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re, Complex.re_sum] at h
  simp only [Complex.exp_ofReal_mul_I_re] at h
  have e2 : ∏ i, Complex.cos (b i : ℂ) = ((∏ i, cos (b i) : ℝ) : ℂ) := by push_cast; rfl
  rw [Ex, h, e2, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]

/-- The mean over the first sign, then over the others. -/
theorem Ex_succ (F : Cube (n + 1) → ℝ) :
    Ex F = Ex fun x : Cube n => (F (Fin.cons true x) + F (Fin.cons false x)) / 2 := by
  unfold Ex
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp F, Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib, ← sum_div, pow_succ]
  simp only [Fin.consEquiv_apply]; field_simp

theorem lin_cons (a : Fin (n + 1) → ℝ) (b : Bool) (x : Cube n) : lin a (Fin.cons b x) = a 0 * sg b + lin (Fin.tail a) x := by
  simp [lin, Fin.sum_univ_succ, Fin.tail]

theorem dot_succ (a b : Fin (n + 1) → ℝ) : dot a b = a 0 * b 0 + dot (Fin.tail a) (Fin.tail b) := by
  simp [dot, Fin.sum_univ_succ, Fin.tail]

theorem Ex_sq (a : Fin n → ℝ) : Ex (fun x => lin a x ^ 2) = dot a a := by
  induction n with
  | zero => simp [Ex, lin, dot]
  | succ n ih =>
    rw [Ex_succ, dot_succ, ← ih]
    simp only [lin_cons, sg, ite_true, Bool.false_eq_true, ite_false]
    have h : ∀ x : Cube n, ((a 0 * 1 + lin (Fin.tail a) x) ^ 2 + (a 0 * -1 + lin (Fin.tail a) x) ^ 2) / 2 = a 0 * a 0 + lin (Fin.tail a) x ^ 2 :=
      fun x => by ring
    rw [Ex_congr h, Ex_add, Ex_const]

theorem Ex_lin_mul (a b : Fin n → ℝ) : Ex (fun x => lin a x * lin b x) = dot a b := by
  have h : ∀ x, lin a x * lin b x = 1 / 2 * (lin (a + b) x ^ 2 - lin a x ^ 2 - lin b x ^ 2) := fun x => by rw [lin_add]; ring
  rw [Ex_congr h, Ex_mul_left, Ex_sub, Ex_sub, Ex_sq, Ex_sq, Ex_sq, dot_add_self]; ring

/-- Flipping one sign. -/
def fl (i : Fin n) : Cube n ≃ Cube n where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := by simp
  right_inv x := by simp

theorem sg_fl (i j : Fin n) (x : Cube n) : sg (fl i x j) = if j = i then -sg (x j) else sg (x j) := by
  by_cases h : j = i
  · subst h; simp [fl, sg_not]
  · simp [fl, h]

theorem lin_fl (v : Fin n → ℝ) (i : Fin n) (x : Cube n) : lin v (fl i x) = lin v x - 2 * (v i * sg (x i)) := by
  have h : ∀ j, v j * sg (fl i x j) = v j * sg (x j) - if j = i then 2 * (v i * sg (x i)) else 0 := fun j => by
    rw [sg_fl]; split_ifs with h
    · subst h; ring
    · ring
  simp only [lin, h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

theorem dot_sum_left {r : ℕ} (α : Fin r → ℝ) (e : Fin r → Fin n → ℝ) (c : Fin n → ℝ) :
    dot (∑ q, α q • e q) c = ∑ q, α q * dot (e q) c := by
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]; exact sum_congr rfl fun q _ => sum_congr rfl fun i _ => by ring

/-- Bessel's inequality for vectors that are orthogonal, but not normalized (a zero vector contributes `0 / 0 = 0`). -/
theorem bessel (c : Fin n → ℝ) {r : ℕ} (e : Fin r → Fin n → ℝ) (he : ∀ p q, p ≠ q → dot (e p) (e q) = 0) :
    ∑ q, dot (e q) c ^ 2 / dot (e q) (e q) ≤ dot c c := by
  set α : Fin r → ℝ := fun q => dot (e q) c / dot (e q) (e q) with hα
  have h1 := dot_self_nonneg (c - ∑ q, α q • e q)
  rw [dot_sub_self, dot_comm c (∑ q, α q • e q), dot_sum_left α e c, dot_sum_left α e (∑ q, α q • e q)] at h1
  have h2 : ∀ q, α q * dot (e q) (∑ p, α p • e p) = dot (e q) c ^ 2 / dot (e q) (e q) := fun q => by
    rw [dot_comm, dot_sum_left, sum_eq_single q (fun p _ hp => by rw [he p q hp, mul_zero]) (fun h => absurd (mem_univ q) h), hα]
    rcases eq_or_ne (dot (e q) (e q)) 0 with h | h
    · simp [h]
    · field_simp
  have h3 : ∀ q, α q * dot (e q) c = dot (e q) c ^ 2 / dot (e q) (e q) := fun q => by rw [hα]; ring
  rw [sum_congr rfl fun q _ => h2 q, sum_congr rfl fun q _ => h3 q] at h1
  linarith

theorem Ex_mul_lin (F : Cube n → ℝ) (e : Fin n → ℝ) : Ex (fun x => F x * lin e x) = dot e fun i => Ex fun x => F x * sg (x i) := by
  simp only [lin, mul_sum, dot]
  rw [Ex_sum]; refine sum_congr rfl fun i _ => ?_
  rw [← Ex_mul_left]; exact Ex_congr fun x => by ring

theorem W_ge (a : Fin n → ℝ) {r : ℕ} (e : Fin r → Fin n → ℝ) (he : ∀ p q, p ≠ q → dot (e p) (e q) = 0) :
    ∑ q, (Ex fun x => Real.sign (lin a x) * lin (e q) x) ^ 2 / dot (e q) (e q) ≤ W a := by
  have := bessel (fun i => Ex fun x => Real.sign (lin a x) * sg (x i)) e he
  rw [dot_self_eq] at this
  simp only [← Ex_mul_lin] at this
  exact this

theorem sign_smul {r : ℝ} (hr : 0 < r) (y : ℝ) : Real.sign (r * y) = Real.sign y := by
  rcases lt_trichotomy y 0 with h | h | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hr h)]
  · simp [h]
  · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hr h)]

theorem W_smul (a : Fin n → ℝ) {r : ℝ} (hr : 0 < r) : W (r • a) = W a := by
  simp only [W, lin_smul, sign_smul hr]

end Halfspace
