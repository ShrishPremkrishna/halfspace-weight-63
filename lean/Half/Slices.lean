import Half.Cube

/-! # Fixed-sum slices, central binomial probabilities and averaging -/

namespace Halfspace

open Real Finset Filter Topology

/-- The probability of a tie among `2 j` signs. -/
noncomputable def tie (j : ℕ) : ℝ := (j.centralBinom : ℝ) / 4 ^ j

/-- The number of points with `k` positive signs. -/
theorem card_plus (n k : ℕ) : #{x : Cube n | #{i | x i = true} = k} = n.choose k := by
  have := card_powersetCard k (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin] at this
  rw [← this]
  refine card_bij' (fun x _ => ({i | x i = true} : Finset (Fin n))) (fun s _ i => decide (i ∈ s)) ?_ ?_ ?_ ?_ <;> simp [mem_powersetCard]

theorem Ex_card (n k : ℕ) : Ex (fun x : Cube n => if #{i | x i = true} = k then 1 else 0) = (n.choose k : ℝ) / 2 ^ n := by
  rw [Ex, sum_boole, card_plus]

theorem lin_one {n : ℕ} (x : Cube n) : lin (fun _ => 1) x = 2 * (#{i | x i = true} : ℝ) - n := by
  have h : ∀ i, 1 * sg (x i) = 2 * (if x i = true then 1 else 0) - 1 := fun i => by cases x i <;> norm_num [sg]
  rw [lin, sum_congr rfl fun i _ => h i, sum_sub_distrib, ← mul_sum, sum_boole]; simp

/-- All coefficients are equal. -/
theorem coef_symm {n : ℕ} (i : Fin (n + 1)) : Ex (fun x : Cube (n + 1) => Real.sign (lin (fun _ => 1) x) * sg (x i))
    = Ex fun x : Cube (n + 1) => Real.sign (lin (fun _ => 1) x) * sg (x 0) := by
  rw [← Ex_equiv (Equiv.arrowCongr (Equiv.swap i 0) (Equiv.refl Bool))]
  refine Ex_congr fun x => ?_
  have h : lin (fun _ => 1) (Equiv.arrowCongr (Equiv.swap i 0) (Equiv.refl Bool) x) = lin (fun _ => 1) x := by
    simp only [lin, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
    exact Equiv.sum_comp (Equiv.swap i 0).symm fun l => 1 * sg (x l)
  rw [h]; simp

theorem coef_zero (n : ℕ) : Ex (fun x : Cube (n + 1) => Real.sign (lin (fun _ => 1) x) * sg (x 0))
    = Ex fun x : Cube n => (Real.sign (1 + lin (fun _ => 1) x) - Real.sign (-1 + lin (fun _ => 1) x)) / 2 := by
  rw [Ex_succ]
  refine Ex_congr fun x => ?_
  simp only [lin_cons, Fin.cons_zero]
  simp only [sg, ite_true, Bool.false_eq_true, ite_false, Fin.tail_def]
  ring_nf

theorem coef_even (j : ℕ) : Ex (fun x : Cube (2 * j + 1 + 1) => Real.sign (lin (fun _ => 1) x) * sg (x 0)) = tie (j + 1) := by
  have h : (tie (j + 1) : ℝ) = 1 / 2 * (((2 * j + 1).choose j : ℝ) / 2 ^ (2 * j + 1)) + 1 / 2 * (((2 * j + 1).choose (j + 1) : ℝ) / 2 ^ (2 * j + 1)) := by
    have e : (4 : ℝ) ^ (j + 1) = 2 * 2 ^ (2 * j + 1) := by rw [← pow_succ', show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul]; norm_num
    rw [tie, Nat.centralBinom_eq_two_mul_choose, show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.choose_succ_succ, e]
    push_cast; field_simp
  rw [coef_zero, h, ← Ex_card, ← Ex_card, ← Ex_mul_left, ← Ex_mul_left, ← Ex_add]
  refine Ex_congr fun x => ?_
  rw [lin_one]
  set c := #{i | x i = true}
  push_cast
  rcases lt_trichotomy c j with g | g | g
  · have g' : (c : ℝ) + 1 ≤ j := by exact_mod_cast g
    rw [ite_eq_right g.ne, ite_eq_right (by omega), Real.sign_of_neg (by linarith), Real.sign_of_neg (by linarith)]; norm_num
  · rw [ite_eq_left g, ite_eq_right (by omega), g, Real.sign_of_neg (show -1 + (2 * (j : ℝ) - (2 * j + 1)) < 0 by linarith),
      show 1 + (2 * (j : ℝ) - (2 * j + 1)) = 0 by ring, Real.sign_zero]; norm_num
  · rcases (Nat.succ_le_of_lt g).eq_or_lt with g | g
    · have g' : (c : ℝ) = j + 1 := by exact_mod_cast g.symm
      rw [ite_eq_right (by omega), ite_eq_left g.symm, g', Real.sign_of_pos (show 0 < 1 + (2 * ((j : ℝ) + 1) - (2 * j + 1)) by linarith),
        show -1 + (2 * ((j : ℝ) + 1) - (2 * j + 1)) = 0 by ring, Real.sign_zero]; norm_num
    · have g' : (j : ℝ) + 1 + 1 ≤ c := by exact_mod_cast g
      rw [ite_eq_right (by omega), ite_eq_right (by omega), Real.sign_of_pos (by linarith), Real.sign_of_pos (by linarith)]; norm_num

end Halfspace

namespace Halfspace.Y
open Real Finset
noncomputable section

/-- The strings with exactly n/2 true entries. -/
abbrev Slice (n : ℕ) := {x : Cube n // (univ.filter fun i => x i = true).card = n / 2}

variable {n q : ℕ}

/-- The uniform mean on the slice and the independent free cube. -/
def E (f : Slice n → Cube q → ℝ) : ℝ := (∑ x, Ex (f x)) / Fintype.card (Slice n)

def form (a : Fin n → ℝ) (b : Fin q → ℝ) (x : Slice n) (y : Cube q) : ℝ :=
  lin a x.val + lin b y

def pn (n : ℕ) : ℝ := (n.choose (n / 2) : ℝ) / 2 ^ n

end
end Halfspace.Y

namespace Halfspace.Y
open Real Finset
variable {n q : ℕ}

lemma pn_even (m : ℕ) : pn (2*m) = tie m := by
  rw [pn, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), tie,
    Nat.centralBinom_eq_two_mul_choose, pow_mul]
  norm_num

end Halfspace.Y

namespace Halfspace.Y
open Real Finset
noncomputable section

variable {n q : ℕ}

lemma slice_card (n : ℕ) : Fintype.card (Slice n) = n.choose (n / 2) := by
  unfold Slice
  rw [Fintype.card_subtype, card_plus]

lemma slice_pos (n : ℕ) : 0 < (Fintype.card (Slice n) : ℝ) := by
  rw [slice_card]
  exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)

lemma pn_pos (n : ℕ) : 0 < pn n := by
  unfold pn
  rw [← slice_card]
  exact div_pos (slice_pos n) (by positivity)

lemma slice_sum (hn : Even n) (x : Slice n) : ∑ i, sg (x.val i) = 0 := by
  have he := lin_one x.val
  rw [x.property, show 2 * ((n / 2 : ℕ) : ℝ) = n by exact_mod_cast Nat.mul_div_cancel' hn.two_dvd] at he
  simpa [lin] using he

lemma perm_true (e : Equiv.Perm (Fin n)) (x : Cube n) :
    #{i | x (e i) = true} = #{i | x i = true} := by
  exact card_equiv e (by simp)

def permSlice (e : Equiv.Perm (Fin n)) : Equiv.Perm (Slice n) where
  toFun x := ⟨fun i => x.val (e i), (perm_true e x.val).trans x.property⟩
  invFun x := ⟨fun i => x.val (e.symm i), (perm_true e.symm x.val).trans x.property⟩
  left_inv x := Subtype.ext (funext fun i => by simp)
  right_inv x := Subtype.ext (funext fun i => by simp)

section Mean
variable (f g : Slice n → Cube q → ℝ) (r : ℝ)

lemma E_add : E (fun x y => f x y + g x y) = E f + E g := by simp only [E, Ex_add, sum_add_distrib, add_div]
lemma E_sub : E (fun x y => f x y - g x y) = E f - E g := by simp only [E, Ex_sub, sum_sub_distrib, sub_div]
lemma E_mul_left : E (fun x y => r * f x y) = r * E f := by simp only [E, Ex_mul_left, ← mul_sum, mul_div_assoc]
lemma E_mul_right : E (fun x y => f x y * r) = E f * r := by simp only [E, Ex_mul_right, ← sum_mul, div_mul_eq_mul_div]

@[simp] lemma E_const : E (fun (_ : Slice n) (_ : Cube q) => r) = r := by
  simp only [E, Ex_const, sum_const, card_univ, nsmul_eq_mul]
  have := slice_pos n
  field_simp

lemma E_sum {ι : Type*} (s : Finset ι) (F : ι → Slice n → Cube q → ℝ) :
    E (fun x y => ∑ i ∈ s, F i x y) = ∑ i ∈ s, E (F i) := by
  simp only [E, Ex_sum]
  rw [sum_comm, sum_div]

lemma E_equiv (e : Equiv.Perm (Slice n)) (f : Slice n → Cube q → ℝ) :
    E (fun x y => f (e x) y) = E f := by
  unfold E
  rw [Equiv.sum_comp e (fun x => Ex (f x))]

lemma E_free_equiv (e : Equiv.Perm (Cube q)) (f : Slice n → Cube q → ℝ) :
    E (fun x y => f x (e y)) = E f := by simp only [E, Ex_equiv]

lemma E_prod : E f = (∑ z : Slice n × Cube q, f z.1 z.2) / (2 ^ q * Fintype.card (Slice n)) := by
  rw [Fintype.sum_prod_type, E]
  simp only [Ex, ← sum_div]
  ring

lemma E_cs : E (fun x y => f x y * g x y) ^ 2 ≤
    E (fun x y => f x y ^ 2) * E (fun x y => g x y ^ 2) := by
  rw [E_prod, E_prod, E_prod, div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

variable {f g}

lemma E_congr (h : ∀ x y, f x y = g x y) : E f = E g := by rw [funext fun x => funext (h x)]
lemma E_mono (h : ∀ x y, f x y ≤ g x y) : E f ≤ E g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => Ex_mono (h i)) (slice_pos n).le
lemma E_nonneg (h : ∀ x y, 0 ≤ f x y) : 0 ≤ E f :=
  div_nonneg (sum_nonneg fun x _ => Ex_nonneg (h x)) (slice_pos n).le

end Mean

end
end Halfspace.Y
