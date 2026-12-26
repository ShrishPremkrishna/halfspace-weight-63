import Half.Affine
import Half.Walk

/-! # The second moment on the product space -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ}

def sm (f : Slice n → ℝ) : ℝ := E (fun x (_ : Cube 0) => f x)

lemma E_sm (f : TestFn n q) : E f = sm (fun x => Ex (f x)) := by simp [sm, E]
lemma E_pure (f : Slice n → ℝ) : E (fun x (_ : Cube q) => f x) = sm f := by simp [sm, E]
lemma sm_equiv (e : Equiv.Perm (Slice n)) (f : Slice n → ℝ) : sm (fun x => f (e x)) = sm f :=
  E_equiv e (fun x _ => f x)
lemma sm_sum {ι : Type*} (s : Finset ι) (F : ι → Slice n → ℝ) :
    sm (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, sm (F i) := E_sum s (fun i x _ => F i x)
lemma sm_mul (c : ℝ) (f : Slice n → ℝ) : sm (fun x => c * f x) = c * sm f :=
  E_mul_left _ _
lemma sm_mul' (c : ℝ) (f : Slice n → ℝ) : sm (fun x => f x * c) = sm f * c :=
  E_mul_right _ _
lemma sm_const (c : ℝ) : sm (fun _ : Slice n => c) = c := E_const _
lemma sm_add (f g : Slice n → ℝ) : sm (fun x => f x + g x) = sm f + sm g := E_add _ _
lemma sm_mono {f g : Slice n → ℝ} (h : ∀ x, f x ≤ g x) : sm f ≤ sm g := E_mono fun x _ => h x
lemma sm_nn {f : Slice n → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ sm f := E_nonneg fun x _ => h x

lemma slice_cov (he : Even n) (i j : Fin n) (hij : i ≠ j) :
    sm (fun x : Slice n => sg (x.val i)*sg (x.val j)) = -1 / (n-1 : ℝ) := by
  let c := sm (fun x : Slice n => sg (x.val i)*sg (x.val j))
  have hk (l : Fin n) : sm (fun x : Slice n => sg (x.val i)*sg (x.val l)) =
      c + (if l = i then 1-c else 0) := by
    by_cases h : l = i
    · subst l; simp [sg_mul_self, sm_const]
    rw [ite_eq_right h, add_zero]
    have ht := sm_equiv (permSlice (Equiv.swap j l)) (fun x : Slice n => sg (x.val i)*sg (x.val j))
    have permSlice_apply (e : Equiv.Perm (Fin n)) (x : Slice n) (i : Fin n) :
        (permSlice e x).val i = x.val (e i) := rfl
    simpa only [permSlice_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij (Ne.symm h)] using ht
  have hh : sm (fun x : Slice n => sg (x.val i)* ∑ l, sg (x.val l)) = 0 := by
    simp only [slice_sum he, mul_zero, sm_const]
  simp only [mul_sum, sm_sum, hk, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq', mem_univ, ite_true] at hh
  have hn : (n:ℝ) ≠ 1 := by
    have h : 2 ≤ n := by have := i.isLt; have := j.isLt; omega
    have : (2:ℝ) ≤ n := by exact_mod_cast h
    linarith
  change c = _
  rw [eq_div_iff (sub_ne_zero.mpr hn)]; linarith

lemma slice_mix (he : Even n) (ha : ∑ i, a i = 0) (i : Fin n) :
    sm (fun x : Slice n => lin a x.val * sg (x.val i)) = (n:ℝ)*a i/(n-1) := by
  have hn : (n:ℝ) ≠ 1 := by
    have h : 2 ≤ n := by obtain ⟨r,hr⟩ := he; have := i.isLt; omega
    have : (2:ℝ) ≤ n := by exact_mod_cast h
    linarith
  have hj (j : Fin n) : sm (fun x : Slice n => a j * sg (x.val j) * sg (x.val i)) =
      a j * (-1/(n-1:ℝ)) + (if j = i then (n:ℝ)*a i/(n-1) else 0) := by
    simp only [mul_assoc, sm_mul]
    by_cases h : j = i
    · subst j; simp only [sg_mul_self, sm_const, ite_true]; field_simp; ring
    rw [slice_cov he j i h, ite_eq_right h, add_zero]
  simp only [lin, sum_mul, sm_sum, hj, sum_add_distrib]
  simp only [← sum_mul, ha, zero_mul, zero_add,
    sum_ite_eq', mem_univ, ite_true]

lemma slice_bilin (he : Even n) (ha : ∑ i, a i = 0) (c : Fin n → ℝ) :
    sm (fun x : Slice n => lin a x.val * lin c x.val) = (n:ℝ)*dot a c/(n-1) := by
  have hh (x : Slice n) : lin a x.val * lin c x.val = ∑ i, (lin a x.val * sg (x.val i)) * c i := by
    unfold lin; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  simp only [hh, sm_sum, sm_mul', slice_mix he ha, dot, mul_sum, sum_div]
  exact sum_congr rfl fun _ _ => by ring

lemma slice_second (he : Even n) (ha : ∑ i, a i = 0) :
    sm (fun x : Slice n => lin a x.val ^ 2) = (n:ℝ)*dot a a/(n-1) := by
  simp only [sq]; exact slice_bilin he ha a

lemma free_odd (b : Fin q → ℝ) (r : ℕ) (hr : Odd r) : Ex (fun y => lin b y ^ r) = 0 := by
  have hh := Ex_equiv (neg (n := q)) (fun y => lin b y ^ r)
  simp only [lin_neg, hr.neg_pow, Ex_neg] at hh
  linarith

lemma free_zero (b : Fin q → ℝ) : Ex (lin b) = 0 := by simpa using free_odd b 1 odd_one

lemma form_second (he : Even n) (ha : ∑ i, a i = 0) (b : Fin q → ℝ) :
    E (fun x y => form a b x y ^ 2) = (n:ℝ)*dot a a/(n-1) + dot b b := by
  rw [E_sm]; simp only [form, add_sq, Ex_add, Ex_const, Ex_mul_left, free_zero, mul_zero, add_zero,
    Ex_sq, sm_add, slice_second he ha, sm_const]

end
end Halfspace.Y
