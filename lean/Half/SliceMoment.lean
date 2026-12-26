import Half.Variance

/-! # A lower bound for the absolute moment on the balanced slice -/

namespace Halfspace.Y
open Real Finset
noncomputable section

def m0 (n : ℕ) := √((1-1/((n:ℝ)-1)^2)/2)

lemma third_absorb {n U V m t g : ℝ} (hn : 3 ≤ n) (hg : g ≤ 2*n*U/(n-2)*m)
    (ht : t ≤ 2*(U+V)*m + 2/n*g) : t ≤ 2*(V+n*U/(n-2))*m := by
  have hn' : 0 < n-2 := by linarith
  have hn₀ : 0 < n := by linarith
  refine ht.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2/n))).trans (le_of_eq ?_))
  field_simp; ring

lemma third_pure {n U m t : ℝ} (hn : 3 ≤ n)
    (ht : t ≤ 2*(U+0)*m + 2/n*t) : t ≤ 2*n*U/(n-2)*m := by
  have hn' : 0 < n-2 := by linarith
  have hn₀ : 0 < n := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hn']
  have h := mul_le_mul_of_nonneg_left ht hn₀.le
  rw [mul_add, ← mul_assoc n (2 / n), mul_div_cancel₀ _ hn₀.ne'] at h
  linarith

lemma max_scaled (s t u : ℝ) (hs : 0 ≤ s) (_ht : 0 ≤ t) (hst : t ≤ s) :
    t * max s u ≤ s * max t u := by
  rcases le_total u s with h | h
  · rw [max_eq_left h, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hs
  · rw [max_eq_right h, max_eq_right (hst.trans h)]
    exact mul_le_mul_of_nonneg_right hst (hs.trans h)

lemma max_anticorr (s t u : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s^2-t^2)*(t*max s u - s*max t u) ≤ 0 := by
  rcases le_total t s with h | h
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (pow_le_pow_left₀ ht h 2))
      (sub_nonpos.mpr (max_scaled s t u hs ht h))
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pow_le_pow_left₀ hs h 2))
      (sub_nonneg.mpr (max_scaled t s u ht hs h))

lemma moment_lower {n : ℕ} (hn : 4 ≤ n) {U V m : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V) (hm : 0 ≤ m)
    (he : ((n:ℝ)*U/(n-1)+V)^2 ≤ m * (2*(V+n*U/(n-2))*m)) :
    m0 n * √(U+V) ≤ m := by
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 0 < (n:ℝ)-1 := by linarith
  have h₂ : 0 < (n:ℝ)-2 := by linarith
  have hh : 0 ≤ (1-1/((n:ℝ)-1)^2)/2 := by
    apply div_nonneg _ (by norm_num)
    rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  rcases (add_nonneg hu hv).eq_or_lt with h0 | h0
  · rw [← h0,sqrt_zero,mul_zero]; exact hm
  have hd : 0 < 2*(V+n*U/(n-2)) := by
    have h' : U ≤ n*U/(n-2) := by rw [le_div_iff₀ h₂]; linarith
    linarith
  apply (abs_le_of_sq_le_sq' _ hm).2
  rw [mul_pow, m0, sq_sqrt hh, sq_sqrt h0.le]
  apply le_of_mul_le_mul_right _ hd
  calc
    _ ≤ ((n:ℝ)*U/(n-1)+V)^2 := by
      have hid : ((n:ℝ)*U/(n-1)+V)^2 -
          (1-1/((n:ℝ)-1)^2)/2*(U+V)*(2*(V+n*U/(n-2))) = V^2/((n:ℝ)-1)^2 := by
        field_simp; ring
      linarith [show 0 ≤ V^2/((n:ℝ)-1)^2 by positivity]
    _ ≤ _ := he.trans (le_of_eq (by ring))

end
end Halfspace.Y

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ}

lemma third_raw (hn : 4 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (b : Fin q → ℝ) :
    E (fun x y => |form a b x y|^3) ≤ 2*(dot a a + dot b b)*E (fun x y => |form a b x y|) +
      2/n*E (fun x y => |form a b x y| *(lin a x.val)^2) := by
  have h (x : Slice n) (y : Cube q) :
      (form a b x y)^2 * op (fun x y => |form a b x y|) x y ≤ |form a b x y|^3 := by
    have h := op_abs (form a b) x y
    rw [op_form hn he ha b, sign_mul_self'] at h
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (le_of_eq (by rw [← sq_abs]; ring))
  have h' (x : Slice n) (y : Cube q) :
      |form a b x y| * op (fun x y => form a b x y ^ 2) x y =
      2 * |form a b x y|^3 - 2*(dot a a + dot b b)*|form a b x y| -
      2/n*(|form a b x y| *(lin a x.val)^2) := by
    rw [op_sq, op_form hn he ha b, gamma_form hn he ha b]
    have hh := sq_abs (form a b x y)
    linear_combination -2 * |form a b x y| * hh
  have hh := E_mono h
  rw [op_symm, E_congr h', E_sub, E_sub, E_mul_left, E_mul_left, E_mul_left] at hh
  linarith

lemma third_slice (hn : 4 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) :
    sm (fun x : Slice n => |lin a x.val|^3) ≤ 2*n*dot a a/(n-2) * sm (fun x : Slice n => |lin a x.val|) := by
  have h := third_raw hn he ha (0 : Fin 0 → ℝ)
  have he' (u : ℝ) : |u| * u^2 = |u|^3 := by rw [← sq_abs u]; ring
  simp only [form, lin_zero, dot_zero_left, add_zero, he', E_pure] at h
  apply third_pure (by exact_mod_cast (show 3 ≤ n by omega) : (3:ℝ) ≤ n)
  simpa using h

lemma free_shift (b : Fin q → ℝ) (t : ℝ) :
    Ex (fun y => |t + lin b y|) = Ex (fun y => max |t| |lin b y|) := by
  have hh := Ex_equiv neg (fun y => |t + lin b y|)
  have h (y : Cube q) : |t + lin b (neg y)| + |t + lin b y| = 2 * max |t| |lin b y| := by
    rw [lin_neg]; simp only [abs_eq_max_neg]; grind
  have hi := Ex_congr h
  rw [Ex_add, Ex_mul_left, hh] at hi; linarith

lemma tilted (u g : Slice n → ℝ)
    (h : ∀ x y, (u x ^ 2 - u y ^ 2) * (u y * g x - u x * g y) ≤ 0) :
    sm (fun x => g x * u x^2) * sm u ≤ sm g * sm (fun x => u x^3) := by
  have hh (x y : Slice n) : g x * u x^2 * u y + g y * u y^2 * u x ≤ g x * u y^3 + g y * u x^3 := by
    linarith [h x y]
  have hi := sm_mono fun x => sm_mono (hh x)
  simp only [sm_add, sm_mul, sm_mul'] at hi
  linarith

lemma sm_pos {f : Slice n → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Slice n) (hx : 0 < f x) : 0 < sm f := by
  rw [sm,E]
  simp only [Ex_const]
  exact div_pos (sum_pos' (fun _ _ => hf _) ⟨x,mem_univ _,hx⟩) (slice_pos n)

lemma tilted_bound (hn : 4 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (b : Fin q → ℝ) :
    E (fun x y => |form a b x y| *(lin a x.val)^2) ≤
      2*n*dot a a/(n-2)*E (fun x y => |form a b x y|) := by
  let u : Slice n → ℝ := fun x => |lin a x.val|
  let g : Slice n → ℝ := fun x => Ex (fun y => max (u x) |lin b y|)
  have hu (x) : 0 ≤ u x := abs_nonneg _
  have hg (x) : 0 ≤ g x := Ex_nonneg fun _ => (hu x).trans (le_max_left _ _)
  have ht (x y : Slice n) : (u x^2-u y^2)*(u y*g x-u x*g y) ≤ 0 := by
    unfold g
    rw [← Ex_mul_left, ← Ex_mul_left, ← Ex_sub, ← Ex_mul_left]
    exact (Ex_mono fun z => max_anticorr _ _ |lin b z| (hu x) (hu y)).trans (Ex_const _).le
  rw [E_sm, E_sm]
  simp only [form, Ex_mul_right, free_shift]
  have he' (x : Slice n) : lin a x.val ^ 2 = u x ^ 2 := (sq_abs _).symm
  simp only [he']
  change sm (fun x => g x * u x ^ 2) ≤ 2*n*dot a a/(n-2)*sm g
  by_cases h : ∃ x, 0 < u x
  · obtain ⟨x,hx⟩ := h
    apply le_of_mul_le_mul_right _ (sm_pos hu x hx)
    refine (tilted u g ht).trans ((mul_le_mul_of_nonneg_left (third_slice hn he ha)
      (sm_nn hg)).trans (le_of_eq ?_))
    change sm g * (2*n*dot a a/(n-2)*sm u) = _
    ring
  · push Not at h
    have hz (x) := le_antisymm (h x) (hu x)
    have h₂ : 0 < (n:ℝ)-2 := by have : (4:ℝ) ≤ n := by exact_mod_cast hn
                                linarith
    simp only [hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sm_const]
    have := dot_self_nonneg a
    have := sm_nn hg
    positivity

theorem form_third (hn : 4 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (b : Fin q → ℝ) :
    E (fun x y => |form a b x y|^3) ≤ 2*(dot b b+n*dot a a/(n-2))*E (fun x y => |form a b x y|) :=
  third_absorb (by exact_mod_cast (show 3 ≤ n by omega)) (tilted_bound hn he ha b) (third_raw hn he ha b)

end
end Halfspace.Y

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ}

lemma abs_moment_cs (f : TestFn n q) :
    E (fun x y => f x y ^ 2)^2 ≤ E (fun x y => |f x y|) * E (fun x y => |f x y|^3) := by
  have h := E_cs (fun x y => √|f x y|) (fun x y => √|f x y| * |f x y|)
  have e (u : ℝ) : √|u| * (√|u| * |u|) = u^2 := by rw [← mul_assoc, mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
  have e' (u : ℝ) : (√|u| * |u|)^2 = |u|^3 := by rw [mul_pow, sq_sqrt (abs_nonneg _)]; ring
  simp only [e, e', sq_sqrt (abs_nonneg _)] at h
  exact h

theorem form_lower (hn : 4 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (b : Fin q → ℝ) :
    m0 n * √(dot a a + dot b b) ≤ E (fun x y => |form a b x y|) := by
  have hh := abs_moment_cs (form a b)
  rw [form_second he ha] at hh
  have hm := E_nonneg (f := fun x y => |form a b x y|) (fun _ _ => abs_nonneg _)
  exact moment_lower hn (dot_self_nonneg a) (dot_self_nonneg b) hm
    (hh.trans (mul_le_mul_of_nonneg_left (form_third hn he ha b) hm))

end
end Halfspace.Y
