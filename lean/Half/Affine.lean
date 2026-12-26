import Half.Cube

/-! # One more sign, removal of ties and coordinate reflection -/

namespace Halfspace

open Real MeasureTheory Finset Filter

/-- The point with all signs changed. -/
def neg {n : ℕ} : Cube n ≃ Cube n := ⟨fun x i => !x i, fun x i => !x i, fun x => by funext i; simp, fun x => by funext i; simp⟩

lemma lin_neg {n : ℕ} (a : Fin n → ℝ) (x : Cube n) : lin a (neg x) = -lin a x := by
  simp only [lin, neg, Equiv.coe_fn_mk, sg_not, mul_neg, sum_neg_distrib]

lemma sg_neg {n : ℕ} (x : Cube n) (i : Fin n) : sg (neg x i) = -sg (x i) := by simp [neg, sg_not]

/-- The threshold is the coefficient of one more coordinate. -/
lemma W_cons {n : ℕ} (a : Fin n → ℝ) (s : ℝ) : W (Fin.cons (-s) a : Fin (n + 1) → ℝ)
    = (Ex fun x => Real.sign (lin a x - s)) ^ 2 + ∑ i, (Ex fun x => Real.sign (lin a x - s) * sg (x i)) ^ 2 := by
  have h1 : ∀ (b : Bool) (x : Cube n), lin (Fin.cons (-s) a : Fin (n + 1) → ℝ) (Fin.cons b x) = -s * sg b + lin a x := fun b x => by
    rw [lin_cons]; simp
  have h2 : ∀ F : Cube n → ℝ, Ex F = Ex fun x => F (neg x) := fun F => (Ex_equiv neg F).symm
  have h3 : ∀ x : Cube n, Real.sign (-s * -1 + lin a (neg x)) = -Real.sign (lin a x - s) := fun x => by
    rw [lin_neg, ← Real.sign_neg]; congr 1; ring
  have hT : sg true = 1 := by simp [sg]
  have hF : sg false = -1 := by simp [sg]
  rw [W, Fin.sum_univ_succ]
  congr 1
  · congr 1
    rw [Ex_succ]
    simp only [h1, Fin.cons_zero, hT, hF]
    rw [Ex_div, Ex_add]
    rw [h2 fun x => Real.sign (-s * -1 + lin a x) * -1]
    simp only [h3]
    have e : ∀ x, Real.sign (-s + lin a x) = Real.sign (lin a x - s) := fun x => by congr 1; ring
    simp only [e, neg_mul_neg, mul_one]; ring
  · refine sum_congr rfl fun i _ => ?_
    congr 1
    rw [Ex_succ]
    simp only [h1, Fin.cons_succ, hT, hF]
    rw [Ex_div, Ex_add]
    rw [h2 fun x => Real.sign (-s * -1 + lin a x) * sg (x i)]
    simp only [h3, sg_neg]
    have e : ∀ x, Real.sign (-s * 1 + lin a x) * sg (x i) = Real.sign (lin a x - s) * sg (x i) := fun x => by congr 2; ring
    simp only [e, neg_mul_neg]; ring

lemma sign_mul_abs' (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

end Halfspace

namespace Halfspace.Y
open Real Finset Filter
variable {m : ℕ}

lemma remove_ties (a : Fin m → ℝ) (s b : ℝ) (hb : b = 1 ∨ b = -1) :
    ∃ t, (∀ x, lin a x ≠ t) ∧
      ∀ x, (if lin a x = s then b else Real.sign (lin a x - s)) = Real.sign (lin a x - t) := by
  -- a shift of `s` smaller than all distances
  obtain ⟨τ, hτ, hτ'⟩ : ∃ τ > 0, ∀ x : Cube m, lin a x ≠ s → τ < |lin a x - s| := by
    have : ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ x : Cube m, lin a x ≠ s → τ < |lin a x - s| := by
      rw [eventually_all]
      intro x
      by_cases hx : lin a x = s
      · exact Eventually.of_forall fun τ h => absurd hx h
      · filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 (sub_ne_zero.2 hx))] with τ hτ _ using hτ.2
    obtain ⟨τ, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨τ, h2, h1⟩
  have hf : ∀ x, (if lin a x = s then b else Real.sign (lin a x - s)) = Real.sign (lin a x - (s - b * τ)) := fun x => by
    have e : lin a x - (s - b * τ) = (lin a x - s) + b * τ := by ring
    rw [e]
    split_ifs with hx
    · rw [hx, sub_self, zero_add]
      rcases hb with rfl | rfl
      · rw [Real.sign_of_pos (by linarith)]
      · rw [Real.sign_of_neg (by linarith)]
    · have h1 := hτ' x hx
      rcases lt_or_gt_of_ne (sub_ne_zero.2 hx) with h2 | h2
      · rw [abs_of_neg h2] at h1
        rw [Real.sign_of_neg h2, Real.sign_of_neg (by rcases hb with rfl | rfl <;> linarith)]
      · rw [abs_of_pos h2] at h1
        rw [Real.sign_of_pos h2, Real.sign_of_pos (by rcases hb with rfl | rfl <;> linarith)]
  have hne : ∀ x, lin a x ≠ s - b * τ := fun x hx => by
    by_cases h0 : lin a x = s
    · rw [h0] at hx
      have : b * τ = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · rcases hb with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
      · linarith
    · have h1 := hτ' x h0
      rw [hx, show s - b * τ - s = -(b * τ) by ring, abs_neg, abs_mul, abs_of_pos hτ] at h1
      rcases hb with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
  exact ⟨_, hne, hf⟩

lemma prepend (a : Fin m → ℝ) (r : ℝ) (x : Cube (m+1)) :
    lin (Fin.cons r a) x = r * sg (x 0) + lin a (Fin.tail x) := by
  have := lin_cons (Fin.cons r a) (x 0) (Fin.tail x)
  rw [Fin.cons_self_tail] at this
  simpa using this

end Halfspace.Y

namespace Halfspace.X
open Real Finset

variable {n : ℕ}

lemma reflect (a : Fin n → ℝ) :
    W (fun i => |a i|) = W a ∧ ((∀ x, lin a x ≠ 0) → ∀ x, lin (fun i => |a i|) x ≠ 0) := by
  let f : Cube n → Cube n := fun x i => if a i < 0 then !(x i) else x i
  have inv : Function.Involutive f := fun x => by
    funext i
    by_cases hi : a i < 0 <;> simp [f, hi]
  let e : Cube n ≃ Cube n := ⟨f, f, inv, inv⟩
  have he (x : Cube n) : lin (fun i => |a i|) x = lin a (e x) := by
    refine sum_congr rfl fun i _ => ?_
    change |a i| * sg (x i) = a i * sg (f x i)
    by_cases hi : a i < 0
    · simp [f, hi, abs_of_neg hi, sg_not]
    · simp [f, hi, abs_of_nonneg (le_of_not_gt hi)]
  constructor
  · refine sum_congr rfl fun i _ => ?_
    rw [← Ex_equiv e (fun x => Real.sign (lin a x) * sg (x i))]
    by_cases hi : a i < 0
    · have hi' (x : Cube n) : sg (e x i) = -sg (x i) := by change sg (f x i) = _; simp [f, hi, sg_not]
      simp only [he, hi', mul_neg, Ex_neg, neg_sq]
    · have hi' (x : Cube n) : sg (e x i) = sg (x i) := by change sg (f x i) = _; simp [f, hi]
      simp only [he, hi']
  · exact fun ht x => by rw [he]; exact ht _

end Halfspace.X
