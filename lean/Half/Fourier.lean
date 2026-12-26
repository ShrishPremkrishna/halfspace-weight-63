import Half.Cube

/-! # The cosine integral for absolute value and bounds on its factors -/

namespace Halfspace

open Real MeasureTheory Filter Topology

lemma le_of_deriv_nonneg {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0) {b : ℝ}
    (hf : ∀ x, 0 ≤ x → x ≤ b → 0 ≤ f' x) : ∀ x, 0 ≤ x → x ≤ b → 0 ≤ f x := by
  intro x hx hb
  have hm : MonotoneOn f (Set.Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(hd y).deriv]
    have := interior_subset hy
    exact hf y this.1 this.2
  exact h0.trans (hm ⟨le_rfl, hx.trans hb⟩ ⟨hx, hb⟩ hx)

lemma tan_quartic {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π / 2) : cos y * (y + y ^ 3 / 3) ≤ sin y := by
  have hs : ∀ y, 0 ≤ y → y ≤ π / 2 → 0 ≤ sin y := fun y a b => sin_nonneg_of_nonneg_of_le_pi a (by linarith)
  have hc : ∀ y, 0 ≤ y → y ≤ π / 2 → 0 ≤ cos y := fun y a b => cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) b
  have p := le_of_deriv_nonneg (f := fun y => sin y * (1 + y ^ 2 / 3) - y * cos y)
    (f' := fun y => y ^ 2 * cos y / 3 + 5 * y / 3 * sin y) (b := π / 2)
    (fun y => by
      have h := ((hasDerivAt_sin y).mul (((hasDerivAt_pow 2 y).div_const 3).const_add 1)).sub
        ((hasDerivAt_id y).mul (hasDerivAt_cos y))
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun y a b => by have := hs y a b; have := hc y a b; positivity)
  have q := le_of_deriv_nonneg (f := fun y => sin y - cos y * (y + y ^ 3 / 3))
    (f' := fun y => y * (sin y * (1 + y ^ 2 / 3) - y * cos y)) (b := π / 2)
    (fun y => by
      have h := (hasDerivAt_sin y).sub
        ((hasDerivAt_cos y).mul ((hasDerivAt_id y).add ((hasDerivAt_pow 3 y).div_const 3)))
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun y a b => mul_nonneg a (p y a b)) y h0 h1
  linarith

/-- the bound with the fourth-order term, on the closed interval -/
theorem cos_le_quartic' {y : ℝ} (h : |y| ≤ π / 2) : cos y ≤ exp (-y ^ 2 / 2 - y ^ 4 / 12) := by
  have q := le_of_deriv_nonneg (f := fun y => 1 - cos y * exp (y ^ 2 / 2 + y ^ 4 / 12))
    (f' := fun y => (sin y - cos y * (y + y ^ 3 / 3)) * exp (y ^ 2 / 2 + y ^ 4 / 12)) (b := π / 2)
    (fun y => by
      have h := ((hasDerivAt_cos y).mul
        (((hasDerivAt_pow 2 y).div_const 2).add ((hasDerivAt_pow 4 y).div_const 12)).exp).const_sub 1
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun y a b => mul_nonneg (by linarith [tan_quartic a b]) (exp_pos _).le)
      |y| (abs_nonneg y) h
  rw [cos_abs, sq_abs, show |y| ^ 4 = y ^ 4 from Even.pow_abs (by decide) y] at q
  rw [show -y ^ 2 / 2 - y ^ 4 / 12 = -(y ^ 2 / 2 + y ^ 4 / 12) by ring, exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  linarith

lemma sin_upper {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have c1 : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ cos x := fun _ => one_sub_sq_div_two_le_cos
  have s1 := fun x hx => le_of_deriv_nonneg (f := fun y => sin y - (y - y ^ 3 / 6)) (f' := fun y => cos y - (1 - y ^ 2 / 2)) (b := x)
    (fun y => by
      have h := (hasDerivAt_sin y).sub ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6))
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun y _ _ => by have := c1 y; linarith) x hx le_rfl
  have c2 := fun x hx => le_of_deriv_nonneg (f := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y)
      (f' := fun y => sin y - (y - y ^ 3 / 6)) (b := x)
      (fun y => by
        have h := (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
          ((hasDerivAt_pow 4 y).div_const 24)).sub (hasDerivAt_cos y)
        refine h.congr_deriv ?_
        simp; ring) (by simp) (fun y hy _ => s1 y hy) x hx le_rfl
  have := le_of_deriv_nonneg (f := fun y => y - y ^ 3 / 6 + y ^ 5 / 120 - sin y)
    (f' := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y) (b := x)
    (fun y => by
      have h := (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
        ((hasDerivAt_pow 5 y).div_const 120)).sub (hasDerivAt_sin y)
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun y hy _ => c2 y hy) x hx le_rfl
  linarith

lemma cos_lower6 (x : ℝ) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have := le_of_deriv_nonneg (f := fun y => cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
    (f' := fun y => y - y ^ 3 / 6 + y ^ 5 / 120 - sin y) (b := |x|)
    (fun y => by
      have h := (hasDerivAt_cos y).sub ((((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 6 y).div_const 720))
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun y hy _ => by linarith [sin_upper hy]) |x| (abs_nonneg x) le_rfl
  rw [cos_abs, sq_abs, show |x| ^ 4 = x ^ 4 from Even.pow_abs (by decide) x,
    show |x| ^ 6 = x ^ 6 from Even.pow_abs (by decide) x] at this
  linarith

lemma dpi_nonneg (y : ℝ) : 0 ≤ dpi y := abs_nonneg _

lemma dpi_le (y : ℝ) : dpi y ≤ π / 2 := by
  have h := abs_sub_round (y / π)
  have e : y - π * round (y / π) = π * (y / π - round (y / π)) := by field_simp
  rw [dpi, e, abs_mul, abs_of_pos pi_pos]
  nlinarith [pi_pos]

lemma abs_cos_dpi (y : ℝ) : |cos y| = cos (dpi y) := by
  have h : |cos (dpi y)| = |cos y| := by
    rw [dpi, cos_abs, mul_comm, cos_sub_int_mul_pi, abs_mul]
    simp
  rw [← h, abs_of_nonneg]
  exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [dpi_nonneg y, pi_pos]) (dpi_le y)

theorem abs_cos_le (y : ℝ) : |cos y| ≤ exp (-(dpi y) ^ 2 / 2) := by
  rw [abs_cos_dpi]
  refine (cos_le_quartic' (by rw [abs_of_nonneg (dpi_nonneg y)]; exact dpi_le y)).trans (exp_le_exp.2 ?_)
  have : 0 ≤ dpi y ^ 4 := by positivity
  linarith

/-- integrable majorant `min 1 t^2 / t^2` -/
lemma min_integrable : IntegrableOn (fun t : ℝ => min 1 (t ^ 2) / t ^ 2) (Set.Ioi 0) := by
  have h0 : IntegrableOn (fun t : ℝ => min 1 (t ^ 2) / t ^ 2) (Set.Ioc 0 1) := by
    refine (integrableOn_const (C := (1 : ℝ)) (by simp)).congr_fun (fun t ht => ?_) measurableSet_Ioc
    have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have h2 : 0 < t ^ 2 := pow_pos ht.1 2
    simp only [min_eq_right this]; exact (div_self h2.ne').symm
  have h1 : IntegrableOn (fun t : ℝ => min 1 (t ^ 2) / t ^ 2) (Set.Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) one_pos).congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht' : 1 < t := ht
    have : 1 ≤ t ^ 2 := by nlinarith
    simp only [min_eq_left this]
    rw [rpow_neg (by linarith), one_div]; norm_cast
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  exact h0.union h1

lemma div_sq_integrable {g : ℝ → ℝ} {C : ℝ} (hg : Continuous g) (h1 : ∀ t, |g t| ≤ C) (h2 : ∀ t, |g t| ≤ C * t ^ 2) :
    IntegrableOn (fun t => g t / t ^ 2) (Set.Ioi 0) := by
  refine Integrable.mono' (min_integrable.const_mul C) ?_ ?_
  · exact (hg.measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable
  · refine Eventually.of_forall fun t => ?_
    rw [norm_div, norm_eq_abs, norm_eq_abs, abs_of_nonneg (sq_nonneg t), ← mul_div_assoc]
    have hC : 0 ≤ C := (abs_nonneg _).trans (h1 0)
    gcongr
    rcases min_choice 1 (t ^ 2) with h | h <;> rw [h]
    · linarith [h1 t]
    · exact h2 t

lemma one_sub_cos_nonneg (t : ℝ) : 0 ≤ 1 - cos t := by linarith [cos_le_one t]

lemma laplace_int {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t => r * exp (-(r * t)) * (1 - cos t)) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), r * exp (-(r * t)) * (1 - cos t) = (1 + r ^ 2)⁻¹ := by
  set F : ℝ → ℝ := fun t => -exp (-(r * t)) + r * (exp (-(r * t)) * (r * cos t - sin t)) / (1 + r ^ 2) with hF
  have hd : ∀ t, HasDerivAt F (r * exp (-(r * t)) * (1 - cos t)) t := fun t => by
    have h1 : HasDerivAt (fun t => exp (-(r * t))) (exp (-(r * t)) * -r) t := by
      have := (((hasDerivAt_id t).const_mul r).neg).exp
      simpa using this
    have h := h1.neg.add (((h1.mul (((hasDerivAt_cos t).const_mul r).sub (hasDerivAt_sin t))).const_mul r).div_const (1 + r ^ 2))
    refine h.congr_deriv ?_
    have : 1 + r ^ 2 ≠ 0 := by positivity
    simp only [Pi.sub_apply]
    field_simp; ring
  have hc : ContinuousWithinAt F (Set.Ici 0) 0 := (hd 0).continuousAt.continuousWithinAt
  have he : Tendsto (fun t => exp (-(r * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
  have hl : Tendsto F atTop (𝓝 0) := by
    have h2 : Tendsto (fun t => exp (-(r * t)) * (r * cos t - sin t)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun t => exp (-(r * t)) * (r + 1)) (fun t => ?_) (by simpa using he.mul_const (r + 1))
      rw [norm_mul, norm_eq_abs, abs_of_pos (exp_pos _), norm_eq_abs]
      gcongr
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hr]
      nlinarith [abs_cos_le_one t, abs_sin_le_one t]
    simpa [hF] using he.neg.add ((h2.const_mul r).div_const (1 + r ^ 2))
  have hn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ r * exp (-(r * t)) * (1 - cos t) := fun t _ =>
    mul_nonneg (by positivity) (one_sub_cos_nonneg t)
  have hi := integrableOn_Ioi_deriv_of_nonneg hc (fun t _ => hd t) hn hl
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc (fun t _ => hd t) hi hl]
  have : 1 + r ^ 2 ≠ 0 := by positivity
  simp [hF]; field_simp; ring

lemma laplace_exp {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => r * exp (-(r * t))) (Set.Ioi 0) ∧ ∫ r in Set.Ioi (0 : ℝ), r * exp (-(r * t)) = 1 / t ^ 2 := by
  set F : ℝ → ℝ := fun r => -(r * exp (-(r * t))) / t - exp (-(r * t)) / t ^ 2 with hF
  have hd : ∀ r, HasDerivAt F (r * exp (-(r * t))) r := fun r => by
    have h1 : HasDerivAt (fun r => exp (-(r * t))) (exp (-(r * t)) * -t) r := by
      have := (((hasDerivAt_id r).mul_const t).neg).exp
      simpa using this
    have h := ((((hasDerivAt_id r).mul h1).neg).div_const t).sub (h1.div_const (t ^ 2))
    refine h.congr_deriv ?_
    simp only [id]; field_simp; ring
  have hc : ContinuousWithinAt F (Set.Ici 0) 0 := (hd 0).continuousAt.continuousWithinAt
  have hm : Tendsto (fun r : ℝ => r * t) atTop atTop := tendsto_id.atTop_mul_const ht
  have he : Tendsto (fun r => exp (-(r * t))) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp hm
  have hl : Tendsto F atTop (𝓝 0) := by
    have h2 : Tendsto (fun r => r * exp (-(r * t))) atTop (𝓝 0) := by
      have := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hm).div_const t
      simp only [zero_div] at this
      refine this.congr fun r => ?_
      simp only [Function.comp, pow_one]; field_simp
    simpa [hF] using (h2.neg.div_const t).sub (he.div_const (t ^ 2))
  have hi := integrableOn_Ioi_deriv_of_nonneg hc (fun r _ => hd r) (fun r (hr : 0 < r) => by positivity) hl
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc (fun r _ => hd r) hi hl]
  simp [hF]

lemma one_sub_cos_integrable (y : ℝ) : IntegrableOn (fun t : ℝ => (1 - cos (t * y)) / t ^ 2) (Set.Ioi 0) := by
  refine div_sq_integrable (C := 2 + y ^ 2) (by fun_prop) (fun t => ?_) (fun t => ?_) <;> rw [abs_of_nonneg (one_sub_cos_nonneg _)]
  · nlinarith [neg_one_le_cos (t * y), sq_nonneg y]
  · nlinarith [one_sub_sq_div_two_le_cos (x := t * y), sq_nonneg t, sq_nonneg (t * y)]

lemma one_sub_cos_int : ∫ t in Set.Ioi (0 : ℝ), (1 - cos t) / t ^ 2 = π / 2 := by
  have key : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - cos t) / t ^ 2) = ENNReal.ofReal (π / 2) := by
    calc _ = ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * exp (-(r * t)) * (1 - cos t)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          obtain ⟨a, b⟩ := laplace_exp ht
          rw [← ofReal_integral_eq_lintegral_ofReal (a.mul_const _), integral_mul_const, b]
          · congr 1; ring
          · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r (hr : 0 < r)
            exact mul_nonneg (by positivity) (one_sub_cos_nonneg t)
      _ = ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * exp (-(r * t)) * (1 - cos t)) := by
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          unfold Function.uncurry; fun_prop
      _ = ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + r ^ 2)⁻¹) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          obtain ⟨a, b⟩ := laplace_int hr
          rw [← ofReal_integral_eq_lintegral_ofReal a, b]
          filter_upwards with t
          exact mul_nonneg (mul_nonneg (le_of_lt hr) (exp_pos _).le) (one_sub_cos_nonneg t)
      _ = _ := by
          rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq.integrableOn, integral_Ioi_inv_one_add_sq]
          · simp
          · filter_upwards with r; positivity
  have hi : IntegrableOn (fun t : ℝ => (1 - cos t) / t ^ 2) (Set.Ioi 0) := by simpa using one_sub_cos_integrable 1
  rw [← ofReal_integral_eq_lintegral_ofReal hi] at key
  · rwa [ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun t => div_nonneg (one_sub_cos_nonneg t) (sq_nonneg t)) (by positivity)] at key
  · filter_upwards with t using div_nonneg (one_sub_cos_nonneg t) (sq_nonneg t)

theorem abs_eq_int (y : ℝ) : |y| = (2 / π) * ∫ t in Set.Ioi (0 : ℝ), (1 - cos (t * y)) / t ^ 2 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hy' : 0 < |y| := abs_pos.2 hy
  have h := integral_comp_mul_right_Ioi (fun t => (1 - cos t) / t ^ 2) 0 hy'
  rw [zero_mul, one_sub_cos_int] at h
  have e : ∫ t in Set.Ioi (0 : ℝ), (1 - cos (t * y)) / t ^ 2 = |y| ^ 2 * ∫ t in Set.Ioi (0 : ℝ), (1 - cos (t * |y|)) / (t * |y|) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have : cos (t * |y|) = cos (t * y) := by
      rcases abs_choice y with h | h <;> rw [h]
      rw [mul_neg, cos_neg]
    simp only [this]; field_simp
  rw [e, h, smul_eq_mul]
  field_simp

end Halfspace

namespace Halfspace

open Real Finset MeasureTheory Filter Topology

variable {n : ℕ}

theorem Ex_one_sub_cos (a : Fin n → ℝ) (s t : ℝ) :
    Ex (fun x => 1 - cos (t * (lin a x + s))) = 1 - cos (t * s) * ∏ i, cos (t * a i) := by
  have h2 := Ex_cos (t • a) (t * s)
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  have h3 : ∀ x, cos (t * (lin a x + s)) = cos (lin (t • a) x + t * s) := fun x => by rw [lin_smul, mul_add]
  rw [Ex_sub, Ex_const, ← h2, Ex_congr h3]

theorem moment_eq (a : Fin n → ℝ) (s : ℝ) :
    Ex (fun x => |lin a x + s|) = (2 / π) * ∫ t in Set.Ioi 0, (1 - cos (t * s) * ∏ i, cos (t * a i)) / t ^ 2 := by
  have h : ∀ x, |lin a x + s| = (2 / π) * ∫ t in Set.Ioi 0, (1 - cos (t * (lin a x + s))) / t ^ 2 := fun x => abs_eq_int _
  rw [Ex_congr h, Ex_mul_left]; congr 1
  unfold Ex
  rw [← integral_finsetSum _ fun x _ => one_sub_cos_integrable _, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [← Ex_one_sub_cos, Ex, ← sum_div]; ring

theorem moment_integrable (a : Fin n → ℝ) (s : ℝ) :
    IntegrableOn (fun t => (1 - cos (t * s) * ∏ i, cos (t * a i)) / t ^ 2) (Set.Ioi 0) := by
  have h : IntegrableOn (fun t => (∑ x : Cube n, (1 - cos (t * (lin a x + s))) / t ^ 2) / 2 ^ n) (Set.Ioi 0) :=
    (integrable_finsetSum _ fun x _ => one_sub_cos_integrable _).div_const _
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only
  rw [← Ex_one_sub_cos, Ex, ← sum_div]; ring

end Halfspace
