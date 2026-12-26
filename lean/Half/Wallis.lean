import Half.Fourier

/-! # Period folding and Wallis estimates for powers of cosine -/

namespace Halfspace

open Real MeasureTheory Filter Topology

lemma lfold (F : ℝ → ENNReal) : ∫⁻ x, F x = ∑' k : ℤ, ∫⁻ x in Set.Ioc 0 π, F (x + k * π) := by
  have h := (isAddFundamentalDomain_Ioc pi_pos 0).lintegral_eq_tsum'' F
  rw [zero_add] at h
  have hb : Function.Bijective (Set.codRestrict (fun n : ℤ => n • π) (AddSubgroup.zmultiples π) fun n => ⟨n, rfl⟩) :=
    (Equiv.ofInjective (fun n : ℤ => n • π) (zsmul_left_strictMono pi_pos).injective).bijective
  rw [h]
  refine ((Equiv.ofBijective _ hb).tsum_eq fun g : AddSubgroup.zmultiples π => ∫⁻ x in Set.Ioc 0 π, F (g +ᵥ x)).symm.trans ?_
  refine tsum_congr fun k => ?_
  refine lintegral_congr fun x => ?_
  congr 1
  change k • π + x = _
  rw [zsmul_eq_mul, add_comm]

/-- A periodic function times any function. -/
lemma lfold_mul {f : ℝ → ENNReal} (hf : Function.Periodic f π) (mf : Measurable f) {g : ℝ → ENNReal} (mg : Measurable g) :
    ∫⁻ x, f x * g x = ∫⁻ x in Set.Ioc 0 π, f x * ∑' k : ℤ, g (x + k * π) := by
  rw [lfold]
  have : ∀ (k : ℤ) x, f (x + k * π) = f x := fun k x => hf.int_mul k x
  simp only [this]
  rw [← lintegral_tsum fun k => (by fun_prop)]
  simp only [ENNReal.tsum_mul_left]

/-- the sum, with values in `[0, ∞]` -/
noncomputable def isq (x : ℝ) : ENNReal := ∑' k : ℤ, ENNReal.ofReal (1 / (x + k * π) ^ 2)

lemma isq_split (x : ℝ) : isq x = ENNReal.ofReal (1 / 4) * (isq (x / 2) + isq ((x + π) / 2)) := by
  have h : ∀ (y : ℝ) (e : ℝ), y = 2 * e → ENNReal.ofReal (1 / y ^ 2) = ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 / e ^ 2) := fun y e he => by
    rw [← ENNReal.ofReal_mul (by norm_num), he]; congr 1; rw [mul_pow, div_mul_div_comm]; norm_num
  unfold isq
  rw [← (Int.divModEquiv 2).symm.tsum_eq, tsum_prod', ← tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [tsum_fintype, Fin.sum_univ_two, mul_add]
  congr 1 <;> refine h _ _ ?_ <;> simp [Int.divModEquiv] <;> ring

lemma inv_sin_sq_le {x : ℝ} (h0 : 0 < x) (h1 : x ≤ π / 2) : 1 / sin x ^ 2 ≤ 1 / x ^ 2 + 1 := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  rw [div_add_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : x * cos x ≤ sin x := by
    rcases h1.eq_or_lt with h | h
    · rw [h, cos_pi_div_two]; simp
    · have h3 := (lt_tan h0 h).le
      have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, h⟩
      rwa [tan_eq_sin_div_cos, le_div_iff₀ hc] at h3
  have hc : 0 ≤ cos x := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  have := sin_sq_add_cos_sq x
  nlinarith

lemma inv_sin_sq_le_isq {x : ℝ} (hx : x ∈ Set.Ioo 0 π) (m : ℕ) : ENNReal.ofReal (1 / sin x ^ 2) ≤ isq x + ENNReal.ofReal ((1 / 2) ^ m) := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero]
    have h : ∀ (y : ℝ) (k : ℤ), 0 < y → y ≤ π / 2 → sin y ^ 2 = sin x ^ 2 → y ^ 2 = (x + k * π) ^ 2 → ENNReal.ofReal (1 / sin x ^ 2) ≤ isq x + ENNReal.ofReal 1 :=
      fun y k h0 h1 h2 h3 => by
        rw [← h2]
        refine (ENNReal.ofReal_le_ofReal (inv_sin_sq_le h0 h1)).trans ?_
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, h3]
        gcongr
        exact le_tsum (f := fun k : ℤ => ENNReal.ofReal (1 / (x + k * π) ^ 2)) k
    rcases le_total x (π / 2) with h1 | h1
    · exact h x 0 hx.1 h1 rfl (by simp)
    · exact h (π - x) (-1) (by linarith [hx.2]) (by linarith) (by rw [sin_pi_sub]) (by push_cast; ring)
  | succ m ih =>
    have hs : 0 < sin (x / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, pi_pos])
    have hc : 0 < cos (x / 2) := cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
    have h1 := ih (x := x / 2) ⟨by linarith [hx.1], by linarith [hx.2, pi_pos]⟩
    have h2 := ih (x := (x + π) / 2) ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
    have e : 1 / sin x ^ 2 = 1 / 4 * (1 / sin (x / 2) ^ 2 + 1 / sin ((x + π) / 2) ^ 2) := by
      rw [show (x + π) / 2 = x / 2 + π / 2 by ring, sin_add_pi_div_two, show sin x = 2 * sin (x / 2) * cos (x / 2) by rw [← sin_two_mul]; congr 1; ring]
      have := sin_sq_add_cos_sq (x / 2)
      field_simp; linear_combination -4 * this
    rw [e, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity), isq_split]
    refine (mul_le_mul_right (add_le_add h1 h2) _).trans (le_of_eq ?_)
    rw [show ((1 : ℝ) / 2) ^ (m + 1) = 1 / 4 * ((1 / 2) ^ m + (1 / 2) ^ m) by ring, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    ring

theorem inv_sin_sq_le_tsum {x : ℝ} (hx : x ∈ Set.Ioo 0 π) : ENNReal.ofReal (1 / sin x ^ 2) ≤ isq x := by
  have h : Tendsto (fun m : ℕ => isq x + ENNReal.ofReal ((1 / 2) ^ m)) atTop (𝓝 (isq x + ENNReal.ofReal 0)) :=
    ((ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))).const_add _
  rw [ENNReal.ofReal_zero, add_zero] at h
  exact ge_of_tendsto' h fun m => inv_sin_sq_le_isq hx m

end Halfspace

namespace Halfspace

open Real MeasureTheory Filter Topology

/-- The mean of `|cos x| ^ n`. -/
noncomputable def pm (n : ℝ) : ℝ := (1 / π) * ∫ x in (0 : ℝ)..π, |cos x| ^ n

section
variable {n : ℝ}

lemma cos_rpow_cont (hn : 0 ≤ n) : Continuous fun x => |cos x| ^ n := by
  exact continuous_cos.abs.rpow_const fun _ => Or.inr hn

lemma cos_rpow_nonneg (x : ℝ) : 0 ≤ |cos x| ^ n := rpow_nonneg (abs_nonneg _) _

lemma cos_rpow_le_one (hn : 0 ≤ n) (x : ℝ) : |cos x| ^ n ≤ 1 := rpow_le_one (abs_nonneg _) (abs_cos_le_one x) hn

lemma pm_nonneg : 0 ≤ pm n := mul_nonneg (by positivity) (intervalIntegral.integral_nonneg pi_pos.le fun _ _ => cos_rpow_nonneg _)

lemma pm_anti {m n : ℝ} (hm : 0 < m) (h : m ≤ n) : pm n ≤ pm m := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on pi_pos.le ((cos_rpow_cont (hm.le.trans h)).intervalIntegrable _ _) ((cos_rpow_cont hm.le).intervalIntegrable _ _) fun x _ => ?_
  rcases (abs_nonneg (cos x)).eq_or_lt with h0 | h0
  · rw [← h0, zero_rpow hm.ne', zero_rpow (hm.trans_le h).ne']
  · exact rpow_le_rpow_of_exponent_ge h0 (abs_cos_le_one x) h

/-- `1 - |cos x| ^ n ≤ n sin² x` for `n ≥ 1`. -/
lemma one_sub_cos_rpow_le (hn : 1 ≤ n) (x : ℝ) : 1 - |cos x| ^ n ≤ n * sin x ^ 2 := by
  have h1 : |cos x| ^ (2 * n) ≤ |cos x| ^ n := by
    rcases (abs_nonneg (cos x)).eq_or_lt with h0 | h0
    · rw [← h0, zero_rpow (by linarith), zero_rpow (by linarith)]
    · exact rpow_le_rpow_of_exponent_ge h0 (abs_cos_le_one x) (by linarith)
  have h2 : 1 + n * (-(sin x ^ 2)) ≤ (1 + -(sin x ^ 2)) ^ n := one_add_mul_self_le_rpow_one_add (by nlinarith [sin_sq_le_one x]) hn
  have h3 : (1 + -(sin x ^ 2)) ^ n = |cos x| ^ (2 * n) := by
    rw [rpow_mul (abs_nonneg _), rpow_two, sq_abs, cos_sq']; congr 1
  rw [h3] at h2; linarith

lemma one_sub_cos_rpow_integrable (hn : 1 ≤ n) : IntegrableOn (fun x => (1 - |cos x| ^ n) / x ^ 2) (Set.Ioi 0) := by
  have := cos_rpow_cont (n := n) (by linarith)
  refine div_sq_integrable (C := n) (by fun_prop) (fun x => ?_) fun x => ?_ <;>
    rw [abs_of_nonneg (by linarith [cos_rpow_le_one (n := n) (by linarith) x])]
  · linarith [cos_rpow_nonneg (n := n) x]
  · refine (one_sub_cos_rpow_le hn x).trans ?_
    have : sin x ^ 2 ≤ x ^ 2 := by rw [← sq_abs, ← sq_abs x]; have := abs_sin_le_abs (x := x); gcongr
    gcongr

lemma hasDerivAt_cos_rpow (hn : 1 < n) (x : ℝ) : HasDerivAt (fun x => |cos x| ^ n) (-(n * |cos x| ^ (n - 2) * cos x * sin x)) x :=
  ((hasDerivAt_abs_rpow (cos x) hn).comp x (hasDerivAt_cos x)).congr_deriv (by ring)

lemma cos_rpow_sub_two (hn : 1 < n) (x : ℝ) : |cos x| ^ (n - 2) * cos x * cos x = |cos x| ^ n := by
  rcases eq_or_ne (cos x) 0 with h | h
  · rw [h, abs_zero, zero_rpow (by linarith : n ≠ 0)]; ring
  · have h0 : 0 < |cos x| := abs_pos.2 h
    rw [mul_assoc, ← sq, ← sq_abs, ← rpow_two, ← rpow_add h0]; congr 1; ring

/-- By parts against the cotangent. -/
lemma int_cos_div_sin (hn : 1 < n) :
    IntegrableOn (fun x => (1 - |cos x| ^ n) / sin x ^ 2) (Set.Ioc 0 π) ∧ ∫ x in Set.Ioc 0 π, (1 - |cos x| ^ n) / sin x ^ 2 = n * (π * pm n) := by
  have hc := cos_rpow_cont (n := n) (by linarith)
  have hs : ∀ x ∈ Set.Ioo 0 π, 0 < sin x := fun x hx => sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have h1 : ∀ x, 0 ≤ 1 - |cos x| ^ n := fun x => by linarith [cos_rpow_le_one (n := n) (by linarith) x]
  have hi : IntegrableOn (fun x => (1 - |cos x| ^ n) / sin x ^ 2) (Set.Ioc 0 π) := by
    refine Integrable.mono' (g := fun _ => n) (integrableOn_const (by simp)) (((continuous_const.sub hc).measurable.div (continuous_sin.pow 2).measurable).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [norm_eq_abs, abs_of_nonneg (div_nonneg (h1 x) (sq_nonneg _))]
    exact div_le_of_le_mul₀ (sq_nonneg _) (by linarith) (one_sub_cos_rpow_le hn.le x)
  refine ⟨hi, ?_⟩
  have hd : ∀ x ∈ Set.Ioo 0 π, HasDerivAt (fun x => -(cos x / sin x * (1 - |cos x| ^ n))) ((1 - |cos x| ^ n) / sin x ^ 2 - n * |cos x| ^ n) x := fun x hx => by
    have h := ((((hasDerivAt_cos x).div (hasDerivAt_sin x) (hs x hx).ne').mul ((hasDerivAt_cos_rpow hn x).const_sub 1))).neg
    refine h.congr_deriv ?_
    have h2 := hs x hx
    have h3 := sin_sq_add_cos_sq x
    have h4 := cos_rpow_sub_two hn x
    simp only [Pi.div_apply]
    rw [← h4]
    field_simp
    linear_combination (1 - |cos x| ^ (n - 2) * cos x * cos x) * h3
  have hb : ∀ x ∈ Set.Ioo 0 π, ‖-(cos x / sin x * (1 - |cos x| ^ n))‖ ≤ n * sin x := fun x hx => by
    have h2 := hs x hx
    rw [norm_neg, norm_eq_abs, abs_mul, abs_div, abs_of_pos h2, abs_of_nonneg (h1 x), div_mul_eq_mul_div, div_le_iff₀ h2]
    calc _ ≤ 1 * (n * sin x ^ 2) := mul_le_mul (abs_cos_le_one x) (one_sub_cos_rpow_le hn.le x) (h1 x) zero_le_one
      _ = _ := by ring
  have hl : ∀ y : ℝ, sin y = 0 → ∀ s : Set ℝ, Set.Ioo 0 π ∈ 𝓝[s] y → Tendsto (fun x => -(cos x / sin x * (1 - |cos x| ^ n))) (𝓝[s] y) (𝓝 0) := fun y hy s hs' => by
    refine squeeze_zero_norm' (a := fun x => n * sin x) (by filter_upwards [hs'] with x hx using hb x hx) ?_
    have : Tendsto (fun x => n * sin x) (𝓝 y) (𝓝 (n * sin y)) := (continuous_const.mul continuous_sin).tendsto y
    rw [hy, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hi' : IntervalIntegrable (fun x => (1 - |cos x| ^ n) / sin x ^ 2) volume 0 π := (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).2 hi
  have hj : IntervalIntegrable (fun x => n * |cos x| ^ n) volume 0 π := (continuous_const.mul hc).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto pi_pos hd (hi'.sub hj)
    (hl 0 sin_zero _ (Ioo_mem_nhdsGT pi_pos)) (hl π sin_pi _ (Ioo_mem_nhdsLT pi_pos))
  rw [intervalIntegral.integral_sub hi' hj, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le pi_pos.le, sub_zero] at h
  rw [pm]; field_simp; linarith

/-- The integral without smoothing. -/
theorem int_cos_rpow (hn : 1 < n) : n * pm n ≤ (2 / π) * ∫ x in Set.Ioi (0 : ℝ), (1 - |cos x| ^ n) / x ^ 2 := by
  have hc := cos_rpow_cont (n := n) (by linarith)
  have h1 : ∀ x, 0 ≤ 1 - |cos x| ^ n := fun x => by linarith [cos_rpow_le_one (n := n) (by linarith) x]
  have hi := one_sub_cos_rpow_integrable hn.le
  set G : ℝ → ℝ := fun x => (1 - |cos x| ^ n) / x ^ 2 with hG
  have e : ∀ x, G |x| = G x := fun x => by simp only [hG, cos_abs, sq_abs]
  have hiR : Integrable G := by
    have h3 : IntegrableOn G (Set.Iic 0) := by
      rw [integrableOn_Iic_iff_integrableOn_Iio]
      have h4 := IntegrableOn.comp_neg_Iio (c := (0 : ℝ)) (f := G) (by rwa [neg_zero])
      exact h4.congr_fun (fun x _ => by simp only [hG, cos_neg, neg_sq]) measurableSet_Iio
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact h3.union hi
  have h2 := integral_comp_abs (f := G)
  simp only [e] at h2
  obtain ⟨j1, j2⟩ := int_cos_div_sin hn
  have G0 : ∀ x, 0 ≤ G x := fun x => div_nonneg (h1 x) (sq_nonneg _)
  have key : ENNReal.ofReal (n * (π * pm n)) ≤ ENNReal.ofReal (∫ x, G x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hiR (Eventually.of_forall G0), ← j2,
      ofReal_integral_eq_lintegral_ofReal j1 (Eventually.of_forall fun x => div_nonneg (h1 x) (sq_nonneg _))]
    have e1 : ∀ x, ENNReal.ofReal (G x) = ENNReal.ofReal (1 - |cos x| ^ n) * ENNReal.ofReal (1 / x ^ 2) := fun x => by
      rw [← ENNReal.ofReal_mul (h1 x), mul_one_div]
    simp only [e1]
    rw [lfold_mul (fun x => by rw [cos_add_pi, abs_neg]) (by fun_prop) (by fun_prop)]
    rw [← restrict_Ioo_eq_restrict_Ioc]
    refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
    rw [← mul_one_div, ENNReal.ofReal_mul (h1 x)]
    gcongr
    exact inv_sin_sq_le_tsum hx
  rw [ENNReal.ofReal_le_ofReal_iff (integral_nonneg G0), h2] at key
  have := pi_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ this]; linarith

end

end Halfspace

namespace Halfspace

open Real MeasureTheory Filter Topology

lemma cos_rpow_add_two {n : ℝ} (hn : 0 < n) (x : ℝ) : |cos x| ^ (n + 2) = |cos x| ^ n * cos x ^ 2 := by
  rw [rpow_add' (abs_nonneg _) (by linarith), rpow_two, sq_abs]

/-- The recurrence. -/
theorem pm_rec {n : ℝ} (hn : 1 < n) : (n + 2) * pm (n + 2) = (n + 1) * pm n := by
  have c1 := cos_rpow_cont (n := n) (by linarith)
  have c2 := cos_rpow_cont (n := n + 2) (by linarith)
  have hd : ∀ x ∈ Set.uIcc 0 π, HasDerivAt (fun x => sin x * (cos x * |cos x| ^ n)) ((n + 2) * |cos x| ^ (n + 2) - (n + 1) * |cos x| ^ n) x := fun x _ => by
    refine ((hasDerivAt_sin x).mul ((hasDerivAt_cos x).mul (hasDerivAt_cos_rpow hn x))).congr_deriv ?_
    have h1 := cos_rpow_sub_two hn x
    have h2 := sin_sq_add_cos_sq x
    rw [cos_rpow_add_two (by linarith)]
    simp only [Pi.mul_apply]
    linear_combination (-n * sin x ^ 2) * h1 - (n + 1) * |cos x| ^ n * h2
  have i1 : IntervalIntegrable (fun x => (n + 2) * |cos x| ^ (n + 2)) volume 0 π := (continuous_const.mul c2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => (n + 1) * |cos x| ^ n) volume 0 π := (continuous_const.mul c1).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simp only [sin_pi, sin_zero, zero_mul, sub_zero] at h
  unfold pm
  linear_combination (1 / π) * h

lemma pm_two : pm 2 = 1 / 2 := by
  have : ∫ x in (0 : ℝ)..π, |cos x| ^ (2 : ℝ) = π / 2 := by
    simp only [rpow_two, sq_abs]; rw [integral_cos_sq]; simp
  rw [pm, this]; field_simp

lemma pm_three : pm 3 = 4 / (3 * π) := by
  have e : ∀ x, |cos x| ^ (3 : ℝ) = |cos x| ^ 3 := fun x => by exact_mod_cast rpow_natCast |cos x| 3
  have hc : ∀ a b : ℝ, IntervalIntegrable (fun x => |cos x| ^ 3) volume a b := fun a b => (continuous_cos.abs.pow 3).intervalIntegrable _ _
  have hp := pi_pos
  have h1 : ∫ x in (0 : ℝ)..(π / 2), |cos x| ^ 3 = 2 / 3 := by
    rw [intervalIntegral.integral_congr (g := fun x => cos x ^ 3) fun x hx => ?_, integral_cos_pow_three]
    · simp; norm_num
    · rw [Set.uIcc_of_le (by linarith)] at hx
      simp only [abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1]) hx.2)]
  have h2 : ∫ x in (π / 2)..π, |cos x| ^ 3 = 2 / 3 := by
    rw [intervalIntegral.integral_congr (g := fun x => -(cos x ^ 3)) fun x hx => ?_, intervalIntegral.integral_neg, integral_cos_pow_three]
    · simp; norm_num
    · rw [Set.uIcc_of_le (by linarith)] at hx
      simp only [abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2]))]; ring
  rw [pm]
  simp only [e]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 (π / 2)) (hc _ _), h1, h2]
  field_simp; norm_num

/-- Wallis at integers. -/
lemma pm_wallis (m : ℕ) : ((m : ℝ) + 3) * (pm (m + 2) * pm (m + 3)) = 2 / π := by
  induction m with
  | zero => simp only [Nat.cast_zero, zero_add]; rw [pm_two, pm_three]; field_simp; norm_num
  | succ m ih =>
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h := pm_rec (n := (m : ℝ) + 2) (by linarith)
    rw [← ih]; push_cast
    rw [show (m : ℝ) + 1 + 2 = m + 3 by ring, show (m : ℝ) + 1 + 3 = m + 2 + 2 by ring]
    linear_combination pm (m + 3) * h

lemma pm_low {t : ℝ} (ht : 1 < t) : 2 / π / (t + 4) ≤ pm t ^ 2 := by
  set m := ⌈t⌉₊
  have h1 : t ≤ m := Nat.le_ceil t
  have h2 : (m : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
  have a1 : pm (m + 2) ≤ pm t := pm_anti (by linarith) (by linarith)
  have a2 : pm (m + 3) ≤ pm t := pm_anti (by linarith) (by linarith)
  have h0 : 0 ≤ pm t := pm_nonneg
  have h3 := mul_le_mul a1 a2 pm_nonneg h0
  rw [div_le_iff₀ (by linarith), ← pm_wallis m]
  calc _ ≤ ((m : ℝ) + 3) * (pm t * pm t) := by gcongr
    _ ≤ (t + 4) * (pm t * pm t) := mul_le_mul_of_nonneg_right (by linarith) (mul_self_nonneg _)
    _ = _ := by ring

/-- The rational function that bounds `(2 / π) / pm t ^ 2`. -/
noncomputable def Rw (t : ℝ) : ℝ := t + 1 / 2 + 1 / (8 * (t + 1 / 2))

lemma Rw_step {t : ℝ} (ht : 0 < t) : ((t + 1) / (t + 2)) ^ 2 * Rw (t + 2) ≤ Rw t := by
  have e : Rw t - ((t + 1) / (t + 2)) ^ 2 * Rw (t + 2) = 9 / (16 * (t + 1 / 2) * (t + 5 / 2) * (t + 2) ^ 2) := by
    unfold Rw
    rw [show t + 2 + 1 / 2 = t + 5 / 2 by ring]
    field_simp; ring
  have : 0 ≤ 9 / (16 * (t + 1 / 2) * (t + 5 / 2) * (t + 2) ^ 2) := by positivity
  linarith

lemma pm_rec_sq {t : ℝ} (ht : 1 < t) : pm (t + 2) ^ 2 = ((t + 1) / (t + 2)) ^ 2 * pm t ^ 2 := by
  have h := pm_rec ht
  have h2 : pm (t + 2) = (t + 1) / (t + 2) * pm t := by field_simp; linarith
  rw [h2]; ring

theorem Rw_pm {t : ℝ} (ht : 1 < t) : 2 / π ≤ Rw t * pm t ^ 2 := by
  have h1 : ∀ k : ℕ, Rw (t + 2 * k) * pm (t + 2 * k) ^ 2 ≤ Rw t * pm t ^ 2 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine le_trans ?_ ih
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      rw [show t + 2 * ((k : ℝ) + 1) = t + 2 * k + 2 by ring, pm_rec_sq (by linarith)]
      have := mul_le_mul_of_nonneg_right (Rw_step (t := t + 2 * k) (by linarith)) (sq_nonneg (pm (t + 2 * k)))
      linarith
  have h2 : ∀ k : ℕ, 2 / π * (1 - 4 / (k + 1)) ≤ Rw t * pm t ^ 2 := fun k => by
    refine le_trans ?_ (h1 k)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h3 := pm_low (t := t + 2 * k) (by linarith)
    have hR : t + 2 * k ≤ Rw (t + 2 * k) := by
      have : 0 ≤ 1 / (8 * (t + 2 * k + 1 / 2)) := by positivity
      unfold Rw; linarith
    calc _ ≤ 2 / π * ((t + 2 * k) / (t + 2 * k + 4)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [show (t + 2 * k) / (t + 2 * k + 4) = 1 - 4 / (t + 2 * k + 4) by field_simp; ring]
          gcongr <;> linarith
      _ = (t + 2 * k) * (2 / π / (t + 2 * k + 4)) := by ring
      _ ≤ _ := mul_le_mul hR h3 (by positivity) (le_trans (by linarith) hR)
  have h3 : Tendsto (fun k : ℕ => 2 / π * (1 - 4 / ((k : ℝ) + 1))) atTop (𝓝 (2 / π * (1 - 0))) := by
    refine (tendsto_const_nhds.sub ?_).const_mul _
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
    simpa [div_eq_mul_inv] using this
  rw [sub_zero, mul_one] at h3
  exact le_of_tendsto' h3 h2

end Halfspace
