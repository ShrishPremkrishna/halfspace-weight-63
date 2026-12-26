import Half.Mixed
import Half.Reduction
import Half.SharpLayers
import Half.SmallBlocks

/-! # Sharper bounds for one or two twos and assembly of the score estimates -/

namespace Halfspace.G
open Real Finset
noncomputable section
variable {k q : ℕ} {w C : ℝ}

def mSq (k : ℕ) := (1-1/((k:ℝ)-1)^2)/2
def oneA (k : ℕ) := tieFirst 1 k ^ 2 * (4+(k:ℝ))*mSq k/k
def oneE (k : ℕ) := tieMass 1 k ^ 2 * mSq k * (((k:ℝ)-2)/k)^2

lemma mSq_pos (hk : 4 ≤ k) : 0 < mSq k := by
  have h : (4:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 < ((k:ℝ)-1)^2 := by nlinarith
  exact div_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr h1)) (by norm_num)

lemma mSq_eq (hk : 4 ≤ k) : (Y.m0 k)^2 = mSq k := sq_sqrt (mSq_pos hk).le

lemma mass_pos (hk : 4 ≤ k) (he : Even k) : 0 < mass k (-2) := by
  have h : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  apply pos_of_mul_pos_right _ (show 0 ≤ (k:ℝ)+2 by positivity)
  rw [mass_flip he]
  exact mul_pos h (Y.pn_pos k)

lemma one_lower (hk : 4 ≤ k) (he : Even k)
    {v : Fin 1 → ℝ} {u : Fin k → ℝ} {b : Fin q → ℝ} (g : Groups v u b) :
    oneA k * meanPart v u + oneE k * (1 - meanPart v u) ≤ tieAbs v u b ^ 2 := by
  have hk' : 0 < k := by omega
  have h4 : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hv : centered v = 0 := by
    ext i; simp [centered, μ, Subsingleton.elim i (0:Fin 1)]
  have hx := g.energy (by decide) hk'
  rw [hv, dot_zero_left] at hx
  have hz : 1 - meanPart v u = dot (centered u) (centered u) + dot b b := by
    unfold meanPart; linarith
  have hd : oneA k * meanPart v u = mass k (-2)^2 * mSq k * δ v u ^ 2 := by
    rw [oneA, meanPart, (tieStatsOne k).2]
    push_cast
    field_simp
  rw [hd, hz, oneE, (tieStatsOne k).1, tieAsLayer]
  have h := layer_flip hk he (centered u) (centered_sum hk' _) b (δ v u)
  have hp := mass_pos hk he
  have ht : 0 ≤ Y.m0 k := sqrt_nonneg _
  have huv := dot_self_nonneg (centered u)
  have hb := dot_self_nonneg b
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h 2)
  rw [mul_pow, mul_pow, mSq_eq hk, sq_sqrt (by positivity)]
  have ha : (((k:ℝ)-2)/k)^2 ≤ 1 := by
    rw [div_pow, div_le_iff₀ (by positivity)]; nlinarith
  have hl := mul_le_mul_of_nonneg_right ha (show 0 ≤ mass k (-2)^2 * mSq k * dot b b by
    have := mSq_pos hk; positivity)
  linarith

theorem one_row (hr : OneRow w k C) : Cap w 1 k C := by
  intro n a
  obtain ⟨hk,he,ha,hb,hc⟩ := hr
  have hk' : 0 < k := by omega
  have h4 : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < oneE k := by
    rw [oneE, (tieStatsOne k).1]
    have := mass_pos hk he
    have := mSq_pos hk
    have h2 : 0 < (k:ℝ)-2 := by linarith
    positivity
  have ha' : oneE k < oneA k := ha
  have hb' : bSq 1 k ≤ oneA k-oneE k := by
    simp only [bSq, Nat.cast_one, mul_one]; exact hb
  have hn : 0 ≤ oneE k*(1-bSq 1 k/(oneA k-oneE k)) :=
    mul_nonneg hp.le (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hb'))
  refine mixed_cap (h := 1) (by decide) (by omega) he (sqrt_nonneg (oneE k*(1-bSq 1 k/(oneA k-oneE k)))) ?_ ?_ a
  · intro q v u b g
    exact mixed_optimize (tie_nonneg v u b) (meanPart_nn v u) hp ha'
      (by unfold bSq; positivity) hb' (off_sq (by decide) hk' v u) (one_lower hk he g)
  · rw [sq_sqrt hn]
    simp only [bSq, Nat.cast_one, mul_one]; exact hc

end
end Halfspace.G

namespace Halfspace.G
open Real Finset
noncomputable section
variable {k q : ℕ} {w C : ℝ}

def twoLoss (k : ℕ) := offMean 2 k - 4*twoMean 2 k/(8+(k:ℝ))
def twoR (k : ℕ) := tieFirst 2 k - |twoLoss k|
def twoL (k : ℕ) := Y.pn k * Y.m0 k / 2
def twoSq (k : ℕ) := min (twoL k ^ 2) (twoR k ^ 2 * (8+(k:ℝ))/(2*k))

lemma twoL_nn (k : ℕ) : 0 ≤ twoL k :=
  div_nonneg (mul_nonneg (Y.pn_pos k).le (sqrt_nonneg _)) (by norm_num)

lemma twoL_sq (hk : 4 ≤ k) :
    twoL k ^ 2 = mSq k * ((k.choose (k/2) : ℝ)/2^(k+1))^2 := by
  rw [twoL, div_pow, mul_pow, mSq_eq hk, Y.pn, pow_succ]
  ring

lemma two_center (hk : 4 ≤ k) (he : Even k)
    {v : Fin 2 → ℝ} {u : Fin k → ℝ} {b : Fin q → ℝ} (g : Groups v u b) :
    twoL k * √(1-meanPart v u) ≤ layer u b (v 0-v 1) 0 / 2 := by
  have hk' : 0 < k := by omega
  have h0 := layer_balanced hk he (centered u) (centered_sum hk' _) b (v 0-v 1)
  rw [layer_center, mul_zero, add_zero]
  refine le_trans ?_ (div_le_div_of_nonneg_right h0 (by norm_num))
  rw [twoL, div_mul_eq_mul_div, mul_assoc]
  have hm : 0 ≤ Y.m0 k := sqrt_nonneg _
  have hp := Y.pn_pos k
  have hE : 1 - meanPart v u = dot (centered v) (centered v) +
      dot (centered u) (centered u) + dot b b := by
    unfold meanPart; linarith [g.energy (by decide) hk']
  have hc : dot (centered v) (centered v) = (v 0-v 1)^2/2 := by
    norm_num [centered, μ, dot, Fin.sum_univ_two]
    ring
  rw [hE,hc]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) hm) hp.le) (by norm_num)
  linarith [sq_nonneg (v 0-v 1)]

lemma two_other (v : Fin 2 → ℝ) (u : Fin k → ℝ) (b : Fin q → ℝ) :
    tieFirst 2 k * |δ v u| ≤ layer u b (v 0+v 1) (-4) / 2 := by
  have h := layer_lower u b (v 0+v 1) (-4)
  have hv : v 0 + v 1 + μ u * (-4) = 2 * δ v u := by
    simp only [δ, μ, Fin.sum_univ_two]
    norm_num; ring
  rw [hv, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  rw [tieStatsTwo]; linarith

lemma two_slope (hk : 4 ≤ k) (he : Even k) (hr : 0 ≤ twoR k) :
    SlopeBound 2 k (√(twoSq k)) := by
  intro q v u b g
  have hk' : 0 < k := by omega
  have hm := meanPart_nn v u
  have hl := twoL_nn k
  have hM : 0 ≤ 1-meanPart v u := by
    unfold meanPart
    linarith [g.energy (by decide) hk', dot_self_nonneg (centered v),
      dot_self_nonneg (centered u),dot_self_nonneg b]
  have h1 : √(twoSq k) ≤ twoL k * √(1-meanPart v u) + twoR k * |δ v u| := by
    rw [sqrt_le_left (by positivity)]
    have hf := mul_le_mul_of_nonneg_right (min_le_left (twoL k ^ 2)
      (twoR k ^ 2 * (8+(k:ℝ))/(2*k))) hM
    have hg := mul_le_mul_of_nonneg_right (min_le_right (twoL k ^ 2)
      (twoR k ^ 2 * (8+(k:ℝ))/(2*k))) hm
    have eq : twoR k ^ 2 * (8+(k:ℝ))/(2*k) * meanPart v u = twoR k ^ 2 * δ v u ^ 2 := by
      rw [meanPart]; norm_num; field_simp
    rw [eq] at hg
    rw [add_sq, mul_pow, sq_sqrt hM, mul_pow, sq_abs, twoSq]
    linarith [show 0 ≤ 2*(twoL k * √(1-meanPart v u))*(twoR k * |δ v u|) by positivity]
  have ha : -|twoLoss k| * |δ v u| ≤ twoLoss k * δ v u := by
    rw [neg_mul, ← abs_mul]; exact neg_abs_le _
  have h2 : offMean 2 k - 2*(2:ℕ)*twoMean 2 k/(4*(2:ℕ)+↑k) = twoLoss k := by
    norm_num [twoLoss]
  rw [h2,tieAsPair]
  refine h1.trans ?_
  rw [twoR, sub_mul]
  linarith [two_center hk he g,two_other v u b]

theorem two_row (hr : TwoRow w k C) : Cap w 2 k C := by
  intro n a
  obtain ⟨hk,he,h0,hc⟩ := hr
  have hn : 0 ≤ twoSq k := by unfold twoSq; positivity
  refine mixed_cap (h := 2) (by decide) (by omega) he (sqrt_nonneg _) (two_slope hk he h0) ?_ a
  rw [sq_sqrt hn, twoSq, twoL_sq hk]
  exact hc

end
end Halfspace.G

namespace Halfspace.G

theorem near : Near (63/100) 1.18 1.84 := by
  rw [show (63:ℝ)/100 = 0.63 by norm_num]
  exact ⟨small630.1, small630.2, fun _ _ hr _ a => flat_cap hr a, fun _ _ _ _ hr _ a => mixed_row hr a⟩

end Halfspace.G

namespace Halfspace.G

theorem sharpen {w S T : ℝ} (hn : Near w S T) : Near630 w S T :=
  ⟨hn, fun _ _ h _ a => one_row h a, fun _ _ h _ a => two_row h a⟩

end Halfspace.G
