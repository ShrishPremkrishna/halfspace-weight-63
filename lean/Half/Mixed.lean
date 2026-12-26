import Half.TieLevels

/-! # Optimize the transverse direction for blocks of twos and ones -/

namespace Halfspace.G
open Real Finset
noncomputable section
variable {h k q : ℕ} {A B E z O T : ℝ}

lemma mixed_nonneg (ht : 0 ≤ T) (hz : 0 ≤ z) (hab : B ≤ A) (ho : O^2 = B*z)
    (hl : A*z ≤ T^2) : 0 ≤ O + T := by
  have hh : -O ≤ T := le_of_sq_le_sq (by rw [neg_sq,ho]; exact (mul_le_mul_of_nonneg_right hab hz).trans hl) ht
  linarith

lemma mixed_optimize (ht : 0 ≤ T) (hz : 0 ≤ z) (he : 0 < E) (ha : E < A)
    (hb : 0 ≤ B) (hab : B ≤ A-E) (ho : O^2 = B*z) (hl : A*z + E*(1-z) ≤ T^2) :
    √(E*(1-B/(A-E))) ≤ O + T := by
  let u := B/(A-E)
  have hu : 0 ≤ u := div_nonneg hb (by linarith)
  have hu' : u ≤ 1 := (div_le_one (by linarith)).mpr hab
  have hf : u * (A-E) = B := div_mul_cancel₀ _ (by linarith)
  have hx : O^2 ≤ u*(T^2-E) := by
    rw [ho, ← hf, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hu
  have h0 := mixed_nonneg ht hz hab ho (by linarith : (A-E)*z ≤ T^2)
  rw [sqrt_le_left h0]
  change E*(1-u) ≤ _
  rcases hu.eq_or_lt with hu | hu
  · rw [← hu, zero_mul] at hx
    rw [← hu, zero_mul] at hf
    have ho' : O = 0 := by nlinarith
    rw [ho',zero_add,← hu]
    linarith [mul_nonneg (sub_nonneg.mpr ha.le) hz]
  apply le_of_mul_le_mul_left _ hu
  linarith [sq_nonneg (u*T+O), mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hx)]

def meanPart (v : Fin h → ℝ) (u : Fin k → ℝ) := δ v u ^ 2 * h * k / (4*(h:ℝ)+k)
def aSq (h k : ℕ) := tieFirst h k ^ 2 * (4*(h:ℝ)+k) / (2*h*k)
def bSq (h k : ℕ) := ((4*(h:ℝ)+k)*offMean h k - 2*h*twoMean h k)^2 / ((4*(h:ℝ)+k)*h*k)

lemma meanPart_nn (v : Fin h → ℝ) (u : Fin k → ℝ) : 0 ≤ meanPart v u := by
  unfold meanPart; positivity

lemma first_sq (hh : 0 < h) (hk : 0 < k) (v : Fin h → ℝ) (u : Fin k → ℝ) :
    (tieFirst h k * |δ v u| / √2)^2 = aSq h k * meanPart v u := by
  rw [div_pow, mul_pow, sq_abs, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold aSq meanPart
  field_simp

lemma off_sq (hh : 0 < h) (hk : 0 < k) (v : Fin h → ℝ) (u : Fin k → ℝ) :
    ((offMean h k - 2*h*twoMean h k/(4*(h:ℝ)+k))*δ v u)^2 = bSq h k * meanPart v u := by
  unfold bSq meanPart
  field_simp

lemma tie_nonneg (v : Fin h → ℝ) (u : Fin k → ℝ) (b : Fin q → ℝ) : 0 ≤ tieAbs v u b :=
  Ex_nonneg fun _ => Ex_nonneg fun _ => by
    split
    · exact Ex_nonneg fun _ => abs_nonneg _
    · exact le_rfl

end
end Halfspace.G

namespace Halfspace.G
open Real Finset
noncomputable section
variable {h k q : ℕ} {w E C : ℝ}

lemma tie_lower (hh : 0 < h) (hk : 0 < k)
    (ht : E ≤ tieMass h k ^ 2 / 2)
    (h2 : E ≤ ((k*tieMass h k - 2*tieFirst h k)/(2*(k:ℝ)-2))^2)
    (h1 : h = 1 ∨ E ≤ ((h*tieMass h k - tieFirst h k)/(2*(h:ℝ)-2))^2)
    {v : Fin h → ℝ} {u : Fin k → ℝ} {b : Fin q → ℝ} (g : Groups v u b) :
    aSq h k * meanPart v u + E*(1-meanPart v u) ≤ tieAbs v u b ^ 2 := by
  have he : 1-meanPart v u = dot (centered v) (centered v) + dot (centered u) (centered u) + dot b b := by
    unfold meanPart; linarith [g.energy hh hk]
  refine le_trans ?_ (tie_sq v u b)
  rw [first_sq hh hk, he, mul_add, mul_add, ← add_assoc, ← add_assoc]
  have h0 : E * dot (centered v) (centered v) ≤
      ((h*tieMass h k - tieFirst h k)*lengthC v/(2*h-2))^2 := by
    rcases h1 with rfl | hi
    · have z : centered v = 0 := by
        ext i
        simp [centered, μ, Subsingleton.elim i (0:Fin 1)]
      rw [z,dot_zero_left,mul_zero]
      exact sq_nonneg _
    rw [mul_div_right_comm, mul_pow, lengthC_sq]
    exact mul_le_mul_of_nonneg_right hi (dot_self_nonneg _)
  have h3 : E * dot (centered u) (centered u) ≤
      ((k*tieMass h k - 2*tieFirst h k)*lengthC u/(2*k-2))^2 := by
    rw [mul_div_right_comm, mul_pow, lengthC_sq]
    exact mul_le_mul_of_nonneg_right h2 (dot_self_nonneg _)
  have h4 : E * dot b b ≤ (tieMass h k * √(dot b b)/√2)^2 := by
    rw [mul_div_right_comm, mul_pow, sq_sqrt (dot_self_nonneg _), div_pow,
      sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right ht (dot_self_nonneg _)
  linarith

lemma slope_zero (hh : 0 < h) (hk : 0 < k) (hb : bSq h k ≤ aSq h k) :
    SlopeBound h k 0 := by
  intro q v u b _
  refine mixed_nonneg (tie_nonneg v u b) (meanPart_nn v u) hb (off_sq hh hk v u) ?_
  rw [← first_sq hh hk]
  refine le_trans ?_ (tie_sq v u b)
  exact ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right
    (sq_nonneg _))).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem mixed_row (hr : MixedRow w h k C E) : Cap w h k C := by
  intro n a
  obtain ⟨hh,hk,he,hr⟩ := hr
  have hk' : 0 < k := by omega
  rcases hr with ⟨_,hb,hc⟩ | ⟨hp,ht,h2,h1,ha,hb,hc⟩
  · exact mixed_cap hh hk he le_rfl (slope_zero hh hk' hb) (by rw [zero_pow (by decide : 2 ≠ 0)]; exact hc) a
  have ha' : E < aSq h k := ha
  have hb' : bSq h k ≤ aSq h k-E := hb
  have hn : 0 ≤ E*(1-bSq h k/(aSq h k-E)) :=
    mul_nonneg hp.le (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hb'))
  refine mixed_cap hh hk he (sqrt_nonneg _) ?_ (by rw [sq_sqrt hn]; exact hc) a
  intro q v u b g
  exact mixed_optimize (tie_nonneg v u b) (meanPart_nn v u) hp ha'
    (by unfold bSq; positivity) hb' (off_sq hh hk' v u) (tie_lower hh hk' ht h2 h1 g)

end
end Halfspace.G
