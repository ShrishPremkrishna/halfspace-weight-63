import Half.Fourier

/-! # Rounding an integer profile and bounding the product of cosines -/

namespace Halfspace

open Real Finset

variable {n : ℕ}

theorem dpi_le_int (y : ℝ) (z : ℤ) : dpi y ≤ |y - π * z| := by
  have e : ∀ w : ℝ, |y - π * w| = π * |y / π - w| := fun w => by
    rw [← abs_of_pos pi_pos, ← abs_mul, abs_of_pos pi_pos]; congr 1; field_simp
  rw [dpi, e, e]; exact mul_le_mul_of_nonneg_left (round_le _ _) pi_pos.le

theorem dpi_le_abs_self (y : ℝ) : dpi y ≤ |y| := by simpa using dpi_le_int y 0

theorem dpi_eq {y : ℝ} (h : |y| ≤ π / 2) : dpi y = |y| := by
  refine le_antisymm (dpi_le_abs_self y) ?_
  unfold dpi
  generalize round (y / π) = z
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    have h2 : |π * (z : ℝ)| - |y| ≤ |y - π * z| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_of_pos pi_pos] at h2
    nlinarith [pi_pos]

theorem D_sq_eq (a : Fin n → ℝ) (t : ℝ) : D a t ^ 2 = ∑ i, dpi (t * a i) ^ 2 := sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- The product of the cosines is small away from the lattice. -/
theorem abs_prod_cos_le (a : Fin n → ℝ) (t : ℝ) : |∏ i, cos (t * a i)| ≤ exp (-(D a t) ^ 2 / 2) := by
  rw [abs_prod, D_sq_eq, neg_div, sum_div, ← sum_neg_distrib, exp_sum]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [← neg_div]; exact abs_cos_le _

end Halfspace

namespace Halfspace.X

open Real Finset
noncomputable section
variable {n : ℕ}

def kr (k : Fin n → ℤ) : Fin n → ℝ := fun i => (k i : ℝ)

end
end Halfspace.X

namespace Halfspace.Z
open Finset Real MeasureTheory Filter X
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {e : Fin n} {t U : ℝ}

def nearest (a : Fin n → ℝ) (t : ℝ) : Fin n → ℤ := fun i => round (t * a i / π)

def err (a : Fin n → ℝ) (t : ℝ) (k : Fin n → ℤ) := t • a - π • kr k

lemma nearest_sq (a : Fin n → ℝ) (t : ℝ) :
    dot (err a t (nearest a t)) (err a t (nearest a t)) = D a t ^ 2 := by
  rw [D_sq_eq, dot_self_eq]
  exact sum_congr rfl fun i _ => by rw [dpi, sq_abs]; rfl

end
end Halfspace.Z
