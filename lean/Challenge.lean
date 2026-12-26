import Mathlib

/-! Independent statement for comparison by con-leche. -/

namespace Halfspace

open Real

abbrev Cube (n : ℕ) := Fin n → Bool

def sg (b : Bool) : ℝ := if b then 1 else -1

def lin {n : ℕ} (a : Fin n → ℝ) (x : Cube n) : ℝ := ∑ i, a i * sg (x i)

noncomputable def Ex {n : ℕ} (F : Cube n → ℝ) : ℝ := (∑ x, F x) / 2 ^ n

theorem weight_ge_63 (n : ℕ) (a : Fin n → ℝ) (s b : ℝ) (hb : b = 1 ∨ b = -1) :
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    63 / 100 ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2 := sorry

end Halfspace
