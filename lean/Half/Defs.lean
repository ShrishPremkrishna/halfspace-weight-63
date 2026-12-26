import Mathlib

/-! # The cube, linear forms and the degree-one weight -/

namespace Halfspace

open Real Filter Finset

/-- The points of the cube. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- `true` is `1`, `false` is `-1`. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

/-- The scalar product. -/
def dot {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ i, a i * b i

/-- The linear form with coefficients `a`. -/
def lin {n : ℕ} (a : Fin n → ℝ) (x : Cube n) : ℝ := ∑ i, a i * sg (x i)

/-- The mean over the cube. -/
noncomputable def Ex {n : ℕ} (F : Cube n → ℝ) : ℝ := (∑ x, F x) / 2 ^ n

/-- The weight of the sign of `lin a` on degree one. -/
noncomputable def W {n : ℕ} (a : Fin n → ℝ) : ℝ := ∑ i, (Ex fun x => Real.sign (lin a x) * sg (x i)) ^ 2

/-- The distance to the multiples of `π`. -/
noncomputable def dpi (y : ℝ) : ℝ := |y - π * round (y / π)|

/-- The distance of `t a` to the lattice `π ℤ ^ n`. -/
noncomputable def D {n : ℕ} (a : Fin n → ℝ) (t : ℝ) : ℝ := √(∑ i, dpi (t * a i) ^ 2)

/-- `u = ± e_i ± e_j`. -/
def IsPair {n : ℕ} (u : Fin n → ℝ) : Prop :=
  ∃ (i j : Fin n) (s s' : ℝ), i ≠ j ∧ (s = 1 ∨ s = -1) ∧ (s' = 1 ∨ s' = -1) ∧
    u = fun l => (if l = i then s else 0) + (if l = j then s' else 0)

end Halfspace
