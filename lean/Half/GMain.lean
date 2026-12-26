import Half.Certificate
import Half.Near
import Half.TreeRoot

/-! # The unconditional bound for affine halfspaces -/

namespace Halfspace

theorem G.far630 (h : G.Near630 (63/100) 1.18 1.84) : G.Far (63/100) 64 := by
  intro n a hn ha
  exact G.Cert.root630.far (G.Cert.valid630 h) a hn (by simpa [G.Cert.weight,G.Cert.rule630] using ha)

/-- Every affine halfspace, with either fixed sign on ties. -/
theorem weight_ge_63 (n : ℕ) (a : Fin n → ℝ) (s b : ℝ) (hb : b = 1 ∨ b = -1) :
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    63 / 100 ≤ (Ex f) ^ 2 + ∑ i, (Ex fun x => f x * sg (x i)) ^ 2 :=
  G.reduce (63/100) 64 (by norm_num) (G.far630 (G.sharpen G.near)) n a s b hb

end Halfspace
