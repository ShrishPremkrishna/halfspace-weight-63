import Half.DistanceReplay
import Half.MeshA
import Half.MeshB
import Half.ScoreReplay
import Half.Tree

/-! # Apply the verified score, mesh and distance tables -/

namespace Halfspace.G.Cert

lemma weights_ok (idx : ℕ) : MeshOK (weights idx) ∧ ∀ p ∈ weights idx, p.1 ≤ 40 := by
  have bound (row : Row) (h : row.all (fun p => decide (p.1 ≤ 40)) = true) :
      ∀ p ∈ row, p.1 ≤ 40 := by simpa using h
  unfold weights
  split_ifs
  · exact ⟨mesh0,bound _ (by decide +kernel)⟩
  · exact ⟨mesh1,bound _ (by decide +kernel)⟩
  · exact ⟨mesh2,bound _ (by decide +kernel)⟩
  · exact ⟨mesh3,bound _ (by decide +kernel)⟩

lemma valid630 (h : Near630 (63/100) 1.18 1.84) : Valid (rule630 table630) := by
  refine ⟨by decide,?_,?_,⟨caps630,?_,table630_ok⟩,weights_ok⟩
  · intro n a hn ha
    have hh := h.pair a hn (by simpa [weight,rule630] using ha)
    norm_num [coord,Q,rule630] at hh ⊢
    exact hh
  · intro n a hn ha
    have hh := h.four a hn (by simpa [weight,rule630] using ha)
    norm_num [coord,Q,rule630] at hh ⊢
    exact hh
  · simpa [weight,rule630] using score630 h

end Halfspace.G.Cert
