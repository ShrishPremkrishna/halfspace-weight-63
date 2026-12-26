import Half.Permutations

/-! # Reduction from affine halfspaces to sorted unit vectors -/

namespace Halfspace.G
open Real Finset Y.Matching
variable {n pad : ℕ} {w : ℝ}

lemma sort_weight (v : Fin n → ℝ) (σ : Perm n) :
    W (fun i => v (σ i)) = W v := by
  rw [W, W, ← Equiv.sum_comp σ (fun i => (Ex fun x => Real.sign (lin v x) * sg (x i)) ^ 2)]
  refine sum_congr rfl fun i _ => ?_
  rw [← Ex_equiv (shuffle σ) (fun x => Real.sign (lin v x) * sg (x (σ i)))]
  simp only [shuffled_lin, shuffle_apply, Equiv.symm_apply_apply]

lemma pad_weight (v : Fin n → ℝ) (pad : ℕ) :
    W (Fin.append v (0 : Fin pad → ℝ)) = W v := by
  rw [Y.W_join (finSumFinEquiv : Fin n ⊕ Fin pad ≃ _)]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left,
    Fin.append_right, Pi.zero_apply]
  change Y.blockWeight (fun x y => Real.sign (lin v x + lin (0 : Fin pad → ℝ) y)) = W v
  simp [Y.blockWeight, lin_zero, Ex_mul_left, Y.Ex_coordinate, W]

lemma pad_free (v : Fin n → ℝ) (pad : ℕ) (hf : ∀ x, lin v x ≠ 0) :
    ∀ x, lin (Fin.append v (0 : Fin pad → ℝ)) x ≠ 0 := by
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (Y.join (finSumFinEquiv : Fin n ⊕ Fin pad ≃ _)).surjective z
  rw [lin_split, front_append, back_append, lin_zero, add_zero]
  exact hf x

lemma normalize_bad (hw : w ≤ 0.64) (v : Fin n → ℝ) (hf : ∀ x, lin v x ≠ 0)
    (hs : W v < w) : ∃ a : Fin n → ℝ, Bad w a := by
  have hv : v ≠ 0 := by
    intro h
    have hh := hf (fun _ => true)
    simp [h] at hh
  let b := fun i => |hat v i|
  let σ := Tuple.sortDesc b
  let a := fun i => b (σ i)
  have hn : dot a a = 1 := by
    simp only [dot_self_eq, a, b, sq_abs]
    rw [Equiv.sum_comp σ (fun i => hat v i ^ 2), ← dot_self_eq, hat_self hv]
  have hp := inv_pos.mpr (hat_pos hv)
  have hne (x) : lin (hat v) x ≠ 0 := by
    rw [hat, lin_smul]; exact mul_ne_zero hp.ne' (hf x)
  have h1 : W a < w := by
    rw [show W a = W b from sort_weight b σ, show W b = W (hat v) from (X.reflect _).1,
      hat, W_smul v hp]
    exact hs
  have hm := (W_ge_abs a ((dot_self_eq a).symm.trans hn)).trans_lt h1
  refine ⟨a, Tuple.antitone_sortDesc b, fun i => abs_nonneg _, hn, fun x => ?_, h1, ?_, hm⟩
  · rw [show lin a x = lin b (shuffle σ x) from (shuffled_lin σ x b).symm]
    exact (X.reflect _).2 hne _
  · intro i
    exact ((le_abs_self _).trans (abs_le_first a i)).trans (by nlinarith)

theorem reduce : Reduction := by
  intro w pad hw hfar n a s b hb f
  obtain ⟨t,ht,he⟩ := Y.remove_ties a s b hb
  have hf : f = fun x => Real.sign (lin a x - t) := funext he
  rw [hf, ← W_cons]
  let v : Fin (n+1) → ℝ := Fin.cons (-t) a
  have hv : ∀ x, lin v x ≠ 0 := by
    intro x
    rw [show v = Fin.cons (-t) a from rfl, Y.prepend]
    cases x 0
    · have hh := ht (neg (Fin.tail x))
      rw [lin_neg] at hh
      simp only [sg, Bool.false_eq_true, ite_false]
      intro hx; apply hh; linarith
    · have hh := ht (Fin.tail x)
      simp only [sg, ite_true]
      intro hx; apply hh; linarith
  by_contra! hs
  obtain ⟨a',ha'⟩ := normalize_bad hw _ (pad_free v pad hv) (by rw [pad_weight]; exact hs)
  exact hfar a' (by omega) ha'

end Halfspace.G
