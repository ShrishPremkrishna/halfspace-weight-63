import Half.Projection

/-! # A common support test for two pairs -/

namespace Halfspace.G
open Finset Real
noncomputable section
variable {n q : ℕ} {p r t w : ℝ}

/-- Absolute moment with a constant term. -/
def shifted (b : Fin q → ℝ) (s : ℝ) := Ex fun y => |s + lin b y|

lemma shifted_neg (b : Fin q → ℝ) (s : ℝ) : shifted b (-s) = shifted b s := by
  unfold shifted
  rw [← Ex_equiv neg]
  simp only [lin_neg, ← neg_add, abs_neg]

lemma shifted_cons (b : Fin q → ℝ) (s : ℝ) :
    shifted b s = Ex (fun x => |lin (Fin.cons s b : Fin (q+1) → ℝ) x|) := by
  rw [Ex_succ, Ex_div, Ex_add]
  simp only [lin_cons, Fin.cons_zero, Fin.tail_cons, sg, ite_true, Bool.false_eq_true,
    ite_false, mul_one, mul_neg_one]
  change shifted b s = (shifted b s + shifted b (-s)) / 2
  rw [shifted_neg]; ring

lemma shifted_lower (b : Fin q → ℝ) (s : ℝ) :
    √(s^2 + dot b b) / √2 ≤ shifted b s := by
  rw [shifted_cons]
  have h := szarek (Fin.cons s b : Fin (q+1) → ℝ)
  simpa only [dot_succ, Fin.cons_zero, Fin.tail_cons, sq] using h

lemma shifted_abs (b : Fin q → ℝ) (s : ℝ) : |s| ≤ shifted b s := by
  have h := abs_Ex_le (fun y => s + lin b y)
  rwa [Ex_add, Ex_const, mean_lin, add_zero] at h

def pairs (q : ℕ) (p r : ℝ) : Fin (4+q) → ℝ :=
  Fin.append ![p/2,p/2,r/2,r/2] 0

def fstSum (v : Fin (4+q) → ℝ) := front 4 v 0 + front 4 v 1
def sndSum (v : Fin (4+q) → ℝ) := front 4 v 2 + front 4 v 3

lemma fst_head (v : Fin (4+q) → ℝ) : fstSum v = headSum v 2 := by
  rw [fstSum, headSum, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
  simp only [front, entry, dite_eq_left (show 0 < 4 + q by omega), dite_eq_left (show 1 < 4 + q by omega)]
  rfl

lemma both_head (v : Fin (4+q) → ℝ) : fstSum v + sndSum v = headSum v 4 := by
  rw [head_front]
  simp [fstSum, sndSum, Fin.sum_univ_succ, add_assoc]

lemma dot_pairs (v : Fin (4+q) → ℝ) (p r : ℝ) :
    dot (pairs q p r) v = p / 2 * fstSum v + r / 2 * sndSum v := by
  rw [dot_split, pairs, front_append, back_append, dot_zero_left]
  simp [dot, fstSum, sndSum, Fin.sum_univ_succ]
  ring

lemma sums_pairs (q : ℕ) (p r : ℝ) :
    fstSum (pairs q p r) = p ∧ sndSum (pairs q p r) = r := by
  simp [fstSum, sndSum, pairs, front_append]

lemma norm_pairs (q : ℕ) (p r : ℝ) :
    dot (pairs q p r) (pairs q p r) = (p ^ 2 + r ^ 2) / 2 := by
  rw [dot_pairs, (sums_pairs q p r).1, (sums_pairs q p r).2]; ring

lemma lin_pairs (x : Cube 4) (y : Cube q) (p r : ℝ) :
    lin (pairs q p r) (Y.join finSumFinEquiv (x,y)) =
      p / 2 * (sg (x 0) + sg (x 1)) + r / 2 * (sg (x 2) + sg (x 3)) := by
  rw [lin_split, pairs, front_append, back_append, lin_zero, add_zero]
  simp [lin, Fin.sum_univ_succ]
  ring

lemma pairs_order (hr : 2*t ≤ r) (hp : 2*t ≤ p-r) (x : Cube (4+q)) :
    ∃ α, lin (pairs q p r) x = α * lin (pairs q 2 1) x ∧ t ≤ α * (1/2) := by
  obtain ⟨⟨z,y⟩, rfl⟩ := (Y.join (finSumFinEquiv : Fin 4 ⊕ Fin q ≃ _)).surjective x
  rw [lin_pairs, lin_pairs]
  have hs (i j : Fin 4) : sg (z i) + sg (z j) = 2 ∨ sg (z i) + sg (z j) = 0 ∨
      sg (z i) + sg (z j) = -2 := by cases z i <;> cases z j <;> norm_num [sg]
  rcases hs 0 1 with h | h | h <;> rcases hs 2 3 with g | g | g <;> rw [h,g]
  · exact ⟨(p+r)/3, by ring, by linarith⟩
  · exact ⟨p/2, by ring, by linarith⟩
  · exact ⟨p-r, by ring, by linarith⟩
  · exact ⟨r, by ring, by linarith⟩
  · exact ⟨r, by ring, by linarith⟩
  · exact ⟨r, by ring, by linarith⟩
  · exact ⟨p-r, by ring, by linarith⟩
  · exact ⟨p/2, by ring, by linarith⟩
  · exact ⟨(p+r)/3, by ring, by linarith⟩

lemma ex_empty (f : Cube 0 → ℝ) : Ex f = f Fin.elim0 := by
  simp only [Ex, univ_unique, sum_singleton, pow_zero, div_one]
  exact congrArg _ (Subsingleton.elim _ _)

def row (x : Cube 4) : ℝ := sg (x 0) + sg (x 1) + (sg (x 2) + sg (x 3)) / 2

lemma lin_row (x : Cube 4) (y : Cube q) :
    lin (pairs q 2 1) (Y.join finSumFinEquiv (x,y)) = row x := by
  rw [lin_pairs, row]; ring

lemma row_cons (i j k l : Bool) :
    row (Fin.cons i (Fin.cons j (Fin.cons k (Fin.cons l Fin.elim0)))) =
      sg i + sg j + (sg k + sg l) / 2 := by rfl

set_option maxRecDepth 4000 in
lemma row_linear (v : Fin 4 → ℝ) :
    Ex (fun x => Real.sign (row x) * lin v x) = (v 0 + v 1) / 2 + (v 2 + v 3) / 4 := by
  rw [Ex_succ, Ex_succ, Ex_succ, Ex_succ, ex_empty]
  simp only [row_cons]
  norm_num [lin, Fin.sum_univ_succ, sg, Real.sign]
  ring

lemma pairs_linear (v : Fin (4+q) → ℝ) :
    Ex (fun x => Real.sign (lin (pairs q 2 1) x) * lin v x) = fstSum v / 2 + sndSum v / 4 := by
  rw [Y.Ex_join (finSumFinEquiv : Fin 4 ⊕ Fin q ≃ _)]
  simp only [lin_row, lin_split v, Ex_mul_left, Ex_add, Ex_const, mean_lin, add_zero]
  exact row_linear _

lemma pairs_moment (q : ℕ) : Ex (fun x => |lin (pairs q 2 1) x|) = 5 / 4 := by
  have h := pairs_linear (pairs q 2 1)
  simp only [sign_mul_abs', (sums_pairs q 2 1).1, (sums_pairs q 2 1).2] at h
  linarith

lemma shifted_pair (b : Fin q → ℝ) (s r : ℝ) :
    Ex (fun x => |lin (Fin.cons s (Fin.cons r b) : Fin (q+2) → ℝ) x|) =
      (shifted b (s+r) + shifted b (s-r)) / 2 := by
  rw [← shifted_cons, shifted, Ex_succ, Ex_div, Ex_add]
  simp only [lin_cons, Fin.cons_zero, Fin.tail_cons, sg, ite_true, Bool.false_eq_true,
    ite_false, mul_one, mul_neg_one, ← add_assoc, sub_eq_add_neg]
  rfl

lemma row_ties (v : Fin 4 → ℝ) (b : Fin q → ℝ) :
    Ex (fun x => shifted b (lin v x) * (if row x = 0 then 1 else 0)) =
      Ex (fun y => |lin (Fin.cons (v 0-v 1) (Fin.cons (v 2-v 3) b) : Fin (q+2) → ℝ) y|) / 4 := by
  rw [shifted_pair, Ex_succ, Ex_succ, Ex_succ, Ex_succ, ex_empty]
  simp only [row_cons]
  norm_num [lin, Fin.sum_univ_succ, sg]
  ring_nf
  simp only [show -v 0 + v 1 + v 2 - v 3 = -(v 0 - v 1 - v 2 + v 3) by ring,
    show -v 0 + v 1 - v 2 + v 3 = -(v 0 - v 1 + v 2 - v 3) by ring, shifted_neg]
  ring

lemma joint_slope {v : Fin (4+q) → ℝ} (hv : dot v v = 1)
    (h1 : fstSum v = 0) (h2 : sndSum v = 0) :
    0.175 ≤ slope (pairs q 2 1) v := by
  rw [slope, pairs_linear, h1, h2, zero_div, zero_div, zero_add, zero_add,
    Y.Ex_join (finSumFinEquiv : Fin 4 ⊕ Fin q ≃ _)]
  simp only [lin_row, lin_split v, Ex_mul_right]
  let z := front 4 v
  let b := back 4 v
  let c : Fin (q+2) → ℝ := Fin.cons (z 0 - z 1) (Fin.cons (z 2 - z 3) b)
  change 0.175 ≤ Ex (fun x => shifted b (lin z x) * (if row x = 0 then 1 else 0))
  rw [row_ties]
  have hc : 1 ≤ dot c c := by
    rw [dot_split] at hv
    change dot z z + dot b b = 1 at hv
    change z 0 + z 1 = 0 at h1
    change z 2 + z 3 = 0 at h2
    rw [dot_self_eq] at hv
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero] at hv
    change z 0 ^ 2 + (z 1 ^ 2 + (z 2 ^ 2 + z 3 ^ 2)) + dot b b = 1 at hv
    simp only [c, dot_succ, Fin.cons_zero, Fin.tail_cons]
    linarith [sq_nonneg (z 0), sq_nonneg (z 2), congrArg (fun x => x^2) h1, congrArg (fun x => x^2) h2, sq_nonneg (z 1), sq_nonneg (z 3)]
  have hl : 0.7 ≤ √(dot c c) / √2 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_sqrt_of_sq_le
    rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  exact le_trans (by norm_num : (0.175:ℝ) ≤ 0.7/4) (div_le_div_of_nonneg_right
    (hl.trans (szarek c)) (by norm_num))

lemma joint_test {a : Fin (4+q) → ℝ} (ha : Bad w a) (hw : w ≤ 0.64)
    (h1 : fstSum a = p) (h2 : sndSum a = r)
    (hr : 2*t ≤ r) (hp : 2*t ≤ p-r) (ht : 0 ≤ t) (ht2 : t^2 = 1-(p^2+r^2)/2) : False := by
  let z := a - pairs q p r
  have hnorm : dot z z = t ^ 2 := by
    unfold z
    rw [dot_sub_self, dot_comm a (pairs q p r), dot_pairs, norm_pairs, ha.unit, h1, h2, ht2]; ring
  have hn : z ≠ 0 := by
    intro he
    have hh := sub_eq_zero.mp he
    have hf := ha.free (Y.join finSumFinEquiv (![true,false,true,false], fun _ : Fin q => true))
    rw [hh, lin_pairs] at hf
    norm_num [sg] at hf
  have hs := hat_pos hn
  rw [hnorm, sqrt_sq ht] at hs
  let v := hat z
  have hv : dot v v = 1 := hat_self hn
  have he : a = pairs q p r + t • v := by
    have htt : √(dot z z) = t := by rw [hnorm, sqrt_sq ht]
    unfold v hat
    rw [htt, smul_inv_smul₀ hs.ne']
    unfold z; abel
  have hfst : fstSum v = 0 := by
    have hh : fstSum a = fstSum (pairs q p r) + t * fstSum v := by
      rw [he]; simp [fstSum, front]; ring
    rw [(sums_pairs q p r).1, h1] at hh
    exact (mul_eq_zero.mp (show t * fstSum v = 0 by linarith)).resolve_left hs.ne'
  have hsnd : sndSum v = 0 := by
    have hh : sndSum a = sndSum (pairs q p r) + t * sndSum v := by
      rw [he]; simp [sndSum, front]; ring
    rw [(sums_pairs q p r).2, h2] at hh
    exact (mul_eq_zero.mp (show t * sndSum v = 0 by linarith)).resolve_left hs.ne'
  have ho : dot (pairs q 2 1) v = 0 := by rw [dot_pairs, hfst, hsnd]; ring
  have hl := switch_test ha.free hv ho hs (r := 1) (t := 1/2) (by norm_num) (fun x => by
    obtain ⟨α, hz, hu⟩ := pairs_order hr hp x
    exact ⟨α, by rw [he, lin_add, lin_smul, hz], by linarith⟩)
  rw [norm_pairs, pairs_moment] at hl
  have hh : 1.3375 ≤ √(((1:ℝ)^2 * (2^2+1^2)/2 + (1/2)^2) * W a) := by
    linarith [joint_slope hv hfst hsnd]
  have hW : 0 ≤ W a := sum_nonneg fun _ _ => sq_nonneg _
  linarith [(le_sqrt (by norm_num) (by positivity)).mp hh, ha.small]

lemma joint {a : Fin n → ℝ} (ha : Bad w a) (hw : w ≤ 0.64) (hn : 4 ≤ n)
    (h1 : headSum a 2 = p) (h2 : headSum a 4 = p + r)
    (hr : 2*t ≤ r) (hp : 2*t ≤ p-r) (ht : 0 ≤ t) (ht2 : t^2 = 1-(p^2+r^2)/2) : False := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [← fst_head] at h1
  rw [← both_head] at h2
  exact joint_test ha hw h1 (by linarith) hr hp ht ht2

end
end Halfspace.G
