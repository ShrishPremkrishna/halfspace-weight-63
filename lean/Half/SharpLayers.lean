import Half.Matching

/-! # An auxiliary flip and the decomposition of the two smallest mixed cases -/

namespace Halfspace.G
open Real Finset
noncomputable section
variable {k q : ℕ}

def layer (u : Fin k → ℝ) (b : Fin q → ℝ) (c r : ℝ) :=
  Ex fun y => if total y = r then shifted b (c + lin u y) else 0

def mass (k : ℕ) (r : ℝ) := Ex fun y : Cube k => if total y = r then (1:ℝ) else 0

lemma total_neg (x : Cube k) : total (neg x) = -total x := lin_neg _ _

lemma mass_neg (k : ℕ) (r : ℝ) : mass k (-r) = mass k r := by
  unfold mass; rw [← Ex_equiv neg]; simp only [total_neg, neg_inj]

lemma layer_neg (u : Fin k → ℝ) (b : Fin q → ℝ) (c r : ℝ) :
    layer u b (-c) (-r) = layer u b c r := by
  unfold layer
  rw [← Ex_equiv neg]
  simp only [total_neg, neg_inj, lin_neg, ← neg_add, shifted_neg]

lemma centered_lin (u : Fin k → ℝ) (y : Cube k) :
    lin (centered u) y = lin u y - μ u * total y := by
  simp only [lin, centered, total, sub_mul, sum_sub_distrib, mul_sum, one_mul]

lemma layer_center (u : Fin k → ℝ) (b : Fin q → ℝ) (c r : ℝ) :
    layer u b c r = layer (centered u) b (c + μ u * r) r := by
  apply Ex_congr; intro x
  rw [centered_lin]
  split
  · rename_i hx; rw [hx]; ring_nf
  · rfl

lemma layer_balanced (hk : 4 ≤ k) (he : Even k) (u : Fin k → ℝ) (hu : ∑ i, u i = 0)
    (b : Fin q → ℝ) (c : ℝ) :
    Y.pn k * (Y.m0 k * √(dot u u + (c^2 + dot b b))) ≤ layer u b c 0 := by
  let b' : Fin (q+1) → ℝ := Fin.cons c b
  have hb : dot b' b' = c^2 + dot b b := by
    simp [b', dot_succ, sq]
  have hf := mul_le_mul_of_nonneg_left (Y.form_lower hk he hu b') (Y.pn_pos k).le
  rw [hb,Y.E] at hf
  simp only [Y.form] at hf
  rw [← Y.on_slice he (fun x => Ex fun y => |lin u x + lin b' y|)] at hf
  have h0 (x : Cube k) :
      (if lin (fun _ => 1) x = 0 then Ex fun y => |lin u x + lin b' y| else 0) =
      ((if total x = 0 then shifted b (c + lin u x) else 0) +
       (if total x = 0 then shifted b (-c + lin u x) else 0)) / 2 := by
    unfold total
    split
    · rw [Ex_succ, Ex_div, Ex_add]
      simp only [b', lin_cons, Fin.cons_zero, Fin.tail_cons, sg, ite_true,
        Bool.false_eq_true, ite_false, mul_one, mul_neg_one, ← add_assoc,
        add_comm (lin u x) c, add_comm (lin u x) (-c), shifted]
    · ring
  rw [Ex_congr h0, Ex_div, Ex_add] at hf
  have hn := layer_neg u b c 0
  rw [neg_zero] at hn
  change _ ≤ (layer u b c 0 + layer u b (-c) 0) / 2 at hf
  linarith

lemma layer_lower (u : Fin k → ℝ) (b : Fin q → ℝ) (c r : ℝ) :
    mass k r * |c + μ u * r| ≤ layer u b c r := by
  have eq : layer u b c r = Ex fun x => if total x = r then
      Y.Matching.avg (fun σ => shifted b (c + lin u (shuffle σ x))) else 0 := by
    unfold layer
    rw [← ex_shuffle]
    refine Ex_congr fun x => ?_
    simp only [shuffled_total]
    split <;> simp [Y.Matching.avg_const]
  rw [eq, mass, ← Ex_mul_right]
  refine Ex_mono fun x => ?_
  split
  · rename_i hx
    rw [one_mul, ← hx, ← avg_lin]
    conv_lhs => rw [← Y.Matching.avg_const (n := k) c, ← Y.Matching.avg_add]
    unfold Y.Matching.avg
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < Fintype.card (Y.Matching.Perm k))]
    gcongr
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => shifted_abs _ _)
  · simp

end
end Halfspace.G

namespace Halfspace.G
open Real Finset
noncomputable section
variable {k q : ℕ}

lemma flip_sum (F : Cube k → ℝ) :
    Ex (fun x => if total x = 0 then
      ∑ i, (1 + sg (x i)) * F (fl i x) else 0) =
      ((k:ℝ)+2) * Ex (fun x => if total x = -2 then F x else 0) := by
  have one (i : Fin k) :
      Ex (fun x => if total x = 0 then (1 + sg (x i)) * F (fl i x) else 0) =
        Ex (fun x => (1 - sg (x i)) * (if total x = -2 then F x else 0)) := by
    rw [← Ex_equiv (fl i)]
    apply Ex_congr
    intro x
    have hinv : fl i (fl i x) = x := (fl i).left_inv x
    have ht : total (fl i x) = total x - 2*sg (x i) := by
      rw [total, lin_fl, total, one_mul]
    rw [hinv, ht, sg_fl, ite_eq_left rfl]
    cases e : x i
    · have h : total x - 2*(-1) = 0 ↔ total x = -2 := by constructor <;> intro <;> linarith
      simp only [sg, Bool.false_eq_true, ite_false, h]
      split <;> ring
    · simp [sg]
  have aux (x : Cube k) :
      (if total x = 0 then ∑ i, (1 + sg (x i)) * F (fl i x) else 0) =
      ∑ i, if total x = 0 then (1 + sg (x i)) * F (fl i x) else 0 := by
    by_cases h : total x = 0 <;> simp [h]
  rw [Ex_congr aux, Ex_sum]
  simp only [one]
  rw [← Ex_sum, ← Ex_mul_left]
  refine Ex_congr fun x => ?_
  rw [← sum_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hx : (∑ i, sg (x i)) = total x := by simp [total, lin]
  rw [hx]; split
  · rename_i h; rw [h]; ring
  · simp

lemma mass_flip (he : Even k) :
    ((k:ℝ)+2)*mass k (-2) = k * Y.pn k := by
  have h := flip_sum (fun _ : Cube k => (1:ℝ))
  have h0 (x : Cube k) : (∑ i, (1 + sg (x i)) * 1) = (k:ℝ) + total x := by
    simp [total, lin, sum_add_distrib]
  simp only [h0] at h
  rw [← show Ex (fun x : Cube k => if total x = 0 then (k:ℝ) + total x else 0) =
      ((k:ℝ)+2)*mass k (-2) from h]
  unfold total
  rw [Y.on_slice he (fun x => (k:ℝ) + lin (fun _ => 1) x)]
  have heq (x : Y.Slice k) : lin (fun _ => 1) x.val = 0 := (Y.block_zero he _).mpr x.property
  simp only [heq, add_zero, sum_const, card_univ, nsmul_eq_mul]
  have hh := Y.slice_pos k
  field_simp

lemma flip_jensen (hk : 0 < k) (u : Fin k → ℝ) (hu : ∑ i, u i = 0)
    (b : Fin q → ℝ) (c : ℝ) (x : Cube k) (hx : total x = 0) :
    k * shifted b (c + lin ((((k:ℝ)-2)/k) • u) x) ≤
      ∑ i, (1 + sg (x i)) * shifted b (c + lin u (fl i x)) := by
  unfold shifted
  simp only [← Ex_mul_left, ← Ex_sum]
  refine Ex_mono fun y => ?_
  have hs : (∑ i, sg (x i)) = 0 := by simpa [total,lin] using hx
  have eq : (∑ i, (1 + sg (x i)) * (c + lin u (fl i x) + lin b y)) =
      k * (c + lin ((((k:ℝ)-2)/k) • u) x + lin b y) := by
    have step (i : Fin k) :
        (1 + sg (x i)) * (c + lin u (fl i x) + lin b y) =
        (1 + sg (x i)) * (c + lin u x + lin b y) - 2*u i - 2*(u i * sg (x i)) := by
      rw [lin_fl]; cases e : x i <;> simp [sg]; ring
    simp only [step, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hs, hu, lin_smul]
    change _ - _ - 2*lin u x = _
    field_simp; ring
  have ab := congrArg abs eq
  rw [abs_mul (k:ℝ), abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)] at ab
  rw [← ab]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  refine sum_congr rfl fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 + sg (x i) by cases x i <;> norm_num [sg])]

end
end Halfspace.G

namespace Halfspace.G
open Real Finset
noncomputable section
variable {k q : ℕ}

lemma layer_flip (hk : 4 ≤ k) (he : Even k) (u : Fin k → ℝ) (hu : ∑ i, u i = 0)
    (b : Fin q → ℝ) (c : ℝ) :
    let l := ((k:ℝ)-2)/k
    mass k (-2) * (Y.m0 k * √(l^2 * dot u u + (c^2 + dot b b))) ≤ layer u b c (-2) := by
  let l := ((k:ℝ)-2)/k
  have heq : dot (l • u) (l • u) = l^2 * dot u u := by
    rw [dot_smul_left, dot_smul_right]; ring
  have h := layer_balanced hk he (l • u) (by simp [← mul_sum, hu]) b c
  rw [heq] at h
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+2 by positivity)
  rw [← mul_assoc, mass_flip he, mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)).trans ?_
  unfold layer
  rw [← flip_sum (fun x => shifted b (c + lin u x)), ← Ex_mul_left]
  refine Ex_mono fun x => ?_
  split
  · exact flip_jensen (by omega) u hu b c x (by assumption)
  · simp

lemma tieAsLayer (v : Fin 1 → ℝ) (u : Fin k → ℝ) (b : Fin q → ℝ) :
    tieAbs v u b = layer (centered u) b (δ v u) (-2) := by
  have hs (x : Cube 1) :
      (Ex fun y => if value x y = 0 then shifted b (lin v x + lin u y) else 0) =
        layer u b (lin v x) (-(2*total x)) := by
    unfold layer value
    exact Ex_congr fun y => by simp only [show 2 * total x + total y = 0 ↔ total y = -(2*total x) by constructor <;> intro <;> linarith]
  rw [tieAbs, Ex_congr hs, Ex_succ, ex_empty]
  have hn := layer_neg u b (v 0) (-2)
  rw [neg_neg] at hn
  simp only [total, lin, Fin.sum_univ_one, Fin.cons_zero, sg, ite_true, Bool.false_eq_true,
    ite_false, mul_one, mul_neg_one, neg_neg, hn, add_self_div_two]
  rw [layer_center]
  have hv : μ v = v 0 := by simp [μ]
  rw [δ, hv, show v 0 + μ u * (-2) = v 0 - 2 * μ u by ring]

lemma tieStatsOne (k : ℕ) :
    tieMass 1 k = mass k (-2) ∧ tieFirst 1 k = mass k (-2) := by
  have h (x : Cube 1) :
      (Ex fun y : Cube k => if value x y = 0 then (1:ℝ) else 0) =
        mass k (-(2*total x)) := by
    unfold mass value
    exact Ex_congr fun y => by simp only [show 2 * total x + total y = 0 ↔ total y = -(2*total x) by constructor <;> intro <;> linarith]
  have ha (x : Cube 1) : |total x| = 1 := by
    simp [total,lin]; cases x 0 <;> norm_num [sg]
  rw [tieMass, tieFirst, block_formula, block_formula]
  simp only [ha, h, and_self]
  rw [Ex_succ, ex_empty]
  have hn := mass_neg k (-2)
  rw [neg_neg] at hn
  simp only [total, lin, Fin.sum_univ_one, Fin.cons_zero, sg, ite_true, Bool.false_eq_true,
    ite_false, mul_one, mul_neg_one, neg_neg, hn, add_self_div_two]

lemma ex_two (f : Cube 2 → ℝ) :
    Ex f = ((f ![true,true]+f ![false,true])/2+(f ![true,false]+f ![false,false])/2)/2 := by
  rw [Ex_succ, Ex_succ, ex_empty]
  rfl

lemma tieAsPair (v : Fin 2 → ℝ) (u : Fin k → ℝ) (b : Fin q → ℝ) :
    tieAbs v u b = (layer u b (v 0 - v 1) 0 + layer u b (v 0 + v 1) (-4))/2 := by
  have hs (x : Cube 2) :
      (Ex fun y => if value x y = 0 then shifted b (lin v x + lin u y) else 0) =
        layer u b (lin v x) (-(2*total x)) := by
    unfold layer value
    exact Ex_congr fun y => by simp only [show 2 * total x + total y = 0 ↔ total y = -(2*total x) by constructor <;> intro <;> linarith]
  rw [tieAbs, Ex_congr hs, ex_two]
  have han := layer_neg u b (v 0 + v 1) (-4)
  have hbn := layer_neg u b (v 0 - v 1) 0
  rw [neg_neg, neg_add, ← sub_eq_add_neg] at han
  rw [neg_zero, show -(v 0-v 1) = -v 0+v 1 by ring] at hbn
  norm_num [total, lin, Fin.sum_univ_two, sg, han, hbn, ← sub_eq_add_neg]
  linarith

lemma tieStatsTwo (k : ℕ) : tieFirst 2 k = mass k (-4) := by
  have h (x : Cube 2) :
      (Ex fun y : Cube k => if value x y = 0 then |total x| else 0) =
        |total x| * mass k (-(2*total x)) := by
    rw [mass, ← Ex_mul_left]
    unfold value
    refine Ex_congr fun y => ?_
    simp only [show 2 * total x + total y = 0 ↔ total y = -(2*total x) by constructor <;> intro <;> linarith, mul_ite, mul_one, mul_zero]
  rw [tieFirst, block_formula, Ex_congr h, ex_two]
  have hn := mass_neg k (-4)
  rw [neg_neg] at hn
  norm_num [total, lin, Fin.sum_univ_two, sg, hn]

end
end Halfspace.G
