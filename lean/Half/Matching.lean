import Half.Permutations

/-! # Uniform partial matchings and their expected energy -/

namespace Halfspace.G
open Real Finset
noncomputable section
variable {h k q : ℕ}

def mixed (h k q : ℕ) : Fin (h+k+q) → ℝ :=
  Fin.append (Fin.append (fun _ : Fin h => (2:ℝ)) (fun _ : Fin k => (1:ℝ))) 0

def triple (x : Cube h) (y : Cube k) (z : Cube q) : Cube (h+k+q) :=
  Y.join finSumFinEquiv (Y.join finSumFinEquiv (x,y),z)

lemma triple_mean (f : Cube (h+k+q) → ℝ) :
    Ex f = Ex fun x => Ex fun y => Ex fun z => f (triple (h := h) (k := k) (q := q) x y z) := by
  rw [Y.Ex_join (finSumFinEquiv : Fin (h+k) ⊕ Fin q ≃ _),
    Y.Ex_join (finSumFinEquiv : Fin h ⊕ Fin k ≃ _)]
  rfl

lemma lin_triple (a : Fin (h+k+q) → ℝ) (x : Cube h) (y : Cube k) (z : Cube q) :
    lin a (triple x y z) = lin (front h (front (h+k) a)) x +
      lin (back h (front (h+k) a)) y + lin (back (h+k) a) z := by
  rw [triple, lin_split, lin_split]

lemma lin_mixed (x : Cube h) (y : Cube k) (z : Cube q) :
    lin (mixed h k q) (triple x y z) = value x y := by
  rw [lin_triple, mixed, front_append, front_append, back_append, back_append, lin_zero, add_zero,
    show (fun _ : Fin h => (2:ℝ)) = (2:ℝ) • (fun _ => 1) by ext; simp, lin_smul]
  rfl

lemma dot_mixed (a : Fin (h+k+q) → ℝ) :
    dot (mixed h k q) a = 2 * (∑ i, front h (front (h+k) a) i) +
      ∑ j, back h (front (h+k) a) j := by
  rw [dot_split, mixed, front_append, back_append, dot_zero_left, add_zero,
    dot_split, front_append, back_append]
  simp [dot, mul_sum]

lemma mixed_norm (h k q : ℕ) : dot (mixed h k q) (mixed h k q) = ((4*h+k : ℕ) : ℝ) := by
  rw [dot_mixed, mixed, front_append, front_append, back_append]
  simp; ring

lemma score_mixed (a : Fin (h+k+q) → ℝ) : score a h k = dot a (mixed h k q) := by
  have hh : headSum a h = ∑ i, front h (front (h+k) a) i := by
    rw [headSum, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => by simp [entry, front, show i.val < h+k+q by omega]; rfl
  have hs : ∑ i, front (h+k) a i = (∑ i, front h (front (h+k) a) i) +
      ∑ j, back h (front (h+k) a) j := by
    rw [← Equiv.sum_comp (finSumFinEquiv : Fin h ⊕ Fin k ≃ _), Fintype.sum_sum_type]
    rfl
  rw [score, dot_comm, dot_mixed, hh, head_front, hs]; ring

lemma total_exists {n i : ℕ} (hi : i ≤ n) : ∃ x : Cube n, total x = 2*(i:ℝ)-n := by
  have he := card_plus n i
  obtain ⟨x,hx⟩ := card_pos.mp (he.symm ▸ Nat.choose_pos hi :
    0 < #{x : Cube n | #{j | x j = true} = i})
  exact ⟨x, by rw [total, lin_one, (mem_filter.mp hx).2]⟩

lemma mixed_zero (hk : 2 ≤ k) (he : Even k) : ∃ x, lin (mixed h k q) x = 0 := by
  obtain ⟨x,hx⟩ := total_exists (Nat.div_le_self h 2)
  obtain ⟨y,hy⟩ := total_exists (show k/2 + h%2 ≤ k by omega)
  refine ⟨triple x y (fun _ => true), ?_⟩
  rw [lin_mixed, value, hx, hy]
  have hh : 2*((h/2:ℕ):ℝ) + (h%2:ℕ) = h := by exact_mod_cast (show 2*(h/2)+h%2=h by omega)
  have hh' : 2*((k/2:ℕ):ℝ) = k := by exact_mod_cast Nat.mul_div_cancel' he.two_dvd
  rw [Nat.cast_add]; linarith

lemma mixed_mean (h k q : ℕ) : Ex (fun x => |lin (mixed h k q) x|) = twoMean h k := by
  rw [triple_mean (h := h) (k := k), twoMean, block_formula]
  simp only [lin_mixed, Ex_const]

lemma slope_formula (hh : 0 < h) (hk : 0 < k)
    {v : Fin h → ℝ} {u : Fin k → ℝ} {b : Fin q → ℝ} (g : Groups v u b) :
    Ex (fun x => Ex fun y => Real.sign (value x y) * (lin v x + lin u y)) =
      (offMean h k - 2*h*twoMean h k/(4*(h:ℝ)+k)) * δ v u := by
  rw [← ex_shuffle₂, offMean, twoMean, block_formula, block_formula]
  simp only [avg_off hh hk g, Ex_mul_right, Ex_sub, Ex_mul_left]
  ring

lemma mixed_slope (hh : 0 < h) (hk : 0 < k) {Y : ℝ} (hy : SlopeBound h k Y)
    (a : Fin (h+k+q) → ℝ) (hn : dot a a = 1) (ho : dot (mixed h k q) a = 0) :
    Y ≤ slope (mixed h k q) a := by
  let v := front h (front (h+k) a)
  let u := back h (front (h+k) a)
  let b := back (h+k) a
  have g : Groups v u b := by
    rw [dot_split, dot_split (k := h)] at hn
    rw [dot_mixed] at ho
    exact ⟨hn, ho⟩
  have hl := hy v u b g
  rw [← slope_formula hh hk g, tieAbs] at hl
  rw [slope, triple_mean (h := h) (k := k), triple_mean (h := h) (k := k) (q := q)
    (fun x => |lin a x| * (if lin (mixed h k q) x = 0 then 1 else 0))]
  simp only [lin_mixed, lin_triple a, Ex_mul_left, Ex_mul_right, Ex_add, mean_lin, Ex_const, add_zero]
  refine hl.trans_eq (congrArg₂ (· + ·) rfl (Ex_congr fun x => Ex_congr fun y => ?_))
  split_ifs <;> simp [shifted, v, u, b]

theorem mixed_cap {w C Y : ℝ} {h k : ℕ} (hh : 0 < h) (hk : 2 ≤ k) (he : Even k)
    (hy : 0 ≤ Y) (hY : SlopeBound h k Y) (hc : Crossing w (4*h+k) (twoMean h k) (Y^2) C) :
    Cap w h k C := by
  intro n a hn ha
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hm : 0 ≤ twoMean h k := by rw [← mixed_mean h k q]; exact Ex_nonneg fun _ => abs_nonneg _
  rw [score_mixed]
  refine (score_test ha.unit ha.free ha.small (mixed_norm h k q) (by positivity) (mixed_zero hk he)
    hc.1 (mixed_slope hh (by omega) hY) ?_).le
  rw [mixed_mean]
  exact crossing_sqrt hm hy (by omega) hc

end
end Halfspace.G

namespace Halfspace.G
open Real Finset Y.Matching
noncomputable section
variable {n m l : ℕ}

lemma shuffle_eq {x y : Cube n} (ht : total x = total y) :
    ∃ σ, shuffle σ x = y := by
  let X : Fin n → Prop := fun i => x i = true
  let Y : Fin n → Prop := fun i => y i = true
  have h : Fintype.card {i // Y i} = Fintype.card {i // X i} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [total, lin_one] at ht
    unfold X Y
    exact_mod_cast (show (#{i | y i = true} : ℝ) = #{i | x i = true} by linarith)
  have h' : Fintype.card {i // ¬Y i} = Fintype.card {i // ¬X i} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h]
  let e := Fintype.equivOfCardEq h
  let e' := Fintype.equivOfCardEq h'
  let g := (Equiv.sumCompl Y).symm.trans ((Equiv.sumCongr e e').trans (Equiv.sumCompl X))
  refine ⟨g.symm, funext fun i => ?_⟩
  obtain ⟨z, rfl⟩ := (Equiv.sumCompl Y).surjective i
  rw [shuffle_apply, Equiv.symm_symm, show g ((Equiv.sumCompl Y) z) =
    (Equiv.sumCompl X) (Equiv.sumCongr e e' z) by simp [g]]
  cases z with
  | inl j => exact (e j).property.trans j.property.symm
  | inr j =>
    change x (e' j).val = y j.val
    have h1 : x (e' j).val ≠ true := (e' j).property
    have h2 : y j.val ≠ true := j.property
    simp at h1 h2
    rw [h1, h2]

lemma same_avg {x y : Cube n} (ht : total x = total y) (F : Cube n → ℝ) :
    avg (fun σ => F (shuffle σ x)) = avg (fun σ => F (shuffle σ y)) := by
  obtain ⟨p,rfl⟩ := shuffle_eq ht
  exact (avg_perm p (fun σ => F (shuffle σ x))).symm

lemma avg_cross (v : Fin n → ℝ) (hv : ∑ i, v i = 0) {i j : Fin n} (hij : i ≠ j) :
    ((n:ℝ)-1) * avg (fun σ => v (σ i) * v (σ j)) = -μ (fun i => v i ^ 2) := by
  let G (j : Fin n) := avg (fun σ => v (σ i) * v (σ j))
  have hh (k : Fin n) : G k = G j + (if k = i then G i - G j else 0) := by
    by_cases hk : k = i
    · simp [hk]
    rw [ite_eq_right hk, add_zero]
    unfold G
    rw [← avg_perm (Equiv.swap j k) (fun σ => v (σ i) * v (σ j))]
    simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij (Ne.symm hk)]
  have hs : ∑ k, G k = 0 := by
    unfold G
    rw [← avg_sum]
    simp only [← mul_sum, Equiv.sum_comp, hv, mul_zero, avg_const]
  have hd : G i = μ (fun i => v i ^ 2) := by
    unfold G; simp only [← sq]; exact avg_coord (fun k => v k ^ 2) i
  rw [sum_congr rfl (fun k _ => hh k), sum_add_distrib] at hs
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ,
    ite_true, hd] at hs
  change ((n:ℝ)-1) * G j = _
  linarith

lemma avg_difference (v : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    avg (fun σ => (v (σ i) - v (σ j)) ^ 2) =
      2 * dot (centered v) (centered v) / ((n:ℝ)-1) := by
  have hn : 1 < n := by omega
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  let z := centered v
  have he (σ : Perm n) : v (σ i) - v (σ j) = z (σ i) - z (σ j) := by simp [z,centered]
  have h0 := avg_cross z (centered_sum (by omega) v) hij
  have h1 := avg_coord (fun i => z i ^ 2) i
  have h2 := avg_coord (fun i => z i ^ 2) j
  have hm := sum_mu (by omega : 0 < n) (fun i => z i ^ 2)
  rw [eq_div_iff (by linarith : (n:ℝ)-1 ≠ 0)]
  simp only [he, sub_sq, mul_assoc, avg_add, avg_sub, avg_mul, h1, h2]
  change _ = 2 * dot z z
  rw [dot_self_eq]
  linarith

def contrast (m : ℕ) {l : ℕ} (v : Fin (m+m+l) → ℝ) : Fin m → ℝ :=
  front m (front (m+m) v) - back m (front (m+m) v)

lemma contrast_bound (v : Fin (m+m+l) → ℝ) :
    dot (contrast m v) (contrast m v) ≤ 2 * dot (centered v) (centered v) := by
  let z := centered v
  let c := front m (front (m+m) z)
  let d := back m (front (m+m) z)
  have he : contrast m v = c - d := by
    ext i; simp [contrast, c, d, z, front, back, centered]
  rw [he, dot_sub_self, dot_split (centered v), dot_split (front (m+m) (centered v))]
  have h := dot_self_nonneg (c+d)
  rw [dot_add_self] at h
  change _ ≤ 2 * (dot c c + dot d d + dot (back (m+m) z) (back (m+m) z))
  linarith [dot_self_nonneg (back (m+m) z)]

lemma contrast_mean (v : Fin (m+m+l) → ℝ) :
    avg (fun σ : Perm (m+m+l) =>
      dot (contrast m (v ∘ σ)) (contrast m (v ∘ σ))) =
      m * (2 * dot (centered v) (centered v) / ((↑(m+m+l:ℕ):ℝ)-1)) := by
  simp only [dot_self_eq (contrast m _), avg_sum]
  refine (sum_congr rfl (g := fun _ => 2 * dot (centered v) (centered v) / ((↑(m+m+l:ℕ):ℝ)-1)) ?_).trans (by simp)
  intro i _
  apply avg_difference v (i := Fin.castAdd l (Fin.castAdd m i))
    (j := Fin.castAdd l (Fin.natAdd m i))
  intro hh
  have h := congrArg Fin.val hh
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h
  omega

lemma match_repr (x : Cube n) :
    ∃ m l : ℕ, ∃ c : Bool, n = m+m+l ∧ total x = l * sg c := by
  let k := #{i | x i = true}
  have hk : k ≤ n := by simpa [k] using card_le_univ (univ.filter fun i => x i = true)
  rw [total, lin_one]
  rcases le_total (2*k) n with h | h
  · refine ⟨k,n-2*k,false,by omega,?_⟩
    rw [Nat.cast_sub h]; unfold k; norm_num [sg]
  · refine ⟨n-k,2*k-n,true,by omega,?_⟩
    rw [Nat.cast_sub h]; unfold k; norm_num [sg]

lemma triple_lin (v : Fin (m+m+l) → ℝ) (z : Cube m) (c : Bool) :
    lin v (triple z (neg z) (fun _ => c)) =
      lin (back (m+m) v) (fun _ => c) + lin (contrast m v) z := by
  rw [lin_triple, lin_neg, contrast, lin_sub]; ring

lemma triple_total (z : Cube m) (c : Bool) :
    total (triple z (neg z) (fun _ : Fin l => c)) = l * sg c := by
  rw [total, triple_lin]
  simp [contrast, front, back, lin]

end
end Halfspace.G

namespace Halfspace.G
open Real Finset Y.Matching
noncomputable section
variable {n m l : ℕ}

def lengthC (v : Fin n → ℝ) := √(dot (centered v) (centered v))

lemma lengthC_sq (v : Fin n → ℝ) : lengthC v ^ 2 = dot (centered v) (centered v) :=
  sq_sqrt (dot_self_nonneg _)

lemma lengthC_nonneg (v : Fin n → ℝ) : 0 ≤ lengthC v := sqrt_nonneg _

lemma lengthC_perm (v : Fin n → ℝ) (σ : Perm n) :
    dot (centered (v ∘ σ)) (centered (v ∘ σ)) = dot (centered v) (centered v) := by
  have h : μ (v ∘ σ) = μ v := by simp [μ, Equiv.sum_comp σ v]
  have he : centered (v ∘ σ) = centered v ∘ σ := by ext; simp [centered,h]
  rw [he, dot_self_eq, dot_self_eq]
  exact Equiv.sum_comp σ (fun i => centered v i ^ 2)

lemma contrast_root (v : Fin (m+m+l) → ℝ) :
    2*m * lengthC v / (√2 * ((↑(m+m+l:ℕ):ℝ)-1)) ≤
      avg (fun σ : Perm (m+m+l) =>
        √(dot (contrast m (v ∘ σ)) (contrast m (v ∘ σ)))) := by
  have hb (σ : Perm (m+m+l)) :
      √(dot (contrast m (v ∘ σ)) (contrast m (v ∘ σ))) ≤ √2 * lengthC v := by
    rw [lengthC, ← sqrt_mul (by norm_num)]
    exact sqrt_le_sqrt ((contrast_bound (v ∘ σ)).trans_eq (by rw [lengthC_perm]))
  have hh := avg_mono (fun σ : Perm (m+m+l) => mul_le_mul_of_nonneg_left (hb σ)
    (sqrt_nonneg (dot (contrast m (v ∘ σ)) (contrast m (v ∘ σ)))))
  simp only [mul_self_sqrt (dot_self_nonneg _), avg_mul', contrast_mean, ← lengthC_sq] at hh
  rcases (lengthC_nonneg v).eq_or_lt with h | h
  · rw [← h, mul_zero, zero_div]
    exact (avg_const (n := m+m+l) (0:ℝ)).symm.le.trans (avg_mono fun _ => sqrt_nonneg _)
  apply le_of_mul_le_mul_right _ (show 0 < √2 * lengthC v by positivity)
  refine le_trans (le_of_eq ?_) hh
  rw [← div_div, div_mul_eq_mul_div, ← mul_div_assoc]
  congr 1
  field_simp

structure Matching (v : Fin n → ℝ) (x : Cube n) (m : ℕ) (c : Perm n → ℝ)
    (D : Perm n → Fin m → ℝ) : Prop where
  law : ∀ F : ℝ → ℝ, avg (fun σ => F (lin v (shuffle σ x))) =
    avg (fun σ => Ex fun y => F (c σ + lin (D σ) y))
  first : avg c = μ v * total x
  energy : (n - |total x|) * lengthC v / (√2 * ((n:ℝ)-1)) ≤
    avg (fun σ => √(dot (D σ) (D σ)))

lemma matching (v : Fin n → ℝ) (x : Cube n) :
    ∃ m c D, Matching v x m c D := by
  obtain ⟨m,l,u,rfl,hu⟩ := match_repr x
  let c := fun σ : Perm (m+m+l) => lin (back (m+m) (v ∘ σ)) (fun _ => u)
  let D := fun σ : Perm (m+m+l) => contrast m (v ∘ σ)
  have he (F : ℝ → ℝ) : avg (fun σ => F (lin v (shuffle σ x))) =
      avg (fun σ => Ex fun y => F (c σ + lin (D σ) y)) := by
    rw [← ex_avg, ← Ex_const (n := m) (avg _)]
    refine Ex_congr fun y => ?_
    rw [same_avg (hu.trans (triple_total y u).symm) (fun z => F (lin v z))]
    simp only [shuffled_lin, triple_lin]
    rfl
  refine ⟨m, c, D, he, ?_, ?_⟩
  · have hh := he id
    simp only [id_eq, avg_lin, Ex_add, Ex_const, mean_lin, add_zero] at hh
    exact hh.symm
  · have hh : (↑(m+m+l:ℕ):ℝ) - |total x| = 2 * m := by
      rw [hu, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sg]
      push_cast
      ring
    rw [hh]
    exact contrast_root v

end
end Halfspace.G
