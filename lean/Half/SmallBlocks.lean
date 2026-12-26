import Half.JointTest
import Half.Mean

/-! # The first two and first four coordinates -/

namespace Halfspace.G
open Real Finset
noncomputable section
variable {n q : ℕ} {S w : ℝ}

open Y in
lemma large_pair {a : Fin n → ℝ} (ha : ∑ i, a i ^ 2 = 1)
    (hm' : Ex (fun x => |lin a x|) < 0.74) :
    ∃ i j, i ≠ j ∧ 1.4 < |a i| + |a j| := by
  have doneM : 0.74 ≤ Ex (fun x => |lin a x|) → ∃ i j, i ≠ j ∧ 1.4 < |a i| + |a j| :=
    fun _ => by exfalso; linarith
  obtain ⟨A, -, hm, ⟨i, hi⟩, -, -⟩ := exists_max a ha
  rcases le_total 0.74 A with h | h
  · exact doneM ((h.trans hi.ge).trans (abs_le_first a i))
  have hd : ∀ j, |a j| < 1 := fun j => by linarith [hm j]
  have he : (univ.erase i).Nonempty := by
    by_contra! h0
    have h1 := add_sum_erase univ (fun j => a j ^ 2) (mem_univ i)
    rw [h0, sum_empty, ha, ← sq_abs (a i), hi] at h1
    nlinarith [abs_nonneg (a i)]
  obtain ⟨j, hj, hj'⟩ := exists_max_image (univ.erase i) (fun m => |a m|) he
  have hij := (ne_of_mem_erase hj).symm
  have hmax : ∀ m, m ≠ i → |a m| ≤ |a j| := fun m hmi => hj' m (mem_erase.mpr ⟨hmi, mem_univ _⟩)
  rcases lt_or_ge 1 (|a i| + |a j|) with hq | hq
  · refine ⟨i, j, hij, ?_⟩
    have h1 := (Y.pair_moment a (by rw [dot_self_eq, ha]) hij).trans_lt hm'
    by_contra! hle
    have hh : 0.75 - (|a i| + |a j|)/2 ≤ √(1-2*|a i| * |a j|)/(2*√2) := by
      rw [le_div_iff₀ (by positivity)]
      apply le_sqrt_of_sq_le
      rw [mul_pow, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      linarith [sq_nonneg (|a i| - |a j|), mul_nonneg (sub_nonneg.mpr hq.le) (sub_nonneg.mpr hle)]
    linarith
  apply doneM
  rcases le_total A 0.5 with h5 | h5
  · have hl : 0.74 ≤ radius 0.5 := radius_lower (by norm_num)
    exact le_trans (by norm_num) (integral_split ha hd (hi.le.trans h5) hl
      (fun m _ => hl.trans (radius_le (abs_nonneg _) ((hm m).trans h5))) le_rfl)
  rcases le_total A 0.64 with h6 | h6
  · exact cube_row ha hd hij hmax (hi.le.trans h) hq (l := 0.5) (H := 0.64) (t := 0.47) (L := 0.7217) (U := 0.7552)
      (by linarith) (by linarith) (radius_lower (by norm_num)) (radius_lower (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ((hm j).trans h)
  rcases le_total A 0.7 with h7 | h7
  · exact cube_row ha hd hij hmax (hi.le.trans h) hq (l := 0.64) (H := 0.7) (t := 0.27) (L := 0.7082) (U := 0.7834)
      (by linarith) (by linarith) (radius_lower (by norm_num)) (radius_lower (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ((hm j).trans h)
  exact cube_row ha hd hij hmax (hi.le.trans h) hq (l := 0.7) (H := 0.74) (t := 0.16) (L := 0.6989) (U := 0.7927)
    (by linarith) (by linarith) (radius_lower (by norm_num)) (radius_lower (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ((hm j).trans h)

lemma large_pair_raw (b : Fin n → ℝ) (hn : 1 ≤ dot b b)
    (hm : Ex (fun x => |lin b x|) < 0.74) : ∃ i j, i ≠ j ∧ 1.4 < |b i| + |b j| := by
  have hb : b ≠ 0 := by intro he; simp [he] at hn; linarith
  have h1 : 1 ≤ √(dot b b) := by apply le_sqrt_of_sq_le; simpa using hn
  have hh : Ex (fun x => |lin (hat b) x|) < 0.74 := by
    simp only [hat, lin_smul, abs_mul, abs_of_pos (inv_pos.mpr (hat_pos hb)), Ex_mul_left]
    rw [inv_mul_lt_iff₀ (hat_pos hb)]
    linarith
  obtain ⟨i, j, hij, hi⟩ := large_pair ((dot_self_eq _).symm.trans (hat_self hb)) hh
  simp only [hat, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr (hat_pos hb))] at hi
  rw [← mul_add, lt_inv_mul_iff₀ (hat_pos hb)] at hi
  exact ⟨i, j, hij, by linarith⟩

lemma pair_slope {v : Fin (2+q) → ℝ} (ho : dot (flat 2 q) v = 0) :
    slope (flat 2 q) v =
      shifted (back 2 v) (front 2 v 0 - front 2 v 1) / 2 := by
  rw [flat_slope (by decide) (by decide) ho]
  have hc : Fintype.card (Y.Slice 2) = 2 := by rw [Y.slice_card]; decide
  have he : lin (front 2 v) Y.twoB.val = -lin (front 2 v) Y.twoA.val := lin_neg _ _
  have hf : lin (front 2 v) Y.twoA.val = front 2 v 0 - front 2 v 1 := by
    simp [Y.twoA, lin, Fin.sum_univ_two, sg, sub_eq_add_neg]
  rw [Y.E, Y.sum_two, hc]
  simp only [Y.form, he, hf]
  change Y.pn 2 * ((shifted _ _ + shifted _ _) / (↑(2:ℕ) : ℝ)) = _
  rw [shifted_neg]
  norm_num [Y.pn, Nat.choose]
  ring

lemma large_tail {v : Fin (2+q) → ℝ} (hv : dot v v = 1) (ho : dot (flat 2 q) v = 0)
    (hm : slope (flat 2 q) v < 0.37) :
    ∃ i j, i ≠ j ∧ 1.4 < |back 2 v i| + |back 2 v j| := by
  let s := front 2 v 0 - front 2 v 1
  let b : Fin (q+1) → ℝ := Fin.cons s (back 2 v)
  have h1 : Ex (fun x => |lin b x|) < 0.74 := by
    rw [pair_slope ho, shifted_cons] at hm
    unfold b s; linarith
  have hh : dot b b = 1 + s^2/2 := by
    rw [dot_flat, Fin.sum_univ_two] at ho
    rw [dot_split, dot_self_eq, Fin.sum_univ_two] at hv
    simp only [b, dot_succ, Fin.cons_zero, Fin.tail_cons]
    unfold s
    linarith [congrArg (fun x => x^2) ho]
  have h0 : |b 0| < 0.44 := by
    have hl := (szarek b).trans_lt h1
    rw [div_lt_iff₀ (by positivity), sqrt_lt (dot_self_nonneg b) (by positivity)] at hl
    have ht := hl
    rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at ht
    simp only [b, Fin.cons_zero]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [sq_abs]; linarith)
  obtain ⟨i,j,hij,hij'⟩ := large_pair_raw b (by linarith [sq_nonneg s]) h1
  have hi : i ≠ 0 := by intro h; rw [h] at hij'; linarith [abs_le_first b j]
  have hj : j ≠ 0 := by intro h; rw [h] at hij'; linarith [abs_le_first b i]
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
  exact ⟨i,j, fun he => hij (congrArg _ he), by simpa only [b, Fin.cons_succ] using hij'⟩

lemma tail_two {a : Fin n → ℝ} (ha : Bad w a) {i j : Fin n} (hi : 2 ≤ i.val)
    (hj : 2 ≤ j.val) (hij : i ≠ j) :
    4 ≤ n ∧ a i + a j ≤ headSum a 4 - headSum a 2 := by
  have hn : 4 ≤ n := by omega
  have he : headSum a 4 - headSum a 2 = a ⟨2, by omega⟩ + a ⟨3, by omega⟩ := by
    unfold headSum
    rw [sum_range_succ, sum_range_succ, entry, entry]
    simp only [dite_eq_left (show 3 < n by omega), dite_eq_left (show 2 < n by omega)]
    ring
  refine ⟨hn, ?_⟩
  rw [he]
  rcases lt_or_gt_of_ne hij with h | h
  · exact add_le_add (ha.sorted (show (⟨2,by omega⟩ : Fin n) ≤ i from hi))
      (ha.sorted (show (⟨3,by omega⟩ : Fin n) ≤ j from (show 3 ≤ j.val by omega)))
  · rw [add_comm (a i)]
    exact add_le_add (ha.sorted (show (⟨2,by omega⟩ : Fin n) ≤ j from hj))
      (ha.sorted (show (⟨3,by omega⟩ : Fin n) ≤ i from (show 3 ≤ i.val by omega)))

lemma pair_energy {a : Fin n → ℝ} (ha : Bad w a) (hn : 4 ≤ n)
    {p r : ℝ} (h1 : headSum a 2 = p) (h2 : headSum a 4 = p + r) :
    (p^2+r^2)/2 ≤ 1 := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [← fst_head] at h1
  rw [← both_head, h1, add_right_inj] at h2
  have h := dot_self_nonneg (a - pairs q p r)
  rw [dot_sub_self, dot_comm a (pairs q p r), dot_pairs, norm_pairs, h1, h2, ha.unit] at h
  linarith

lemma pair_case {a : Fin (2+q) → ℝ} (ha : Bad w a) (hw : w ≤ 0.64)
    (hs : 1.16 ≤ S) (hc : √w ≤ S/2 + 0.37 * √(1-S^2/2)) :
    dot a (flat 2 q) < S := by
  by_contra! hl
  have he : Even 2 := by decide
  obtain ⟨l,v,hl0,hv,ho,heq,hu,ht⟩ := projected_test ha.unit ha.free (flat_norm 2 q)
    (by norm_num) (flat_zero he) (by linarith : 0 ≤ S) hl
  rw [flat_moment (by decide) he] at ht
  norm_num [Y.pn, Nat.choose] at ht hu
  have h0 : 0 ≤ W a := sum_nonneg fun _ _ => sq_nonneg _
  have hm : slope (flat 2 q) v < 0.37 := by
    by_contra! h
    linarith [sqrt_lt_sqrt h0 ha.small, mul_le_mul_of_nonneg_left h (sqrt_nonneg (1-S^2/2))]
  obtain ⟨i,j,hij,hij'⟩ := large_tail hv ho hm
  have hback (u : Fin q) : a (Fin.natAdd 2 u) = l * |back 2 v u| := by
    have h1 := congrFun heq (Fin.natAdd 2 u)
    simp only [flat, Fin.append_right, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_zero, zero_add] at h1
    rw [← abs_of_nonneg (ha.nonneg _), h1, abs_mul, abs_of_pos hl0]
    rfl
  obtain ⟨hn,hsum⟩ := tail_two ha (i := Fin.natAdd 2 i) (j := Fin.natAdd 2 j)
    (by simp) (by simp) (by simpa using hij)
  rw [hback, hback] at hsum
  let p := headSum a 2
  let r := headSum a 4 - p
  have h4 : headSum a 4 = p + r := by unfold r; ring
  have hsq := pair_energy ha hn (p := p) rfl h4
  have h2 : p = dot a (flat 2 q) := by rw [dot_comm, dot_flat, ← head_front]
  have h3 : 1.4*l < r := by unfold r p; linarith [mul_lt_mul_of_pos_left hij' hl0]
  rw [← h2] at hu hl
  have hp : 1.16 ≤ p := hs.trans hl
  have hsmall : l ≤ 0.573 := by nlinarith
  have hr : r ≤ 0.82 := by nlinarith
  let t := √(1-(p^2+r^2)/2)
  have ht0 : 0 ≤ t := sqrt_nonneg _
  have ht2 : t^2 = 1-(p^2+r^2)/2 := sq_sqrt (by linarith)
  have ht1 : t ≤ 0.15*l := by nlinarith [pow_le_pow_left₀ (by positivity) h3.le 2]
  exact joint ha hw hn (p := p) rfl h4 (by linarith) (by linarith) ht0 ht2

theorem pair_cap (hw : w ≤ 0.64) (hs : 1.16 ≤ S) (hc : √w ≤ S/2 + 0.37 * √(1-S^2/2)) :
    Cap w 0 2 S := by
  intro n a hn ha
  rw [zero_add] at hn
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [score_flat]
  exact (pair_case ha hw hs hc).le

end
end Halfspace.G

namespace Halfspace.G
open Real Finset
noncomputable section
variable {q : ℕ} {T w : ℝ}

/-- The chord from squared displacement zero to one, weakened to a rational slope. -/
lemma chord_four {b x : ℝ} (hb : 0 ≤ b) (h1 : b ≤ 1) (hx : |x| ≤ 1) :
    4*(1+b)*b + 3*x^2 ≤ 4*(1+b)*√(x^2 + b^2) := by
  have hl : b ≤ √(x^2 + b^2) := le_sqrt_of_sq_le (by nlinarith)
  have hu : 3*(√(x^2 + b^2)+b) ≤ 4*(1+b) := by
    have h : √(x^2 + b^2) ≤ (4+b)/3 := by
      rw [sqrt_le_left (by positivity)]
      nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
    linarith
  linarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),
    sq_sqrt (by positivity : 0 ≤ x^2+b^2)]

lemma four_scalar (v : Fin q → ℝ) (s x y : ℝ) (hs : |x| ≤ s) (hy : |y| ≤ s)
    (he : s^2+x^2+y^2 = 4*(1-dot v v))
    (hm : shifted v s + shifted v x + shifted v y < 3 / √2) :
    1 < s ∧ 1 - s^2/4 < 0.1^2 := by
  let b := √(dot v v)
  have hb : 0 ≤ b := sqrt_nonneg _
  have hb2 : b^2 = dot v v := sq_sqrt (dot_self_nonneg _)
  rw [← hb2] at he
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg x, sq_nonneg y]
  have h0 : 0 ≤ s := (abs_nonneg _).trans hs
  have h (u : ℝ) : √(u^2 + b^2) ≤ √2 * shifted v u := by
    rw [hb2, mul_comm, ← div_le_iff₀ (by positivity)]
    exact shifted_lower v u
  rw [lt_div_iff₀ (by positivity)] at hm
  have hs1 : 1 < s := by
    by_contra! hs'
    have hsum : √(s^2+b^2)+√(x^2+b^2)+√(y^2+b^2) < 3 := by
      linarith [h s, h x, h y]
    have h3 := mul_lt_mul_of_pos_left hsum (by positivity : 0 < 4*(1+b))
    linarith [chord_four hb hb1 (hs.trans hs'), chord_four hb hb1 (hy.trans hs'),
      chord_four hb hb1 (show |s| ≤ 1 by rwa [abs_of_nonneg h0])]
  refine ⟨hs1, ?_⟩
  let r := √(1-s^2/4)
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hr2 : r^2 = 1-s^2/4 := sq_sqrt (by nlinarith [sq_nonneg b, sq_nonneg x, sq_nonneg y])
  have hr1 : r ≤ 0.87 := by nlinarith
  have hl : 2*r ≤ √(x^2+b^2)+√(y^2+b^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hx : b ≤ √(x^2+b^2) := le_sqrt_of_sq_le (by nlinarith)
    have hy' : b ≤ √(y^2+b^2) := le_sqrt_of_sq_le (by nlinarith)
    linarith [sq_sqrt (by positivity : 0 ≤ x^2+b^2), sq_sqrt (by positivity : 0 ≤ y^2+b^2),
      mul_le_mul hx hy' hb (by positivity)]
  have hs2 : s ≤ shifted v s := (le_abs_self s).trans (shifted_abs _ _)
  have hh : √2*s < 3-2*r := by
    linarith [h x,h y,mul_le_mul_of_nonneg_left hs2 (sqrt_nonneg 2)]
  have hh' := pow_lt_pow_left₀ hh (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hh'
  have hr : r < 0.1 := by
    by_contra! h1
    linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hr1)]
  nlinarith

lemma slope_four {v : Fin (4+q) → ℝ} (ho : dot (flat 4 q) v = 0) :
    let z := front 4 v
    let b := back 4 v
    slope (flat 4 q) v = (shifted b (z 0 + z 1 - z 2 - z 3) +
      shifted b (z 0 + z 2 - z 1 - z 3) + shifted b (z 0 + z 3 - z 1 - z 2)) / 8 := by
  intro z b
  rw [flat_slope (by decide) (by decide) ho]
  have hc : Fintype.card (Y.Slice 4) = 6 := by rw [Y.slice_card]; decide
  have hd : lin z Y.fourD.val = -lin z Y.fourA.val := lin_neg _ _
  have he : lin z Y.fourE.val = -lin z Y.fourB.val := lin_neg _ _
  have hf : lin z Y.fourF.val = -lin z Y.fourC.val := lin_neg _ _
  have h1 : lin z Y.fourA.val = z 0+z 1-z 2-z 3 := by
    norm_num [Y.fourA, lin, Fin.sum_univ_succ, sg]; ring
  have h2 : lin z Y.fourB.val = z 0+z 2-z 1-z 3 := by
    norm_num [Y.fourB, lin, Fin.sum_univ_succ, sg]; ring
  have h3 : lin z Y.fourC.val = z 0+z 3-z 1-z 2 := by
    norm_num [Y.fourC, lin, Fin.sum_univ_succ, sg]; ring
  change Y.pn 4 * ((∑ x : Y.Slice 4, shifted b (lin z x.val)) / Fintype.card (Y.Slice 4)) = _
  rw [Y.sum_four, hc, hd, he, hf, shifted_neg, shifted_neg, shifted_neg, h1, h2, h3]
  norm_num [Y.pn, Nat.choose]
  ring

lemma four_shape {v : Fin (4+q) → ℝ} (hv : dot v v = 1) (ho : dot (flat 4 q) v = 0)
    (h : Antitone (front 4 v)) (hm : slope (flat 4 q) v < 3 / (8*√2)) :
    1 < fstSum v - sndSum v ∧ 1 - (fstSum v - sndSum v)^2 / 4 < 0.1^2 := by
  let z := front 4 v
  let s := z 0 + z 1 - z 2 - z 3
  let x := z 0 + z 2 - z 1 - z 3
  let y := z 0 + z 3 - z 1 - z 2
  have h0 : fstSum v - sndSum v = s := by unfold s z fstSum sndSum; ring
  rw [h0]
  have h1 : z 1 ≤ z 0 := h (by decide : (0:Fin 4) ≤ 1)
  have h2 : z 2 ≤ z 1 := h (by decide : (1:Fin 4) ≤ 2)
  have h3 : z 3 ≤ z 2 := h (by decide : (2:Fin 4) ≤ 3)
  refine four_scalar (back 4 v) s x y (by rw [abs_le]; unfold x s; constructor <;> linarith)
    (by rw [abs_le]; unfold y s; constructor <;> linarith) ?_ ?_
  · rw [dot_flat] at ho
    rw [dot_split, dot_self_eq] at hv
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero] at ho hv
    change z 0 + (z 1 + (z 2 + z 3)) = 0 at ho
    change z 0^2 + (z 1^2 + (z 2^2 + z 3^2)) + dot (back 4 v) (back 4 v) = 1 at hv
    unfold s x y
    linarith [congrArg (fun t => t^2) ho]
  · rw [slope_four ho, show 3 / (8 * √2) = 3 / √2 / 8 by ring] at hm
    exact (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 8)).mp hm

lemma four_case {a : Fin (4+q) → ℝ} (ha : Bad w a) (hw : w ≤ 0.64)
    (hs : 1.81 ≤ T) (hc : √w ≤ T*3/8 + 3/(8*√2) * √(1-T^2/4)) :
    dot a (flat 4 q) < T := by
  by_contra! hl
  have he : Even 4 := by decide
  obtain ⟨l,v,hl0,hv,ho,heq,hu,ht⟩ := projected_test ha.unit ha.free (flat_norm 4 q)
    (by norm_num) (flat_zero he) (by linarith : 0 ≤ T) hl
  rw [flat_moment (by decide) he] at ht
  norm_num [Y.pn, Nat.choose] at ht hu
  have h0 : 0 ≤ W a := sum_nonneg fun _ _ => sq_nonneg _
  have hm : slope (flat 4 q) v < 3 / (8*√2) := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h (sqrt_nonneg (1-T^2/4))
    linarith [sqrt_lt_sqrt h0 ha.small]
  have hfront (i : Fin 4) :
      front 4 a i = dot a (flat 4 q) / 4 + l * front 4 v i := by
    have hh := congrFun heq (Fin.castAdd q i)
    simpa only [front, flat, Fin.append_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_one, Nat.cast_ofNat] using hh
  have hsort : Antitone (front 4 v) := by
    intro i j hij
    have hh : front 4 a j ≤ front 4 a i := ha.sorted (show Fin.castAdd q i ≤ Fin.castAdd q j from hij)
    rw [hfront, hfront] at hh
    exact (mul_le_mul_iff_right₀ hl0).mp (le_of_add_le_add_left hh)
  obtain ⟨h1,h2⟩ := four_shape hv ho hsort hm
  let p := fstSum a
  let r := sndSum a
  let s := fstSum v - sndSum v
  have he1 : p+r = dot a (flat 4 q) := by
    rw [dot_comm, dot_flat, ← head_front, ← both_head]
  have he2 : p-r = l*s := by
    unfold p r s fstSum sndSum
    rw [hfront, hfront, hfront, hfront]
    ring
  rw [← he1] at hl hu
  change 1 < s at h1
  change 1 - s^2/4 < 0.1^2 at h2
  have hg : (p^2+r^2)/2 ≤ 1 := pair_energy ha (by omega) (fst_head a).symm (both_head a).symm
  have hsmall : l ≤ 0.426 := by nlinarith
  have hdiff : l < p-r := by nlinarith
  have hd : p-r ≤ 2*l := by nlinarith
  let t := √(1-(p^2+r^2)/2)
  have ht0 : 0 ≤ t := sqrt_nonneg _
  have ht2 : t^2 = 1-(p^2+r^2)/2 := sq_sqrt (by linarith)
  have ht3 : t^2 < (0.1*l)^2 := by
    linarith [congrArg (fun x => x^2) he2, mul_lt_mul_of_pos_left h2 (by positivity : 0 < l^2)]
  have ht1 : t < 0.1*l := lt_of_pow_lt_pow_left₀ 2 (by positivity) ht3
  exact joint_test ha hw (p := p) (r := r) rfl rfl (by linarith) (by linarith) ht0 ht2

theorem four_cap (hw : w ≤ 0.64) (hs : 1.81 ≤ T) (hc : √w ≤ T*3/8 + 3/(8*√2) * √(1-T^2/4)) :
    Cap w 0 4 T := by
  intro n a hn ha
  rw [zero_add] at hn
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [score_flat]
  exact (four_case ha hw hs hc).le

lemma small_caps {S : ℝ} (hw : w ≤ 0.64) (hs : 1.16 ≤ S) (ht : 1.81 ≤ T)
    (hS : √w ≤ S/2 + 0.37 * √(1-S^2/2)) (hT : √w ≤ T*3/8 + 3/(8*√2) * √(1-T^2/4)) :
    Cap w 0 2 S ∧ Cap w 0 4 T := ⟨pair_cap hw hs hS, four_cap hw ht hT⟩

lemma small630 : Cap 0.63 0 2 1.18 ∧ Cap 0.63 0 4 1.84 := by
  have hh : √(0.63:ℝ) ≤ 0.7938 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have h1 : (0.5511:ℝ) ≤ √(1-1.18^2/2 : ℝ) := le_sqrt_of_sq_le (by norm_num)
  have h2 : (0.3919:ℝ) ≤ √(1-1.84^2/4 : ℝ) := le_sqrt_of_sq_le (by norm_num)
  have hc : (0.265:ℝ) ≤ 3/(8*√2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show √(2:ℝ) ≤ 1.415 by rw [sqrt_le_left (by norm_num)]; norm_num]
  exact small_caps (by norm_num) (by norm_num) (by norm_num) (by linarith)
    (by linarith [mul_le_mul hc h2 (by norm_num) (by positivity)])

end
end Halfspace.G
