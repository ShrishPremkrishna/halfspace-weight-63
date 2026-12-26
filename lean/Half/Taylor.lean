import Half.Arithmetic
import Half.Fourier

/-! # Taylor bounds for cosine with directed rounding -/

namespace Halfspace.G.Cert
open Real

lemma trig7 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sin x - (x - x^3/6 + x^5/120 - x^7/5040) := by
  refine le_of_deriv_nonneg (f := fun x => sin x - (x - x^3/6 + x^5/120 - x^7/5040))
    (f' := fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720))
    (fun x => ?_) (by norm_num) (fun x _ _ => sub_nonneg.mpr (cos_lower6 x)) x hx le_rfl
  refine ((hasDerivAt_sin x).sub ((((hasDerivAt_id' x).sub
        ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub
        ((hasDerivAt_pow 7 x).div_const 5040))).congr_deriv ?_
  ring

lemma trig8 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x := by
  refine le_of_deriv_nonneg (f := fun x => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x)
    (f' := fun x => sin x - (x - x^3/6 + x^5/120 - x^7/5040))
    (fun x => ?_) (by norm_num) (fun x hx _ => trig7 hx) x hx le_rfl
  refine ((((((hasDerivAt_const x (1:ℝ)).sub
        ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub
        ((hasDerivAt_pow 6 x).div_const 720)).add
        ((hasDerivAt_pow 8 x).div_const 40320)).sub (hasDerivAt_cos x)).congr_deriv ?_
  ring

lemma trig9 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x := by
  refine le_of_deriv_nonneg (f := fun x => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x)
    (f' := fun x => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x)
    (fun x => ?_) (by norm_num) (fun x hx _ => trig8 hx) x hx le_rfl
  refine ((((((hasDerivAt_id' x).sub
        ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub
        ((hasDerivAt_pow 7 x).div_const 5040)).add
        ((hasDerivAt_pow 9 x).div_const 362880)).sub (hasDerivAt_sin x)).congr_deriv ?_
  ring

lemma trig10 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800) := by
  refine le_of_deriv_nonneg (f := fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800))
    (f' := fun x => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x)
    (fun x => ?_) (by norm_num) (fun x hx _ => trig9 hx) x hx le_rfl
  refine ((hasDerivAt_cos x).sub ((((((hasDerivAt_const x (1:ℝ)).sub
        ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub
        ((hasDerivAt_pow 6 x).div_const 720)).add
        ((hasDerivAt_pow 8 x).div_const 40320)).sub
        ((hasDerivAt_pow 10 x).div_const 3628800))).congr_deriv ?_
  ring

lemma trig11 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800) := by
  refine le_of_deriv_nonneg (f := fun x => sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800))
    (f' := fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800))
    (fun x => ?_) (by norm_num) (fun x hx _ => trig10 hx) x hx le_rfl
  refine ((hasDerivAt_sin x).sub ((((((hasDerivAt_id' x).sub
        ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub
        ((hasDerivAt_pow 7 x).div_const 5040)).add
        ((hasDerivAt_pow 9 x).div_const 362880)).sub
        ((hasDerivAt_pow 11 x).div_const 39916800))).congr_deriv ?_
  ring

lemma trig12 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600) - cos x := by
  refine le_of_deriv_nonneg (f := fun x => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600) - cos x)
    (f' := fun x => sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800))
    (fun x => ?_) (by norm_num) (fun x hx _ => trig11 hx) x hx le_rfl
  refine ((((((((hasDerivAt_const x (1:ℝ)).sub
        ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub
        ((hasDerivAt_pow 6 x).div_const 720)).add
        ((hasDerivAt_pow 8 x).div_const 40320)).sub
        ((hasDerivAt_pow 10 x).div_const 3628800)).add
        ((hasDerivAt_pow 12 x).div_const 479001600)).sub (hasDerivAt_cos x)).congr_deriv ?_
  ring

lemma trig13 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800) - sin x := by
  refine le_of_deriv_nonneg (f := fun x => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800) - sin x)
    (f' := fun x => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600) - cos x)
    (fun x => ?_) (by norm_num) (fun x hx _ => trig12 hx) x hx le_rfl
  refine ((((((((hasDerivAt_id' x).sub
        ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub
        ((hasDerivAt_pow 7 x).div_const 5040)).add
        ((hasDerivAt_pow 9 x).div_const 362880)).sub
        ((hasDerivAt_pow 11 x).div_const 39916800)).add
        ((hasDerivAt_pow 13 x).div_const 6227020800)).sub (hasDerivAt_sin x)).congr_deriv ?_
  ring

lemma trig14 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200) := by
  refine le_of_deriv_nonneg (f := fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200))
    (f' := fun x => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800) - sin x)
    (fun x => ?_) (by norm_num) (fun x hx _ => trig13 hx) x hx le_rfl
  refine ((hasDerivAt_cos x).sub ((((((((hasDerivAt_const x (1:ℝ)).sub
        ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub
        ((hasDerivAt_pow 6 x).div_const 720)).add
        ((hasDerivAt_pow 8 x).div_const 40320)).sub
        ((hasDerivAt_pow 10 x).div_const 3628800)).add
        ((hasDerivAt_pow 12 x).div_const 479001600)).sub
        ((hasDerivAt_pow 14 x).div_const 87178291200))).congr_deriv ?_
  ring

lemma trig15 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000) := by
  refine le_of_deriv_nonneg (f := fun x => sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000))
    (f' := fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200))
    (fun x => ?_) (by norm_num) (fun x hx _ => trig14 hx) x hx le_rfl
  refine ((hasDerivAt_sin x).sub ((((((((hasDerivAt_id' x).sub
        ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub
        ((hasDerivAt_pow 7 x).div_const 5040)).add
        ((hasDerivAt_pow 9 x).div_const 362880)).sub
        ((hasDerivAt_pow 11 x).div_const 39916800)).add
        ((hasDerivAt_pow 13 x).div_const 6227020800)).sub
        ((hasDerivAt_pow 15 x).div_const 1307674368000))).congr_deriv ?_
  ring

lemma trig16 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200 + x^16/20922789888000) - cos x := by
  refine le_of_deriv_nonneg (f := fun x => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200 + x^16/20922789888000) - cos x)
    (f' := fun x => sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000))
    (fun x => ?_) (by norm_num) (fun x hx _ => trig15 hx) x hx le_rfl
  refine ((((((((((hasDerivAt_const x (1:ℝ)).sub
        ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub
        ((hasDerivAt_pow 6 x).div_const 720)).add
        ((hasDerivAt_pow 8 x).div_const 40320)).sub
        ((hasDerivAt_pow 10 x).div_const 3628800)).add
        ((hasDerivAt_pow 12 x).div_const 479001600)).sub
        ((hasDerivAt_pow 14 x).div_const 87178291200)).add
        ((hasDerivAt_pow 16 x).div_const 20922789888000)).sub (hasDerivAt_cos x)).congr_deriv ?_
  ring

lemma trig17 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000 + x^17/355687428096000) - sin x := by
  refine le_of_deriv_nonneg (f := fun x => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000 + x^17/355687428096000) - sin x)
    (f' := fun x => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200 + x^16/20922789888000) - cos x)
    (fun x => ?_) (by norm_num) (fun x hx _ => trig16 hx) x hx le_rfl
  refine ((((((((((hasDerivAt_id' x).sub
        ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub
        ((hasDerivAt_pow 7 x).div_const 5040)).add
        ((hasDerivAt_pow 9 x).div_const 362880)).sub
        ((hasDerivAt_pow 11 x).div_const 39916800)).add
        ((hasDerivAt_pow 13 x).div_const 6227020800)).sub
        ((hasDerivAt_pow 15 x).div_const 1307674368000)).add
        ((hasDerivAt_pow 17 x).div_const 355687428096000)).sub (hasDerivAt_sin x)).congr_deriv ?_
  ring

lemma trig18 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200 + x^16/20922789888000 - x^18/6402373705728000) := by
  refine le_of_deriv_nonneg (f := fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200 + x^16/20922789888000 - x^18/6402373705728000))
    (f' := fun x => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000 + x^17/355687428096000) - sin x)
    (fun x => ?_) (by norm_num) (fun x hx _ => trig17 hx) x hx le_rfl
  refine ((hasDerivAt_cos x).sub ((((((((((hasDerivAt_const x (1:ℝ)).sub
        ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub
        ((hasDerivAt_pow 6 x).div_const 720)).add
        ((hasDerivAt_pow 8 x).div_const 40320)).sub
        ((hasDerivAt_pow 10 x).div_const 3628800)).add
        ((hasDerivAt_pow 12 x).div_const 479001600)).sub
        ((hasDerivAt_pow 14 x).div_const 87178291200)).add
        ((hasDerivAt_pow 16 x).div_const 20922789888000)).sub
        ((hasDerivAt_pow 18 x).div_const 6402373705728000))).congr_deriv ?_
  ring

lemma Ppos : (0:ℝ) < P := by norm_num [P]
lemma piLo_le : (piLo:ℝ)/P ≤ π := by
  norm_num [piLo,P]; linarith [pi_gt_d20]
lemma pi_le : π ≤ (piHi:ℝ)/P := by
  norm_num [piHi,P]; linarith [pi_lt_d20]

lemma up_ge (a b : ℕ) (hb : 0 < b) : (a:ℝ) / b ≤ up a b := by
  rw [div_le_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)]
  exact_mod_cast (show a ≤ up a b * b by
    unfold up
    exact (Nat.div_lt_iff_lt_mul hb |>.mp (Nat.lt_succ_self _)).le)

lemma scaled_diff (a b c : ℕ) (hc : 0 < c) :
    ((a:ℝ)-b)/c ≤ (up (P * (a-b)) c:ℝ) / P := by
  rw [le_div_iff₀ Ppos]
  refine le_trans ?_ (up_ge _ _ hc)
  rw [div_mul_eq_mul_div, Nat.cast_mul, mul_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by rw [sub_le_iff_le_add]; exact_mod_cast (by omega : a ≤ a - b + b)) Ppos.le) (by positivity)

lemma taylor12 (a b : ℕ) (hb : 0 < b) :
    cos ((a:ℝ)/b) ≤ (up (P * (plus12 a b - minus12 a b)) (den12 b):ℝ) / P := by
  refine (sub_nonneg.mp (trig12 (show (0:ℝ) ≤ (a:ℝ)/b by positivity))).trans
    (le_trans (le_of_eq ?_) (scaled_diff _ _ _ (by unfold den12; positivity)))
  unfold plus12 minus12 den12
  push_cast
  field_simp; ring

lemma taylor18 (a b : ℕ) (hb : 0 < b) :
    1 - cos ((a:ℝ)/b) ≤ (up (P * (plus18 a b - minus18 a b)) (den18 b):ℝ) / P := by
  have h := sub_nonneg.mp (trig18 (show (0:ℝ) ≤ (a:ℝ)/b by positivity))
  refine (sub_le_sub_left h 1).trans
    (le_trans (le_of_eq ?_) (scaled_diff _ _ _ (by unfold den18; positivity)))
  unfold plus18 minus18 den18
  push_cast
  field_simp; ring

lemma cos_hi (x y : ℕ) (hy : 0 < y) (h : x ≤ y) :
    cos (π * (x / (y:ℝ))) ≤ (cosHi x y:ℝ)/P := by
  have hp : 0 < P := by decide
  refine le_trans ?_ (taylor12 (piLo*x) (P*y) (by positivity))
  rw [Nat.cast_mul,Nat.cast_mul,← div_mul_div_comm]
  refine cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · exact mul_le_of_le_one_right pi_pos.le ((div_le_one (by positivity : (0:ℝ) < y)).mpr (by exact_mod_cast h))
  · exact mul_le_mul_of_nonneg_right piLo_le (by positivity)

lemma loss_hi {period : ℕ} (hm : 0 < period) (x : ℕ) (hx : x ≤ period) :
    1 - cos (π * (x / (period:ℝ))) ≤ (lossHi period x:ℝ)/P := by
  have hp : 0 < P := by decide
  have ht := taylor18 (piLo*x) (P*period) (by positivity)
  rw [Nat.cast_mul,Nat.cast_mul,← div_mul_div_comm] at ht
  have hd := abs_cos_sub_cos_le (π * (x / (period:ℝ))) ((piLo:ℝ)/P * (x / (period:ℝ)))
  rw [← sub_mul,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr piLo_le) (by positivity))] at hd
  have he := mul_le_of_le_one_right (sub_nonneg.mpr piLo_le)
    (show (x:ℝ)/period ≤ 1 by rw [div_le_one (by positivity)]; exact_mod_cast hx)
  have hg : π - (piLo:ℝ)/P ≤ 1/(P:ℝ) := by
    have hb := pi_le
    norm_num [piLo,piHi,P] at hb ⊢
    linarith
  unfold lossHi
  rw [Nat.cast_add,Nat.cast_one,add_div]
  linarith only [ht,(abs_le.mp hd).1,he,hg]

end Halfspace.G.Cert

namespace Halfspace.G.Cert
open Real

lemma product_up (x y : ℕ) :
    (x:ℝ) / P * (y / (P:ℝ)) ≤ (up (x*y) P:ℝ) / P := by
  rw [div_mul_div_comm,← div_div]
  have hh := up_ge (x*y) P (by decide)
  rw [Nat.cast_mul] at hh
  exact div_le_div_of_nonneg_right hh Ppos.le

lemma square_up (n x : ℕ) : ((x:ℝ) / P) ^ (2^n : ℕ) ≤ (squareUp n x:ℝ) / P := by
  induction n with
  | zero => simp [squareUp]
  | succ n ih =>
    rw [pow_succ,pow_mul,squareUp,sq (squareUp n x)]
    refine (pow_le_pow_left₀ (by positivity) ih 2).trans ?_
    rw [sq]
    exact product_up _ _

lemma gaussian_hi (a b : ℕ) (hb : 0 < b) :
    exp (-(π^2/2) * ((a:ℝ)/b)) ≤ (gaussian a b:ℝ)/P := by
  let u := 2097152 * P^2 * b
  have hu : 0 < u := by unfold u P; positivity
  have hv := up_ge (P*u) (u+piLo^2*a) (by positivity)
  push_cast at hv
  refine le_trans ?_ (square_up 20 (up (P*u) (u+piLo^2*a)))
  let t : ℝ := (piLo:ℝ)^2 * a / u
  have ht : 0 ≤ t := by unfold t; positivity
  have h1 : exp (-t) ≤ (up (P*u) (u+piLo^2*a):ℝ)/P := by
    rw [exp_neg,le_div_iff₀ Ppos]
    refine le_trans ?_ hv
    rw [inv_mul_le_iff₀ (exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp t) (by positivity))
    unfold t
    have hp := Ppos
    field_simp; linarith
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h1 (2^20 : ℕ))
  rw [← exp_natCast_mul,exp_le_exp]
  have h2 := pow_le_pow_left₀ (by have := Ppos; positivity) piLo_le 2
  rw [div_pow,div_le_iff₀ (by have := Ppos; positivity)] at h2
  unfold t u
  push_cast
  have hp := Ppos
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg a)]

lemma gaussian_of_le {x : ℝ} {a b : ℕ} (hb : 0 < b) (hle : (a:ℝ)/b ≤ x) :
    exp (-(π^2/2) * x) ≤ (gaussian a b:ℝ)/P :=
  (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr (by positivity)))).trans (gaussian_hi a b hb)

end Halfspace.G.Cert
