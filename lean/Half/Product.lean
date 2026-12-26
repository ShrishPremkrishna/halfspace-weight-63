import Half.Distance
import Half.Minorant

/-! # Product bounds for exposed coordinates and the remaining tail -/

namespace Halfspace.G.Cert
open Real Finset
noncomputable section

def m : ℕ := 5*Q
def coord (x : ℕ) : ℝ := (x:ℝ)/Q
def z (j : ℕ) : ℝ := (j:ℝ)/5
def band (j x y : ℕ) : ℕ :=
  let q := (j*x)/m
  min (j*x % m) ((q+1)*m - j*y)
def reach (j t : ℕ) := min (j*t) (m-j*t)
def rate (j t : ℕ) : ℝ := (reach j t:ℝ) / (5*(t:ℝ))

lemma Qpos : (0:ℝ) < Q := by norm_num [Q]
lemma mpos : (0:ℝ) < m := by norm_num [m,Q]
lemma coord_nn (x : ℕ) : 0 ≤ coord x := by unfold coord; positivity
lemma z_nn (j : ℕ) : 0 ≤ z j := by unfold z; positivity
lemma rate_nn (j t : ℕ) : 0 ≤ rate j t := by unfold rate; positivity
lemma coord_mul (j x : ℕ) : z j * coord x = (↑(j*x:ℕ):ℝ)/m := by
  unfold z coord m
  push_cast; ring

lemma cos_decay {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ π/2) (hxy : x ≤ y) :
    |cos y| ≤ cos x * exp (-(y^2-x^2)/2) := by
  have hh : AntitoneOn (fun t => cos t * exp (t^2/2)) (Set.Icc 0 (π/2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop) (by fun_prop) ?_
    intro t ht
    obtain ⟨hl,hu⟩ := interior_subset ht
    have hd := (hasDerivAt_cos t).mul (((hasDerivAt_pow 2 t).div_const 2).exp)
    erw [hd.deriv]
    have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith : -(π/2) ≤ t) hu
    have ht' : 0 ≤ t := hl
    have hm := mul_nonneg hc (show 0 ≤ t^3/3 by positivity)
    have hs : cos t*t ≤ sin t := by linarith only [hm,tan_quartic hl hu]
    have he := mul_le_mul_of_nonneg_right hs (exp_pos (t^2/2)).le
    push_cast
    linarith only [he]
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos] : -(π/2) ≤ y) hy
  rw [abs_of_nonneg hc, show -(y^2-x^2)/2 = x^2/2-y^2/2 by ring, exp_sub,
    ← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  exact hh ⟨hx,hxy.trans hy⟩ ⟨hx.trans hxy,hy⟩ hxy

lemma central_factor {j x : ℕ} {u : ℝ} (hl : coord x ≤ u) (hu : z j*u ≤ 1/2) :
    |cos (freq j*u)| ≤ (cosHi (j*x) m:ℝ)/P *
      exp (-(π^2/2) * ((z j)^2 * (u^2-(coord x)^2))) := by
  have hi := mul_le_mul_of_nonneg_left hl (z_nn j)
  have hm : j*x ≤ m := by
    have hh : z j * coord x ≤ 1 := by linarith
    rw [coord_mul, div_le_one mpos] at hh
    exact_mod_cast hh
  have hc := cos_hi (j*x) m (by decide) hm
  rw [← coord_mul,← mul_assoc] at hc
  have hf : freq j = π * z j := rfl
  have ht := cos_decay (x := freq j * coord x) (y := freq j*u)
    (by rw [hf]; exact mul_nonneg (mul_nonneg pi_pos.le (z_nn _)) (coord_nn _))
    (by rw [hf,mul_assoc]; linarith only [mul_le_mul_of_nonneg_left hu pi_pos.le])
    (by rw [hf,mul_assoc,mul_assoc]; exact mul_le_mul_of_nonneg_left hi pi_pos.le)
  rw [hf,show -((π*z j*u)^2-(π*z j*coord x)^2)/2 =
    -(π^2/2) * ((z j)^2 * (u^2-(coord x)^2)) by ring] at ht
  rw [hf]
  exact ht.trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le)

lemma dist_between {q : ℕ} {u v : ℝ} (hl : q + v ≤ u) (hu : u + v ≤ q+1) :
    π*v ≤ dpi (π*u) := by
  unfold dpi
  generalize round (π*u/π) = k
  rcases le_or_gt k (q:ℤ) with h | h
  · have hh : (k:ℝ) ≤ q := by exact_mod_cast h
    refine le_trans ?_ (le_abs_self _)
    rw [← mul_sub]; gcongr; linarith
  · have hh : (q:ℝ)+1 ≤ k := by exact_mod_cast (show (q:ℤ)+1 ≤ k by omega)
    refine le_trans ?_ (neg_le_abs _)
    rw [neg_sub,← mul_sub]; gcongr; linarith

lemma interval_dist {j x y : ℕ} {u : ℝ} (hl : coord x ≤ u) (hu : u ≤ coord y) :
    π*((band j x y:ℝ)/m) ≤ dpi (freq j*u) := by
  by_cases h : band j x y = 0
  · rw [h,Nat.cast_zero,zero_div,mul_zero]; exact dpi_nonneg _
  have h₁ := mul_le_mul_of_nonneg_left hl (z_nn j)
  have h₂ := mul_le_mul_of_nonneg_left hu (z_nn j)
  rw [coord_mul] at h₁ h₂
  rw [show freq j = π*z j from rfl,mul_assoc]
  let q := j*x/m
  have hd : q*m + band j x y ≤ j*x := by
    have he := Nat.mod_add_div (j*x) m
    rw [mul_comm m] at he
    simp only [band,q]
    omega
  have hd' : j*y + band j x y ≤ (q+1)*m := by
    simp only [band,q] at *
    omega
  apply dist_between (q := q)
  · refine le_trans ?_ h₁
    rw [le_div_iff₀ mpos,add_mul,div_mul_cancel₀ _ mpos.ne']
    exact_mod_cast hd
  · refine le_trans (add_le_add_left h₂ _) ?_
    rw [← add_div,div_le_iff₀ mpos]
    exact_mod_cast hd'

lemma interval_factor {j x y : ℕ} {u : ℝ} (hl : coord x ≤ u) (hu : u ≤ coord y) :
    |cos (freq j*u)| ≤ (cosHi (band j x y) m:ℝ)/P := by
  have hb : band j x y ≤ m := (min_le_left _ _).trans (Nat.mod_lt _ (by decide : 0 < m)).le
  rw [abs_cos_dpi]
  exact (cos_le_cos_of_nonneg_of_le_pi (by positivity)
    ((dpi_le _).trans (by linarith [pi_pos])) (interval_dist hl hu)).trans (cos_hi _ _ (by decide) hb)

lemma tail_dist {j t : ℕ} {u : ℝ} (ht : 0 < t) (h0 : 0 ≤ u) (hu : u ≤ coord t) :
    π*(rate j t*u) ≤ dpi (freq j*u) := by
  by_cases h : m ≤ j*t
  · simp only [rate,reach,Nat.sub_eq_zero_of_le h,Nat.min_zero,Nat.cast_zero,zero_div,zero_mul,mul_zero]
    exact dpi_nonneg _
  have hh : (reach j t:ℝ) ≤ (j:ℝ)*t := by exact_mod_cast (min_le_left _ _ : reach j t ≤ j*t)
  have hh' : (j:ℝ)*t + (reach j t:ℝ) ≤ 5*Q := by
    exact_mod_cast (show j*t + reach j t ≤ 5*Q by unfold reach; change j*t + _ ≤ m; omega)
  rw [show freq j = π*z j from rfl,mul_assoc]
  refine dist_between (q := 0) ?_ ?_
  · rw [Nat.cast_zero,zero_add]
    apply mul_le_mul_of_nonneg_right _ h0
    unfold rate z; field_simp; linarith
  · rw [Nat.cast_zero,zero_add,← add_mul]
    refine (mul_le_mul_of_nonneg_left hu (add_nonneg (z_nn _) (rate_nn _ _))).trans ?_
    unfold coord rate z
    have := Qpos
    field_simp
    linarith only [hh']

end
end Halfspace.G.Cert

namespace Halfspace.G.Cert
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {w : ℝ} {o j t : ℕ}

abbrev Box := List (ℕ × ℕ)

def Fits (a : Fin n → ℝ) (t : ℕ) : ℕ → Box → Prop
  | o, [] => ∀ i, o ≤ i → entry a i ≤ coord t
  | o, (x,y)::xs => coord x ≤ entry a o ∧ entry a o ≤ coord y ∧ Fits a t (o+1) xs

def limit (xs : Box) (t : ℕ) := match xs with
  | [] => t
  | (_,y)::_ => y

def lowerSq : Box → ℕ
  | [] => 0
  | (x,_)::xs => x^2 + lowerSq xs

def upperSq : Box → ℕ
  | [] => 0
  | (_,y)::xs => y^2 + upperSq xs

def chain (f : ℕ → ℕ → ℕ) (p : ℕ) : Box → ℕ
  | [] => p
  | (x,y)::xs => up (f x y * chain f p xs) P

def chainReal (f : ℕ → ℕ → ℕ) : Box → ℝ
  | [] => 1
  | (x,y)::xs => (f x y:ℝ) / P * chainReal f xs

def central (j : ℕ) (xs : Box) :=
  chain (fun x _ => cosHi (j*x) m) (gaussian (j^2 * (Q^2-lowerSq xs)) (m^2)) xs

def side (j t : ℕ) (xs : Box) :=
  chain (fun x y => cosHi (band j x y) m)
    (gaussian ((reach j t)^2 * (Q^2-upperSq xs)) ((m*t)^2)) xs

def energy (a : Fin n → ℝ) (o : ℕ) := ∑ i ∈ Ico o n, (entry a i)^2
def remaining (a : Fin n → ℝ) (j o : ℕ) := ∏ i ∈ Ico o n, |cos (freq j * entry a i)|
def bell (x : ℝ) := exp (-(π^2/2) * x)

lemma bell_anti : Antitone bell := fun _ _ h =>
  exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (by positivity)))
lemma bell_add (x y : ℝ) : bell (x+y) = bell x * bell y := by rw [bell,mul_add,exp_add]; rfl

lemma chain_nn (f : ℕ → ℕ → ℕ) (xs : Box) : 0 ≤ chainReal f xs := by
  induction xs with
  | nil => simp [chainReal]
  | cons xy xs ih => obtain ⟨x,y⟩ := xy; rw [chainReal]; positivity

lemma chain_le (f : ℕ → ℕ → ℕ) (xs : Box) {p : ℕ} {r : ℝ} (h : r ≤ (p:ℝ)/P) :
    chainReal f xs * r ≤ (chain f p xs:ℝ)/P := by
  induction xs with
  | nil => simpa [chain,chainReal]
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    rw [chainReal,mul_assoc,chain]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (product_up _ _)

lemma entry_nn (ha : Bad w a) (i : ℕ) : 0 ≤ entry a i := by
  unfold entry
  split
  · exact ha.nonneg _
  · exact le_rfl

lemma entry_anti (ha : Bad w a) : Antitone (entry a) := by
  intro i j hij
  unfold entry
  split_ifs with hi hj
  · exact ha.sorted (show (⟨i,hj⟩ : Fin n) ≤ ⟨j,hi⟩ from hij)
  · omega
  · exact ha.nonneg _
  · exact le_rfl

lemma Fits.limit_le {xs : Box} (h : Fits a t 0 xs) : entry a 0 ≤ coord (limit xs t) := by
  match xs with
  | [] => exact h 0 le_rfl
  | (_,_)::_ => exact h.2.1

lemma energy_unit (ha : Bad w a) : energy a 0 = 1 := by
  have he := Fin.sum_univ_eq_sum_range (fun i => (entry a i)^2) n
  rw [energy,← range_eq_Ico,← he]
  simpa only [entry,dite_eq_left (Fin.isLt _),Fin.eta] using (show ∑ i, a i^2 = 1 by rw [← dot_self_eq,ha.unit])

lemma prod_remaining (a : Fin n → ℝ) (j : ℕ) : prodAt a j ≤ remaining a j 0 := by
  refine (le_abs_self _).trans_eq ?_
  rw [prodAt,abs_prod,remaining,← range_eq_Ico,← Fin.prod_univ_eq_prod_range]
  simp [entry]

lemma remaining_nn (a : Fin n → ℝ) (j o : ℕ) : 0 ≤ remaining a j o := prod_nonneg fun _ _ => abs_nonneg _

lemma tail_bound {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ Ico o n,
    π * (r * entry a i) ≤ dpi (freq j * entry a i)) (ha : Bad w a) :
    remaining a j o ≤ bell (r^2 * energy a o) := by
  rw [remaining,bell,energy,mul_sum,mul_sum,Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => (abs_cos_le _).trans ?_
  apply exp_le_exp.mpr
  linarith only [pow_le_pow_left₀ (mul_nonneg pi_pos.le (mul_nonneg hr (entry_nn ha i))) (h i hi) 2]

variable {xs : Box}

lemma Fits.middle (h : Fits a t o xs) (ha : Bad w a) (hn : o + xs.length ≤ n)
    (hc : ∀ i, z j * entry a i ≤ 1/2) :
    remaining a j o ≤ chainReal (fun x _ => cosHi (j*x) m) xs *
      bell ((z j)^2 * (energy a o - lowerSq xs / (Q:ℝ)^2)) := by
  induction xs generalizing o with
  | nil =>
    simp only [lowerSq,chainReal,Nat.cast_zero,zero_div,sub_zero,one_mul]
    refine tail_bound (z_nn j) (fun i _ => ?_) ha
    have he : freq j * entry a i = π * (z j * entry a i) := mul_assoc _ _ _
    have h0 := mul_nonneg pi_pos.le (mul_nonneg (z_nn j) (entry_nn ha i))
    have hh := mul_le_mul_of_nonneg_left (hc i) pi_pos.le
    rw [he,dpi_eq (by rw [abs_of_nonneg h0]; linarith),abs_of_nonneg h0]
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    rw [Fits] at h
    rw [List.length_cons] at hn
    have ho : o < n := by omega
    have ht := ih h.2.2 (by omega)
    have hh := central_factor h.1 (hc o)
    have he : energy a o = entry a o ^ 2 + energy a (o+1) := sum_eq_sum_Ico_succ_bot ho _
    have he' : remaining a j o = |cos (freq j * entry a o)| * remaining a j (o+1) :=
      prod_eq_prod_Ico_succ_bot ho _
    rw [he',he,chainReal,lowerSq,Nat.cast_add,Nat.cast_pow,show
      (z j)^2 * (entry a o^2 + energy a (o+1) - ((x:ℝ)^2 + lowerSq xs)/(Q:ℝ)^2) =
      (z j)^2 * (entry a o^2 - coord x^2) +
      (z j)^2 * (energy a (o+1) - lowerSq xs/(Q:ℝ)^2) by unfold coord; ring,bell_add]
    refine (mul_le_mul hh ht (remaining_nn _ _ _) (by positivity)).trans_eq ?_
    unfold bell; ring

lemma Fits.outside (h : Fits a t o xs) (ha : Bad w a) (hn : o + xs.length ≤ n) (ht : 0 < t) :
    remaining a j o ≤ chainReal (fun x y => cosHi (band j x y) m) xs *
      bell ((rate j t)^2 * max 0 (energy a o - upperSq xs / (Q:ℝ)^2)) := by
  induction xs generalizing o with
  | nil =>
    have he : 0 ≤ energy a o := sum_nonneg fun _ _ => sq_nonneg _
    simp only [upperSq,chainReal,Nat.cast_zero,zero_div,sub_zero,one_mul,max_eq_right he]
    exact tail_bound (rate_nn j t) (fun i hi => tail_dist ht (entry_nn ha i) (h i (mem_Ico.mp hi).1)) ha
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    rw [Fits] at h
    rw [List.length_cons] at hn
    have ho : o < n := by omega
    have hh := interval_factor (j := j) h.1 h.2.1
    have he : energy a o = entry a o ^ 2 + energy a (o+1) := sum_eq_sum_Ico_succ_bot ho _
    have he' : remaining a j o = |cos (freq j * entry a o)| * remaining a j (o+1) :=
      prod_eq_prod_Ico_succ_bot ho _
    have hd : energy a o - upperSq ((x,y)::xs) / (Q:ℝ)^2 ≤ energy a (o+1) - upperSq xs / (Q:ℝ)^2 := by
      rw [he,upperSq,Nat.cast_add,Nat.cast_pow,add_div]
      have hs := pow_le_pow_left₀ (entry_nn ha o) h.2.1 2
      rw [coord,div_pow] at hs; linarith
    rw [he',chainReal,mul_assoc]
    refine mul_le_mul hh ((ih h.2.2 (by omega)).trans ?_) (remaining_nn _ _ _) (by positivity)
    exact mul_le_mul_of_nonneg_left (bell_anti (mul_le_mul_of_nonneg_left (max_le_max le_rfl hd)
      (sq_nonneg _))) (chain_nn _ _)

lemma Fits.central_bound (h : Fits a t 0 xs) (ha : Bad w a) (hn : xs.length ≤ n)
    (hc : 2*j*limit xs t ≤ m) (hl : lowerSq xs ≤ Q^2) :
    prodAt a j ≤ (central j xs:ℝ)/P := by
  have hu : ∀ i, z j * entry a i ≤ 1/2 := by
    intro i
    refine (mul_le_mul_of_nonneg_left ((entry_anti ha (Nat.zero_le i)).trans h.limit_le) (z_nn j)).trans ?_
    rw [coord_mul,div_le_iff₀ mpos]
    have hh : 2*((j*limit xs t:ℕ):ℝ) ≤ m := by exact_mod_cast (show 2*(j*limit xs t) ≤ m by rwa [← mul_assoc])
    linarith
  refine (prod_remaining a j).trans ((h.middle ha (by simpa) hu).trans (chain_le _ _ ?_))
  rw [energy_unit ha]
  refine gaussian_of_le (by decide : 0 < m^2) ?_
  rw [Nat.cast_mul,Nat.cast_sub hl]
  unfold m z
  push_cast
  exact le_of_eq (by have := Qpos; field_simp)

lemma Fits.side_bound (h : Fits a t 0 xs) (ha : Bad w a) (hn : xs.length ≤ n) (ht : 0 < t) :
    prodAt a j ≤ (side j t xs:ℝ)/P := by
  refine (prod_remaining a j).trans ((h.outside (j := j) ha (by simpa) ht).trans (chain_le _ _ ?_))
  rw [energy_unit ha]
  refine gaussian_of_le (by unfold m Q; positivity) ?_
  rcases le_total (upperSq xs) (Q^2) with hl | hl
  · rw [Nat.cast_mul,Nat.cast_sub hl]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
    unfold m rate
    push_cast
    exact le_of_eq (by have := Qpos; field_simp)
  · rw [Nat.sub_eq_zero_of_le hl,mul_zero,Nat.cast_zero,zero_div]
    exact mul_nonneg (sq_nonneg _) (le_max_left _ _)

end
end Halfspace.G.Cert
