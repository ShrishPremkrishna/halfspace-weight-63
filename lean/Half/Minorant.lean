import Half.Profiles
import Half.Taylor

/-! # Interpolate the cosine minorant and apply it to a sign sum -/

namespace Halfspace.G.Cert
open Real Finset
noncomputable section

def freq (j : ℕ) : ℝ := π * (j / (5 : ℝ))
def linear (f : ℕ → ℝ) : Row → ℝ
  | [] => 0
  | (j,w) :: xs => w * f j + linear f xs

def series (row : Row) (y : ℝ) := linear (fun j => 1 - cos (freq j * y)) row
def slope (row : Row) (y : ℝ) := linear (fun j => freq j * sin (freq j * y)) row
def curv (row : Row) := (π/5)^2 * accum (fun j => j*j) row

lemma cos_support (x y : ℝ) :
    cos y ≤ cos x - sin x * (y-x) + (y-x)^2/2 := by
  have hh (s t : ℝ) (ht : s ≤ t) :
      cos t ≤ cos s - sin s * (t-s) + (t-s)^2/2 := by
    have hg := le_of_deriv_nonneg
      (f := fun u => cos s - sin s * u + u^2/2 - cos (s+u))
      (f' := fun u => sin (s+u) - sin s + u) (b := t-s)
      (fun u => by
        have h := ((((hasDerivAt_id' u).const_mul (sin s)).const_sub (cos s)).add
          ((hasDerivAt_pow 2 u).div_const 2)).sub (((hasDerivAt_id' u).const_add s).cos)
        refine h.congr_deriv ?_
        ring)
      (by simp) (fun u hu _ => by
        have h := abs_sin_sub_sin_le (s+u) s
        rw [add_sub_cancel_left,abs_of_nonneg hu] at h
        linarith only [(abs_le.mp h).1]) _ (sub_nonneg.mpr ht) le_rfl
    rw [add_sub_cancel] at hg
    exact sub_nonneg.mp hg
  rcases le_total x y with h | h
  · exact hh x y h
  · have h' := hh (-x) (-y) (neg_le_neg h)
    rw [cos_neg, cos_neg, sin_neg] at h'
    linarith only [h']

lemma series_support (row : Row) (x y : ℝ) :
    series row x + slope row x * (y-x) - curv row * (y-x)^2/2 ≤ series row y := by
  unfold series slope curv
  induction row with
  | nil => simp [linear,accum]
  | cons jw xs ih =>
    obtain ⟨j,w⟩ := jw
    simp only [linear,accum,Nat.cast_add,Nat.cast_mul]
    have hc := mul_le_mul_of_nonneg_left (cos_support (freq j*x) (freq j*y)) (Nat.cast_nonneg w)
    unfold freq at *
    linarith only [ih,hc]

lemma series_even (row : Row) (y : ℝ) : series row |y| = series row y := by
  rcases abs_choice y with h | h
  · rw [h]
  · simp only [h,series,mul_neg,cos_neg]

lemma series_max (row : Row) (y : ℝ) : series row y ≤ 2 * (accum (fun _ => 1) row : ℝ) := by
  unfold series
  induction row with
  | nil => simp [linear,accum]
  | cons jw xs ih =>
    obtain ⟨j,w⟩ := jw
    simp only [linear,accum,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    linarith only [ih,mul_le_mul_of_nonneg_left (neg_one_le_cos (freq j*y)) (Nat.cast_nonneg w)]

lemma folded {period : ℕ} (hm : 0 < period) (x : ℕ) :
    cos (π * (x / (period:ℝ))) = cos (π * (foldPhase period x / (period:ℝ))) ∧ foldPhase period x ≤ period := by
  let r := x % (2*period)
  let q := x / (2*period)
  have hr : r < 2*period := Nat.mod_lt _ (by positivity)
  have he : (r:ℝ) + 2 * (period:ℝ) * q = x := by exact_mod_cast Nat.mod_add_div x (2*period)
  have h₁ : π * (x / (period:ℝ)) = π * (r / (period:ℝ)) + q * (2*π) := by
    rw [← he]; field_simp
  rw [h₁,cos_add_nat_mul_two_pi]
  change _ = cos (π * (((if r ≤ period then r else 2*period-r : ℕ):ℝ) / period)) ∧
    (if r ≤ period then r else 2*period-r) ≤ period
  split_ifs with h
  · exact ⟨rfl,h⟩
  rw [Nat.cast_sub hr.le,Nat.cast_mul,Nat.cast_ofNat,
    show π * ((2*(period:ℝ)-r)/period) = 2*π-π*(r/(period:ℝ)) by field_simp,cos_two_pi_sub]
  exact ⟨rfl,by omega⟩

variable {mesh : ℕ}

lemma series_mesh (hm : 0 < mesh) (row : Row) (i : ℕ) :
    series row (i / (mesh:ℝ)) * P ≤ accum (fun j => lossHi (5*mesh) (foldPhase (5*mesh) (j*i))) row := by
  unfold series
  induction row with
  | nil => simp [linear,accum]
  | cons jw xs ih =>
    obtain ⟨j,w⟩ := jw
    have he : freq j * (i / (mesh:ℝ)) = π * ((↑(j*i:ℕ)) / ((5*mesh:ℕ):ℝ)) := by
      unfold freq
      push_cast
      ring
    have hh := (le_div_iff₀ Ppos).mp (loss_hi (show 0 < 5*mesh by positivity) _ (folded (by positivity) (j*i)).2)
    rw [linear,accum,he,(folded (show 0 < 5*mesh by positivity) (j*i)).1,Nat.cast_add,Nat.cast_mul w]
    linarith only [ih,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg w)]

lemma curv_mesh (hm : 0 < mesh) (row : Row) : curv row / (8 * (mesh:ℝ)^2) * P ≤
    up (accum (fun j => j*j) row * piHi^2) (8*(5*mesh)^2*P) := by
  have hp : 0 < P := by decide
  refine le_trans ?_ (up_ge _ _ (by positivity))
  have hb := (le_div_iff₀ Ppos).mp pi_le
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg pi_pos.le Ppos.le) hb 2)
    (Nat.cast_nonneg (α := ℝ) (accum (fun j => j*j) row))
  unfold curv
  push_cast
  have := Ppos
  field_simp
  linarith only [hh]

lemma endpoint_sound (hm : 0 < mesh) {row : Row} {i : ℕ} (h : endpoint mesh row i = true) :
    series row (i / (mesh:ℝ)) + curv row / (8*(mesh:ℝ)^2) ≤
      B * (i / (mesh:ℝ)) + allowance := by
  unfold endpoint at h
  simp only [decide_eq_true_eq] at h
  have hh := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at hh
  have hs := series_mesh hm row i
  have hc := curv_mesh hm row
  apply le_of_mul_le_mul_right _ Ppos
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < mesh by positivity)
  have hmes : (mesh:ℝ) * (B * ((i:ℝ)/mesh) + allowance) = B*i + mesh*allowance := by
    field_simp
  have hs' := mul_le_mul_of_nonneg_left (add_le_add hs hc) (Nat.cast_nonneg (α := ℝ) mesh)
  linarith only [hh,hs',congrArg (fun x : ℝ => x*P) hmes]

lemma interpolate {x y z D L M g δ : ℝ} (hδ : 0 < δ) (hd : 0 ≤ D) (hx : x ≤ y) (hz : y ≤ z)
    (he : z-x = δ)
    (h₁ : g + L * (x-y) - D * (x-y)^2/2 + D*δ^2/8 ≤ B*x + M)
    (h₂ : g + L * (z-y) - D * (z-y)^2/2 + D*δ^2/8 ≤ B*z + M) :
    g ≤ B*y + M := by
  have ht := add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hz))
    (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hx))
  rw [show z = x + δ by linarith] at ht
  apply le_of_mul_le_mul_left _ hδ
  linarith only [ht,mul_nonneg (mul_nonneg hd hδ.le) (sq_nonneg (y-x-δ/2))]

lemma minorant {row : Row} (h : MeshOK row) (x : ℝ) :
    series row x ≤ B * |x| + allowance := by
  obtain ⟨mesh,hm,h⟩ := h
  rw [← series_even]
  set y := |x|
  rcases le_or_gt 5 y with hy | hy
  · have hh := Nat.cast_le (α := ℝ) |>.mpr h.1
    push_cast at hh
    exact (series_max row y).trans (by linarith only [hh,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) B),Nat.cast_nonneg (α := ℝ) allowance])
  let i := ⌊mesh*y⌋₊
  have hl : (i:ℝ) ≤ mesh*y := Nat.floor_le (mul_nonneg (Nat.cast_nonneg mesh) (abs_nonneg _))
  have hu : mesh*y < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hm' : (0:ℝ) < mesh := by positivity
  have hmax : i < 5*mesh := by
    exact_mod_cast (show (i:ℝ) < 5*mesh by linarith only [hl,mul_lt_mul_of_pos_left hy hm'])
  have hpoint (j : ℕ) (hj : j ≤ 5*mesh) :
      series row y + slope row y * (j / (mesh:ℝ)-y) - curv row * (j / (mesh:ℝ)-y)^2/2 +
        curv row * (1/(mesh:ℝ))^2/8 ≤ B*(j / (mesh:ℝ)) + allowance := by
    have ht := endpoint_sound hm (h.2 j hj)
    rw [show curv row * (1/(mesh:ℝ))^2/8 = curv row/(8*(mesh:ℝ)^2) by ring]
    exact (add_le_add_left (series_support row y (j / (mesh:ℝ))) _).trans ht
  refine interpolate (by positivity) (by unfold curv; positivity) ?_ ?_ ?_
    (hpoint i hmax.le) (hpoint (i+1) hmax)
  · rw [div_le_iff₀ hm']; linarith
  · rw [le_div_iff₀ hm']; push_cast; linarith
  · push_cast; ring

end
end Halfspace.G.Cert

namespace Halfspace.G.Cert
open Real Finset
noncomputable section

variable {n : ℕ} {a : Fin n → ℝ} {row : Row}

def prodAt (a : Fin n → ℝ) (j : ℕ) := ∏ i, cos (freq j * a i)

lemma series_mean (a : Fin n → ℝ) (row : Row) :
    Ex (fun x => series row (lin a x)) = linear (fun j => 1 - prodAt a j) row := by
  unfold series
  induction row with
  | nil => simp [linear]
  | cons jw xs ih =>
    obtain ⟨j,w⟩ := jw
    have he := Ex_cos (freq j • a) 0
    simp only [lin_smul,add_zero,cos_zero,one_mul,Pi.smul_apply,smul_eq_mul] at he
    simp only [linear]; rw [Ex_add,Ex_mul_left,Ex_sub,Ex_const,he,ih]; rfl

lemma weighted_mean (h : MeshOK row) (a : Fin n → ℝ) :
    linear (fun j => 1 - prodAt a j) row ≤ B * Ex (fun x => |lin a x|) + allowance := by
  have ht := Ex_mono (fun x => minorant h (lin a x))
  rwa [series_mean,Ex_add,Ex_mul_left,Ex_const] at ht

lemma lin_bound {f : ℕ → ℕ}
    (hf : ∀ jw ∈ row, prodAt a jw.1 ≤ (f jw.1:ℝ) / P) :
    (accum (fun _ => P) row : ℝ) - accum f row ≤
      P * linear (fun j => 1 - prodAt a j) row := by
  induction row with
  | nil => simp [accum,linear]
  | cons jw xs ih =>
    obtain ⟨j,w⟩ := jw
    have hh : prodAt a j * P ≤ f j := (le_div_iff₀ Ppos).mp (hf (j,w) (by simp))
    have ht := ih fun jw hj => hf jw (List.mem_cons_of_mem _ hj)
    simp only [linear,accum,Nat.cast_add,Nat.cast_mul]
    linarith only [ht,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg w)]

end

def passes (num den : ℕ) (row : Row) (f : ℕ → ℕ) : Bool :=
  let v := accum (fun _ => P) row - (accum f row + allowance*P)
  decide (num*(P*B)^2 ≤ den*v^2)

lemma passes_sound {n : ℕ} {a : Fin n → ℝ} {num den : ℕ} (hd : 0 < den)
    (ha : Bad ((num:ℝ)/den) a) {row : Row} (h : MeshOK row) {f : ℕ → ℕ}
    (hf : ∀ jw ∈ row, prodAt a jw.1 ≤ (f jw.1:ℝ)/P) (hp : passes num den row f = true) : False := by
  let v := accum (fun _ => P) row - (accum f row + allowance*P)
  have hv : (v:ℝ) ≤ (P:ℝ)*B * Ex (fun x => |lin a x|) := by
    have hn : 0 ≤ Ex (fun x => |lin a x|) := Ex_nonneg fun _ => abs_nonneg _
    unfold v
    rcases le_total (accum f row + allowance*P) (accum (fun _ => P) row) with h₁ | h₁
    · rw [Nat.cast_sub h₁,Nat.cast_add,Nat.cast_mul]
      linarith only [lin_bound hf,mul_le_mul_of_nonneg_left (weighted_mean h a) Ppos.le]
    · rw [Nat.sub_eq_zero_of_le h₁,Nat.cast_zero]; positivity
  have hv' := pow_le_pow_left₀ (Nat.cast_nonneg _) hv 2
  have hpb : 0 < ((P:ℝ)*B)^2 := by norm_num [P,B]
  unfold passes at hp
  simp only [decide_eq_true_eq] at hp
  have hh : (num:ℝ)*((P:ℝ)*B)^2 ≤ den*(v:ℝ)^2 := by exact_mod_cast hp
  have hm := (lt_div_iff₀ (by positivity : (0:ℝ) < den)).mp ha.moment
  linarith only [hh,mul_lt_mul_of_pos_right hm hpb,mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg den)]

end Halfspace.G.Cert
