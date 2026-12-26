import Half.JointTest

/-! # Center the two groups and average over permutations -/

namespace Halfspace.Y.Matching
open Finset
noncomputable section

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
variable {n : ℕ}

def avg (F : Perm n → ℝ) := (∑ σ, F σ) / Fintype.card (Perm n)

lemma avg_const (c : ℝ) : avg (fun _ : Perm n => c) = c := by
  have h : 0 < (Fintype.card (Perm n) : ℝ) := by positivity
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

lemma avg_congr {F G : Perm n → ℝ} (h : ∀ σ, F σ = G σ) : avg F = avg G := by
  rw [funext h]

lemma avg_mono {F G : Perm n → ℝ} (h : ∀ σ, F σ ≤ G σ) : avg F ≤ avg G :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

lemma avg_sum {ι : Type*} (s : Finset ι) (F : ι → Perm n → ℝ) :
    avg (fun σ => ∑ i ∈ s, F i σ) = ∑ i ∈ s, avg (F i) := by
  unfold avg; rw [sum_comm, sum_div]

lemma avg_add (F G : Perm n → ℝ) :
    avg (fun σ => F σ + G σ) = avg F + avg G := by rw [avg, sum_add_distrib, add_div]; rfl

lemma avg_sub (F G : Perm n → ℝ) :
    avg (fun σ => F σ - G σ) = avg F - avg G := by rw [avg, sum_sub_distrib, sub_div]; rfl

lemma avg_mul (c : ℝ) (F : Perm n → ℝ) : avg (fun σ => c * F σ) = c * avg F := by
  rw [avg, ← mul_sum, mul_div_assoc]; rfl

lemma avg_mul' (c : ℝ) (F : Perm n → ℝ) : avg (fun σ => F σ * c) = avg F * c := by
  rw [avg, avg, ← sum_mul, div_mul_eq_mul_div]

lemma avg_div (c : ℝ) (F : Perm n → ℝ) : avg (fun σ => F σ / c) = avg F / c := by
  simp only [div_eq_mul_inv, avg_mul']

lemma avg_perm (p : Perm n) (F : Perm n → ℝ) :
    avg (fun σ => F (p.trans σ)) = avg F := by
  unfold avg
  exact congrArg (fun t : ℝ => t / Fintype.card (Perm n)) (Equiv.sum_comp (Equiv.mulRight p) F)

end
end Halfspace.Y.Matching

namespace Halfspace.G
open Real Finset
noncomputable section
variable {n h k q : ℕ}

def μ (v : Fin n → ℝ) := (∑ i, v i) / n
def centered (v : Fin n → ℝ) := fun i => v i - μ v
def δ (v : Fin h → ℝ) (u : Fin k → ℝ) := μ v - 2 * μ u
def total (x : Cube n) := lin (fun _ => 1) x
def value (x : Cube h) (y : Cube k) := 2 * total x + total y
def twoMean (h k : ℕ) := blockMean h k (fun _ v => |v|)
def offMean (h k : ℕ) := blockMean h k (fun s v => s * Real.sign v)
def tieMass (h k : ℕ) := blockMean h k (fun _ v => if v = 0 then 1 else 0)
def tieFirst (h k : ℕ) := blockMean h k (fun s v => if v = 0 then |s| else 0)
def tieAbs (v : Fin h → ℝ) (u : Fin k → ℝ) (b : Fin q → ℝ) :=
  Ex fun x => Ex fun y => if value x y = 0 then shifted b (lin v x + lin u y) else 0

structure Groups (v : Fin h → ℝ) (u : Fin k → ℝ) (b : Fin q → ℝ) : Prop where
  unit : dot v v + dot u u + dot b b = 1
  perp : 2 * (∑ i, v i) + (∑ j, u j) = 0

def SlopeBound (h k : ℕ) (Y : ℝ) : Prop :=
  ∀ {q : ℕ} (v : Fin h → ℝ) (u : Fin k → ℝ) (b : Fin q → ℝ), Groups v u b →
    Y ≤ (offMean h k - 2*h*twoMean h k/(4*(h:ℝ)+k)) * δ v u + tieAbs v u b

lemma sum_mu (hn : 0 < n) (v : Fin n → ℝ) : (∑ i, v i) = n * μ v := by
  unfold μ; field_simp

lemma centered_sum (hn : 0 < n) (v : Fin n → ℝ) : ∑ i, centered v i = 0 := by
  simp only [centered, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_mu hn v, sub_self]

lemma centered_norm (hn : 0 < n) (v : Fin n → ℝ) :
    dot (centered v) (centered v) = dot v v - n * μ v ^ 2 := by
  simp only [dot_self_eq, centered, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul, ← mul_sum, sum_mu hn v]
  ring

lemma Groups.means {v : Fin h → ℝ} {u : Fin k → ℝ} {b : Fin q → ℝ}
    (g : Groups v u b) (hh : 0 < h) (hk : 0 < k) :
    μ v = k * δ v u / (4*(h:ℝ)+k) ∧ μ u = -2*h*δ v u/(4*(h:ℝ)+k) := by
  have hp := g.perp
  rw [sum_mu hh, sum_mu hk] at hp
  unfold δ
  constructor <;> field_simp <;> linarith

lemma Groups.energy {v : Fin h → ℝ} {u : Fin k → ℝ} {b : Fin q → ℝ}
    (g : Groups v u b) (hh : 0 < h) (hk : 0 < k) :
    δ v u ^ 2 * h * k / (4*(h:ℝ)+k) + dot (centered v) (centered v) +
      dot (centered u) (centered u) + dot b b = 1 := by
  have he : δ v u ^ 2 * h * k / (4*(h:ℝ)+k) = h * μ v ^ 2 + k * μ u ^ 2 := by
    rw [(g.means hh hk).1, (g.means hh hk).2]
    field_simp; ring
  rw [he, centered_norm hh, centered_norm hk]
  linarith [g.unit]

end
end Halfspace.G

namespace Halfspace.G
open Real Finset Y.Matching
noncomputable section
variable {n h k q : ℕ}

def shuffle (σ : Perm n) : Equiv.Perm (Cube n) := Equiv.arrowCongr σ (Equiv.refl Bool)

lemma shuffle_apply (σ : Perm n) (x : Cube n) (i : Fin n) : shuffle σ x i = x (σ.symm i) := rfl

lemma shuffled_lin (σ : Perm n) (x : Cube n) (v : Fin n → ℝ) :
    lin v (shuffle σ x) = lin (fun i => v (σ i)) x := by
  rw [lin, ← Equiv.sum_comp σ]
  simp [shuffle_apply, lin]

lemma shuffled_total (σ : Perm n) (x : Cube n) : total (shuffle σ x) = total x :=
  shuffled_lin _ _ _

lemma avg_coord (v : Fin n → ℝ) (i : Fin n) :
    avg (fun σ => v (σ i)) = μ v := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from Nat.zero_lt_of_lt i.isLt)
  have hh (j : Fin n) : avg (fun σ => v (σ j)) = avg (fun σ => v (σ i)) := by
    rw [← avg_perm (Equiv.swap i j) (fun σ => v (σ i))]
    simp
  have he := avg_congr (fun σ : Perm n => Equiv.sum_comp σ v)
  rw [avg_const, avg_sum] at he
  simp only [hh, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  rw [μ, eq_div_iff hn.ne', mul_comm, he]

lemma avg_lin (x : Cube n) (v : Fin n → ℝ) :
    avg (fun σ => lin v (shuffle σ x)) = μ v * total x := by
  simp only [shuffled_lin]
  simp only [total, lin, avg_sum, avg_mul', avg_coord, mul_sum, one_mul]

lemma ex_avg (F : Cube k → Perm n → ℝ) :
    Ex (fun x => avg (F x)) = avg (fun σ => Ex fun x => F x σ) := by
  unfold Ex avg
  rw [← sum_div, ← sum_div, sum_comm]; ring

lemma ex_shuffle (F : Cube n → ℝ) : Ex (fun x => avg (fun σ => F (shuffle σ x))) = Ex F := by
  rw [ex_avg]
  simp only [Ex_equiv, avg_const]

lemma ex_shuffle₂ (F : Cube h → Cube k → ℝ) :
    Ex (fun x => Ex fun y => avg fun σ => avg fun τ => F (shuffle σ x) (shuffle τ y)) =
      Ex (fun x => Ex fun y => F x y) := by
  simp only [ex_avg, Ex_equiv, avg_const]
  exact (avg_congr fun σ => Ex_equiv (shuffle σ) (fun x => Ex (F x))).trans (avg_const _)

lemma avg_off (hh : 0 < h) (hk : 0 < k) {v : Fin h → ℝ} {u : Fin k → ℝ} {b : Fin q → ℝ}
    (g : Groups v u b) (x : Cube h) (y : Cube k) :
    avg (fun σ => avg fun τ => Real.sign (value (shuffle σ x) (shuffle τ y)) *
      (lin v (shuffle σ x) + lin u (shuffle τ y))) =
      (total x * Real.sign (value x y) - 2*h/(4*(h:ℝ)+k) * |value x y|) * δ v u := by
  have he : μ v * total x + μ u * total y =
      (total x - 2*h/(4*(h:ℝ)+k) * value x y) * δ v u := by
    rw [(g.means hh hk).1, (g.means hh hk).2, value]; field_simp; ring
  simp only [value, shuffled_total, avg_mul, avg_add, avg_const, avg_lin]
  rw [he, ← sign_mul_abs' (2 * total x + total y)]
  unfold value; ring

lemma avg_tie (v : Fin h → ℝ) (u : Fin k → ℝ) (b : Fin q → ℝ) :
    tieAbs v u b = Ex fun x => Ex fun y =>
      if value x y = 0 then
        avg (fun σ => avg fun τ => shifted b (lin v (shuffle σ x) + lin u (shuffle τ y))) else 0 := by
  unfold tieAbs
  rw [← ex_shuffle₂]
  refine Ex_congr fun x => Ex_congr fun y => ?_
  have hg (σ : Perm h) (τ : Perm k) : value (shuffle σ x) (shuffle τ y) = value x y := by simp [value, shuffled_total]
  simp only [hg]
  by_cases he : value x y = 0 <;> simp [he, avg_const]

lemma total_sum (n : ℕ) (f : ℝ → ℝ) :
    (∑ x : Cube n, f (total x)) =
      ∑ i ∈ range (n+1), (n.choose i : ℝ) * f (2*(i:ℝ)-n) := by
  let j (x : Cube n) := #{i | x i = true}
  have h (x : Cube n) : j x ∈ range (n+1) := by
    rw [mem_range, Nat.lt_succ_iff]
    simpa using card_le_univ (univ.filter fun i => x i = true)
  have he (x : Cube n) : f (total x) = ∑ i ∈ range (n+1),
      if j x = i then f (2*(i:ℝ)-n) else 0 := by
    rw [sum_ite_eq, ite_eq_left (h x), total, lin_one]
  rw [sum_congr rfl (fun x _ => he x), sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, show #{x : Cube n | j x = i} = _ from card_plus n i]

lemma block_formula (h k : ℕ) (f : ℝ → ℝ → ℝ) :
    blockMean h k f = Ex (fun x : Cube h => Ex fun y : Cube k => f (total x) (value x y)) := by
  unfold blockMean Ex value
  rw [← sum_div, div_div, pow_add, mul_comm ((2:ℝ)^k)]
  congr 1
  rw [total_sum h (fun t => ∑ y : Cube k, f t (2*t + total y))]
  refine sum_congr rfl fun i _ => ?_
  rw [total_sum k (fun t => f (2*i-h) (2*(2*i-h)+t)), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← add_sub_assoc]

end
end Halfspace.G
