import Half.Profiles
import Half.SliceCube
import Half.SliceMoment
import Half.Szarek

/-! # Support tests for tied forms and even flat blocks -/

namespace Halfspace.G
open Real Finset
noncomputable section
variable {n : ℕ} {a b v : Fin n → ℝ} {d w r t C : ℝ}

/-- Right derivative of the absolute moment in the direction v. -/
def slope (b v : Fin n → ℝ) :=
  Ex (fun x => Real.sign (lin b x) * lin v x) +
    Ex (fun x => |lin v x| * (if lin b x = 0 then 1 else 0))

lemma test_le (a c : Fin n → ℝ) :
    Ex (fun x => Real.sign (lin a x) * lin c x) ≤ √(dot c c * W a) := by
  rw [Ex_mul_lin, W, ← dot_self_eq]
  exact le_sqrt_of_sq_le (dot_cs _ _)

/-- The coefficient of the block can vary with the signs. This allows a single
test for two pairs with different means. -/
lemma switch_test (hf : ∀ x, lin a x ≠ 0) (hv : dot v v = 1) (ho : dot b v = 0)
    {τ : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t)
    (hs : ∀ x, ∃ α, lin a x = α * lin b x + τ * lin v x ∧ r * τ ≤ α * t) :
    r * Ex (fun x => |lin b x|) + t * slope b v ≤ √((r ^ 2 * dot b b + t ^ 2) * W a) := by
  let c := r • b + t • v
  have hc : dot c c = r ^ 2 * dot b b + t ^ 2 := by
    unfold c
    rw [dot_add_self, dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right,
      dot_smul_left, dot_smul_right, ho, hv]
    ring
  have hp (x : Cube n) : r * |lin b x| + t * (Real.sign (lin b x) * lin v x +
      |lin v x| * (if lin b x = 0 then 1 else 0)) ≤ Real.sign (lin a x) * lin c x := by
    obtain ⟨α, he, hi⟩ := hs x
    have hn := hf x
    rw [he] at hn
    unfold c
    rw [he, lin_add, lin_smul, lin_smul]
    exact Y.pair_point ht hτ hi _ _ hn
  have h := (Ex_mono hp).trans (test_le a c)
  rw [Ex_add, Ex_mul_left, Ex_mul_left, Ex_add, hc] at h
  exact h

lemma perpendicular (ha : dot a a = 1) (hf : ∀ x, lin a x ≠ 0)
    (hb : dot b b = d) (hd : 0 < d) (hz : ∃ x, lin b x = 0) :
    ∃ (τ : ℝ) (v : Fin n → ℝ), 0 < τ ∧ dot v v = 1 ∧ dot b v = 0 ∧
      a = (dot a b / d) • b + τ • v ∧ (dot a b / d) ^ 2 * d + τ ^ 2 = 1 := by
  let α := dot a b / d
  let z := a - α • b
  have hn : z ≠ 0 := by
    intro he
    obtain ⟨x, hx⟩ := hz
    apply hf x
    rw [show a = α • b from sub_eq_zero.mp he, lin_smul, hx, mul_zero]
  have he : dot z b = 0 := by
    unfold z α
    rw [dot_sub_left, dot_smul_left, hb, div_mul_cancel₀ _ hd.ne', sub_self]
  have hτ := hat_pos hn
  refine ⟨_, hat z, hτ, hat_self hn, ?_, ?_, ?_⟩
  · rw [dot_comm, hat_dot, he, mul_zero]
  · rw [hat, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
    unfold z α; abel
  · rw [sq_sqrt (dot_self_nonneg z)]
    unfold z α
    rw [dot_sub_self, dot_smul_right, dot_smul_left, dot_smul_right, hb, ha]
    field_simp
    ring

/-- The projection rule with b left unnormalized, and r the coefficient of b. -/
lemma projection (hf : ∀ x, lin a x ≠ 0) (hb : dot b b = d)
    {α τ : ℝ} (hτ : 0 < τ) (hv : dot v v = 1) (ho : dot b v = 0)
    (ha : a = α • b + τ • v) (hs : α ^ 2 * d + τ ^ 2 = 1)
    (hr : 0 ≤ r) (hl : r ≤ α) (ht : 0 ≤ t) (hu : r ^ 2 * d + t ^ 2 = 1) :
    r * Ex (fun x => |lin b x|) + t * slope b v ≤ √(W a) := by
  have hc : r * τ ≤ α * t := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (hr.trans hl) ht)
    rw [mul_pow, mul_pow]
    linarith [pow_le_pow_left₀ hr hl 2, congrArg (fun x => r ^ 2 * x) hs,
      congrArg (fun x => α ^ 2 * x) hu]
  have hh := switch_test hf hv ho hτ ht (r := r) (fun x => ⟨α, by rw [ha, lin_add, lin_smul, lin_smul], hc⟩)
  rwa [hb, hu, one_mul] at hh

lemma projected_test (ha : dot a a = 1) (hf : ∀ x, lin a x ≠ 0)
    (hb : dot b b = d) (hd : 0 < d) (hz : ∃ x, lin b x = 0)
    (hc : 0 ≤ C) (hle : C ≤ dot a b) :
    ∃ (τ : ℝ) (v : Fin n → ℝ), 0 < τ ∧ dot v v = 1 ∧ dot b v = 0 ∧
      a = (dot a b / d) • b + τ • v ∧ (dot a b / d) ^ 2 * d + τ ^ 2 = 1 ∧
      C / d * Ex (fun x => |lin b x|) + √(1 - C ^ 2 / d) * slope b v ≤ √(W a) := by
  obtain ⟨τ, v, hτ, hv, ho, he, hu⟩ := perpendicular ha hf hb hd hz
  refine ⟨τ, v, hτ, hv, ho, he, hu, projection hf hb hτ hv ho he hu
    (by positivity) (by gcongr) (sqrt_nonneg _) ?_⟩
  have hh := dot_cs a b
  rw [ha, one_mul, hb] at hh
  have h1 := (pow_le_pow_left₀ hc hle 2).trans hh
  rw [sq_sqrt (sub_nonneg.mpr ((div_le_one hd).mpr h1))]
  field_simp
  ring

lemma score_test (ha : dot a a = 1) (hf : ∀ x, lin a x ≠ 0) (hw : W a < w)
    (hb : dot b b = d) (hd : 0 < d) (hz : ∃ x, lin b x = 0)
    (hc : 0 ≤ C) {Y : ℝ} (hy : ∀ v, dot v v = 1 → dot b v = 0 → Y ≤ slope b v)
    (ht : √w ≤ Ex (fun x => |lin b x|) * C / d + Y * √(1 - C ^ 2 / d)) :
    dot a b < C := by
  by_contra! hle
  obtain ⟨_, v, _, hv, ho, _, _, hh⟩ := projected_test ha hf hb hd hz hc hle
  have h0 : 0 ≤ W a := sum_nonneg fun _ _ => sq_nonneg _
  have h1 := sqrt_lt_sqrt h0 hw
  rw [div_mul_eq_mul_div, mul_comm C] at hh
  linarith [mul_le_mul_of_nonneg_left (hy v hv ho) (sqrt_nonneg (1 - C ^ 2 / d))]

end
end Halfspace.G

namespace Halfspace.G
open Real Finset
noncomputable section
variable {n k q : ℕ} {C w : ℝ}

def front (k : ℕ) {q : ℕ} (a : Fin (k + q) → ℝ) : Fin k → ℝ := fun i => a (Fin.castAdd q i)
def back (k : ℕ) {q : ℕ} (a : Fin (k + q) → ℝ) : Fin q → ℝ := fun i => a (Fin.natAdd k i)
def flat (k q : ℕ) : Fin (k + q) → ℝ := Fin.append (fun _ => 1) 0

lemma dot_split (a b : Fin (k + q) → ℝ) :
    dot a b = dot (front k a) (front k b) + dot (back k a) (back k b) := by
  unfold dot
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin k ⊕ Fin q ≃ Fin (k+q)), Fintype.sum_sum_type]
  rfl

lemma lin_split (a : Fin (k + q) → ℝ) (x : Cube k) (y : Cube q) :
    lin a (Y.join finSumFinEquiv (x,y)) = lin (front k a) x + lin (back k a) y :=
  Y.lin_join _ _ _ _

lemma front_append (a : Fin k → ℝ) (b : Fin q → ℝ) : front k (Fin.append a b) = a := by
  funext i; simp [front]
lemma back_append (a : Fin k → ℝ) (b : Fin q → ℝ) : back k (Fin.append a b) = b := by
  funext i; simp [back]

lemma lin_flat (x : Cube k) (y : Cube q) :
    lin (flat k q) (Y.join finSumFinEquiv (x,y)) = lin (fun _ => 1) x := by
  rw [lin_split, flat, front_append, back_append, lin_zero, add_zero]

lemma dot_flat (a : Fin (k + q) → ℝ) : dot (flat k q) a = ∑ i, front k a i := by
  rw [dot_split, flat, front_append, back_append, dot_zero_left, add_zero, dot]
  simp

lemma flat_norm (k q : ℕ) : dot (flat k q) (flat k q) = k := by
  rw [dot_flat, flat, front_append]; simp

lemma head_front (a : Fin (k + q) → ℝ) : headSum a k = ∑ i, front k a i := by
  rw [headSum, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp [entry, front, show i.val < k + q by omega]; rfl

lemma score_flat (a : Fin (k + q) → ℝ) : score a 0 k = dot a (flat k q) := by
  rw [score, zero_add, dot_comm, dot_flat, ← head_front]
  simp [headSum]

lemma flat_zero (he : Even k) : ∃ x, lin (flat k q) x = 0 := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Y.Slice k) by exact_mod_cast Y.slice_pos k)
  exact ⟨Y.join finSumFinEquiv (x.val, fun _ : Fin q => true), by
    rw [lin_flat, Y.block_zero he]; exact x.property⟩

lemma mean_lin (b : Fin n → ℝ) : Ex (lin b) = 0 := by
  have h := Ex_equiv neg (lin b)
  simp only [lin_neg, Ex_neg] at h
  linarith

lemma flat_linear (hk : 0 < k) (he : Even k) (v : Fin (k + q) → ℝ) :
    Ex (fun x => Real.sign (lin (flat k q) x) * lin v x) = Y.pn k * dot (flat k q) v := by
  rw [Y.Ex_join (finSumFinEquiv : Fin k ⊕ Fin q ≃ _), dot_flat]
  simp only [lin_flat, lin_split v, Ex_mul_left, Ex_add, Ex_const, mean_lin, add_zero]
  rw [Ex_mul_lin, dot, mul_sum]
  exact sum_congr rfl fun i _ => by rw [Y.block_coef he hk, mul_comm]

lemma flat_moment (hk : 0 < k) (he : Even k) :
    Ex (fun x => |lin (flat k q) x|) = k * Y.pn k := by
  have h := flat_linear hk he (flat k q)
  simp only [sign_mul_abs', flat_norm] at h; exact h.trans (mul_comm _ _)

lemma flat_slope (hk : 0 < k) (he : Even k) {v : Fin (k + q) → ℝ} (ho : dot (flat k q) v = 0) :
    slope (flat k q) v = Y.pn k * Y.E (fun x y => |Y.form (front k v) (back k v) x y|) := by
  rw [slope, flat_linear hk he, ho, mul_zero, zero_add,
    Y.Ex_join (finSumFinEquiv : Fin k ⊕ Fin q ≃ _), Y.E]
  simp only [Y.form]
  rw [← Y.on_slice he
      (fun x => Ex fun y => |lin (front k v) x + lin (back k v) y|)]
  refine Ex_congr fun x => ?_
  simp only [lin_flat, lin_split v]
  split_ifs <;> simp

lemma crossing_sqrt {M Y : ℝ} (hm : 0 ≤ M) (hy : 0 ≤ Y) (hd : 0 < k)
    (hc : Crossing w k M (Y ^ 2) C) :
    √w ≤ M * C / k + Y * √(1 - C ^ 2 / k) := by
  obtain ⟨h0, h1, h2⟩ := hc
  have hk : 0 < (k : ℝ) := by positivity
  have hn : 0 ≤ 1 - C ^ 2 / (k : ℝ) := sub_nonneg.mpr ((div_le_one hk).mpr h1)
  set x := M * C / k
  set y := Y * √(1 - C ^ 2 / k)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy' : 0 ≤ y := by unfold y; positivity
  have he : y ^ 2 = Y ^ 2 * (1 - C ^ 2 / k) := by unfold y; rw [mul_pow, sq_sqrt hn]
  change w ≤ x ^ 2 + _ ∨ (w - x ^ 2 - _) ^ 2 ≤ 4 * x ^ 2 * _ at h2
  rw [← he] at h2
  rw [sqrt_le_left (by positivity)]
  rcases h2 with h | h
  · nlinarith
  have hh : w - x ^ 2 - y ^ 2 ≤ 2 * x * y := le_of_sq_le_sq (by linarith) (by positivity)
  linarith

theorem flat_cap (hr : FlatRow w k C) : Cap w 0 k C := by
  obtain ⟨hk, he, hc⟩ := hr
  intro n a hn h
  rw [zero_add] at hn
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [score_flat]
  have hp : 0 ≤ Y.pn k := by unfold Y.pn; positivity
  have hm : 0 ≤ Y.m0 k := sqrt_nonneg _
  have hpos : 0 < k := by omega
  have hsq : (Y.pn k * Y.m0 k) ^ 2 = Y.pn k ^ 2 * (1 - 1 / ((k:ℝ) - 1) ^ 2) / 2 := by
    have h1 : 6 ≤ (k : ℝ) := by exact_mod_cast hk
    have h2 : 1 ≤ ((k:ℝ) - 1) ^ 2 := by nlinarith
    have h3 : 1 / ((k:ℝ) - 1) ^ 2 ≤ 1 := (div_le_one (by linarith)).mpr h2
    rw [mul_pow, Y.m0, sq_sqrt (by linarith)]
    ring
  change Crossing w k (k * Y.pn k) (Y.pn k ^ 2 * (1 - 1 / ((k:ℝ) - 1) ^ 2) / 2) C at hc
  rw [← hsq] at hc
  refine (score_test h.unit h.free h.small (flat_norm k q) (by positivity) (flat_zero he) hc.1
    (Y := Y.pn k * Y.m0 k) ?_ ?_).le
  · intro v hv ho
    rw [flat_slope hpos he ho]
    rw [dot_flat] at ho
    have hh := Y.form_lower (by omega) he ho (back k v)
    rw [← dot_split, hv, sqrt_one, mul_one] at hh
    exact mul_le_mul_of_nonneg_left hh hp
  · rw [flat_moment hpos he]
    exact crossing_sqrt (by positivity) (by positivity) hpos hc

end
end Halfspace.G
