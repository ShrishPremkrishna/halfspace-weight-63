import Half.Product

/-! # A positive product gives a sorted block with even parity -/

namespace Halfspace.G.Cert
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {w : ℝ} {j t o : ℕ} {xs : Box}

/-- Threshold sets of a decreasing integer vector are initial intervals. -/
lemma initial {p : Fin n → Prop} [DecidablePred p] (hp : ∀ i l, i ≤ l → p l → p i)
    (i : Fin n) : p i ↔ i.val < (univ.filter p).card := by
  constructor
  · intro hi
    have hh : Iic i ⊆ univ.filter p := fun l hl =>
      mem_filter.mpr ⟨mem_univ _,hp l i (mem_Iic.mp hl) hi⟩
    simpa using card_le_card hh
  · contrapose!
    intro hi
    have hh : univ.filter p ⊆ Iio i := fun l hl =>
      mem_Iio.mpr (lt_of_not_ge fun h => hi (hp i l h (mem_filter.mp hl).2))
    simpa using card_le_card hh

lemma sorted_block {b : Fin n → ℤ} (hb : Antitone b) (hl : ∀ i, 0 ≤ b i)
    (hu : ∀ i, b i ≤ 2) (he : (∑ i, b i) % 2 = 0) :
    ∃ h k, h+k ≤ n ∧ Even k ∧ X.kr b = block n h k ∧
      ∀ i, i.val < h → b i = 2 := by
  let H := univ.filter (fun i => 2 ≤ b i)
  let K := univ.filter (fun i => 1 ≤ b i)
  have hs : H ⊆ K := fun i hi => mem_filter.mpr ⟨mem_univ _,by have := (mem_filter.mp hi).2; omega⟩
  have hh := card_le_card hs
  have hk : K.card ≤ n := by simpa using card_le_univ K
  have h2 (i) : 2 ≤ b i ↔ i.val < H.card := initial (p := fun i => 2 ≤ b i)
    (fun _ _ hi hi' => hi'.trans (hb hi)) i
  have h1 (i) : 1 ≤ b i ↔ i.val < K.card := initial (p := fun i => 1 ≤ b i)
    (fun _ _ hi hi' => hi'.trans (hb hi)) i
  have hi (i) : b i = (if 2 ≤ b i then 1 else 0) + (if 1 ≤ b i then 1 else 0) := by
    have := hl i; have := hu i
    split_ifs <;> omega
  refine ⟨H.card,K.card-H.card,by omega,?_,?_,fun i h => le_antisymm (hu i) ((h2 i).mpr h)⟩
  · have hsum : ∑ i, b i = (H.card:ℤ) + K.card := by
      rw [sum_congr rfl fun i _ => hi i,sum_add_distrib]
      simp [H,K]
    rw [hsum] at he
    rw [even_iff_two_dvd,Nat.dvd_iff_mod_eq_zero]; omega
  · ext i
    rw [X.kr,hi,block,Nat.add_sub_of_le hh]
    simp only [Int.cast_add, apply_ite Int.cast, Int.cast_one, Int.cast_zero,h1,h2]

def twosAbove (j : ℕ) : Box → ℕ
  | [] => 0
  | (_,y)::ys => (if 3*m ≤ 2*j*y then 1 else 0) + twosAbove j ys

def maxTwos (j t : ℕ) (xs : Box) :=
  if 3*m ≤ 2*j*t then 16 else min 16 (twosAbove j xs)

lemma Fits.twos_limit {h : ℕ} (hs : Fits a t o xs) (ht : 2*j*t < 3*m)
    (hh : ∀ i, i < h → 3/2 ≤ z j * entry a i) : h ≤ o + twosAbove j xs := by
  have h₁ {o : ℕ} (x : ℕ) (hx : entry a o ≤ coord x) (ho : o < h) : 3*m ≤ 2*j*x := by
    have hg := (hh o ho).trans (mul_le_mul_of_nonneg_left hx (z_nn j))
    rw [coord_mul,le_div_iff₀ mpos,Nat.cast_mul] at hg
    exact_mod_cast (show 3*(m:ℝ) ≤ 2*j*x by linarith)
  induction xs generalizing o with
  | nil =>
    rw [twosAbove,add_zero]
    exact le_of_not_gt fun ho => ht.not_ge (h₁ t (hs o le_rfl) ho)
  | cons xy ys ih =>
    obtain ⟨x,y⟩ := xy
    rw [Fits] at hs
    rw [twosAbove]
    by_cases ho : o < h
    · rw [ite_eq_left (h₁ y hs.2.1 ho),← add_assoc]
      exact ih hs.2.2
    · omega

def firstLo : Box → ℕ
  | [] => 0
  | (x,_)::_ => x

def cost (a : Fin n → ℝ) (j h k : ℕ) : ℝ :=
  (z j)^2 + (4*(h:ℝ)+k) - 2*z j*score a h k

lemma positive_block (ha : Bad w a) (hs : Fits a t 0 xs)
    (hl : 2*j*limit xs t < 5*m) (hp : 0 < prodAt a j) :
    ∃ h k, h+k ≤ n ∧ Even k ∧ prodAt a j ≤ bell (cost a j h k) ∧
      (h+k = 0 → 2*j*firstLo xs ≤ m) ∧ (h ≤ 16 → h ≤ maxTwos j t xs) := by
  let b := Z.nearest a (freq j)
  have hb (i) : b i = round (z j * a i) := by
    unfold b Z.nearest
    rw [show freq j = π*z j from rfl,mul_assoc,mul_div_cancel_left₀ _ pi_pos.ne']
  have hr (i) : |z j*a i - (b i:ℝ)| ≤ 1/2 := by rw [hb]; exact abs_sub_round _
  have hsort : Antitone b := by
    intro i l hil
    rw [hb,hb,round_eq,round_eq]
    exact Int.floor_mono (by gcongr; exact z_nn _; exact ha.sorted hil)
  have hn (i) : 0 ≤ b i := by
    have hh : 0 ≤ z j*a i := mul_nonneg (z_nn _) (ha.nonneg _)
    rw [hb,round_eq]
    exact Int.floor_nonneg.mpr (by linarith)
  have hu (i) : b i ≤ 2 := by
    have hi : a i ≤ coord (limit xs t) := by
      simpa [entry] using (entry_anti ha (Nat.zero_le i.val)).trans hs.limit_le
    have hz := mul_le_mul_of_nonneg_left hi (z_nn j)
    rw [coord_mul] at hz
    have hlt : (↑(j*limit xs t:ℕ):ℝ)/m < 5/2 := by
      rw [div_lt_iff₀ mpos]
      have : 2*((j*limit xs t:ℕ):ℝ) < 5*m := by exact_mod_cast (show 2*(j*limit xs t) < 5*m by rwa [← mul_assoc])
      linarith
    have : (b i:ℝ) < 3 := by linarith [(abs_le.mp (hr i)).1]
    have : b i < 3 := by exact_mod_cast this
    omega
  have he : (∑ i, b i) % 2 = 0 := by
    by_contra h
    have ho : Odd (∑ i, b i) := by rw [Int.odd_iff]; omega
    have hprod (s : Finset (Fin n)) :
        ∏ i ∈ s, cos (dpi (freq j * a i)) =
          (-1 : ℝ) ^ (∑ i ∈ s, b i) * ∏ i ∈ s, cos (freq j * a i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [prod_insert hi,sum_insert hi,prod_insert hi,ih,zpow_add₀ (by norm_num),
          dpi,cos_abs,mul_comm π,cos_sub_int_mul_pi]
        unfold b Z.nearest; ring
    have h1 := hprod univ
    simp only [← abs_cos_dpi,← abs_prod,ho.neg_one_zpow] at h1
    exact absurd (abs_nonneg (prodAt a j)) (by unfold prodAt at *; linarith)
  obtain ⟨h,k,hk,hev,hb',htwo⟩ := sorted_block hsort hn hu he
  refine ⟨h,k,hk,hev,?_,?_,?_⟩
  · have hd := Z.nearest_sq a (freq j)
    change dot (freq j • a - π • X.kr b) (freq j • a - π • X.kr b) = _ at hd
    rw [hb',dot_sub_self,dot_smul_left,dot_smul_right,ha.unit,dot_smul_right,
      dot_smul_left,dot_block a hk,dot_smul_left,dot_smul_right,block_norm hk] at hd
    refine ((le_abs_self _).trans (abs_prod_cos_le a (freq j))).trans (exp_le_exp.mpr ?_)
    rw [← hd,show freq j = π*z j from rfl,cost]; exact le_of_eq (by ring)
  · intro hz
    rcases xs with _ | ⟨⟨x,y⟩,ys⟩
    · simp [firstLo]
    have hn' : 0 < n := by
      by_contra! h0
      have hh := ha.unit
      rw [dot_self_eq] at hh
      have hx : (univ : Finset (Fin n)) = ∅ := by ext i; have := i.isLt; omega
      simp [hx] at hh
    let i : Fin n := ⟨0,hn'⟩
    have heq : (b i:ℝ) = 0 := by
      change X.kr b i = 0
      rw [hb',block,show h = 0 by omega,show k = 0 by omega]; simp
    have hi : coord x ≤ a i := by simpa [entry,hn',i] using hs.1
    have hx := mul_le_mul_of_nonneg_left hi (z_nn j)
    rw [coord_mul] at hx
    have hh : (↑(j*x:ℕ):ℝ)/m ≤ 1/2 := by linarith only [hx,heq,(abs_le.mp (hr i)).2]
    rw [div_le_iff₀ mpos] at hh
    rw [firstLo, mul_assoc]
    exact_mod_cast (show 2*((j*x:ℕ):ℝ) ≤ m by linarith)
  · intro h16
    unfold maxTwos
    split_ifs with ht
    · exact h16
    refine le_min h16 ?_
    rw [← zero_add (twosAbove j xs)]
    refine hs.twos_limit (lt_of_not_ge ht) ?_
    intro i hi
    have hi' : i < n := by omega
    rw [entry,dite_eq_left hi']
    linarith only [(abs_le.mp (hr ⟨i,hi'⟩)).1,
      show (b ⟨i,hi'⟩:ℝ) = 2 by exact_mod_cast htwo ⟨i,hi'⟩ hi]

end
end Halfspace.G.Cert
