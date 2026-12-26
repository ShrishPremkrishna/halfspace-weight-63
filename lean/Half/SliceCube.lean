import Half.Affine
import Half.Slices

/-! # Independent signs beside a slice and enumeration of two and four signs -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ}

def blockWeight (f : Cube n → Cube q → ℝ) : ℝ :=
  (∑ i, (Ex fun x => Ex fun y => f x y * sg (x i)) ^ 2) +
  ∑ j, (Ex fun x => Ex fun y => f x y * sg (y j)) ^ 2

lemma block_coef (hn : Even n) (hn' : 0 < n) (i : Fin n) :
    Ex (fun x : Cube n => Real.sign (lin (fun _ => 1) x) * sg (x i)) = pn n := by
  obtain ⟨m, hm⟩ := hn.two_dvd
  cases m with
  | zero => omega
  | succ m =>
    suffices h : n = 2*m + 1 + 1 by
      clear hm
      subst n
      rw [coef_symm, coef_even, show 2*m + 1 + 1 = 2 * (m + 1) by ring, pn_even]
    omega

lemma block_zero (hn : Even n) (x : Cube n) :
    lin (fun _ => 1) x = 0 ↔ #{i | x i = true} = n / 2 := by
  rw [lin_one, sub_eq_zero]
  have h : 2 ∣ n := hn.two_dvd
  have he : 2 * (#{i | x i = true} : ℝ) = n ↔ 2 * #{i | x i = true} = n := by norm_cast
  rw [he]
  omega

lemma on_slice (hn : Even n) (g : Cube n → ℝ) :
    Ex (fun x => if lin (fun _ => 1) x = 0 then g x else 0) =
      pn n * ((∑ x : Slice n, g x.val) / Fintype.card (Slice n)) := by
  simp only [Ex, block_zero hn, ← sum_filter]
  rw [sum_subtype (p := fun x : Cube n => #{i | x i = true} = n / 2) _
    (fun x => by simp) g, pn, ← slice_card]
  have := slice_pos n
  field_simp

lemma Ex_coordinate (j : Fin q) : Ex (fun y : Cube q => sg (y j)) = 0 := by
  have h := Ex_equiv (fl j) (fun y => sg (y j))
  simp only [sg_fl, ite_true, Ex_neg] at h
  linarith

end
end Halfspace.Y

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q m : ℕ}

def join (e : Fin n ⊕ Fin q ≃ Fin m) : Cube n × Cube q ≃ Cube m :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr e (Equiv.refl Bool))

@[simp] lemma left_join (e : Fin n ⊕ Fin q ≃ Fin m) (x : Cube n) (y : Cube q) (i : Fin n) :
    join e (x, y) (e (.inl i)) = x i := by simp [join]

@[simp] lemma right_join (e : Fin n ⊕ Fin q ≃ Fin m) (x : Cube n) (y : Cube q) (j : Fin q) :
    join e (x, y) (e (.inr j)) = y j := by simp [join]

lemma lin_join (e : Fin n ⊕ Fin q ≃ Fin m) (v : Fin m → ℝ) (x : Cube n) (y : Cube q) :
    lin v (join e (x, y)) = lin (fun i => v (e (.inl i))) x + lin (fun j => v (e (.inr j))) y := by
  unfold lin
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp

lemma Ex_join (e : Fin n ⊕ Fin q ≃ Fin m) (f : Cube m → ℝ) :
    Ex f = Ex (fun x => Ex fun y => f (join e (x, y))) := by
  have h := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  unfold Ex
  rw [← Equiv.sum_comp (join e), Fintype.sum_prod_type, ← sum_div, div_div,
    show (2 : ℝ) ^ m = 2 ^ n * 2 ^ q by rw [← pow_add, h]]
  ring

lemma W_join (e : Fin n ⊕ Fin q ≃ Fin m) (v : Fin m → ℝ) :
    W v = blockWeight (fun x y => Real.sign
      (lin (fun i => v (e (.inl i))) x + lin (fun j => v (e (.inr j))) y)) := by
  rw [W, ← Equiv.sum_comp e, Fintype.sum_sum_type, blockWeight]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [Ex_join e]
    simp only [lin_join, left_join]
  · refine sum_congr rfl fun j _ => ?_
    rw [Ex_join e]
    simp only [lin_join, right_join]

end
end Halfspace.Y

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {q n : ℕ}

def twoA : Slice 2 := ⟨![true, false], by decide⟩
def twoB : Slice 2 := ⟨neg twoA.val, by decide⟩

def fourA : Slice 4 := ⟨![true, true, false, false], by decide⟩
def fourB : Slice 4 := ⟨![true, false, true, false], by decide⟩
def fourC : Slice 4 := ⟨![true, false, false, true], by decide⟩
def fourD : Slice 4 := ⟨neg fourA.val, by decide⟩
def fourE : Slice 4 := ⟨neg fourB.val, by decide⟩
def fourF : Slice 4 := ⟨neg fourC.val, by decide⟩

lemma sum_two (f : Slice 2 → ℝ) : ∑ x, f x = f twoA + f twoB := by
  let e : Fin 2 → Slice 2 := ![twoA, twoB]
  have h : Function.Injective e := by
    have hh : ∀ i j, e i = e j → i = j := by decide
    exact fun i j => hh i j
  have hb := (Fintype.bijective_iff_injective_and_card e).mpr ⟨h, by rw [Fintype.card_fin, slice_card]; decide⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective e hb), Fin.sum_univ_two]; rfl

set_option maxRecDepth 4000 in
lemma sum_four (f : Slice 4 → ℝ) : ∑ x, f x =
    f fourA + f fourB + f fourC + f fourD + f fourE + f fourF := by
  let e : Fin 6 → Slice 4 := ![fourA, fourB, fourC, fourD, fourE, fourF]
  have h : Function.Injective e := by
    have hh : ∀ i j, e i = e j → i = j := by decide
    exact fun i j => hh i j
  have hb := (Fintype.bijective_iff_injective_and_card e).mpr ⟨h, by rw [Fintype.card_fin, slice_card]; decide⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective e hb)]
  simp [Fin.sum_univ_succ, e, add_assoc]

end
end Halfspace.Y
