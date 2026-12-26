import Half.Cube

/-! # Sorted vectors, score bounds and the two sharper tests -/

namespace Halfspace.G
open Finset
noncomputable section

def entry {n : ℕ} (a : Fin n → ℝ) (i : ℕ) : ℝ :=
  if hi : i < n then a ⟨i,hi⟩ else 0

def headSum {n : ℕ} (a : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, entry a i

def score {n : ℕ} (a : Fin n → ℝ) (h k : ℕ) : ℝ :=
  headSum a h + headSum a (h+k)

structure Bad {n : ℕ} (w : ℝ) (a : Fin n → ℝ) : Prop where
  sorted : Antitone a
  nonneg : ∀ i, 0 ≤ a i
  unit : dot a a = 1
  free : ∀ x, lin a x ≠ 0
  small : W a < w
  top : ∀ i, a i ≤ 0.8
  moment : (Ex fun x => |lin a x|)^2 < w

def Cap (w : ℝ) (h k : ℕ) (C : ℝ) : Prop :=
  ∀ {n : ℕ} (a : Fin n → ℝ), h+k ≤ n → Bad w a → score a h k ≤ C

/-- Y2 is the squared transverse bound.
The last line squares (2) using nonnegative terms. -/
def Crossing (w : ℝ) (d : ℕ) (M Y2 C : ℝ) : Prop :=
  0 ≤ C ∧ C^2 ≤ d ∧
  let x := M*C/d
  let y2 := Y2*(1-C^2/d)
  w ≤ x^2 + y2 ∨ (w-x^2-y2)^2 ≤ 4*x^2*y2

def FlatRow (w : ℝ) (k : ℕ) (C : ℝ) : Prop :=
  6 ≤ k ∧ Even k ∧
  let p := (k.choose (k/2) : ℝ) / 2^k
  Crossing w k (k*p) (p^2*(1-1/((k:ℝ)-1)^2)/2) C

/-- Expectation of a test function of the sum in the first block
and the full integer form. -/
def blockMean (h k : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  (∑ i ∈ range (h+1), ∑ j ∈ range (k+1),
    (h.choose i : ℝ) * (k.choose j : ℝ) *
      f (2*(i:ℝ)-h) (2*(2*(i:ℝ)-h) + 2*(j:ℝ)-k)) / 2^(h+k)

def MixedRow (w : ℝ) (h k : ℕ) (C E : ℝ) : Prop :=
  1 ≤ h ∧ 2 ≤ k ∧ Even k ∧
  let d : ℝ := 4*(h:ℝ)+k
  let M := blockMean h k (fun _ v => |v|)
  let U := blockMean h k (fun s v => s * Real.sign v)
  let P := blockMean h k (fun _ v => if v = 0 then 1 else 0)
  let J := blockMean h k (fun s v => if v = 0 then |s| else 0)
  let a2 := J^2*d/(2*h*k)
  let b2 := (d*U-2*h*M)^2/(d*h*k)
  (E = 0 ∧ b2 ≤ a2 ∧ Crossing w (4*h+k) M 0 C) ∨
  (0 < E ∧ E ≤ P^2/2 ∧ E ≤ ((k*P-2*J)/(2*(k:ℝ)-2))^2 ∧
   (h = 1 ∨ E ≤ ((h*P-J)/(2*(h:ℝ)-2))^2) ∧
   E < a2 ∧ b2 ≤ a2-E ∧ Crossing w (4*h+k) M (E*(1-b2/(a2-E))) C)

structure Near (w S T : ℝ) : Prop where
  pair : Cap w 0 2 S
  four : Cap w 0 4 T
  flat : ∀ (k : ℕ) (C : ℝ), FlatRow w k C → Cap w 0 k C
  mixed : ∀ (h k : ℕ) (C E : ℝ), MixedRow w h k C E → Cap w h k C

def Far (w : ℝ) (pad : ℕ) : Prop :=
  ∀ {n : ℕ} (a : Fin n → ℝ), pad ≤ n → Bad w a → False

def Reduction : Prop :=
  ∀ (w : ℝ) (pad : ℕ), w ≤ 0.64 → Far w pad →
    ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
      let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
      w ≤ (Ex f)^2 + ∑ i, (Ex fun x => f x * sg (x i))^2

end
end Halfspace.G

namespace Halfspace.G
noncomputable section

def OneRow (w : ℝ) (k : ℕ) (C : ℝ) : Prop :=
  4 ≤ k ∧ Even k ∧
  let d : ℝ := 4 + (k:ℝ)
  let M := blockMean 1 k (fun _ v => |v|)
  let U := blockMean 1 k (fun s v => s * Real.sign v)
  let P := blockMean 1 k (fun _ v => if v = 0 then 1 else 0)
  let J := blockMean 1 k (fun s v => if v = 0 then |s| else 0)
  let m2 := (1-1/((k:ℝ)-1)^2)/2
  let a2 := J^2*d*m2/k
  let c2 := P^2*m2*(((k:ℝ)-2)/k)^2
  let b2 := (d*U-2*M)^2/(d*k)
  c2 < a2 ∧ b2 ≤ a2-c2 ∧ Crossing w (4+k) M (c2*(1-b2/(a2-c2))) C

def TwoRow (w : ℝ) (k : ℕ) (C : ℝ) : Prop :=
  4 ≤ k ∧ Even k ∧
  let d : ℝ := 8 + (k:ℝ)
  let M := blockMean 2 k (fun _ v => |v|)
  let U := blockMean 2 k (fun s v => s * Real.sign v)
  let J := blockMean 2 k (fun s v => if v = 0 then |s| else 0)
  let m2 := (1-1/((k:ℝ)-1)^2)/2
  let r := J - |U-4*M/d|
  0 ≤ r ∧ Crossing w (8+k) M
    (min (m2*((k.choose (k/2) : ℝ)/2^(k+1))^2) (r^2*d/(2*k))) C

structure Near630 (w S T : ℝ) : Prop extends Near w S T where
  one : ∀ (k : ℕ) (C : ℝ), OneRow w k C → Cap w 1 k C
  two : ∀ (k : ℕ) (C : ℝ), TwoRow w k C → Cap w 2 k C

end
end Halfspace.G

namespace Halfspace.G
open Finset

def ScoreTable (w : ℝ) (caps : ℕ → ℕ → ℕ) : Prop :=
  ∀ h k : ℕ, Even k → 0 < 4*h+k → 4*h+k ≤ 64 → Cap w h k ((caps h k : ℝ) / 1000000)

namespace Cert

def block (n h k : ℕ) (i : Fin n) : ℝ :=
  (if i.val < h then 1 else 0) + (if i.val < h+k then 1 else 0)

lemma first_sum {n l : ℕ} (f : Fin n → ℝ) (hl : l ≤ n) :
    ∑ i, (if i.val < l then f i else 0) = headSum f l := by
  rw [sum_fin_eq_sum_range,headSum]
  have he : ∀ i ∈ range n, (if h : i < n then (if i < l then f ⟨i,h⟩ else 0) else 0) =
      if i < l then entry f i else 0 := by
    intro i hi; simp only [entry,dite_eq_left (mem_range.mp hi)]
  rw [sum_congr rfl he,← sum_filter]
  congr 1
  ext i; simp only [mem_filter,mem_range]; omega

lemma dot_block {n h k : ℕ} (a : Fin n → ℝ) (hn : h+k ≤ n) :
    dot a (block n h k) = score a h k := by
  simp only [dot,block,mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero]
  rw [first_sum a (show h ≤ n by omega),first_sum a hn,score]

lemma block_norm {n h k : ℕ} (hn : h+k ≤ n) :
    dot (block n h k) (block n h k) = 4*(h:ℝ)+k := by
  rw [dot_block _ hn,score,headSum,headSum]
  have he (i : ℕ) (hi : i ∈ range (h+k)) :
      entry (block n h k) i = (if i < h then 1 else 0) + 1 := by
    have hi' := mem_range.mp hi
    simp [entry,block,hi',hi'.trans_le hn]
  have he' (i : ℕ) (hi : i ∈ range h) : entry (block n h k) i = 2 := by
    rw [he i (mem_range.mpr (by have := mem_range.mp hi; omega)),ite_eq_left (mem_range.mp hi)]
    norm_num
  rw [sum_congr rfl he',sum_congr rfl he,sum_add_distrib,← sum_filter]
  have hf : (range (h+k)).filter (fun i => i < h) = range h := by
    ext; simp; omega
  rw [hf]; simp; ring

lemma score_sq {n h k : ℕ} {w : ℝ} {a : Fin n → ℝ} (ha : Bad w a) (hn : h+k ≤ n) :
    score a h k ^ 2 ≤ 4*(h:ℝ)+k := by
  have hh := dot_cs a (block n h k)
  rwa [dot_block a hn,ha.unit,block_norm hn,one_mul] at hh

end Cert

lemma trivialCap {w : ℝ} {h k c : ℕ} (hc : 1000000^2 * (4*h+k) ≤ c^2) :
    Cap w h k ((c:ℝ)/1000000) := by
  intro n a hn ha
  apply le_of_sq_le_sq _ (by positivity)
  refine (Cert.score_sq ha hn).trans ?_
  rw [div_pow,le_div_iff₀ (by norm_num : (0:ℝ) < 1000000^2),mul_comm]
  exact_mod_cast hc

end Halfspace.G
