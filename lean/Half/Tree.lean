import Half.CosineWeights
import Half.Shell

/-! # The tree checker and proof that every passing subtree excludes its box

A cut index of zero exposes the next entry on the high side.
Positive cut indices are one-based positions among the exposed entries.
A test leaf chooses a weight row and, for each frequency j, may ask for
the even-lattice bound by setting bit j. -/

namespace Halfspace.G.Cert

def weights (idx : ℕ) : Row :=
  if idx = 0 then row0 else if idx = 1 then row1 else if idx = 2 then row2 else row3

structure Rule where
  num : ℕ
  den : ℕ
  pair : ℕ
  four : ℕ
  table : Table

def rule630 (table : Table) : Rule := ⟨63,100,1180000,1840000,table⟩

def upper (xs : Box) (t mask : ℕ) (table : Table) (j : ℕ) : ℕ :=
  if 2*j*limit xs t ≤ m then central j xs
  else if (mask / 2^j) % 2 = 1 ∧ 2*j*limit xs t < 5*m then lattice xs t j table
  else side j t xs

def lowerTotal : ℕ → Box → ℕ
  | 0, _ => 0
  | _+1, [] => 0
  | i+1, (x,_)::xs => x + lowerTotal i xs

def reject (r : Rule) (xs : Box) : Bool :=
  xs.any (fun p => decide (p.2 < p.1)) || decide (r.pair < lowerTotal 2 xs) ||
    decide (r.four < lowerTotal 4 xs) || decide (Q^2 < lowerSq xs)

def lowerChild (v : ℕ) : ℕ → Box → Box
  | _, [] => []
  | 0, (x,y)::xs => (x,min y v) :: lowerChild v 0 xs
  | i+1, xy::xs => xy :: lowerChild v i xs

def upperChild (v : ℕ) : ℕ → Box → Box
  | _, [] => []
  | 0, xs => xs
  | i+1, (x,y)::xs => (max x v,y) :: upperChild v i xs

def leftBox (xs : Box) (i v : ℕ) : Box :=
  if i = 0 then xs else lowerChild v (i-1) xs

def rightBox (xs : Box) (t i v : ℕ) : Box :=
  if i = 0 then xs ++ [(v,t)] else upperChild v i xs

inductive Tree
  | dead
  | test (idx mask : ℕ)
  | cut (i v : ℕ) (left right : Tree)

def verify (r : Rule) : Tree → Box → ℕ → Bool
  | .dead, xs, _ => decide (xs.length ≤ 64) && reject r xs
  | .test idx mask, xs, t =>
    decide (xs.length ≤ 64) && decide (0 < t) && decide (lowerSq xs ≤ Q^2) &&
      passes r.num r.den (weights idx) (upper xs t mask r.table)
  | .cut i v l u, xs, t =>
    decide (i ≤ xs.length) &&
    verify r l (leftBox xs i v) (min t v) && verify r u (rightBox xs t i v) t

end Halfspace.G.Cert

namespace Halfspace.G.Cert
open Real Finset
noncomputable section
variable {n o t i v j : ℕ} {a : Fin n → ℝ} {w : ℝ} {xs : Box}

lemma coord_min (x y : ℕ) : coord (min x y) = min (coord x) (coord y) := by
  unfold coord; rw [Nat.cast_min,min_div_div_right Qpos.le]
lemma coord_max (x y : ℕ) : coord (max x y) = max (coord x) (coord y) := by
  unfold coord; rw [Nat.cast_max,max_div_div_right Qpos.le]

lemma Fits.tight (hs : Fits a t o xs) (ha : Bad w a) (hi : i ≤ xs.length)
    (hc : entry a (o+i) ≤ coord v) :
    Fits a (min t v) o (lowerChild v i xs) := by
  induction xs generalizing o i with
  | nil =>
    have h0 : i = 0 := by simpa using hi
    rw [h0,add_zero] at hc
    rw [lowerChild,Fits]
    intro j hj
    rw [coord_min]; exact le_min (hs j hj) ((entry_anti ha hj).trans hc)
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    rw [Fits] at hs
    cases i with
    | zero =>
      rw [add_zero] at hc
      rw [lowerChild,Fits,coord_min]
      refine ⟨hs.1,le_min hs.2.1 hc,ih hs.2.2 (Nat.zero_le _) ?_⟩
      exact (entry_anti ha (by omega : o ≤ o+1+0)).trans hc
    | succ i =>
      rw [lowerChild,Fits]
      exact ⟨hs.1,hs.2.1,ih hs.2.2 (by simpa using hi) (by rwa [show o+1+i=o+i.succ by omega])⟩

lemma Fits.raise (hs : Fits a t o xs)
    (hc : ∀ j < o+i, coord v ≤ entry a j) : Fits a t o (upperChild v i xs) := by
  induction xs generalizing o i with
  | nil => rw [upperChild]; exact hs
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    cases i with
    | zero => exact hs
    | succ i =>
      rw [Fits] at hs
      rw [upperChild,Fits,coord_max]
      exact ⟨max_le hs.1 (hc o (by omega)),hs.2.1,ih hs.2.2 (fun j hj => hc j (by omega))⟩

lemma Fits.expose (hs : Fits a t o xs) (hc : coord v ≤ entry a (o+xs.length)) :
    Fits a t o (xs ++ [(v,t)]) := by
  induction xs generalizing o with
  | nil =>
    simp only [List.length_nil,add_zero] at hc
    exact ⟨hc,hs o le_rfl,fun i hi => hs i (by omega)⟩
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    rw [Fits] at hs
    rw [List.length_cons] at hc
    exact ⟨hs.1,hs.2.1,ih hs.2.2 (by rwa [show o+1+xs.length = o+(xs.length+1) by omega])⟩

lemma Fits.cut (hs : Fits a t 0 xs) (ha : Bad w a) (hi : i ≤ xs.length) (v : ℕ) :
    Fits a (min t v) 0 (leftBox xs i v) ∨ Fits a t 0 (rightBox xs t i v) := by
  cases i with
  | zero =>
    rcases le_total (entry a (0+xs.length)) (coord v) with hc | hc
    · have hh := hs.tight ha le_rfl hc
      have he (ys : Box) : lowerChild v ys.length ys = ys := by
        induction ys with
        | nil => rfl
        | cons p ps ih => rw [List.length_cons,lowerChild,ih]
      rw [he] at hh
      exact Or.inl hh
    · exact Or.inr (hs.expose hc)
  | succ i =>
    rcases le_total (entry a (0+i)) (coord v) with hc | hc
    · exact Or.inl (hs.tight ha (by omega : i ≤ xs.length) hc)
    · exact Or.inr (hs.raise (i := i+1) (fun j hj => hc.trans (entry_anti ha (by omega))))

lemma Fits.consistent (hs : Fits a t o xs) : xs.any (fun p => decide (p.2 < p.1)) = false := by
  induction xs generalizing o with
  | nil => rfl
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    rw [Fits] at hs
    have hh := hs.1.trans hs.2.1
    rw [coord,coord,div_le_div_iff_of_pos_right Qpos,Nat.cast_le] at hh
    simp [ih hs.2.2,not_lt.mpr hh]

lemma Fits.energy_lower (hs : Fits a t o xs) (hn : o+xs.length ≤ n) :
    (lowerSq xs:ℝ)/(Q:ℝ)^2 ≤ energy a o := by
  induction xs generalizing o with
  | nil => rw [lowerSq,Nat.cast_zero,zero_div]; exact sum_nonneg fun _ _ => sq_nonneg _
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    rw [Fits] at hs
    rw [List.length_cons] at hn
    have he : energy a o = entry a o ^ 2 + energy a (o+1) := sum_eq_sum_Ico_succ_bot (by omega) _
    rw [lowerSq,Nat.cast_add,Nat.cast_pow,add_div,he,← div_pow]
    exact add_le_add (pow_le_pow_left₀ (coord_nn _) hs.1 2) (ih hs.2.2 (by omega))

lemma Fits.lower (hs : Fits a t o xs) (ha : Bad w a) (l : ℕ) :
    coord (lowerTotal l xs) ≤ ∑ i ∈ range l, entry a (o+i) := by
  induction l generalizing o xs with
  | zero => simp [lowerTotal,coord]
  | succ l ih =>
    cases xs with
    | nil =>
      rw [lowerTotal,coord,Nat.cast_zero,zero_div]
      exact sum_nonneg fun _ _ => entry_nn ha _
    | cons xy xs =>
      obtain ⟨x,y⟩ := xy
      rw [Fits] at hs
      have hh := add_le_add hs.1 (ih hs.2.2)
      rw [sum_range_succ',lowerTotal,coord,Nat.cast_add,add_div,add_comm _ (entry a (o+0))]
      simpa only [coord,add_zero,add_assoc,add_comm 1] using hh

def weight (r : Rule) := (r.num:ℝ)/r.den
structure Valid (r : Rule) : Prop where
  pos : 0 < r.den
  pair : Cap (weight r) 0 2 (coord r.pair)
  four : Cap (weight r) 0 4 (coord r.four)
  tables : ∃ caps, ScoreTable (weight r) caps ∧ TableOK caps r.table
  rows : ∀ idx, MeshOK (weights idx) ∧ ∀ p ∈ weights idx, p.1 ≤ 40

def Safe (r : Rule) (xs : Box) (t : ℕ) : Prop :=
  Valid r → ∀ {n : ℕ} (a : Fin n → ℝ), 64 ≤ n → Bad (weight r) a → Fits a t 0 xs → False

variable {r : Rule}

lemma join_safe (i v : ℕ) (hi : i ≤ xs.length)
    (hl : Safe r (leftBox xs i v) (min t v)) (hr : Safe r (rightBox xs t i v) t) :
    Safe r xs t := by
  intro h n a hn ha hs
  exact (hs.cut ha hi v).elim (hl h a hn ha) (hr h a hn ha)

lemma Fits.accepted (hs : Fits a t 0 xs) (hr : Valid r) (ha : Bad (weight r) a)
    (hn : 64 ≤ n) (hl : xs.length ≤ 64) : reject r xs = false := by
  have hc (k c : ℕ) (hk : k ≤ 64) (hb : Cap (weight r) 0 k (coord c)) : lowerTotal k xs ≤ c := by
    have h1 := hb a (by omega) ha
    simp only [score,headSum,range_zero,sum_empty,zero_add] at h1
    have hh := hs.lower ha k
    simp only [zero_add] at hh
    have he := hh.trans h1
    rwa [coord,coord,div_le_div_iff_of_pos_right Qpos,Nat.cast_le] at he
  have he := hs.energy_lower (by omega)
  rw [energy_unit ha,div_le_one (sq_pos_of_pos Qpos),← Nat.cast_pow,Nat.cast_le] at he
  simp only [reject,hs.consistent,decide_eq_false (not_lt.mpr he),
    decide_eq_false (not_lt.mpr (hc 2 _ (by decide) hr.pair)),
    decide_eq_false (not_lt.mpr (hc 4 _ (by decide) hr.four)),Bool.or_false]

lemma verify_safe {tr : Tree} (h : verify r tr xs t = true) : Safe r xs t := by
  induction tr generalizing xs t with
  | dead =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    intro hr n a hn ha hs
    have hh := hs.accepted hr ha hn h.1
    exact Bool.false_ne_true (hh.symm.trans h.2)
  | test idx mask =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hl,ht⟩,hq⟩,hp⟩ := h
    intro hr n a hn ha hs
    obtain ⟨caps,hcap,hok⟩ := hr.tables
    obtain ⟨hm,hj⟩ := hr.rows idx
    refine passes_sound hr.pos ha hm ?_ hp
    intro jw hw
    unfold upper
    split_ifs with hc hu
    · exact hs.central_bound ha (hl.trans hn) hc hq
    · exact lattice_bound hok hcap ha hs (hj jw hw) hu.2
    · exact hs.side_bound ha (hl.trans hn) ht
  | cut i v l u ih₁ ih₂ =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    exact join_safe i v h.1.1 (ih₁ h.1.2) (ih₂ h.2)

lemma Safe.far (h : Safe r [] 800000) (hr : Valid r) : Far (weight r) 64 := by
  intro n a hn ha
  apply h hr a hn ha
  intro i _
  rw [entry]
  split
  · exact (ha.top _).trans (by norm_num [coord,Q])
  · exact coord_nn _

end
end Halfspace.G.Cert
