import Half.EvenLattice

/-! # Lower bounds on distances to the even lattice -/

namespace Halfspace.G.Cert
open Real Finset
noncomputable section

abbrev Caps := ℕ → ℕ → ℕ
abbrev OptionCost := ℕ × ℕ × ℕ
abbrev Shell := ℕ × List OptionCost
abbrev Table := ℕ → ℕ → Shell

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | s+1 => f s && every f s

lemma every_ok {f : ℕ → Bool} {s i : ℕ} (h : every f s = true) (hi : i < s) : f i = true := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (show i ≤ s by omega) with rfl | he
    · exact h.1
    · exact ih h.2 he

def delta (j h k c : ℕ) := Q * (j^2 + (4*h+k)*25) - 10*j*c

def accept (s : Shell) (h k v : ℕ) :=
  decide (s.1 ≤ v) || s.2.any (fun p => decide (p.1 = h) && decide (p.2.1 = k) && decide (p.2.2 ≤ v))

def checkShell (caps : Caps) (j H : ℕ) (s : Shell) : Bool :=
  decide (s.1 = 0) ||
  (decide (s.1 ≤ Q * (40-j)^2) &&
    every (fun h => every (fun p =>
      decide (h+2*p = 0) || accept s h (2*p) (delta j h (2*p) (caps h (2*p))))
        ((64-4*h)/2+1)) (H+1))

def TableOK (caps : Caps) (table : Table) : Prop :=
  ∀ j H, j ≤ 40 → H ≤ 16 → checkShell caps j H (table j H) = true

def upperTotal (t : ℕ) : ℕ → Box → ℕ
  | 0, _ => 0
  | l+1, [] => (l+1)*t
  | l+1, (_,y)::xs => y + upperTotal t l xs

def evalOptions (xs : Box) (t j base : ℕ) : List OptionCost → ℕ
  | [] => base
  | (h,k,v)::ys => min (max v (delta j h k (upperTotal t h xs + upperTotal t (h+k) xs)))
      (evalOptions xs t j base ys)

def evalShell (xs : Box) (t j : ℕ) (s : Shell) := evalOptions xs t j s.1 s.2

def lattice (xs : Box) (t j : ℕ) (table : Table) :=
  let v := evalShell xs t j (table j (maxTwos j t xs))
  let p := gaussian v (Q * 25)
  if 2*j*firstLo xs ≤ m then max p (gaussian (j*j) 25) else p

lemma eval_base (xs : Box) (t j : ℕ) (s : Shell) : evalShell xs t j s ≤ s.1 := by
  obtain ⟨b,opts⟩ := s
  change evalOptions xs t j b opts ≤ b
  induction opts with
  | nil => exact le_rfl
  | cons p ps ih => obtain ⟨h,k,v⟩ := p; rw [evalOptions]; exact (min_le_right _ _).trans ih

lemma eval_mem {xs : Box} {t j h k v base : ℕ} {opts : List OptionCost} (hp : (h,k,v) ∈ opts) :
    evalOptions xs t j base opts ≤ max v (delta j h k (upperTotal t h xs + upperTotal t (h+k) xs)) := by
  induction opts with
  | nil => simp at hp
  | cons p ps ih =>
    rcases List.mem_cons.mp hp with rfl | hh
    · rw [evalOptions]; exact min_le_left _ _
    · obtain ⟨_,_,_⟩ := p; rw [evalOptions]; exact (min_le_right _ _).trans (ih hh)

variable {n o t j h k H : ℕ} {a : Fin n → ℝ} {xs : Box} {w : ℝ} {caps : Caps} {s : Shell}

lemma Fits.upper (hs : Fits a t o xs) (l : ℕ) :
    ∑ i ∈ range l, entry a (o+i) ≤ coord (upperTotal t l xs) := by
  induction l generalizing o xs with
  | zero => simp [upperTotal,coord]
  | succ l ih =>
    cases xs with
    | nil =>
      rw [Fits] at hs
      refine (sum_le_sum (fun i _ => hs (o+i) (by omega))).trans ?_
      rw [sum_const,card_range,nsmul_eq_mul,upperTotal,coord,coord,Nat.cast_mul,mul_div_assoc]
    | cons xy xs =>
      obtain ⟨x,y⟩ := xy
      rw [Fits] at hs
      have hh := add_le_add hs.2.1 (ih hs.2.2)
      rw [sum_range_succ',upperTotal,coord,Nat.cast_add,add_div,add_comm]
      simpa only [coord,add_zero,add_assoc,add_comm 1] using hh

lemma Fits.score_le (hs : Fits a t 0 xs) (h k : ℕ) :
    score a h k ≤ coord (upperTotal t h xs + upperTotal t (h+k) xs) := by
  simpa only [score,headSum,zero_add,coord,Nat.cast_add,add_div] using
    add_le_add (hs.upper h) (hs.upper (h+k))

lemma cost_nn (ha : Bad w a) (j : ℕ) (hn : h+k ≤ n) : 0 ≤ cost a j h k := by
  unfold cost
  linarith only [sq_nonneg (z j-score a h k),score_sq ha hn]

lemma delta_bound (ha : Bad w a) (hn : h+k ≤ n) {c : ℕ} (hc : score a h k ≤ coord c) (j : ℕ) :
    (delta j h k c:ℝ)/(↑(Q*25:ℕ)) ≤ cost a j h k := by
  unfold delta
  rcases le_total (10*j*c) (Q*(j^2+(4*h+k)*25)) with hl | hl
  · rw [Nat.cast_sub hl]
    unfold coord Q at hc
    unfold cost z Q
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) j)]
  · rw [Nat.sub_eq_zero_of_le hl,Nat.cast_zero,zero_div]; exact cost_nn ha _ hn

lemma far_cost (ha : Bad w a) (hj : j ≤ 40) (hn : h+k ≤ n) (hd : 64 < 4*h+k) :
    (↑(Q*(40-j)^2:ℕ):ℝ)/(↑(Q*25:ℕ)) ≤ cost a j h k := by
  have he : (64:ℝ) < 4*(h:ℝ)+k := by exact_mod_cast hd
  have hu : z j ≤ 8 := by unfold z; linarith only [show (j:ℝ) ≤ 40 by exact_mod_cast hj]
  have ht : (8-z j)^2 ≤ cost a j h k := by
    unfold cost
    rcases le_total (score a h k) 8 with hs | hs
    · linarith only [he,mul_le_mul_of_nonneg_left hs (z_nn j)]
    · linarith only [score_sq ha hn,sq_nonneg (score a h k - 8),
        mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)]
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hj]
  refine le_trans (le_of_eq ?_) ht
  unfold Q z; push_cast; ring

lemma shell_le (ha : Bad w a) (hs : Fits a t 0 xs) (hj : j ≤ 40) (hcap : ScoreTable w caps)
    (hh : checkShell caps j H s = true)
    (hn : h+k ≤ n) (he : Even k) (hp : 0 < h+k) (hm : h ≤ 16 → h ≤ H) :
    (evalShell xs t j s:ℝ)/(↑(Q*25:ℕ)) ≤ cost a j h k := by
  have hbase := eval_base xs t j s
  have mono {x y : ℕ} (hxy : x ≤ y) :
      (x:ℝ)/(↑(Q*25:ℕ)) ≤ (y:ℝ)/(↑(Q*25:ℕ)) := by gcongr
  simp only [checkShell,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases hh with hz | ⟨hb,hh⟩
  · rw [hz] at hbase
    rw [Nat.eq_zero_of_le_zero hbase,Nat.cast_zero,zero_div]
    exact cost_nn ha _ hn
  rcases lt_or_ge 64 (4*h+k) with hd | hd
  · exact (mono (hbase.trans hb)).trans (far_cost ha hj hn hd)
  have hc := hcap h k he (by omega) hd a hn ha
  have hd' := delta_bound ha hn (c := caps h k) hc j
  have h₁ := every_ok hh (i := h) (by have := hm (by omega); omega)
  obtain ⟨p,rfl⟩ := he
  rw [← two_mul] at *
  have h₂ := every_ok h₁ (i := p) (by omega)
  simp only [Bool.or_eq_true,decide_eq_true_eq,accept] at h₂
  rcases h₂ with hz | hv | hv
  · omega
  · exact (mono (hbase.trans hv)).trans hd'
  obtain ⟨⟨i,l,v⟩,hmem,hv⟩ := List.any_eq_true.mp hv
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨rfl,rfl⟩,hv⟩ := hv
  refine (mono (eval_mem hmem)).trans ?_
  rw [Nat.cast_max,← max_div_div_right (by positivity)]
  exact max_le ((mono hv).trans hd') (delta_bound ha hn (hs.score_le _ _) j)

lemma lattice_bound {table : Table} (hok : TableOK caps table) (hcap : ScoreTable w caps)
    (ha : Bad w a) (hs : Fits a t 0 xs) (hj : j ≤ 40) (hl : 2*j*limit xs t < 5*m) :
    prodAt a j ≤ (lattice xs t j table:ℝ)/P := by
  by_cases hp : 0 < prodAt a j
  · obtain ⟨h,k,hn,he,hp',hz,hh⟩ := positive_block ha hs hl hp
    have hm : maxTwos j t xs ≤ 16 := by unfold maxTwos; split; exact le_rfl; exact min_le_left _ _
    refine hp'.trans ?_
    unfold lattice
    dsimp only
    rcases eq_zero_or_pos (h+k) with h0 | h0
    · have hh' : h = 0 := by omega
      have hk' : k = 0 := by omega
      rw [ite_eq_left (hz h0),Nat.cast_max,← max_div_div_right Ppos.le]
      refine le_trans ?_ (le_max_right _ _)
      refine gaussian_of_le (by decide) ?_
      simp [hh',hk',cost,z,score,headSum]; exact le_of_eq (by ring)
    · have ht := shell_le ha hs hj hcap (hok _ _ hj hm) hn he h0 hh
      refine (gaussian_of_le (by decide) ht).trans ?_
      split_ifs
      · gcongr; exact le_max_left _ _
      · exact le_rfl
  · exact (le_of_not_gt hp).trans (by positivity)

end
end Halfspace.G.Cert

namespace Halfspace.G.Cert

def bandOK (caps : Caps) (table : Table) (j₀ n : ℕ) : Bool :=
  every (fun i => every (fun H => checkShell caps (j₀+i) H (table (j₀+i) H)) 17) n

lemma band_ok {caps : Caps} {table : Table} {j₀ n j H : ℕ}
    (h : bandOK caps table j₀ n = true) (hl : j₀ ≤ j) (hu : j < j₀+n) (hh : H ≤ 16) :
    checkShell caps j H (table j H) = true := by
  unfold bandOK at h
  have hi := every_ok h (i := j-j₀) (by omega)
  have hp := every_ok hi (i := H) (by omega)
  rwa [Nat.add_sub_of_le hl] at hp

end Halfspace.G.Cert
