import Half.ScoreChecker

/-! # Every successful score test yields a cap on the corresponding block -/

namespace Halfspace.G.Counts

lemma cross_iff (w : ℚ) (d : ℕ) (m y c : ℚ) :
    cross w d m y c = true ↔ Crossing w d m y c := by
  simp only [cross, decide_eq_true_eq, Crossing]
  norm_cast

lemma flat_iff (w : ℚ) (k : ℕ) (c : ℚ) (he : Even k) :
    flatTest w k c = true ↔ FlatRow w k c := by
  simp only [flatTest, FlatRow, he, true_and, Bool.and_eq_true, decide_eq_true_eq,
    cross_iff, bin_eq]
  push_cast
  rfl

lemma le_real (x y : ℚ) : x ≤ y ↔ (x:ℝ) ≤ (y:ℝ) := Rat.cast_le.symm
lemma lt_real (x y : ℚ) : x < y ↔ (x:ℝ) < (y:ℝ) := Rat.cast_lt.symm
lemma eq_real (x y : ℚ) : x = y ↔ (x:ℝ) = (y:ℝ) := Rat.cast_inj.symm

lemma one_iff (w : ℚ) (k : ℕ) (c : ℚ) (he : Even k) :
    oneTest w k c = true ↔ OneRow w k c := by
  simp only [oneTest, OneRow, he, true_and, Bool.and_eq_true, decide_eq_true_eq,
    cross_iff, le_real, lt_real, and_assoc]
  push_cast
  simp only [cast_M, cast_U, cast_P, cast_J]

lemma two_iff (w : ℚ) (k : ℕ) (c : ℚ) (he : Even k) :
    twoTest w k c = true ↔ TwoRow w k c := by
  simp only [twoTest, TwoRow, he, true_and, Bool.and_eq_true, decide_eq_true_eq,
    cross_iff, le_real, and_assoc, bin_eq, Rat.cast_min]
  push_cast
  simp only [cast_M, cast_U, cast_J]

lemma mixed_iff (w : ℚ) (h k : ℕ) (c e : ℚ) (he : Even k) :
    mixedTest w h k c e = true ↔ MixedRow w h k c e := by
  simp only [mixedTest, MixedRow, he, true_and, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, cross_iff, le_real, lt_real, eq_real, and_assoc]
  push_cast
  simp only [cast_M, cast_U, cast_P, cast_J]

end Halfspace.G.Counts

namespace Halfspace.G.Counts

structure Task.Sound (p : Task) : Prop where
  near : Near630 p.target ((p.pair:ℝ)/1000000) ((p.four:ℝ)/1000000)

lemma Task.basic_cap {p : Task} (hs : p.Sound) {k : ℕ} (he : Even k) {c : ℚ}
    (hc : p.basic k c = true) : Cap p.target 0 k c := by
  unfold basic at hc
  split at hc
  · subst k
    rw [of_decide_eq_true hc, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
    exact hs.near.pair
  split at hc
  · subst k
    rw [of_decide_eq_true hc, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
    exact hs.near.four
  exact hs.near.flat _ _ ((flat_iff _ _ _ he).mp hc)

lemma Task.test_cap {p : Task} (hs : p.Sound) {h k : ℕ} (he : Even k)
    (hc : p.test h k = true) : Cap p.target h k ((p.caps h k : ℝ)/1000000) := by
  let c : ℚ := (p.caps h k:ℚ)/1000000
  have hcast : (c:ℝ) = (p.caps h k:ℝ)/1000000 := by unfold c; push_cast; rfl
  simp only [test] at hc
  split at hc
  · intro n a hn ha; exact trivialCap (by assumption) a hn ha
  rw [← hcast]
  split at hc
  · rename_i hk
    subst k
    obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp hc

    intro n a hn ha
    have hm := basic_cap hs (Nat.even_iff.mpr (of_decide_eq_true hh)) ht a (by omega) ha
    rw [Rat.cast_div, Rat.cast_ofNat, score, zero_add] at hm
    have hz : headSum a 0 = 0 := by simp [headSum]
    rw [score, add_zero]
    unfold c
    linarith
  split at hc
  · subst h
    intro n a hn ha; exact basic_cap hs he hc a hn ha
  split at hc
  · rename_i e
    obtain ⟨rfl,rfl⟩ := e
    rw [hcast, of_decide_eq_true hc, Nat.cast_add]
    intro n a hn ha
    have hp := hs.near.pair a (by omega) ha
    have hf := hs.near.four a (by omega) ha
    have hz : headSum a 0 = 0 := by simp [headSum]
    simp only [score, zero_add, hz] at hp hf
    change headSum a 2 + headSum a 4 ≤ _
    linarith
  split at hc
  · obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp hc
    have hh' : h = 1 := of_decide_eq_true hh
    subst h
    intro n a hn ha; exact hs.near.one _ _ ((one_iff _ _ _ he).mp ht) a hn ha
  split at hc
  · obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp hc
    have hh' : h = 2 := of_decide_eq_true hh
    subst h
    intro n a hn ha; exact hs.near.two _ _ ((two_iff _ _ _ he).mp ht) a hn ha
  intro n a hn ha; exact hs.near.mixed _ _ _ _ ((mixed_iff _ _ _ _ _ he).mp hc) a hn ha

lemma Task.table {p : Task} (hs : p.Sound) (rows : ∀ h ≤ 16, p.row h = true) :
    ScoreTable p.target p.caps := by
  intro h k he _ hd
  apply test_cap hs he
  obtain ⟨l,rfl⟩ := he
  rw [← two_mul]
  apply (List.all_eq_true.mp (rows h (by omega))) l
  exact List.mem_range.mpr (by omega)

end Halfspace.G.Counts
