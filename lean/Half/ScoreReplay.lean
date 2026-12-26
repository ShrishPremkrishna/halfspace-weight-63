import Half.ScoreSound

/-! # Kernel evaluation of the 17 score rows -/

namespace Halfspace.G.Counts

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

lemma row630_0 : p630.row 0 = true := by decide +kernel
lemma row630_1 : p630.row 1 = true := by decide +kernel
lemma row630_2 : p630.row 2 = true := by decide +kernel
lemma row630_3 : p630.row 3 = true := by decide +kernel
lemma row630_4 : p630.row 4 = true := by decide +kernel
lemma row630_5 : p630.row 5 = true := by decide +kernel
lemma row630_6 : p630.row 6 = true := by decide +kernel
lemma row630_7 : p630.row 7 = true := by decide +kernel
lemma row630_8 : p630.row 8 = true := by decide +kernel
lemma row630_9 : p630.row 9 = true := by decide +kernel
lemma row630_10 : p630.row 10 = true := by decide +kernel
lemma row630_11 : p630.row 11 = true := by decide +kernel
lemma row630_12 : p630.row 12 = true := by decide +kernel
lemma row630_13 : p630.row 13 = true := by decide +kernel
lemma row630_14 : p630.row 14 = true := by decide +kernel
lemma row630_15 : p630.row 15 = true := by decide +kernel
lemma row630_16 : p630.row 16 = true := by decide +kernel

end Halfspace.G.Counts

namespace Halfspace.G
open Counts

lemma rows630 (h : ℕ) (hh : h ≤ 16) : p630.row h = true := by
  interval_cases h
  · exact row630_0
  · exact row630_1
  · exact row630_2
  · exact row630_3
  · exact row630_4
  · exact row630_5
  · exact row630_6
  · exact row630_7
  · exact row630_8
  · exact row630_9
  · exact row630_10
  · exact row630_11
  · exact row630_12
  · exact row630_13
  · exact row630_14
  · exact row630_15
  · exact row630_16

theorem score630 (hnear : Near630 (63/100) 1.18 1.84) :
    ScoreTable (63/100) caps630 := by
  have hs : p630.Sound := by
    constructor
    norm_num [p630] at *
    exact hnear
  have h := Task.table hs rows630
  norm_num [p630] at h
  exact h

end Halfspace.G
