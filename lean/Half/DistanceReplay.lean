import Half.DistanceData

/-! # Check the distance tables against all relevant blocks -/

namespace Halfspace.G.Cert
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem band630_0 : bandOK caps630 table630 0 4 = true := by decide +kernel
theorem band630_4 : bandOK caps630 table630 4 4 = true := by decide +kernel
theorem band630_8 : bandOK caps630 table630 8 4 = true := by decide +kernel
theorem band630_12 : bandOK caps630 table630 12 4 = true := by decide +kernel
theorem band630_16 : bandOK caps630 table630 16 4 = true := by decide +kernel
theorem band630_20 : bandOK caps630 table630 20 4 = true := by decide +kernel
theorem band630_24 : bandOK caps630 table630 24 4 = true := by decide +kernel
theorem band630_28 : bandOK caps630 table630 28 4 = true := by decide +kernel
theorem band630_32 : bandOK caps630 table630 32 4 = true := by decide +kernel
theorem band630_36 : bandOK caps630 table630 36 4 = true := by decide +kernel
theorem band630_40 : bandOK caps630 table630 40 1 = true := by decide +kernel

theorem table630_ok : TableOK caps630 table630 := by
  intro j H hj hH
  by_cases h0 : j < 4
  · exact band_ok band630_0 (by omega) h0 hH
  by_cases h4 : j < 8
  · exact band_ok band630_4 (by omega) h4 hH
  by_cases h8 : j < 12
  · exact band_ok band630_8 (by omega) h8 hH
  by_cases h12 : j < 16
  · exact band_ok band630_12 (by omega) h12 hH
  by_cases h16 : j < 20
  · exact band_ok band630_16 (by omega) h16 hH
  by_cases h20 : j < 24
  · exact band_ok band630_20 (by omega) h20 hH
  by_cases h24 : j < 28
  · exact band_ok band630_24 (by omega) h24 hH
  by_cases h28 : j < 32
  · exact band_ok band630_28 (by omega) h28 hH
  by_cases h32 : j < 36
  · exact band_ok band630_32 (by omega) h32 hH
  by_cases h36 : j < 40
  · exact band_ok band630_36 (by omega) h36 hH
  exact band_ok band630_40 (by omega) (by omega) hH

end Halfspace.G.Cert
