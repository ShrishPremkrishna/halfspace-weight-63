import Half.CosineWeights

/-! # Endpoint inequalities for the other two rows -/

namespace Halfspace.G.Cert
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem grid2_0 : segment 320 row2 0 128 = true := by decide +kernel
theorem grid2_128 : segment 320 row2 128 128 = true := by decide +kernel
theorem grid2_256 : segment 320 row2 256 128 = true := by decide +kernel
theorem grid2_384 : segment 320 row2 384 128 = true := by decide +kernel
theorem grid2_512 : segment 320 row2 512 128 = true := by decide +kernel
theorem grid2_640 : segment 320 row2 640 128 = true := by decide +kernel
theorem grid2_768 : segment 320 row2 768 128 = true := by decide +kernel
theorem grid2_896 : segment 320 row2 896 128 = true := by decide +kernel
theorem grid2_1024 : segment 320 row2 1024 128 = true := by decide +kernel
theorem grid2_1152 : segment 320 row2 1152 128 = true := by decide +kernel
theorem grid2_1280 : segment 320 row2 1280 128 = true := by decide +kernel
theorem grid2_1408 : segment 320 row2 1408 128 = true := by decide +kernel
theorem grid2_1536 : segment 320 row2 1536 65 = true := by decide +kernel

theorem mesh2 : MeshOK row2 := by
  refine ⟨320, by decide, by decide +kernel, fun i hi => ?_⟩
  change i ≤ 1600 at hi
  by_cases h0 : i < 128
  · exact segment_ok grid2_0 (by omega) h0
  by_cases h128 : i < 256
  · exact segment_ok grid2_128 (by omega) h128
  by_cases h256 : i < 384
  · exact segment_ok grid2_256 (by omega) h256
  by_cases h384 : i < 512
  · exact segment_ok grid2_384 (by omega) h384
  by_cases h512 : i < 640
  · exact segment_ok grid2_512 (by omega) h512
  by_cases h640 : i < 768
  · exact segment_ok grid2_640 (by omega) h640
  by_cases h768 : i < 896
  · exact segment_ok grid2_768 (by omega) h768
  by_cases h896 : i < 1024
  · exact segment_ok grid2_896 (by omega) h896
  by_cases h1024 : i < 1152
  · exact segment_ok grid2_1024 (by omega) h1024
  by_cases h1152 : i < 1280
  · exact segment_ok grid2_1152 (by omega) h1152
  by_cases h1280 : i < 1408
  · exact segment_ok grid2_1280 (by omega) h1280
  by_cases h1408 : i < 1536
  · exact segment_ok grid2_1408 (by omega) h1408
  exact segment_ok grid2_1536 (by omega) (by omega)

theorem grid3_0 : segment 320 row3 0 128 = true := by decide +kernel
theorem grid3_128 : segment 320 row3 128 128 = true := by decide +kernel
theorem grid3_256 : segment 320 row3 256 128 = true := by decide +kernel
theorem grid3_384 : segment 320 row3 384 128 = true := by decide +kernel
theorem grid3_512 : segment 320 row3 512 128 = true := by decide +kernel
theorem grid3_640 : segment 320 row3 640 128 = true := by decide +kernel
theorem grid3_768 : segment 320 row3 768 128 = true := by decide +kernel
theorem grid3_896 : segment 320 row3 896 128 = true := by decide +kernel
theorem grid3_1024 : segment 320 row3 1024 128 = true := by decide +kernel
theorem grid3_1152 : segment 320 row3 1152 128 = true := by decide +kernel
theorem grid3_1280 : segment 320 row3 1280 128 = true := by decide +kernel
theorem grid3_1408 : segment 320 row3 1408 128 = true := by decide +kernel
theorem grid3_1536 : segment 320 row3 1536 65 = true := by decide +kernel

theorem mesh3 : MeshOK row3 := by
  refine ⟨320, by decide, by decide +kernel, fun i hi => ?_⟩
  change i ≤ 1600 at hi
  by_cases h0 : i < 128
  · exact segment_ok grid3_0 (by omega) h0
  by_cases h128 : i < 256
  · exact segment_ok grid3_128 (by omega) h128
  by_cases h256 : i < 384
  · exact segment_ok grid3_256 (by omega) h256
  by_cases h384 : i < 512
  · exact segment_ok grid3_384 (by omega) h384
  by_cases h512 : i < 640
  · exact segment_ok grid3_512 (by omega) h512
  by_cases h640 : i < 768
  · exact segment_ok grid3_640 (by omega) h640
  by_cases h768 : i < 896
  · exact segment_ok grid3_768 (by omega) h768
  by_cases h896 : i < 1024
  · exact segment_ok grid3_896 (by omega) h896
  by_cases h1024 : i < 1152
  · exact segment_ok grid3_1024 (by omega) h1024
  by_cases h1152 : i < 1280
  · exact segment_ok grid3_1152 (by omega) h1152
  by_cases h1280 : i < 1408
  · exact segment_ok grid3_1280 (by omega) h1280
  by_cases h1408 : i < 1536
  · exact segment_ok grid3_1408 (by omega) h1408
  exact segment_ok grid3_1536 (by omega) (by omega)

end Halfspace.G.Cert
