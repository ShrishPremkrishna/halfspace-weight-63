import Half.CosineWeights

/-! # Endpoint inequalities for the first two rows -/

namespace Halfspace.G.Cert
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem grid0_0 : segment 320 row0 0 128 = true := by decide +kernel
theorem grid0_128 : segment 320 row0 128 128 = true := by decide +kernel
theorem grid0_256 : segment 320 row0 256 128 = true := by decide +kernel
theorem grid0_384 : segment 320 row0 384 128 = true := by decide +kernel
theorem grid0_512 : segment 320 row0 512 128 = true := by decide +kernel
theorem grid0_640 : segment 320 row0 640 128 = true := by decide +kernel
theorem grid0_768 : segment 320 row0 768 128 = true := by decide +kernel
theorem grid0_896 : segment 320 row0 896 128 = true := by decide +kernel
theorem grid0_1024 : segment 320 row0 1024 128 = true := by decide +kernel
theorem grid0_1152 : segment 320 row0 1152 128 = true := by decide +kernel
theorem grid0_1280 : segment 320 row0 1280 128 = true := by decide +kernel
theorem grid0_1408 : segment 320 row0 1408 128 = true := by decide +kernel
theorem grid0_1536 : segment 320 row0 1536 65 = true := by decide +kernel

theorem mesh0 : MeshOK row0 := by
  refine ⟨320, by decide, by decide +kernel, fun i hi => ?_⟩
  change i ≤ 1600 at hi
  by_cases h0 : i < 128
  · exact segment_ok grid0_0 (by omega) h0
  by_cases h128 : i < 256
  · exact segment_ok grid0_128 (by omega) h128
  by_cases h256 : i < 384
  · exact segment_ok grid0_256 (by omega) h256
  by_cases h384 : i < 512
  · exact segment_ok grid0_384 (by omega) h384
  by_cases h512 : i < 640
  · exact segment_ok grid0_512 (by omega) h512
  by_cases h640 : i < 768
  · exact segment_ok grid0_640 (by omega) h640
  by_cases h768 : i < 896
  · exact segment_ok grid0_768 (by omega) h768
  by_cases h896 : i < 1024
  · exact segment_ok grid0_896 (by omega) h896
  by_cases h1024 : i < 1152
  · exact segment_ok grid0_1024 (by omega) h1024
  by_cases h1152 : i < 1280
  · exact segment_ok grid0_1152 (by omega) h1152
  by_cases h1280 : i < 1408
  · exact segment_ok grid0_1280 (by omega) h1280
  by_cases h1408 : i < 1536
  · exact segment_ok grid0_1408 (by omega) h1408
  exact segment_ok grid0_1536 (by omega) (by omega)

theorem grid1_0 : segment 320 row1 0 128 = true := by decide +kernel
theorem grid1_128 : segment 320 row1 128 128 = true := by decide +kernel
theorem grid1_256 : segment 320 row1 256 128 = true := by decide +kernel
theorem grid1_384 : segment 320 row1 384 128 = true := by decide +kernel
theorem grid1_512 : segment 320 row1 512 128 = true := by decide +kernel
theorem grid1_640 : segment 320 row1 640 128 = true := by decide +kernel
theorem grid1_768 : segment 320 row1 768 128 = true := by decide +kernel
theorem grid1_896 : segment 320 row1 896 128 = true := by decide +kernel
theorem grid1_1024 : segment 320 row1 1024 128 = true := by decide +kernel
theorem grid1_1152 : segment 320 row1 1152 128 = true := by decide +kernel
theorem grid1_1280 : segment 320 row1 1280 128 = true := by decide +kernel
theorem grid1_1408 : segment 320 row1 1408 128 = true := by decide +kernel
theorem grid1_1536 : segment 320 row1 1536 65 = true := by decide +kernel

theorem mesh1 : MeshOK row1 := by
  refine ⟨320, by decide, by decide +kernel, fun i hi => ?_⟩
  change i ≤ 1600 at hi
  by_cases h0 : i < 128
  · exact segment_ok grid1_0 (by omega) h0
  by_cases h128 : i < 256
  · exact segment_ok grid1_128 (by omega) h128
  by_cases h256 : i < 384
  · exact segment_ok grid1_256 (by omega) h256
  by_cases h384 : i < 512
  · exact segment_ok grid1_384 (by omega) h384
  by_cases h512 : i < 640
  · exact segment_ok grid1_512 (by omega) h512
  by_cases h640 : i < 768
  · exact segment_ok grid1_640 (by omega) h640
  by_cases h768 : i < 896
  · exact segment_ok grid1_768 (by omega) h768
  by_cases h896 : i < 1024
  · exact segment_ok grid1_896 (by omega) h896
  by_cases h1024 : i < 1152
  · exact segment_ok grid1_1024 (by omega) h1024
  by_cases h1152 : i < 1280
  · exact segment_ok grid1_1152 (by omega) h1152
  by_cases h1280 : i < 1408
  · exact segment_ok grid1_1280 (by omega) h1280
  by_cases h1408 : i < 1536
  · exact segment_ok grid1_1408 (by omega) h1408
  exact segment_ok grid1_1536 (by omega) (by omega)

end Halfspace.G.Cert
