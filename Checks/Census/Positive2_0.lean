module

public import UP0511.Census.Records

@[expose] public section

namespace UP0511.Census
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem key2_0 : keys 2 [0, 1] = [297754, 453962] := by
  decide +kernel

theorem word2_0 : ∀ c ∈ [0, 1], WordRepresentable (graph 2 c) := by
  apply positive [[8], [1]]
  decide +kernel

end UP0511.Census
