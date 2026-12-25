module

public import UP0511.Census.Records

@[expose] public section

namespace UP0511.Census
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem key1_0 : keys 1 [0] = [148877] := by
  decide +kernel

theorem word1_0 : ∀ c ∈ [0], WordRepresentable (graph 1 c) := by
  apply positive [[]]
  decide +kernel

end UP0511.Census
