module

public import UP0511.Census.Records

@[expose] public section

namespace UP0511.Census
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem key3_0 : keys 3 [0, 1, 3, 7] = [446631, 602839, 3531735, 1771002064233772839207] := by
  decide +kernel

theorem word3_0 : ∀ c ∈ [0, 1, 3, 7], WordRepresentable (graph 3 c) := by
  apply positive [[40, 34], [32, 33], [17, 5], [1, 5]]
  decide +kernel

end UP0511.Census
