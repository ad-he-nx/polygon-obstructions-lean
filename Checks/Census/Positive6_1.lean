module

public import UP0511.Census.Records

@[expose] public section

namespace UP0511.Census
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem key6_6 : keys 6 [4095, 16351, 8191, 16383, 32767] = [790678773346422202906318, 902501692191927937507662, 1182402776814581469619022, 1985606697087714974572878, 3562574747451487903981902] := by
  decide +kernel

theorem word6_6 : ∀ c ∈ [4095, 16351, 8191, 16383, 32767], WordRepresentable (graph 6 c) := by
  apply positive [[1029, 1450, 1, 1045, 341], [69, 21, 1, 1109, 341], [1386, 1, 1045, 341, 5, 1109], [21, 1, 1109, 341, 5], [21, 1, 85, 5, 341]]
  decide +kernel

end UP0511.Census
