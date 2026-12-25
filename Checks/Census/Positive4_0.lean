module

public import UP0511.Census.Records

@[expose] public section

namespace UP0511.Census
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem key4_0 : keys 4 [0, 1, 12, 3, 13, 30, 11, 7, 15, 31, 63] = [595508, 751716, 907924, 3680612, 7109476, 23718964, 541542908, 1771002064233772988084, 1771192922607488969804, 10626949788962490189108, 63764024402182686055988] := by
  decide +kernel

theorem word4_0 : ∀ c ∈ [0, 1, 12, 3, 13, 30, 11, 7, 15, 31, 63], WordRepresentable (graph 4 c) := by
  apply positive [[168, 162, 138], [160, 138, 161], [40, 5], [26, 145], [134, 21], [5, 4, 1, 69, 21], [90, 81, 69, 21], [129, 26], [65, 21, 69], [90, 1, 69, 21], [5, 1, 21]]
  decide +kernel

end UP0511.Census
