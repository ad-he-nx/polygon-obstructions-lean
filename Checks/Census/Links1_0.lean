module

public import Checks.Census.Base1

@[expose] public section

namespace UP0511.Census
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem link1_0 : ∀ c ∈ [0], Supports 0 tree1 c := by
  apply rows_ok [[2097152]]
  decide +kernel

end UP0511.Census
