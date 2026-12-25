module

public import Checks.Census.Base2

@[expose] public section

namespace UP0511.Census
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem link2_0 : ∀ c ∈ [0], Supports 1 tree2 c := by
  apply rows_ok [[2097160, 4194312]]
  decide +kernel

end UP0511.Census
