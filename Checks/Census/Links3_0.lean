module

public import Checks.Census.Base3

@[expose] public section

namespace UP0511.Census
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem link3_0 : ∀ c ∈ [0, 1], Supports 2 tree3 c := by
  apply rows_ok [[2097169, 4194370, 4194384, 8388744], [6291592, 2097281, 2097288, 4194440]]
  decide +kernel

end UP0511.Census
