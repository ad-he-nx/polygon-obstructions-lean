module

public import UP0511.Census.Enumeration

@[expose] public section

namespace UP0511.Census
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def yes5 : List Nat := [0, 1, 12, 3, 76, 13, 86, 30, 236, 11, 77, 94, 222, 75, 7, 116, 15, 117, 87, 237, 79, 235, 31, 119, 254, 95, 239, 223, 507, 63, 127, 255, 511, 1023]
def min5 : List Nat := []
def other5 : List Nat := []
def list5 := yes5 ++ min5 ++ other5

def tree5 : Index := (.branch 117 (.branch 236 (.branch 76 (.branch 12 (.branch 1 (.branch 0 .empty .empty) .empty) (.branch 3 .empty .empty)) (.branch 86 (.branch 13 .empty .empty) (.branch 30 .empty .empty))) (.branch 75 (.branch 94 (.branch 77 (.branch 11 .empty .empty) .empty) (.branch 222 .empty .empty)) (.branch 116 (.branch 7 .empty .empty) (.branch 15 .empty .empty)))) (.branch 239 (.branch 31 (.branch 79 (.branch 237 (.branch 87 .empty .empty) .empty) (.branch 235 .empty .empty)) (.branch 254 (.branch 119 .empty .empty) (.branch 95 .empty .empty))) (.branch 127 (.branch 507 (.branch 223 .empty .empty) (.branch 63 .empty .empty)) (.branch 511 (.branch 255 .empty .empty) (.branch 1023 .empty .empty)))))

theorem codes5 : tree5.codes = list5 := by decide +kernel

end UP0511.Census
