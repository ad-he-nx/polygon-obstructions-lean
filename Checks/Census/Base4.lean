module

public import UP0511.Census.Enumeration

@[expose] public section

namespace UP0511.Census
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def yes4 : List Nat := [0, 1, 12, 3, 13, 30, 11, 7, 15, 31, 63]
def min4 : List Nat := []
def other4 : List Nat := []
def list4 := yes4 ++ min4 ++ other4

def tree4 : Index := (.branch 30 (.branch 12 (.branch 1 (.branch 0 .empty .empty) .empty) (.branch 13 (.branch 3 .empty .empty) .empty)) (.branch 15 (.branch 7 (.branch 11 .empty .empty) .empty) (.branch 63 (.branch 31 .empty .empty) .empty)))

theorem codes4 : tree4.codes = list4 := by decide +kernel

end UP0511.Census
