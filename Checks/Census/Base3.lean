module

public import UP0511.Census.Enumeration

@[expose] public section

namespace UP0511.Census
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def yes3 : List Nat := [0, 1, 3, 7]
def min3 : List Nat := []
def other3 : List Nat := []
def list3 := yes3 ++ min3 ++ other3

def tree3 : Index := (.branch 3 (.branch 1 (.branch 0 .empty .empty) .empty) (.branch 7 .empty .empty))

theorem codes3 : tree3.codes = list3 := by decide +kernel

end UP0511.Census
