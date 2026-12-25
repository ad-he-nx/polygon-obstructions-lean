module

public import UP0511.Census.Enumeration

@[expose] public section

namespace UP0511.Census
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def yes2 : List Nat := [0, 1]
def min2 : List Nat := []
def other2 : List Nat := []
def list2 := yes2 ++ min2 ++ other2

def tree2 : Index := (.branch 1 (.branch 0 .empty .empty) .empty)

theorem codes2 : tree2.codes = list2 := by decide +kernel

end UP0511.Census
