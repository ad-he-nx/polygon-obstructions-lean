module

public import UP0511.Census.Enumeration

@[expose] public section

namespace UP0511.Census
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def yes0 : List Nat := [0]
def min0 : List Nat := []
def other0 : List Nat := []
def list0 := yes0 ++ min0 ++ other0

def tree0 : Index := (.branch 0 .empty .empty)

theorem codes0 : tree0.codes = list0 := by decide +kernel

end UP0511.Census
