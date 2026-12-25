module

public import UP0511.Census.Enumeration

@[expose] public section

namespace UP0511.Census
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def yes1 : List Nat := [0]
def min1 : List Nat := []
def other1 : List Nat := []
def list1 := yes1 ++ min1 ++ other1

def tree1 : Index := (.branch 0 .empty .empty)

theorem codes1 : tree1.codes = list1 := by decide +kernel

end UP0511.Census
