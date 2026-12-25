module

public import Checks.Census.Base0
public import Checks.Census.Links1_0
public import Checks.Census.Links2_0
public import Checks.Census.Links3_0
public import Checks.Census.Links4_0
public import Checks.Census.Links5_0
public import Checks.Census.Links6_0
public import Checks.Census.Links6_1
public import Checks.Census.Links7_0
public import Checks.Census.Links7_1
public import Checks.Census.Links7_2
public import Checks.Census.Links7_3
public import Checks.Census.Links7_4
public import Checks.Census.Links7_5
public import Checks.Census.Links7_6

@[expose] public section

namespace UP0511.Census
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem cover0 : Covers 0 list0 := empty_covers

theorem cover1 : Covers 1 list1 := by
  refine covers_succ cover0 codes1 ?_
  exact link1_0

theorem cover2 : Covers 2 list2 := by
  refine covers_succ cover1 codes2 ?_
  exact link2_0

theorem cover3 : Covers 3 list3 := by
  refine covers_succ cover2 codes3 ?_
  exact link3_0

theorem cover4 : Covers 4 list4 := by
  refine covers_succ cover3 codes4 ?_
  exact link4_0

theorem cover5 : Covers 5 list5 := by
  refine covers_succ cover4 codes5 ?_
  have h := (List.forall_mem_append.mpr ⟨link5_0,(List.forall_mem_append.mpr ⟨link5_1,link5_2⟩)⟩)
  exact h

theorem cover6 : Covers 6 list6 := by
  refine covers_succ cover5 codes6 ?_
  have h := (List.forall_mem_append.mpr ⟨link6_0,(List.forall_mem_append.mpr ⟨link6_1,(List.forall_mem_append.mpr ⟨link6_2,(List.forall_mem_append.mpr ⟨link6_3,(List.forall_mem_append.mpr ⟨link6_4,(List.forall_mem_append.mpr ⟨link6_5,(List.forall_mem_append.mpr ⟨link6_6,(List.forall_mem_append.mpr ⟨link6_7,link6_8⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  exact h

theorem cover7 : Covers 7 list7 := by
  refine covers_succ cover6 codes7 ?_
  have h := (List.forall_mem_append.mpr ⟨link7_0,(List.forall_mem_append.mpr ⟨link7_1,(List.forall_mem_append.mpr ⟨link7_2,(List.forall_mem_append.mpr ⟨link7_3,(List.forall_mem_append.mpr ⟨link7_4,(List.forall_mem_append.mpr ⟨link7_5,(List.forall_mem_append.mpr ⟨link7_6,(List.forall_mem_append.mpr ⟨link7_7,(List.forall_mem_append.mpr ⟨link7_8,(List.forall_mem_append.mpr ⟨link7_9,(List.forall_mem_append.mpr ⟨link7_10,(List.forall_mem_append.mpr ⟨link7_11,(List.forall_mem_append.mpr ⟨link7_12,(List.forall_mem_append.mpr ⟨link7_13,(List.forall_mem_append.mpr ⟨link7_14,(List.forall_mem_append.mpr ⟨link7_15,(List.forall_mem_append.mpr ⟨link7_16,(List.forall_mem_append.mpr ⟨link7_17,(List.forall_mem_append.mpr ⟨link7_18,(List.forall_mem_append.mpr ⟨link7_19,(List.forall_mem_append.mpr ⟨link7_20,(List.forall_mem_append.mpr ⟨link7_21,(List.forall_mem_append.mpr ⟨link7_22,(List.forall_mem_append.mpr ⟨link7_23,(List.forall_mem_append.mpr ⟨link7_24,(List.forall_mem_append.mpr ⟨link7_25,(List.forall_mem_append.mpr ⟨link7_26,(List.forall_mem_append.mpr ⟨link7_27,(List.forall_mem_append.mpr ⟨link7_28,(List.forall_mem_append.mpr ⟨link7_29,(List.forall_mem_append.mpr ⟨link7_30,(List.forall_mem_append.mpr ⟨link7_31,(List.forall_mem_append.mpr ⟨link7_32,(List.forall_mem_append.mpr ⟨link7_33,(List.forall_mem_append.mpr ⟨link7_34,(List.forall_mem_append.mpr ⟨link7_35,(List.forall_mem_append.mpr ⟨link7_36,(List.forall_mem_append.mpr ⟨link7_37,link7_38⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  exact h

end UP0511.Census
