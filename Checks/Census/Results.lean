module

public import Checks.Census.Covers
public import UP0511.Census.Records
public import Checks.Data01
public import Checks.Data02
public import Checks.Data03
public import Checks.Data04
public import Checks.Data05
public import Checks.Data06
public import Checks.Data07
public import Checks.Data08
public import Checks.Data09
public import Checks.Data10
public import Checks.Data11
public import Checks.Seven
public import Checks.Wheel5
public import Checks.Census.Positive1_0
public import Checks.Census.Positive2_0
public import Checks.Census.Positive3_0
public import Checks.Census.Positive4_0
public import Checks.Census.Positive5_0
public import Checks.Census.Positive6_0
public import Checks.Census.Positive6_1
public import Checks.Census.Positive7_0
public import Checks.Census.Positive7_1
public import Checks.Census.Positive7_2
public import Checks.Census.Positive7_3
public import Checks.Census.Positive7_4
public import Checks.Census.Positive7_5
public import Checks.Census.Positive7_6

@[expose] public section

namespace UP0511.Census
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem sameAdj {n : Nat} {G H : Graph (Fin n)} (h : ∀ x y, G.adj x y = H.adj x y) :
    G = H := by
  have he : G.adj = H.adj := funext (fun x => funext (h x))
  cases G
  cases H
  cases he
  rfl

theorem allWord1 : ∀ c ∈ yes1, WordRepresentable (graph 1 c) := by
  have hp := word1_0
  exact hp

theorem unique1 : Distinct 1 list1 := by
  have hp := key1_0
  have hm : keys 1 min1 = [] := by decide +kernel
  have ho : keys 1 other1 = [] := by decide +kernel
  exact distinct_keys hp hm ho (by decide +kernel)

theorem allWord2 : ∀ c ∈ yes2, WordRepresentable (graph 2 c) := by
  have hp := word2_0
  exact hp

theorem unique2 : Distinct 2 list2 := by
  have hp := key2_0
  have hm : keys 2 min2 = [] := by decide +kernel
  have ho : keys 2 other2 = [] := by decide +kernel
  exact distinct_keys hp hm ho (by decide +kernel)

theorem allWord3 : ∀ c ∈ yes3, WordRepresentable (graph 3 c) := by
  have hp := word3_0
  exact hp

theorem unique3 : Distinct 3 list3 := by
  have hp := key3_0
  have hm : keys 3 min3 = [] := by decide +kernel
  have ho : keys 3 other3 = [] := by decide +kernel
  exact distinct_keys hp hm ho (by decide +kernel)

theorem allWord4 : ∀ c ∈ yes4, WordRepresentable (graph 4 c) := by
  have hp := word4_0
  exact hp

theorem unique4 : Distinct 4 list4 := by
  have hp := key4_0
  have hm : keys 4 min4 = [] := by decide +kernel
  have ho : keys 4 other4 = [] := by decide +kernel
  exact distinct_keys hp hm ho (by decide +kernel)

theorem allWord5 : ∀ c ∈ yes5, WordRepresentable (graph 5 c) := by
  have hp := (List.forall_mem_append.mpr ⟨word5_0,word5_1⟩)
  exact hp

theorem unique5 : Distinct 5 list5 := by
  have hp := (join_keys key5_0 key5_1)
  have hm : keys 5 min5 = [] := by decide +kernel
  have ho : keys 5 other5 = [] := by decide +kernel
  exact distinct_keys hp hm ho (by decide +kernel)

theorem allWord6 : ∀ c ∈ yes6, WordRepresentable (graph 6 c) := by
  have hp := (List.forall_mem_append.mpr ⟨word6_0,(List.forall_mem_append.mpr ⟨word6_1,(List.forall_mem_append.mpr ⟨word6_2,(List.forall_mem_append.mpr ⟨word6_3,(List.forall_mem_append.mpr ⟨word6_4,(List.forall_mem_append.mpr ⟨word6_5,word6_6⟩)⟩)⟩)⟩)⟩)⟩)
  exact hp

theorem unique6 : Distinct 6 list6 := by
  have hp := (join_keys key6_0 (join_keys key6_1 (join_keys key6_2 (join_keys key6_3 (join_keys key6_4 (join_keys key6_5 key6_6))))))
  have hm : keys 6 min6 = [97555786356116452059982] := by decide +kernel
  have ho : keys 6 other6 = [] := by decide +kernel
  exact distinct_keys hp hm ho (by decide +kernel)

theorem allWord7 : ∀ c ∈ yes7, WordRepresentable (graph 7 c) := by
  have hp := (List.forall_mem_append.mpr ⟨word7_0,(List.forall_mem_append.mpr ⟨word7_1,(List.forall_mem_append.mpr ⟨word7_2,(List.forall_mem_append.mpr ⟨word7_3,(List.forall_mem_append.mpr ⟨word7_4,(List.forall_mem_append.mpr ⟨word7_5,(List.forall_mem_append.mpr ⟨word7_6,(List.forall_mem_append.mpr ⟨word7_7,(List.forall_mem_append.mpr ⟨word7_8,(List.forall_mem_append.mpr ⟨word7_9,(List.forall_mem_append.mpr ⟨word7_10,(List.forall_mem_append.mpr ⟨word7_11,(List.forall_mem_append.mpr ⟨word7_12,(List.forall_mem_append.mpr ⟨word7_13,(List.forall_mem_append.mpr ⟨word7_14,(List.forall_mem_append.mpr ⟨word7_15,(List.forall_mem_append.mpr ⟨word7_16,(List.forall_mem_append.mpr ⟨word7_17,(List.forall_mem_append.mpr ⟨word7_18,(List.forall_mem_append.mpr ⟨word7_19,(List.forall_mem_append.mpr ⟨word7_20,(List.forall_mem_append.mpr ⟨word7_21,(List.forall_mem_append.mpr ⟨word7_22,(List.forall_mem_append.mpr ⟨word7_23,(List.forall_mem_append.mpr ⟨word7_24,(List.forall_mem_append.mpr ⟨word7_25,(List.forall_mem_append.mpr ⟨word7_26,(List.forall_mem_append.mpr ⟨word7_27,(List.forall_mem_append.mpr ⟨word7_28,(List.forall_mem_append.mpr ⟨word7_29,(List.forall_mem_append.mpr ⟨word7_30,(List.forall_mem_append.mpr ⟨word7_31,(List.forall_mem_append.mpr ⟨word7_32,(List.forall_mem_append.mpr ⟨word7_33,(List.forall_mem_append.mpr ⟨word7_34,(List.forall_mem_append.mpr ⟨word7_35,(List.forall_mem_append.mpr ⟨word7_36,(List.forall_mem_append.mpr ⟨word7_37,(List.forall_mem_append.mpr ⟨word7_38,(List.forall_mem_append.mpr ⟨word7_39,word7_40⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  exact hp

theorem unique7 : Distinct 7 list7 := by
  have hp := (join_keys key7_0 (join_keys key7_1 (join_keys key7_2 (join_keys key7_3 (join_keys key7_4 (join_keys key7_5 (join_keys key7_6 (join_keys key7_7 (join_keys key7_8 (join_keys key7_9 (join_keys key7_10 (join_keys key7_11 (join_keys key7_12 (join_keys key7_13 (join_keys key7_14 (join_keys key7_15 (join_keys key7_16 (join_keys key7_17 (join_keys key7_18 (join_keys key7_19 (join_keys key7_20 (join_keys key7_21 (join_keys key7_22 (join_keys key7_23 (join_keys key7_24 (join_keys key7_25 (join_keys key7_26 (join_keys key7_27 (join_keys key7_28 (join_keys key7_29 (join_keys key7_30 (join_keys key7_31 (join_keys key7_32 (join_keys key7_33 (join_keys key7_34 (join_keys key7_35 (join_keys key7_36 (join_keys key7_37 (join_keys key7_38 (join_keys key7_39 key7_40))))))))))))))))))))))))))))))))))))))))
  have hm : keys 7 min7 = [49643251373924710493915, 102868449069196917648091, 240349531106149946788187, 245643584447639725328219, 302580233245905997742683, 329263799110630410387547, 371979244926373286489307, 514419690914408384178395, 663028917080896659023579, 1099416270371225620376795] := by decide +kernel
  have ho : keys 7 other7 = [97555786356116452208859, 97580790809858336628723, 97605894750932070941275, 98541539609571027026419, 120708393199171444130395, 120736408314946884480219, 158038144084531455470811, 164442082220402837226587, 202499812414637282601179, 255277938366225522585307, 311264002132901515456219, 337934242430824976525019, 444943885666703198513883, 540262910472895469578971, 869894365001364569319643, 1575733545620570034775771] := by decide +kernel
  exact distinct_keys hp hm ho (by decide +kernel)

theorem isoData01 : Iso Data01.graph (graph 6 7915) := by
  have he : Data01.graph = graph 6 32531 := by
    apply sameAdj
    decide +kernel
  rw [he]
  exact code_iso (w := 13609) (by decide +kernel)

theorem isoData02 : Iso Data02.graph (graph 7 515819) := by
  have he : Data02.graph = graph 7 2093711 := by
    apply sameAdj
    decide +kernel
  rw [he]
  exact code_iso (w := 109865) (by decide +kernel)

theorem isoData03 : Iso Data03.graph (graph 7 257905) := by
  have he : Data03.graph = graph 7 1993131 := by
    apply sameAdj
    decide +kernel
  rw [he]
  exact code_iso (w := 1425942) (by decide +kernel)

theorem isoData04 : Iso Data04.graph (graph 7 241524) := by
  have he : Data04.graph = graph 7 1993099 := by
    apply sameAdj
    decide +kernel
  rw [he]
  exact code_iso (w := 858480) (by decide +kernel)

theorem isoData05 : Iso Data05.graph (graph 7 241527) := by
  have he : Data05.graph = graph 7 2061784 := by
    apply sameAdj
    decide +kernel
  rw [he]
  exact code_iso (w := 559013) (by decide +kernel)

theorem isoData06 : Iso Data06.graph (graph 7 241535) := by
  have he : Data06.graph = graph 7 2095960 := by
    apply sameAdj
    decide +kernel
  rw [he]
  exact code_iso (w := 107310) (by decide +kernel)

theorem isoData07 : Iso Data07.graph (graph 7 112591) := by
  have he : Data07.graph = graph 7 2093708 := by
    apply sameAdj
    decide +kernel
  rw [he]
  exact code_iso (w := 140014) (by decide +kernel)

theorem isoData08 : Iso Data08.graph (graph 7 104063) := by
  have he : Data08.graph = graph 7 2093704 := by
    apply sameAdj
    decide +kernel
  rw [he]
  exact code_iso (w := 107310) (by decide +kernel)

theorem isoData09 : Iso Data09.graph (graph 7 257911) := by
  have he : Data09.graph = graph 7 2026996 := by
    apply sameAdj
    decide +kernel
  rw [he]
  exact code_iso (w := 558894) (by decide +kernel)

theorem isoData10 : Iso Data10.graph (graph 7 106359) := by
  have he : Data10.graph = graph 7 2062020 := by
    apply sameAdj
    decide +kernel
  rw [he]
  exact code_iso (w := 559846) (by decide +kernel)

theorem isoData11 : Iso Data11.graph (graph 7 103871) := by
  have he : Data11.graph = graph 7 2062016 := by
    apply sameAdj
    decide +kernel
  rw [he]
  exact code_iso (w := 558894) (by decide +kernel)

theorem isoSeven : Iso Seven.graph (graph 7 241524) := by
  have he : Seven.graph = graph 7 1993099 := by
    apply sameAdj
    decide +kernel
  rw [he]
  exact code_iso (w := 858480) (by decide +kernel)

theorem isoWheel5 : Iso Wheel5.graph (graph 6 7915) := by
  have he : Wheel5.graph = graph 6 32357 := by
    apply sameAdj
    decide +kernel
  rw [he]
  exact code_iso (w := 18089) (by decide +kernel)

theorem allMin1 : ∀ c ∈ min1, Search.Minimal (graph 1 c) :=
  by simp [min1,other1]

theorem allOther1 : ∀ c ∈ other1, Larger (graph 1 c) :=
  by simp [min1,other1]

theorem order1 : Counts 1 1 0 0 :=
  table cover1 unique1 allWord1 allMin1 allOther1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem allMin2 : ∀ c ∈ min2, Search.Minimal (graph 2 c) :=
  by simp [min2,other2]

theorem allOther2 : ∀ c ∈ other2, Larger (graph 2 c) :=
  by simp [min2,other2]

theorem order2 : Counts 2 2 0 0 :=
  table cover2 unique2 allWord2 allMin2 allOther2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem allMin3 : ∀ c ∈ min3, Search.Minimal (graph 3 c) :=
  by simp [min3,other3]

theorem allOther3 : ∀ c ∈ other3, Larger (graph 3 c) :=
  by simp [min3,other3]

theorem order3 : Counts 3 4 0 0 :=
  table cover3 unique3 allWord3 allMin3 allOther3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem allMin4 : ∀ c ∈ min4, Search.Minimal (graph 4 c) :=
  by simp [min4,other4]

theorem allOther4 : ∀ c ∈ other4, Larger (graph 4 c) :=
  by simp [min4,other4]

theorem order4 : Counts 4 11 0 0 :=
  table cover4 unique4 allWord4 allMin4 allOther4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem allMin5 : ∀ c ∈ min5, Search.Minimal (graph 5 c) :=
  by simp [min5,other5]

theorem allOther5 : ∀ c ∈ other5, Larger (graph 5 c) :=
  by simp [min5,other5]

theorem order5 : Counts 5 34 0 0 :=
  table cover5 unique5 allWord5 allMin5 allOther5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem allMin6 : ∀ c ∈ min6, Search.Minimal (graph 6 c) :=
  List.forall_mem_cons.mpr ⟨isoData01.minimal Data01.minimal, by simp⟩

theorem allOther6 : ∀ c ∈ other6, Larger (graph 6 c) :=
  by simp [min6,other6]

theorem order6 : Counts 6 156 1 1 :=
  table cover6 unique6 allWord6 allMin6 allOther6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem noWheel : ¬ WordRepresentable (graph 6 7915) :=
  fun hw => Data01.excluded (isoData01.word.mpr hw)

theorem allMin7 : ∀ c ∈ min7, Search.Minimal (graph 7 c) :=
  List.forall_mem_cons.mpr ⟨isoData04.minimal Data04.minimal, List.forall_mem_cons.mpr ⟨isoData03.minimal Data03.minimal, List.forall_mem_cons.mpr ⟨isoData11.minimal Data11.minimal, List.forall_mem_cons.mpr ⟨isoData08.minimal Data08.minimal, List.forall_mem_cons.mpr ⟨isoData10.minimal Data10.minimal, List.forall_mem_cons.mpr ⟨isoData07.minimal Data07.minimal, List.forall_mem_cons.mpr ⟨isoData05.minimal Data05.minimal, List.forall_mem_cons.mpr ⟨isoData09.minimal Data09.minimal, List.forall_mem_cons.mpr ⟨isoData02.minimal Data02.minimal, List.forall_mem_cons.mpr ⟨isoData06.minimal Data06.minimal, by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem allOther7 : ∀ c ∈ other7, Larger (graph 7 c) :=
  List.forall_mem_cons.mpr ⟨(larger (w := 181896) noWheel (by decide +kernel) 6 (by decide +kernel)), List.forall_mem_cons.mpr ⟨(larger (w := 181889) noWheel (by decide +kernel) 6 (by decide +kernel)), List.forall_mem_cons.mpr ⟨(larger (w := 181826) noWheel (by decide +kernel) 6 (by decide +kernel)), List.forall_mem_cons.mpr ⟨(larger (w := 181896) noWheel (by decide +kernel) 6 (by decide +kernel)), List.forall_mem_cons.mpr ⟨(larger (w := 170178) noWheel (by decide +kernel) 6 (by decide +kernel)), List.forall_mem_cons.mpr ⟨(larger (w := 218753) noWheel (by decide +kernel) 4 (by decide +kernel)), List.forall_mem_cons.mpr ⟨(larger (w := 88131) noWheel (by decide +kernel) 6 (by decide +kernel)), List.forall_mem_cons.mpr ⟨(larger (w := 181896) noWheel (by decide +kernel) 6 (by decide +kernel)), List.forall_mem_cons.mpr ⟨(larger (w := 219272) noWheel (by decide +kernel) 3 (by decide +kernel)), List.forall_mem_cons.mpr ⟨(larger (w := 214664) noWheel (by decide +kernel) 5 (by decide +kernel)), List.forall_mem_cons.mpr ⟨(larger (w := 174280) noWheel (by decide +kernel) 6 (by decide +kernel)), List.forall_mem_cons.mpr ⟨(larger (w := 219345) noWheel (by decide +kernel) 0 (by decide +kernel)), List.forall_mem_cons.mpr ⟨(larger (w := 218760) noWheel (by decide +kernel) 4 (by decide +kernel)), List.forall_mem_cons.mpr ⟨(larger (w := 218760) noWheel (by decide +kernel) 4 (by decide +kernel)), List.forall_mem_cons.mpr ⟨(larger (w := 219272) noWheel (by decide +kernel) 3 (by decide +kernel)), List.forall_mem_cons.mpr ⟨(larger (w := 219345) noWheel (by decide +kernel) 0 (by decide +kernel)), by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem order7 : Counts 7 1044 26 10 :=
  table cover7 unique7 allWord7 allMin7 allOther7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem throughSeven :
    Counts 1 1 0 0 ∧
    Counts 2 2 0 0 ∧
    Counts 3 4 0 0 ∧
    Counts 4 11 0 0 ∧
    Counts 5 34 0 0 ∧
    Counts 6 156 1 1 ∧
    Counts 7 1044 26 10 :=
  ⟨order1,order2,order3,order4,order5,order6,order7⟩

end UP0511.Census
