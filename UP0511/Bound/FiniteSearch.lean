module

public import UP0511.Bound.Theorem

@[expose] public section

/-! # Finite certificate search and induced minimality

This is a proof of finite generation, not a practical enumeration method.
The list of candidates is finite but extremely large. For concrete instances
use `check` on a supplied certificate.
-/
namespace UP0511
namespace Search
variable {V : Type} {n : Nat}

def numbers (n : Nat) : List (Fin n) := List.ofFn (fun x => x)

theorem mem_numbers (x : Fin n) : x ∈ numbers n := List.mem_ofFn.mpr ⟨x,rfl⟩

def lists (alphabet : List V) : Nat → List (List V)
  | 0 => [[]]
  | k+1 => [] :: alphabet.flatMap (fun x => (lists alphabet k).map (fun t => x :: t))

private theorem mem_lists (vs : List V) (k : Nat) (l : List V)
    (hlen : l.length ≤ k) (hm : ∀ x ∈ l, x ∈ vs) : l ∈ lists vs k := by
  induction k generalizing l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this,lists]
  | succ k ih =>
    cases l with
    | nil => simp [lists]
    | cons x l =>
      rw [lists]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,hm _ List.mem_cons_self,
        List.mem_map.mpr ⟨l,ih _ (by simp at hlen; omega)
          (fun a h => hm _ (List.mem_cons_of_mem _ h)),rfl⟩⟩)

def shapes (n : Nat) : List (Polygon (Fin n)) :=
  let vs := numbers n
  let ws := lists vs n
  vs.flatMap (fun x => vs.flatMap (fun y =>
    ws.flatMap (fun a => ws.map (fun b => ⟨x,a,y,b⟩))))

private theorem mem_shapes (p : Polygon (Fin n)) (hl : p.vertices.length ≤ n) :
    p ∈ shapes n := by
  simp only [Polygon.vertices,List.length_cons,List.length_append] at hl
  have ha := mem_lists (numbers n) n p.outMid (by omega) (fun x _ => mem_numbers x)
  have hb := mem_lists (numbers n) n p.backMid (by omega) (fun x _ => mem_numbers x)
  exact List.mem_flatMap.mpr ⟨p.x,mem_numbers _,List.mem_flatMap.mpr ⟨p.y,mem_numbers _,
    List.mem_flatMap.mpr ⟨p.outMid,ha,List.mem_map.mpr ⟨p.backMid,hb,rfl⟩⟩⟩⟩

def signed (B : Nat) : List Int :=
  (List.range B).flatMap (fun (x : Nat) => [(x : Int),-(x : Int)])

private theorem mem_signed (z : Int) (B : Nat) (hz : z.natAbs < B) : z ∈ signed B := by
  refine List.mem_flatMap.mpr ⟨z.natAbs,List.mem_range.mpr hz,?_⟩
  simpa using Int.natAbs_eq z

/-- A graph-independent finite superset of every chain within the bound.
Validity of the shapes and nonzero weights is tested by `check`. -/
def candidates (n : Nat) : List (Chain (Fin n)) :=
  let alphabet := (shapes n).flatMap (fun p =>
    (signed ((n^3 + 1)^(2^n))).map (fun w => (p,w)))
  lists alphabet (2^n)

theorem mem_candidates {L : Chain (Fin n)} (hs : SizeBound n L) :
    L ∈ candidates n := by
  apply mem_lists _ _ L hs.1
  intro a ha
  obtain ⟨hl,hw⟩ := hs.2 a ha
  exact List.mem_flatMap.mpr ⟨a.1,mem_shapes _ hl,
    List.mem_map.mpr ⟨a.2,mem_signed _ _ hw,rfl⟩⟩

def passing (G : Graph (Fin n)) := (candidates n).filter (check G)

theorem passing_iff (G : Graph (Fin n)) :
    passing G ≠ [] ↔ ¬ WordRepresentable G := by
  constructor
  · intro hn
    obtain ⟨L,hl⟩ := List.exists_mem_of_ne_nil _ hn
    exact (check_iff.mp (List.mem_filter.mp hl).2).not_wordRepresentable
  · intro h
    obtain ⟨L,hc,hs⟩ := bounded_obstruction G h
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨mem_candidates hs,check_iff.mpr hc⟩)

theorem cover_induced {H : Graph V} {G : Graph (Fin n)} (e : Induced H G) :
    ∃ vs : List V, vs.length ≤ n ∧ ∀ x, x ∈ vs := by
  classical
  let pick (y : Fin n) : Option V :=
    if h : ∃ x, e.f x = y then some (Classical.choose h) else none
  refine ⟨(numbers n).filterMap pick,?_,?_⟩
  · apply Nat.le_trans (List.length_filterMap_le _ _)
    simp [numbers]
  · intro x
    have h : ∃ z, e.f z = e.f x := ⟨x,rfl⟩
    have eq : Classical.choose h = x := e.inj (Classical.choose_spec h)
    exact List.mem_filterMap.mpr ⟨e.f x,mem_numbers _,by simp [pick,h,eq]⟩

private theorem mono_size {m : Nat} {L : Chain V} (hs : SizeBound m L) (hm : m ≤ n) :
    SizeBound n L := by
  have exp := Nat.pow_le_pow_right (n := 2) (by decide) hm
  refine ⟨Nat.le_trans hs.1 exp,?_⟩
  intro a ha
  obtain ⟨hl,hw⟩ := hs.2 _ ha
  refine ⟨Nat.le_trans hl hm,Nat.lt_of_lt_of_le hw ?_⟩
  have base : m^3 + 1 ≤ n^3 + 1 := Nat.add_le_add_right (Nat.pow_le_pow_left hm _) _
  exact Nat.le_trans (Nat.pow_le_pow_left base _) (Nat.pow_le_pow_right (by omega) exp)

/-- Proper induced subgraphs are expressed by an embedding missing a vertex. -/
def Minimal (G : Graph (Fin n)) : Prop :=
  ¬ WordRepresentable G ∧
  ∀ {V : Type} [DecidableEq V] (H : Graph V) (e : Induced H G),
    (∃ x, ∀ y, e.f y ≠ x) → WordRepresentable H

/-- A graph is minimal exactly when at least one certificate passes, and
every passing certificate uses all its vertices. -/
theorem minimal_iff (G : Graph (Fin n)) :
    Minimal G ↔ passing G ≠ [] ∧ ∀ L ∈ passing G, ∀ x, Used L x := by
  rw [passing_iff]
  constructor
  · rintro ⟨h,hm⟩
    refine ⟨h,?_⟩
    intro L hl x
    have hc := check_iff.mp (List.mem_filter.mp hl).2
    apply Classical.byContradiction
    intro hx
    apply hc.on_corners.not_wordRepresentable
    apply hm (onCorners G L) (inclusion G L)
    refine ⟨x,?_⟩
    intro y he
    change y.val = x at he
    exact hx (he ▸ y.property)
  · rintro ⟨h,hm⟩
    refine ⟨h,?_⟩
    intro W inst H e hproper
    obtain ⟨x,hx⟩ := hproper
    apply Classical.byContradiction
    intro hno
    obtain ⟨vs,hlen,hall⟩ := cover_induced e
    obtain ⟨L,hc,hs⟩ := covered_obstruction H vs hall hno
    have hg := (e.certificate_iff L).mpr hc
    have hsize := (sizeBound_map_iff e.f L n).mpr (mono_size hs hlen)
    have hpass : mapChain e.f L ∈ passing G :=
      List.mem_filter.mpr ⟨mem_candidates hsize,check_iff.mpr hg⟩
    obtain ⟨a,ha,hv⟩ := hm _ hpass x
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    change x ∈ (b.1.map e.f).vertices at hv
    rw [Polygon.map_vertices] at hv
    obtain ⟨y,_,he⟩ := List.mem_map.mp hv
    exact hx y he

def testMinimal (G : Graph (Fin n)) : Bool :=
  let ls := passing G
  !ls.isEmpty && ls.all (fun L => decide (∀ x, ∃ a ∈ L, x ∈ a.1.vertices))

theorem testMinimal_iff (G : Graph (Fin n)) : testMinimal G = true ↔ Minimal G := by
  rw [minimal_iff]
  simp [testMinimal,Used,List.all_eq_true]

theorem graph_ext {G H : Graph V} (h : ∀ x y, G.adj x y = H.adj x y) : G = H := by
  have he : G.adj = H.adj := funext (fun x => funext (h x))
  cases G
  cases H
  cases he
  rfl

instance decGraph : DecidableEq (Graph (Fin n)) := fun G H =>
  if h : ∀ x y, G.adj x y = H.adj x y then isTrue (graph_ext h)
  else isFalse (fun he => h (by rw [he]; simp))

def edgeLists (n : Nat) : List (List (Fin n × Fin n)) :=
  let vs := numbers n
  let pairs := vs.flatMap (fun x => vs.map (fun y => (x,y)))
  Bound.subsets pairs

private theorem covers_graphs (G : Graph (Fin n)) :
    G ∈ (edgeLists n).map Graph.ofEdges := by
  let vs := numbers n
  let pairs := vs.flatMap (fun x => vs.map (fun y => (x,y)))
  let selected := pairs.filter (fun a => G.adj a.1 a.2)
  obtain ⟨edges,h,hmem⟩ := Bound.pick_subset pairs selected
  have mem (x y : Fin n) : (x,y) ∈ pairs :=
    List.mem_flatMap.mpr ⟨x,mem_numbers _,List.mem_map.mpr ⟨y,mem_numbers _,rfl⟩⟩
  have isEdge (x y : Fin n) : (x,y) ∈ edges ↔ G.adj x y = true := by
    rw [hmem]
    simp [selected,mem x y]
  apply List.mem_map.mpr
  refine ⟨edges,h,graph_ext ?_⟩
  intro x y
  by_cases hn : x = y
  · subst y
    simp [Graph.loopless]
  · simp [Graph.ofEdges,hn,isEdge x y,isEdge y x,G.symm y x]

/-- A finite list of labelled simple graphs. Relabellings may be distinct
entries. The definition uses only graph generation and polygon tests. -/
def minimalGraphs (n : Nat) : List (Graph (Fin n)) :=
  uniqueList (((edgeLists n).map Graph.ofEdges).filter testMinimal)

/-- Corollary 4 for graphs on n numbered vertices. The list contains every minimal
graph exactly once. -/
theorem minimalGraphs_spec (n : Nat) :
    (minimalGraphs n).Nodup ∧ ∀ G : Graph (Fin n), G ∈ minimalGraphs n ↔ Minimal G := by
  unfold minimalGraphs
  obtain ⟨hd,h⟩ := uniqueList_spec (((edgeLists n).map Graph.ofEdges).filter testMinimal)
  refine ⟨hd,?_⟩
  intro G
  rw [h,List.mem_filter,testMinimal_iff]
  exact ⟨And.right,fun hm => ⟨covers_graphs G,hm⟩⟩

end Search
end UP0511
