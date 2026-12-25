module

public import Checks.Census.Results
public import UP0511.Forest
public import Checks.Illustrations

@[expose] public section

/-! # The 25 connected exceptions and the unique disconnected one -/
namespace UP0511.Census

def Connected {n : Nat} (G : Graph (Fin n)) := ∀ x y, Forest.Joined G x y

theorem Iso.connected {n : Nat} {G H : Graph (Fin n)} (h : Iso G H)
    (hc : Connected G) : Connected H := by
  obtain ⟨e⟩ := h
  have move {x y es} (p : Steps G x es y) : Forest.Joined H (e.f x) (e.f y) := by
    induction p with
    | nil => exact ⟨_,.nil _⟩
    | cons he _ ih =>
      obtain ⟨_,hp⟩ := ih
      exact ⟨_,.cons (by rwa [← e.adj]) hp⟩
  intro u v
  obtain ⟨x,rfl⟩ := onto e u
  obtain ⟨y,rfl⟩ := onto e v
  obtain ⟨_,p⟩ := hc x y
  exact move p

def connectedCodes := min7 ++ other7.tail

set_option maxHeartbeats 6000000 in
theorem connected_all : ∀ c ∈ connectedCodes, Connected (graph 7 c) := by
  have tests : ∀ c ∈ connectedCodes, ∀ i : Fin 7, i = 0 ∨ (graph 7 c).adj 0 i = true ∨
      ∃ j ∈ Search.numbers 7, (graph 7 c).adj 0 j = true ∧ (graph 7 c).adj j i = true := by
    decide +kernel
  intro c hc
  have go (x) : Forest.Joined (graph 7 c) 0 x := by
    rcases tests c hc x with rfl|e|⟨j,_,e,e'⟩
    · exact ⟨[],.nil _⟩
    · exact ⟨_,.cons e (.nil _)⟩
    · exact ⟨_,.cons e (.cons e' (.nil _))⟩
  intro x y
  obtain ⟨_,p⟩ := go x
  obtain ⟨_,q⟩ := go y
  exact ⟨_,p.reverse.append q⟩

theorem isolated : (∀ x, (graph 7 7915).adj 6 x = false) ∧
    Iso (initial (graph 7 7915)) Wheel5.graph := by
  have he : initial (graph 7 7915) = graph 6 7915 := by
    have hh : ∀ x y, (initial (graph 7 7915)).adj x y = (graph 6 7915).adj x y := by
      decide +kernel
    have ext {G H : Graph (Fin 6)} (h : ∀ x y, G.adj x y = H.adj x y) : G = H := by
      have ha : G.adj = H.adj := funext (fun x => funext (h x))
      cases G; cases H; cases ha; rfl
    exact ext hh
  rw [he]
  exact ⟨by decide +kernel,isoWheel5.symm⟩

theorem disconnected : ¬ Connected (graph 7 7915) := by
  intro h
  obtain ⟨es,p⟩ := h 6 0
  have hne : (6 : Fin 7) ≠ 0 := by decide
  generalize he : (0 : Fin 7) = x at p
  cases p with
  | nil => exact hne he.symm
  | @cons _ y _ _ e _ => rw [isolated.1 y] at e; contradiction

theorem excluded7 (G : Graph (Fin 7)) :
    ¬ WordRepresentable G ↔ ∃ c ∈ min7 ++ other7, Iso G (graph 7 c) := by
  constructor
  · intro hn
    obtain ⟨c,hc,hi⟩ := cover7 G
    rw [list7,List.append_assoc,List.mem_append] at hc
    exact ⟨c,hc.resolve_left (fun hm => hn (hi.word.mpr (allWord7 c hm))),hi⟩
  · rintro ⟨c,hc,hi⟩ hw
    rcases List.mem_append.mp hc with hm|ho
    · exact (allMin7 _ hm).1 (hi.word.mp hw)
    exact (allOther7 _ ho).1 (hi.word.mp hw)

theorem connected25 :
    connectedCodes.length = 25 ∧ Distinct 7 connectedCodes ∧
    (∀ G : Graph (Fin 7), (¬ WordRepresentable G ∧ Connected G) ↔
      ∃ c ∈ connectedCodes, Iso G (graph 7 c)) ∧
    (∀ G : Graph (Fin 7), (¬ WordRepresentable G ∧ ¬ Connected G) ↔
      Iso G (graph 7 7915)) := by
  have split (c : Nat) : c ∈ min7 ++ other7 ↔ c = 7915 ∨ c ∈ connectedCodes := by
    change c ∈ min7 ++ 7915 :: other7.tail ↔ _
    rw [List.mem_append,List.mem_cons,connectedCodes,List.mem_append,or_left_comm]
  have subl : connectedCodes.Sublist (min7 ++ other7) :=
    List.Sublist.append (List.Sublist.refl _) (List.tail_sublist _)
  have hd := unique7
  unfold Distinct list7 at hd
  rw [List.append_assoc] at hd
  refine ⟨by decide +kernel,List.Pairwise.sublist subl (List.pairwise_append.mp hd).2.1,?_,?_⟩
  · intro G
    rw [excluded7]
    constructor
    · rintro ⟨⟨c,hc,hi⟩,h⟩
      rcases (split _).mp hc with rfl|hm
      · exact False.elim (disconnected (hi.connected h))
      exact ⟨c,hm,hi⟩
    · rintro ⟨c,hc,hi⟩
      exact ⟨⟨c,(split _).mpr (.inr hc),hi⟩,hi.symm.connected (connected_all _ hc)⟩
  · intro G
    rw [excluded7]
    constructor
    · rintro ⟨⟨c,hc,hi⟩,h⟩
      rcases (split _).mp hc with rfl|hm
      · exact hi
      exact False.elim (h (hi.symm.connected (connected_all _ hm)))
    · intro hi
      exact ⟨⟨7915,(split _).mpr (.inl rfl),hi⟩,fun h => disconnected (hi.connected h)⟩

end UP0511.Census
