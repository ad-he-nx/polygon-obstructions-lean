module

public import UP0511.Pairing

@[expose] public section

/-! # Equal corner sets determine the perimeter

If two legal polygons have the same corners, every side of either is
a side of the other up to reversal. In a quadrilateral the two endpoints
of a missing diagonal form a vertex cover of the perimeter. This works
for induced diamonds and chordless four-cycles alike.
-/
namespace UP0511.Bound
variable {V : Type} {G : Graph V} {p q : Polygon V}

def Same (p q : Polygon V) : Prop := ∀ x, x ∈ p.vertices ↔ x ∈ q.vertices

theorem Same.symm (h : Same p q) : Same q p := fun x => (h x).symm

theorem Same.length [DecidableEq V] (h : Same p q) (hp : p.Legal G) (hq : q.Legal G) :
    p.vertices.length = q.vertices.length :=
  Nat.le_antisymm (length_le_cover _ _ hp.2.1 (fun x => (h x).mp))
    (length_le_cover _ _ hq.2.1 (fun x => (h x).mpr))

theorem ends_route {u v x y : V} {a : List V} (he : (u,v) ∈ route x a y) :
    u ∈ x :: a ∧ v ∈ a ++ [y] := by
  induction a generalizing x with
  | nil => simpa [route] using he
  | cons z zs ih =>
    rw [route,List.mem_cons] at he
    rcases he with he | he
    · cases he
      simp
    · have h := ih he
      exact ⟨List.mem_cons_of_mem _ h.1,List.mem_cons_of_mem _ h.2⟩

theorem side_ends {u v : V} (he : (u,v) ∈ p.sides) :
    u ∈ p.vertices ∧ v ∈ p.vertices := by
  unfold Polygon.sides at he
  rw [← route_split] at he
  obtain ⟨ha,hb⟩ := ends_route he
  refine ⟨ha,?_⟩
  rcases List.mem_append.mp hb with hm | hm
  · exact List.mem_cons_of_mem _ hm
  · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hm))

private theorem shape_four (hp : p.Legal G) (hl : p.vertices.length = 4) :
    ∃ a b, p.outMid = [a] ∧ p.backMid = [b] := by
  have hm := (hp.2.2.2.resolve_left (by omega)).1
  have h₁ : p.outMid ≠ [] := by
    intro he
    have := hp.2.2.1 (p.x,p.y) (by simp [Polygon.sides,he,route])
    simp [hm] at this
  have h₂ : p.backMid ≠ [] := by
    intro he
    have := hp.2.2.1 (p.y,p.x) (by simp [Polygon.sides,he,route])
    have hn := Graph.flip (x := p.y) (y := p.x) this
    simp [hm] at hn
  simp only [Polygon.vertices,List.length_cons,List.length_append] at hl
  have h₃ := List.ne_nil_iff_length_pos.mp h₁
  have h₄ := List.ne_nil_iff_length_pos.mp h₂
  have aux (l : List V) (h : l.length = 1) : ∃ a, l = [a] := by
    cases l with
    | nil => simp at h
    | cons a l => exact ⟨a,by simp at h; simp [h]⟩
  obtain ⟨a,ha⟩ := aux p.outMid (by omega)
  obtain ⟨b,hb⟩ := aux p.backMid (by omega)
  exact ⟨a,b,ha,hb⟩

private theorem covers_four (hp : p.Legal G) (hl : p.vertices.length = 4)
    {x y u v : V} (hx : x ∈ p.vertices) (hy : y ∈ p.vertices) (hn : x ≠ y)
    (hm : G.adj x y = false) (he : (u,v) ∈ p.sides) :
    u = x ∨ u = y ∨ v = x ∨ v = y := by
  obtain ⟨a,b,ha,hb⟩ := shape_four hp hl
  have hs := hp.2.2.1
  simp [Polygon.sides,ha,hb,route] at hs he
  simp [Polygon.vertices,ha,hb] at hx hy
  obtain ⟨e₁,e₂,e₃,e₄⟩ := hs
  have r₁ := Graph.flip e₁
  have r₂ := Graph.flip e₂
  have r₃ := Graph.flip e₃
  have r₄ := Graph.flip e₄
  have hd : (x = p.x ∧ y = p.y) ∨ (x = p.y ∧ y = p.x) ∨
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first | exact False.elim (hn rfl) | contradiction | simp_all
  rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

private theorem at_cut (hp : p.Legal G) (hl : p.vertices.length = 4)
    {u v : V} (hu : u ∈ p.vertices) (hv : v ∈ p.vertices) (he : G.adj u v = true)
    (h : u = p.x ∨ u = p.y) : (u,v) ∈ p.sides ∨ (v,u) ∈ p.sides := by
  obtain ⟨a,b,ha,hb⟩ := shape_four hp hl
  have hm := (hp.2.2.2.resolve_left (by omega)).1
  have hr : G.adj p.y p.x = false := by rw [G.symm,hm]
  simp [Polygon.vertices,ha,hb] at hv
  rcases h with rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
  all_goals first | solve | simp [Polygon.sides,ha,hb,route] | simp [G.loopless,hm,hr] at he

private theorem triangle_side (hl : p.vertices.length = 3)
    {u v : V} (hu : u ∈ p.vertices) (hv : v ∈ p.vertices) (hn : u ≠ v) :
    (u,v) ∈ p.sides ∨ (v,u) ∈ p.sides := by
  let m := p.outMid ++ p.y :: p.backMid
  have len : m.length + 1 = 3 := hl
  change u ∈ p.x :: m at hu
  change v ∈ p.x :: m at hv
  unfold Polygon.sides
  rw [← route_split]
  change (u,v) ∈ route p.x m p.x ∨ (v,u) ∈ route p.x m p.x
  have shape (l : List V) (h : l.length + 1 = 3) : ∃ a b, l = [a,b] := by
    match l with
    | [] => simp at h
    | [_] => simp at h
    | a :: b :: t => exact ⟨a,b,by simp at h; simp [h]⟩
  obtain ⟨a,b,he⟩ := shape m len
  rw [he] at hu hv ⊢
  simp at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  all_goals first | exact False.elim (hn rfl) | simp [route]

theorem same_sides [DecidableEq V] (hp : p.Legal G) (hq : q.Legal G) (h : Same p q)
    {u v : V} (he : (u,v) ∈ q.sides) : (u,v) ∈ p.sides ∨ (v,u) ∈ p.sides := by
  obtain ⟨hu,hv⟩ := side_ends he
  have hu' := (h u).mpr hu
  have hv' := (h v).mpr hv
  have adj : G.adj u v = true := hq.2.2.1 (u,v) he
  rcases hp.2.2.2 with hl | ⟨hm,hl | hc⟩
  · exact triangle_side hl hu' hv' (Graph.distinct adj)
  · have hx : p.x ∈ q.vertices := (h _).mp List.mem_cons_self
    have hy : p.y ∈ q.vertices := (h _).mp (by simp [Polygon.vertices])
    have hq4 := (h.length hp hq).symm.trans hl
    have cut := covers_four hq hq4 hx hy hp.distinct hm he
    rcases cut with h₁ | h₂ | h₃ | h₄
    · exact at_cut hp hl hu' hv' adj (Or.inl h₁)
    · exact at_cut hp hl hu' hv' adj (Or.inr h₂)
    · exact (at_cut hp hl hv' hu' (Graph.flip adj) (Or.inl h₃)).symm
    · exact (at_cut hp hl hv' hu' (Graph.flip adj) (Or.inr h₄)).symm
  · exact hc _ hu' _ hv' adj

end UP0511.Bound
