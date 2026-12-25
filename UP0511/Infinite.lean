module

public import UP0511.Wheel
public import UP0511.Census.Iso

@[expose] public section

/-! # Minimality of all odd wheels and impossibility of a finite list -/
namespace UP0511
namespace Wheel
variable (r : Wheel)

/-- For a deleted hub, give the last rim vertex a third colour. For a
deleted rim vertex, flip the parity after the gap and put the hub in
the third colour. -/
def paint (x i : Fin (r.q+1)) :=
  if x.val = r.q then (if i.val+1 = r.q then 2 else i.val%2)
  else if i.val = r.q then 2 else if i.val < x.val then i.val%2 else (i.val+1)%2

theorem paint_small (x i) : r.paint x i ≤ 2 := by
  unfold paint
  split <;> repeat' first | split | omega

set_option maxHeartbeats 1500000 in
theorem paint_edge (x i j) (hi : i ≠ x) (hj : j ≠ x) (h : r.graph.adj i j = true) :
    r.paint x i ≠ r.paint x j := by
  rw [edge,Adj] at h
  have := r.odd
  have := r.large
  unfold paint
  split <;> repeat' first | split | omega

def deletion {V : Type} {H : Graph V} (e : Induced H r.graph)
    (x : Fin (r.q+1)) (h : ∀ i, e.f i ≠ x) : ThreeColor H where
  c i := r.paint x (e.f i)
  small _ := r.paint_small _ _
  proper i j he := r.paint_edge x _ _ (h i) (h j) (by rwa [← e.adj])

theorem minimal : Search.Minimal r.graph := by
  refine ⟨r.verified.not_wordRepresentable,?_⟩
  rintro V inst H e ⟨x,hx⟩
  obtain ⟨vs,_,hv⟩ := Search.cover_induced e
  exact (r.deletion e x hx).word vs hv

end Wheel

theorem odd_wheels (q : Nat) (hq : 5 ≤ q) (ho : q % 2 = 1) :
    let r : Wheel := ⟨q,hq,ho⟩
    Gluing r.graph ∧ weights r.chain = [2] ∧ Search.Minimal r.graph :=
  ⟨Wheel.gluing _,Wheel.singleton _,Wheel.minimal _⟩

abbrev FiniteGraph := (n : Nat) × Graph (Fin n)

def ForbiddenList (l : List FiniteGraph) : Prop :=
  ∀ n (G : Graph (Fin n)), WordRepresentable G ↔
    ∀ a ∈ l, Induced a.2 G → False

/-- No finite family of finite graphs characterizes the class by induced
avoidance. Every listed graph must itself be excluded. A wheel larger
than all listed graphs has no such proper induced copy. -/
theorem no_finite_list (l : List FiniteGraph) : ¬ ForbiddenList l := by
  intro h
  have size : ∃ m : Nat, ∀ a ∈ l, a.1 ≤ m := by
    clear h
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨m,hm⟩ := ih
      exact ⟨a.1 + m,List.forall_mem_cons.mpr ⟨by omega,fun b hb => by have := hm b hb; omega⟩⟩
  obtain ⟨m,hm⟩ := size
  let r : Wheel := ⟨2*m+5,by omega,by omega⟩
  apply r.minimal.1
  apply (h _ _).mpr
  intro a ha e
  have small : a.1 < r.q + 1 := by
    have := hm a ha
    change a.1 < 2*m+5+1
    omega
  have miss : ∃ x, ∀ y, e.f y ≠ x := by
    apply Classical.byContradiction
    intro hn
    let u := Search.numbers (r.q+1)
    have hu : u.Nodup := Census.nodup_nums _
    have cov : ∀ x ∈ u, x ∈ (Search.numbers a.1).map e.f := by
      intro x _
      apply Classical.byContradiction
      intro hx
      exact hn ⟨x,fun y eq => hx (List.mem_map.mpr ⟨y,Search.mem_numbers y,eq⟩)⟩
    have le := length_le_cover _ _ hu cov
    simp only [u,Search.numbers,List.length_map,List.length_ofFn] at le
    have he : r.q = 2*m+5 := rfl
    omega
  have hw := r.minimal.2 a.2 e miss
  exact (h _ _).mp hw a ha ⟨id,fun _ _ he => he,fun _ _ => rfl⟩

end UP0511
