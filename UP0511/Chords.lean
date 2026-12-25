module

public import UP0511.Cycles

@[expose] public section

/-! # The chord argument (Lemma 2, reverse direction)

A chord splits a shortest offending walk into two smaller walks. Both have
cost one and induce cliques. Any missing cross-edge would give the forbidden
diamond test. The triangle and hole tests dispose of chordless walks.
-/
namespace UP0511
variable {V : Type} {G : Graph V} {c : V → V → Int}

namespace Bad
variable {n : Nat} {x y : V} {a b m : List V}

private theorem via (h : Bad G c n x m) (test : PolygonTest G c)
    {u v z : V} {l : List V} (hp : Arc G u l v) (hl : l.length < n)
    (hz : z ∈ l) (hu : G.adj u z = true) (hv : G.adj z v = true) :
    c u z + c z v ≤ along c (route u l v) := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hz
  obtain ⟨ha,hb⟩ := (arc_split _ _ _ _ _).mp hp
  simp only [List.length_append,List.length_cons] at hl
  rw [route_split,along_append]
  exact Int.add_le_add (h.shortcut test ha hu (by omega)).1
    (h.shortcut test hb hv (by omega)).1

private theorem four (test : PolygonTest G c) {u v : V}
    (hxy : x ≠ y) (huv : u ≠ v) (hxu : G.adj x u = true)
    (huy : G.adj u y = true) (hyv : G.adj y v = true) (hvx : G.adj v x = true)
    (hs : c x u + c u y + (c y v + c v x) ≤ 1) : G.adj u v = true := by
  cases hmiss : G.adj u v with
  | true => rfl
  | false =>
    let p : Polygon V := ⟨u,[y],v,[x]⟩
    have hl : p.Legal G := by
      refine ⟨by change 3 ≤ 4; decide,?_,?_,Or.inr ⟨hmiss,Or.inl rfl⟩⟩
      · simp [p,Polygon.vertices,huv,hxy.symm,Graph.distinct hxu |>.symm,
          Graph.distinct huy,Graph.distinct hyv,Graph.distinct hvx]
      · simp [p,Polygon.sides,route,hxu,huy,hyv,hvx]
    have h := test.bound p hl
    simp [p,Polygon.vertices,Polygon.sides,route,along] at h
    omega

private theorem merge (G : Graph V) (x y : V) (a b : List V)
    (ha : Clique G (x :: (a ++ [y]))) (hb : Clique G (y :: (b ++ [x])))
    (cross : ∀ u ∈ a, ∀ v ∈ b, u ≠ v → G.adj u v = true) :
    Clique G (x :: (a ++ y :: b)) := by
  intro u hu v hv hn
  have ha' (s t : V) (hs : s = x ∨ s = y ∨ s ∈ a)
      (ht : t = x ∨ t = y ∨ t ∈ a) (hne : s ≠ t) : G.adj s t = true := by
    apply ha s _ t _ hne <;> simp only [List.mem_cons,List.mem_append,List.mem_singleton]
    · rcases hs with e | e | e <;> simp [e]
    · rcases ht with e | e | e <;> simp [e]
  have hb' (s t : V) (hs : s = x ∨ s = y ∨ s ∈ b)
      (ht : t = x ∨ t = y ∨ t ∈ b) (hne : s ≠ t) : G.adj s t = true := by
    apply hb s _ t _ hne <;> simp only [List.mem_cons,List.mem_append,List.mem_singleton]
    · rcases hs with e | e | e <;> simp [e]
    · rcases ht with e | e | e <;> simp [e]
  simp only [List.mem_cons,List.mem_append] at hu hv
  have rev (h : u ∈ b) (k : v ∈ a) := Graph.flip (cross _ k _ h hn.symm)
  have ina (s : V) (hs : s = x ∨ s ∈ a ∨ s = y ∨ s ∈ b) (h : s ∉ b) :
      s = x ∨ s = y ∨ s ∈ a := by
    rcases hs with e | e | e | e <;> simp [e] at *
  have inb (s : V) (hs : s = x ∨ s ∈ a ∨ s = y ∨ s ∈ b) (h : s ∉ a) :
      s = x ∨ s = y ∨ s ∈ b := by
    rcases hs with e | e | e | e <;> simp [e] at *
  by_cases hua : u ∈ a
  · by_cases hvb : v ∈ b
    · exact cross u hua v hvb hn
    · exact ha' _ _ (by simp [hua]) (ina _ hv hvb) hn
  by_cases hva : v ∈ a
  · by_cases hub : u ∈ b
    · exact rev hub hva
    · exact ha' _ _ (ina _ hu hub) (by simp [hva]) hn
  exact hb' _ _ (inb _ hu hua) (inb _ hv hva) hn

/-- Neither of the two open arcs of a chord can be nonempty simultaneously. -/
theorem no_chord (h : Bad G c n x (a ++ y :: b)) (test : PolygonTest G c)
    (ha : a ≠ []) (hb : b ≠ []) : G.adj x y = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  have hl := h.len
  simp only [List.length_append,List.length_cons] at hl
  have hla := List.ne_nil_iff_length_pos.mp ha
  have hlb := List.ne_nil_iff_length_pos.mp hb
  obtain ⟨pa,pb⟩ := (arc_split _ _ _ _ _).mp h.edges
  obtain ⟨sa,ca⟩ := h.shortcut test pa he (by omega)
  obtain ⟨sb,cb⟩ := h.shortcut test pb (Graph.flip he) (by omega)
  have hc := test.opposite x y he
  have hs := h.small
  rw [route_split,along_append] at hs
  have qa := ca (by omega)
  have qb := cb (by omega)
  apply h.fails
  unfold Good
  rw [route_split,along_append]
  refine ⟨by omega,fun _ => merge G x y a b qa qb ?_⟩
  intro u hu v hv hne
  have nux : u ≠ x := by
    intro e
    subst u
    exact h.root_not_mem (List.mem_append_left _ hu)
  have nuy : u ≠ y := by
    intro e
    subst u
    exact h.rotate.root_not_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hu))
  have nvx : v ≠ x := by
    intro e
    subst v
    exact h.root_not_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hv))
  have nvy : v ≠ y := by
    intro e
    subst v
    exact h.rotate.root_not_mem (List.mem_append_left _ hv)
  have xu := qa x (by simp) u (by simp [hu]) nux.symm
  have uy := qa u (by simp [hu]) y (by simp) nuy
  have yv := qb y (by simp) v (by simp [hv]) nvy.symm
  have vx := qb v (by simp [hv]) x (by simp) nvx
  have s₁ := h.via test pa (by omega) hu xu uy
  have s₂ := h.via test pb (by omega) hv yv vx
  exact four test (Graph.distinct he) hne xu uy yv vx (by omega)

theorem chordless (h : Bad G c n x m) (test : PolygonTest G c)
    (u : V) (hu : u ∈ x :: m) (v : V) (hv : v ∈ x :: m) (he : G.adj u v = true) :
    (u,v) ∈ route x m x ∨ (v,u) ∈ route x m x := by
  obtain ⟨t,hb,hm,hs⟩ := h.rebase hu
  have hv' := (List.mem_cons.mp ((hm v).mp hv)).resolve_left (Graph.distinct he).symm
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hv'
  rw [hs,hs,route_split]
  by_cases ha : a = []
  · left; simp [ha,route]
  by_cases hc : b = []
  · right; simp [hc,route]
  simp [hb.no_chord test ha hc] at he

theorem impossible (h : Bad G c n x m) (test : PolygonTest G c) : False := by
  match m with
  | [] =>
    have := h.edges
    simp [G.loopless] at this
  | [y] =>
    have e : G.adj x y = true := h.edges (x,y) (by simp [route])
    have s := test.opposite _ _ e
    apply h.fails
    refine ⟨by simp [route,along,s],?_⟩
    intro _ a ha b hb hn
    simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hn rfl)
    · exact e
    · exact Graph.flip e
    · exact False.elim (hn rfl)
  | [y,z] =>
    let p : Polygon V := ⟨x,[],y,[z]⟩
    have hl : p.Legal G := ⟨by change 3 ≤ 3; decide,h.simple,h.edges,Or.inl rfl⟩
    have hc : 1 ≤ along c (route x [y,z] x) := test.bound p hl
    have e := h.edges
    simp [Arc,route] at e
    obtain ⟨xy,yz,zx⟩ := e
    apply h.fails
    refine ⟨hc,?_⟩
    intro _ a ha b hb hn
    simp at ha hb
    have yx := Graph.flip xy
    have zy := Graph.flip yz
    have xz := Graph.flip zx
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | exact False.elim (hn rfl) | assumption
  | a :: y :: z :: zs =>
    let p : Polygon V := ⟨x,[a],y,z :: zs⟩
    have h' : Bad G c n x ([a] ++ y :: z :: zs) := h
    have hxy := h'.no_chord test (by simp) (by simp)
    have hl : p.Legal G := by
      refine ⟨?_,h.simple,?_,Or.inr ⟨hxy,Or.inr ?_⟩⟩
      · simp [p,Polygon.vertices]
      · change ∀ e ∈ route x [a] y ++ route y (z :: zs) x, _
        rw [← route_split]
        exact h.edges
      · unfold Polygon.sides
        rw [← route_split]
        exact h.chordless test
    have hb := test.bound _ hl
    have hh : p.vertices.length ≠ 3 := by simp [p,Polygon.vertices]
    rw [if_neg hh,Polygon.sides,← route_split] at hb
    have hs : along c (route x ([a] ++ y :: z :: zs) x) ≤ 1 := h.small
    have hb' : 2 ≤ along c (route x ([a] ++ y :: z :: zs) x) := hb
    omega

end Bad
end UP0511
