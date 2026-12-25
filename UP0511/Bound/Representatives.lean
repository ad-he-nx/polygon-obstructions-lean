module

public import UP0511.Bound.Sides

@[expose] public section

/-! # One polygon per eligible vertex set

For a fixed polygon, subtract a vertex potential to reduce every edge
labelling on its perimeter to one carrying the whole sum on the last side.
A second traversal therefore evaluates to an integral multiple of the
first, independent of the labelling. By symmetry that multiple can be
chosen to be a unit. This avoids assumptions about a canonical ordering.
-/
namespace UP0511.Bound
variable {V : Type} [DecidableEq V] {G : Graph V} {p q : Polygon V}

private theorem suffix_potential (f : V → V → Int) (x : V) (m : List V) (z : V)
    (hn : (x :: m).Nodup) (hz : z ∉ m) :
    ∃ h : V → Int, h x = along f (route x m z) ∧
      ∀ e ∈ route x m z, h e.1 = f e.1 e.2 + (if e.2 = z then 0 else h e.2) := by
  induction m generalizing x with
  | nil => exact ⟨fun _ => f x z,by simp [route,along],by simp [route]⟩
  | cons y ys ih =>
    obtain ⟨hx,hy⟩ := List.nodup_cons.mp hn
    obtain ⟨h,hh,he⟩ := ih y hy (fun hm => hz (List.mem_cons_of_mem _ hm))
    have hxy : y ≠ x := fun e => hx (List.mem_cons.mpr (Or.inl e.symm))
    have hyz : y ≠ z := fun e => hz (List.mem_cons.mpr (Or.inl e.symm))
    let g (u : V) := if u = x then f x y + h y else h u
    refine ⟨g,by simp [g,route,along,hh],?_⟩
    rintro ⟨u,v⟩ hm
    rw [route,List.mem_cons] at hm
    rcases hm with heq | hm
    · cases heq
      simp [g,hxy,hyz]
    · obtain ⟨hu,hv⟩ := ends_route hm
      have hux : u ≠ x := fun e => hx (e ▸ hu)
      have := he (u,v) hm
      dsimp at this
      by_cases hvz : v = z
      · simpa [g,hux,hvz] using this
      have hvs : v ∈ ys := (List.mem_append.mp hv).resolve_right
        (fun h => hvz (List.mem_singleton.mp h))
      have hvx : v ≠ x := fun e => hx (List.mem_cons_of_mem _ (e ▸ hvs))
      simpa [g,hux,hvx] using this

omit [DecidableEq V] in
private theorem integrate (f g : V → V → Int) (h : V → Int) (k : Int)
    (x : V) (m : List V) (z : V)
    (he : ∀ e ∈ route x m z, f e.1 e.2 = g e.1 e.2 * k + (h e.1 - h e.2)) :
    along f (route x m z) = along g (route x m z) * k + (h x - h z) := by
  induction m generalizing x with
  | nil =>
    have := he (x,z) List.mem_cons_self
    simpa [route,along] using this
  | cons y ys ih =>
    have hxy := he (x,y) List.mem_cons_self
    dsimp at hxy
    have hs := ih y (fun e h => he e (List.mem_cons_of_mem _ h))
    simp only [route,along,hs,Int.add_mul]
    omega

private theorem multiple (hp : p.Legal G) (hq : q.Legal G) (same : Same p q) :
    ∃ k : Int, ∀ f, Skew f → q.imbalance f = k * p.imbalance f := by
  let g (u v : V) : Int :=
    if (u,v) ∈ p.sides then (if v = p.x then 1 else 0)
    else (if u = p.x then -1 else 0)
  refine ⟨q.imbalance g,?_⟩
  intro f hf
  let m := p.outMid ++ p.y :: p.backMid
  have hn : (p.x :: m).Nodup := hp.2.1
  obtain ⟨h,hs,he⟩ := suffix_potential f p.x m p.x hn (List.nodup_cons.mp hn).1
  have hroute : route p.x m p.x = p.sides := route_split _ _ _ _ _
  rw [hroute] at he hs
  have hlocal (e : V × V) (hm : e ∈ q.sides) :
      f e.1 e.2 = g e.1 e.2 * p.imbalance f + (h e.1 - h e.2) := by
    obtain ⟨u,v⟩ := e
    dsimp
    unfold Polygon.imbalance g
    by_cases hmem : (u,v) ∈ p.sides
    · have h₁ := he (u,v) hmem
      dsimp at h₁
      rw [if_pos hmem]
      by_cases hv : v = p.x
      · simp [hv] at h₁ ⊢
        omega
      · simp [hv] at h₁ ⊢
        omega
    · have h₁ := he (v,u) ((same_sides hp hq same hm).resolve_left hmem)
      dsimp at h₁
      rw [if_neg hmem,hf u v]
      by_cases hu : u = p.x
      · simp [hu] at h₁ ⊢
        omega
      · simp [hu] at h₁ ⊢
        omega
  unfold Polygon.imbalance Polygon.sides at hlocal ⊢
  rw [← route_split] at hlocal
  rw [← route_split]
  have hi := integrate _ _ _ _ _ _ _ hlocal
  simpa only [Int.sub_self,Int.add_zero] using hi

theorem same_sign (hp : p.Legal G) (hq : q.Legal G) (same : Same p q) :
    ∃ s : Int, s.natAbs = 1 ∧ ∀ f, Skew f → q.imbalance f = s * p.imbalance f := by
  obtain ⟨k,hk⟩ := multiple hp hq same
  obtain ⟨l,hl⟩ := multiple hq hp same.symm
  by_cases nz : ∃ f, Skew f ∧ p.imbalance f ≠ 0
  · obtain ⟨f,hf,hn⟩ := nz
    have unit : l * k = 1 := by
      apply Int.eq_of_mul_eq_mul_right hn
      rw [Int.mul_assoc,← hk f hf,← hl f hf,Int.one_mul]
    have h := congrArg Int.natAbs unit
    rw [Int.natAbs_mul,Int.natAbs_one] at h
    have kle : k.natAbs ≤ 1 := Nat.le_of_dvd (by decide) ⟨l.natAbs,by rw [Nat.mul_comm,h]⟩
    have kn : k.natAbs ≠ 0 := by intro he; simp [he] at h
    exact ⟨k,by omega,hk⟩
  · refine ⟨1,rfl,?_⟩
    intro f hf
    have hz : p.imbalance f = 0 := Classical.byContradiction (fun h => nz ⟨f,hf,h⟩)
    rw [hk f hf,hz,Int.mul_zero,Int.mul_zero]

/-- Every legal polygon agrees with a listed one, up to orientation. -/
structure Representatives (G : Graph V) (n : Nat) where
  ps : List (Polygon V)
  distinct : ps.Nodup
  num : ps.length ≤ 2^n
  legal : ∀ p ∈ ps, p.Legal G
  short : ∀ p ∈ ps, p.vertices.length ≤ n
  cover : ∀ q : Polygon V, q.Legal G → ∃ p ∈ ps, Same p q

omit [DecidableEq V] in
def subsets : List V → List (List V)
  | [] => [[]]
  | x :: xs => subsets xs ++ (subsets xs).map (fun l => x :: l)

omit [DecidableEq V] in
private theorem count_subsets (l : List V) : (subsets l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [subsets,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

theorem pick_subset (vs S : List V) :
    ∃ t ∈ subsets vs, ∀ x, x ∈ t ↔ x ∈ vs ∧ x ∈ S := by
  induction vs with
  | nil => exact ⟨[],by simp [subsets],by simp⟩
  | cons a vs ih =>
    obtain ⟨t,ht,he⟩ := ih
    rw [subsets]
    by_cases ha : a ∈ S
    · refine ⟨a :: t,List.mem_append_right _ (List.mem_map.mpr ⟨t,ht,rfl⟩),?_⟩
      intro x
      by_cases h : x = a
      · simp [h,ha]
      · simp [h,he]
    · refine ⟨t,List.mem_append_left _ ht,?_⟩
      intro x
      by_cases h : x = a
      · simp [h,ha,he]
      · simp [h,he]

theorem representatives (G : Graph V) (vs : List V) (hall : ∀ x, x ∈ vs) :
    Nonempty (Representatives G vs.length) := by
  classical
  let P (t : List V) (p : Polygon V) := p.Legal G ∧ ∀ x, x ∈ p.vertices ↔ x ∈ t
  let choose (t : List V) : Option (Polygon V) :=
    if h : ∃ p, P t p then some (Classical.choose h) else none
  let l := (subsets vs).filterMap choose
  let ps := uniqueList l
  obtain ⟨hd,hm⟩ := uniqueList_spec l
  have legal (p : Polygon V) (hp : p ∈ ps) : p.Legal G := by
    obtain ⟨t,_,he⟩ := List.mem_filterMap.mp ((hm p).mp hp)
    unfold choose at he
    split at he
    · rename_i h
      rw [← Option.some.inj he]
      exact (Classical.choose_spec h).1
    · contradiction
  refine ⟨⟨ps,hd,?_,legal,?_,?_⟩⟩
  · apply Nat.le_trans (length_le_cover ps l hd (fun p => (hm p).mp))
    rw [← count_subsets vs]
    exact List.length_filterMap_le _ _
  · intro p hp
    exact length_le_cover _ _ (legal p hp).2.1 (fun x _ => hall x)
  · intro q hq
    obtain ⟨t,ht,h⟩ := pick_subset vs q.vertices
    have he (x : V) : x ∈ q.vertices ↔ x ∈ t := by simp [h,hall x]
    have hx : ∃ p, P t p := ⟨q,hq,he⟩
    refine ⟨Classical.choose hx,(hm _).mpr ?_,fun x =>
      ((Classical.choose_spec hx).2 x).trans (he x).symm⟩
    exact List.mem_filterMap.mpr ⟨t,ht,by simp [choose,hx]⟩

end UP0511.Bound
