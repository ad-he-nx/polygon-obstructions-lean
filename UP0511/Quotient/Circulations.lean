module

public import UP0511.Quotient.Group

@[expose] public section

/-! # The edge-vector interpretation

An edge list stores an integral edge vector by repeating edges and reversing
negative entries. Circulation means vanishing against every vertex gradient.
Taking indicator functions for the potentials tests conservation at each
vertex. The proofs work for graphs with more than one component.
-/
namespace UP0511.Cycle
variable {V : Type} {G : Graph V}

def grad (h : V → Int) (x y : V) := h x - h y

theorem grad_skew (h : V → Int) : Skew (grad h) := by
  intro x y
  unfold grad
  omega

structure Circulation (G : Graph V) (es : List (V × V)) : Prop where
  edges : ∀ a ∈ es, G.adj a.1 a.2 = true
  conservation : ∀ h : V → Int, along (grad h) es = 0

theorem Sum.circulation (x : Sum G) : Circulation G (expanded x.raw) := by
  constructor
  · intro e he
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp he
    obtain ⟨s,hs,hes⟩ := List.mem_flatten.mp hm
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs
    have adj := (x.legal a ha).2.2.1
    split at hes
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hes
      exact Graph.flip (adj r (List.mem_reverse.mp hr))
    exact adj _ hes
  intro h
  rw [along_expanded _ _ (grad_skew h)]
  have eq (p : Polygon V) (hp : p.Legal G) : p.imbalance (grad h) = 0 := by
    rw [polygon_telescope _ (fun _ _ => 0) h (G := G)
      (by intro a b _; simp [grad]) p hp]
    have hz (es : List (V × V)) : along (fun _ _ => 0) es = 0 := by
      induction es with
      | nil => rfl
      | cons a es ih => rw [along,ih]; rfl
    exact hz _
  suffices ∀ L, LegalChain G L → integral L (grad h) = 0 from this _ x.legal
  intro L hl
  unfold integral
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨p,w⟩ := a
    rw [evalChain,eq p (hl (p,w) List.mem_cons_self),Int.mul_zero,Int.zero_add]
    exact ih fun a ha => hl _ (List.mem_cons_of_mem _ ha)

theorem presentation (vs : List V) (hall : ∀ x, x ∈ vs)
    {es : List (V × V)} (hc : Circulation G es) :
    ∃ x : Sum G, ∀ d, Skew d → x.val d = along d es := by
  classical
  obtain ⟨num,inj⟩ := numbering vs hall
  obtain ⟨R⟩ := rootPaths_exist G
  obtain ⟨D⟩ := R.expansion num inj
  have hl : LegalChain G (D.expand es) := by
    intro a ha
    obtain ⟨e,_,h⟩ := List.mem_flatMap.mp ha
    exact D.valid _ _ _ h
  refine ⟨⟨D.expand es,hl⟩,?_⟩
  intro d hd
  obtain ⟨h,hh⟩ := D.boundary _ hd
  let t (p : Polygon V) := p.imbalance d
  have diff (l : List (V × V)) (hs : ∀ a ∈ l, G.adj a.1 a.2 = true) :
      along (D.labels t) l = along d l + along (grad h) l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have he : D.labels t a.1 a.2 = d a.1 a.2 + grad h a.1 a.2 := hh _ _ (hs _ List.mem_cons_self)
      rw [along,he,ih (fun a ha => hs _ (List.mem_cons_of_mem _ ha)),along,along]
      omega
  change evalChain t (D.expand es) = _
  rw [D.eval_expand,diff es hc.edges,hc.conservation,Int.add_zero]

theorem reference_edges {num : V → Nat} (inj : ∀ x y, num x = num y → x = y)
    (es : List (V × V)) (h : ∀ a ∈ es, G.adj a.1 a.2 = true) :
    along (reference num) es % 2 = (es.length : Int) % 2 := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    have := reference_odd num inj _ _ (Graph.distinct (h _ List.mem_cons_self))
    have := ih (fun a ha => h _ (List.mem_cons_of_mem _ ha))
    rw [along,List.length_cons]
    omega

end UP0511.Cycle
