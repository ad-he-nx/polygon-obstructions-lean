module

public import UP0511.Compression

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! # The induced graph on the retained corners

Remove unused vertices after compression. The resulting graph uses exactly
the corner names in the certificate. Its inclusion into the original graph
reflects all prescribed missing edges.
-/
namespace UP0511
variable {V U : Type}

def Polygon.map (f : V → U) (p : Polygon V) : Polygon U :=
  ⟨f p.x, p.outMid.map f, f p.y, p.backMid.map f⟩

@[simp] theorem Polygon.map_vertices (f : V → U) (p : Polygon V) :
    (p.map f).vertices = p.vertices.map f := by simp [vertices,map]

theorem route_map (f : V → U) (x : V) (m : List V) (y : V) :
    route (f x) (m.map f) (f y) = (route x m y).map (Prod.map f f) := by
  induction m generalizing x with
  | nil => rfl
  | cons a m ih => simp [route,ih]

@[simp] theorem Polygon.map_sides (f : V → U) (p : Polygon V) :
    (p.map f).sides = p.sides.map (Prod.map f f) := by
  simp [sides,map,route_map]

theorem Induced.legal_iff {H : Graph V} {G : Graph U} (e : Induced H G)
    (p : Polygon V) : (p.map e.f).Legal G ↔ p.Legal H := by
  have inj (a b : V) : e.f a = e.f b ↔ a = b :=
    ⟨fun h => e.inj h, fun h => congrArg _ h⟩
  have pair (a b : V) :
      (e.f a,e.f b) ∈ p.sides.map (Prod.map e.f e.f) ↔ (a,b) ∈ p.sides := by
    constructor
    · intro h
      obtain ⟨⟨u,v⟩,hm,he⟩ := List.mem_map.mp h
      simp only [Prod.map, Prod.mk.injEq,inj] at he
      simpa [he.1,he.2] using hm
    · intro h
      exact List.mem_map_of_mem h
  simp only [Polygon.Legal, Polygon.map_sides, Polygon.map_vertices, List.length_map,
    List.Nodup, List.pairwise_map, ne_eq, inj, List.forall_mem_map, Prod.map,
    pair, e.adj]
  rfl

def mapChain (f : V → U) (L : Chain V) : Chain U :=
  L.map (Prod.map (Polygon.map f) id)

theorem weights_map (f : V → U) (L : Chain V) :
    weights (mapChain f L) = weights L := by
  unfold mapChain
  induction L with
  | nil => rfl
  | cons a ps ih =>
    rcases a with ⟨p,w⟩
    simp [weights, Polygon.radius, ih]

theorem integral_map (f : V → U) (L : Chain V) (g : U → U → Int) :
    integral (mapChain f L) g = integral L (fun x y => g (f x) (f y)) := by
  have aux (es : List (V × V)) :
      along g (es.map (Prod.map f f)) = along (fun x y => g (f x) (f y)) es := by
    induction es with
    | nil => rfl
    | cons a es ih => simp [along,ih]
  unfold integral mapChain
  induction L with
  | nil => rfl
  | cons a ps ih =>
    rcases a with ⟨p,w⟩
    simp only [Polygon.imbalance] at ih
    simp [evalChain, Polygon.imbalance, aux, ih]

section
variable [DecidableEq V] [DecidableEq U] {H : Graph V} {G : Graph U}

theorem Induced.certificate_iff (e : Induced H G) (L : Chain V) :
    Certificate G (mapChain e.f L) ↔ Certificate H L := by
  have inj (a b : V) : e.f a = e.f b ↔ a = b :=
    ⟨fun h => e.inj h, fun h => congrArg _ h⟩
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro a ha
      have hv := h.valid _ (List.mem_map_of_mem (f := Prod.map (Polygon.map e.f) id) ha)
      exact ⟨(e.legal_iff _).mp hv.1,hv.2⟩
    · intro x y
      have hs := h.balance (e.f x) (e.f y)
      rw [integral_map] at hs
      simpa only [probe,inj] using! hs
    · simpa only [weights_map] using h.obstruction
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact ⟨(e.legal_iff _).mpr (h.valid b hb).1,(h.valid b hb).2⟩
    · intro x y
      rw [integral_map]
      exact h.balance.cancel _ (fun u v => probe_skew x y _ _)
    · rw [weights_map]; exact h.obstruction

omit [DecidableEq V] [DecidableEq U] in
theorem sizeBound_map_iff (f : V → U) (L : Chain V) (n : Nat) :
    SizeBound n (mapChain f L) ↔ SizeBound n L := by
  simp only [SizeBound, mapChain, List.length_map, List.forall_mem_map, Prod.map,
    Polygon.map_vertices, id_eq]

end

def Used (L : Chain V) (x : V) : Prop := ∃ a ∈ L, x ∈ a.1.vertices

def onCorners (G : Graph V) (L : Chain V) : Graph {x // Used L x} where
  adj x y := G.adj x.val y.val
  symm x y := G.symm x.val y.val
  loopless x := G.loopless x.val

def inclusion (G : Graph V) (L : Chain V) : Induced (onCorners G L) G where
  f := Subtype.val
  inj := fun _ _ h => Subtype.ext h
  adj _ _ := rfl

/-- Add membership proofs to each corner, without changing its name or order. -/
def Polygon.lift (p : Polygon V) (P : V → Prop) (h : ∀ x ∈ p.vertices, P x) :
    Polygon {x // P x} :=
  ⟨⟨p.x, h _ List.mem_cons_self⟩,
   p.outMid.attachWith P (fun x hx => h _ (by simp [vertices,hx])),
   ⟨p.y, h _ (by simp [vertices])⟩,
   p.backMid.attachWith P (fun x hx => h _ (by simp [vertices,hx]))⟩

theorem Polygon.lift_map (p : Polygon V) (P : V → Prop) (h : ∀ x ∈ p.vertices, P x) :
    (p.lift P h).map Subtype.val = p := by
  have aux (l : List V) (hl : ∀ x ∈ l, P x) :
      (l.attachWith P hl).map Subtype.val = l := by
    simp
  simp [map,lift,aux]

def liftChain (L : Chain V) : Chain {x // Used L x} :=
  L.attach.map (fun a =>
    (a.val.1.lift (Used L) (fun _ hx => ⟨a.val,a.property,hx⟩), a.val.2))

theorem liftChain_map (L : Chain V) : mapChain Subtype.val (liftChain L) = L := by
  simp [mapChain,liftChain,Function.comp_def,Polygon.lift_map]
  change L.attach.map Subtype.val = L
  exact (List.attach_map_val (l := L) (f := id)).trans (List.map_id _)

theorem liftChain_covers (L : Chain V) : ∀ x, Used (liftChain L) x := by
  intro x
  have hx := x.property
  obtain ⟨a,ha,hv⟩ := hx
  rw [← liftChain_map L] at ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  change x.val ∈ (b.1.map Subtype.val).vertices at hv
  rw [Polygon.map_vertices] at hv
  obtain ⟨y,hy,he⟩ := List.mem_map.mp hv
  exact ⟨b,hb,Subtype.ext he ▸ hy⟩

theorem Certificate.on_corners [DecidableEq V] {G : Graph V} {L : Chain V}
    (h : Certificate G L) : Certificate (onCorners G L) (liftChain L) := by
  apply ((inclusion G L).certificate_iff _).mp
  change Certificate G (mapChain Subtype.val (liftChain L))
  rwa [liftChain_map]

theorem Certificate.member [DecidableEq V] {G : Graph V} {L : Chain V}
    (h : Certificate G L) : Family (onCorners G L) :=
  ⟨liftChain L,h.on_corners,liftChain_covers L⟩

theorem avoids_iff [DecidableEq V] (G : Graph V) :
    AvoidsFamily G ↔ ¬ ∃ L, Certificate G L := by
  constructor
  · rintro h ⟨L,hL⟩
    exact h _ hL.member (inclusion G L)
  · intro h W inst H hm e
    obtain ⟨L,hL,_⟩ := hm
    exact h ⟨_,(e.certificate_iff L).mpr hL⟩

end UP0511
