module

public import UP0511.Bound.Theorem

@[expose] public section

/-! # Directed paths and cycle imbalances

An orientation has value +1 in the forward direction. Travel charges zero
for a forward edge and one for a backward edge. Thus a zero-cost walk is
a directed path once acyclicity holds. We express the clique requirement
by allowing any two distinct vertices in order on that path.
-/
namespace UP0511
variable {V : Type} {G : Graph V} {d : V → V → Int}

structure Orientation (G : Graph V) (d : V → V → Int) : Prop where
  skew : Skew d
  unit : ∀ x y, G.adj x y = true → d x y = 1 ∨ d x y = -1

def price (d : V → V → Int) (x y : V) := (1 - d x y) / 2

def Directed (G : Graph V) (d : V → V → Int) (x y : V) := Travel G (price d) x y 0

structure Semitransitive (G : Graph V) (d : V → V → Int) : Prop extends Orientation G d where
  acyclic : ∀ {x y}, G.adj x y = true → d x y = 1 → Directed G d y x → False
  forward : ∀ {x y u v}, G.adj x y = true → Directed G d x u → Directed G d u v →
    Directed G d v y → u ≠ v → G.adj u v = true ∧ d u v = 1

namespace Orientation
variable (o : Orientation G d)
include o

theorem charges {x y} (e : G.adj x y = true) :
    (price d x y = 0 ∧ price d y x = 1 ∧ d x y = 1) ∨
    (price d x y = 1 ∧ price d y x = 0 ∧ d x y = -1) := by
  have := o.skew x y
  have := o.unit _ _ e
  unfold price
  omega

theorem nonneg {x y k} (p : Travel G (price d) x y k) : 0 ≤ k := by
  induction p with
  | nil => exact Int.le_refl _
  | cons e _ ih => have := o.charges e; omega

theorem split_one {x y k} (p : Travel G (price d) x y k) (hk : k = 1) :
    ∃ a b, Directed G d x a ∧ G.adj a b = true ∧ Directed G d b y := by
  induction p with
  | nil => contradiction
  | @cons x u y k e p ih =>
    have := o.nonneg p
    rcases o.charges e with ⟨he,_⟩|⟨he,_⟩
    · obtain ⟨a,b,h,hab,q⟩ := ih (by omega)
      exact ⟨a,b,by simpa [he] using! Travel.cons e h,hab,q⟩
    · have eq : k = 0 := by omega
      exact ⟨x,u,Travel.nil _,e,by unfold Directed; rwa [eq] at p⟩

theorem of_bounds (hb : WalkBounds G (price d)) : Semitransitive G d := by
  refine ⟨o,?_,?_⟩
  · intro x y he hd p
    have := (hb.roundTrip (Graph.distinct he) (.edge he) p).1
    unfold price at this
    omega
  · intro x y u v he p q r hn
    have back := (Travel.append (Travel.append r (.edge (Graph.flip he))) p)
    have h := hb.roundTrip hn q back
    have := o.charges he
    have e : G.adj u v = true := by
      cases hu : G.adj u v with
      | true => rfl
      | false => have := h.2 hu; omega
    refine ⟨e,?_⟩
    have := (hb.roundTrip hn q (.edge (Graph.flip e))).1
    have := o.charges e
    omega

theorem arc_cost (x : V) (l : List V) (y : V) (h : Arc G x l y) :
    ∃ a b, Travel G (price d) x y a ∧ Travel G (price d) y x b ∧
      a+b = (l.length : Int)+1 ∧ along d (route x l y) = b-a := by
  induction l generalizing x with
  | nil =>
    have e := (arc_nil _ _).mp h
    refine ⟨_,_,.edge e,.edge (Graph.flip e),?_⟩
    have := o.charges e
    simp only [route,along,List.length_nil]
    omega
  | cons u l ih =>
    obtain ⟨e,ha⟩ := (arc_split x [] u l y).mp h
    have he := (arc_nil _ _).mp e
    obtain ⟨a,b,p,q,hs,hv⟩ := ih u ha
    refine ⟨_,_,.cons he p,q.append (.edge (Graph.flip he)),?_⟩
    have := o.charges he
    simp only [route,along,List.length_cons]
    omega

theorem polygon_cost (p : Polygon V) (h : p.Legal G) :
    ∃ a b, Travel G (price d) p.x p.y a ∧ Travel G (price d) p.y p.x b ∧
      ∃ c e, Travel G (price d) p.y p.x c ∧ Travel G (price d) p.x p.y e ∧
        a+b+c+e = (p.vertices.length : Int) ∧ p.imbalance d = b+e-(a+c) := by
  obtain ⟨a,b,h₁,h₂,u,v⟩ := o.arc_cost p.x p.outMid p.y
    (fun z hz => h.2.2.1 z (List.mem_append.mpr (.inl hz)))
  obtain ⟨c,e,h₃,h₄,w,r⟩ := o.arc_cost p.y p.backMid p.x
    (fun z hz => h.2.2.1 z (List.mem_append.mpr (.inr hz)))
  refine ⟨a,b,h₁,h₂,c,e,h₃,h₄,?_⟩
  simp only [Polygon.vertices,List.length_cons,List.length_append,Polygon.imbalance,
    Polygon.sides,along_append]
  omega

/-- Lemma 2 in the direction from the local absolute bounds to paths. -/
theorem of_polygons (h : ∀ p : Polygon V, p.Legal G → (p.imbalance d).natAbs ≤ p.radius) :
    Semitransitive G d := by
  apply o.of_bounds
  apply PolygonTest.walkBounds
  have oh : OddTest G (fun x y => -d x y) := by
    refine ⟨fun x y => by have := o.skew x y; omega,
      fun x y he => by have := o.unit x y he; omega,?_⟩
    intro p hp
    have hn (es : List (V × V)) : along (fun x y => -d x y) es = -along d es := by
      induction es with
      | nil => rfl
      | cons a es ih => rw [along,ih,along]; omega
    have he : p.imbalance (fun x y => -d x y) = -p.imbalance d := hn _
    obtain ⟨a,b,_,_,c,e,_,_,hu,hv⟩ := o.polygon_cost p hp
    rw [he]
    refine ⟨by rw [Int.natAbs_neg]; exact h p hp,?_⟩
    have := hp.1
    unfold Polygon.radius
    split <;> omega
  simpa only [price,Int.sub_eq_add_neg] using! oh.costs
end Orientation

namespace Semitransitive
variable (s : Semitransitive G d)
include s

theorem round {x y a b} (hn : x ≠ y) (p : Travel G (price d) x y a)
    (q : Travel G (price d) y x b) (ha : a = 0) :
    1 ≤ a+b ∧ (G.adj x y = false → 2 ≤ a+b) := by
  subst a
  have hb := s.nonneg q
  have pos : b ≠ 0 := by
    intro h
    subst b
    generalize hzero : (0 : Int) = cost at p
    cases p with
    | nil => exact hn rfl
    | @cons _ z _ k e r =>
      have := s.nonneg r
      have := s.charges e
      apply s.acyclic e (by omega)
      have hk : k = 0 := by omega
      unfold Directed
      simpa [hk] using r.append q
  refine ⟨by omega,?_⟩
  intro he
  by_cases h : b = 1
  · obtain ⟨u,v,hy,e,hx⟩ := s.split_one q h
    have := (s.forward (Graph.flip e) hx p hy hn).1
    simp [he] at this
  omega

theorem bounds : WalkBounds G (price d) := by
  refine ⟨fun _ _ he => by have := s.charges he; omega,?_⟩
  intro x y a b hn p q
  by_cases ha : a = 0
  · exact s.round hn p q ha
  by_cases hb : b = 0
  · have := s.round hn.symm q p hb
    rwa [Int.add_comm,G.symm]
  have := s.nonneg p
  have := s.nonneg q
  exact ⟨by omega,fun _ => by omega⟩

theorem domain (p : Polygon V) (hp : p.Legal G) : InDomain p.radius (p.imbalance d) := by
  obtain ⟨a,b,ha,hb,c,e,hc,he,hu,hv⟩ := s.polygon_cost p hp
  have u := s.bounds.roundTrip hp.distinct ha hc
  have v := s.bounds.roundTrip hp.distinct he hb
  unfold InDomain Polygon.radius
  split
  · omega
  · have hm := (hp.2.2.2.resolve_left (by assumption)).1
    have := u.2 hm
    have := v.2 hm
    omega

end Semitransitive

theorem lemma2 (o : Orientation G d) :
    Semitransitive G d ↔ ∀ p : Polygon V, p.Legal G → (p.imbalance d).natAbs ≤ p.radius :=
  ⟨fun s p h => (s.domain p h).1,o.of_polygons⟩

theorem word_iff_semitransitive [DecidableEq V] (G : Graph V) (vs : List V)
    (hall : ∀ x, x ∈ vs) : WordRepresentable G ↔ ∃ d, Semitransitive G d := by
  constructor
  · intro hw
    obtain ⟨a⟩ := hw.profile
    have ho : Orientation G a.sign :=
      ⟨a.skew,fun _ _ e => (a.step e).imp And.left And.left⟩
    exact ⟨a.sign,ho.of_polygons fun _ hp => (a.polygon_domain hp).1⟩
  · rintro ⟨d,s⟩
    exact s.bounds.word vs hall

end UP0511
