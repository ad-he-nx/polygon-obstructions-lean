module

public import UP0511.RootPaths
public import UP0511.Solve

@[expose] public section

/-! # Realization of compatible polygon values

Expand each traversed edge using its closed walk. The difference between a
polygon and its expansion is a zero-boundary relation. For a common solution
t, the edge labels obtained by evaluating the expansions already give t on
every polygon. Subtract a potential computed on a reference orientation to
make the edge labels odd, preserving every polygon sum.
-/
namespace UP0511
variable {V : Type} {G : Graph V}

theorem telescope (f g : V → V → Int) (h : V → Int) (x : V) (m : List V) (y : V)
    (e : Arc G x m y) (hf : ∀ u v, G.adj u v = true → f u v = g u v + (h u - h v)) :
    along f (route x m y) = along g (route x m y) + (h x - h y) := by
  induction m generalizing x with
  | nil =>
    have := hf x y ((arc_nil _ _).mp e)
    simp [route,along,this]
  | cons a m ih =>
    obtain ⟨ha,hm⟩ := (arc_split x [] a m y).mp e
    have := hf x a ((arc_nil _ _).mp ha)
    simp only [route,along,ih a hm]
    omega

theorem polygon_telescope (f g : V → V → Int) (h : V → Int)
    (hf : ∀ u v, G.adj u v = true → f u v = g u v + (h u - h v))
    (p : Polygon V) (hp : p.Legal G) : p.imbalance f = p.imbalance g := by
  have he := hp.2.2.1
  unfold Polygon.sides at he
  rw [← route_split] at he
  unfold Polygon.imbalance Polygon.sides
  rw [← route_split, telescope f g h _ _ _ (G := G) he hf]
  simp

/-- Two arbitrary legal assignments of the correct parity agree modulo two
after evaluation on every signed list of legal polygons. -/
theorem parity_eval (t u : Row V) (L : Chain V) (hl : LegalChain G L)
    (h : ∀ p : Polygon V, p.Legal G → t p % 2 = u p % 2) :
    evalChain t L % 2 = evalChain u L % 2 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rcases a with ⟨p,w⟩
    have eq := h p (hl (p,w) List.mem_cons_self)
    have he := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    rw [evalChain,evalChain,Int.add_emod,Int.add_emod (w * u p),Int.mul_emod,
      Int.mul_emod w (u p),eq,he]

def reference (num : V → Nat) (x y : V) : Int :=
  if num x < num y then 1 else if num y < num x then -1 else 0

theorem reference_skew (num : V → Nat) : Skew (reference num) := by
  intro x y
  unfold reference
  split <;> split <;> omega

theorem reference_odd (num : V → Nat) (inj : ∀ x y, num x = num y → x = y)
    (x y : V) (hn : x ≠ y) : reference num x y % 2 = 1 := by
  have : num x ≠ num y := fun h => hn (inj _ _ h)
  unfold reference
  split <;> (try split) <;> omega

theorem reference_parity (num : V → Nat) (inj : ∀ x y, num x = num y → x = y)
    (p : Polygon V) (hp : p.Legal G) :
    p.imbalance (reference num) % 2 = (p.radius : Int) % 2 := by
  have aux (es : List (V × V)) (he : ∀ e ∈ es, G.adj e.1 e.2 = true) :
      along (reference num) es % 2 = (es.length : Int) % 2 := by
    induction es with
    | nil => rfl
    | cons a es ih =>
      have h := ih (fun e h => he e (List.mem_cons_of_mem _ h))
      have := reference_odd num inj _ _ (Graph.distinct (he a List.mem_cons_self))
      rw [along,List.length_cons]
      omega
  have := hp.1
  rw [Polygon.imbalance,aux _ hp.2.2.1,p.length_sides]
  unfold Polygon.radius
  split <;> omega

namespace Expansion
variable (D : Expansion G)

def labels (t : Row V) (x y : V) := evalChain t (D.pieces x y)

def expand (es : List (V × V)) : Chain V :=
  es.flatMap (fun e => D.pieces e.1 e.2)

def relation (p : Polygon V) : Chain V := (p,1) :: negate (D.expand p.sides)

theorem legal_relation (p : Polygon V) (hp : p.Legal G) :
    LegalChain G (D.relation p) := by
  have hex : LegalChain G (D.expand p.sides) := by
    intro a ha
    obtain ⟨e,_,h⟩ := List.mem_flatMap.mp ha
    exact D.valid _ _ _ h
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hp
  · exact hex.neg _ ha

theorem eval_expand (es : List (V × V)) (t : Row V) :
    evalChain t (D.expand es) = along (D.labels t) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold expand at *
    rw [List.flatMap_cons,eval_append,ih,along]
    rfl

theorem eval_relation (p : Polygon V) (t : Row V) :
    evalChain t (D.relation p) = t p - p.imbalance (D.labels t) := by
  rw [relation,evalChain,eval_negate,eval_expand,Polygon.imbalance,Int.one_mul]
  omega

theorem balanced_relation [DecidableEq V] (p : Polygon V) (hp : p.Legal G) :
    Balanced (D.relation p) := by
  apply (balanced_iff _).mpr
  intro f hf
  obtain ⟨h,hh⟩ := D.boundary _ hf
  let t (q : Polygon V) := q.imbalance f
  have ht := polygon_telescope (D.labels t) f h (G := G) hh p hp
  change evalChain t _ = 0
  rw [D.eval_relation,ht]
  exact Int.sub_self _

/-- The odd edge labelling realizes every prescribed polygon value. -/
theorem realize (num : V → Nat) (inj : ∀ x y, num x = num y → x = y)
    (t : Row V) (ht : ∀ p : Polygon V, p.Legal G → InDomain p.radius (t p))
    (he : ∀ p : Polygon V, p.Legal G → evalChain t (D.relation p) = 0) :
    ∃ b, OddTest G b ∧ ∀ p : Polygon V, p.Legal G → p.imbalance b = t p := by
  let f := reference num
  let u := fun p : Polygon V => p.imbalance f
  obtain ⟨h,hh⟩ := D.boundary f (reference_skew _)
  let b := fun x y => D.labels t x y - (h x - h y)
  have sums (p : Polygon V) (hp : p.Legal G) : p.imbalance b = t p := by
    have eq : p.imbalance (D.labels t) = p.imbalance b :=
      polygon_telescope _ _ h (G := G) (by intro x y _; unfold b; omega) p hp
    have hs := he p hp
    rw [D.eval_relation,eq] at hs
    omega
  refine ⟨b,⟨?_,?_,fun p hp => by rw [sums _ hp]; exact ht p hp⟩,sums⟩
  · intro x y
    have skew : D.labels t x y = -D.labels t y x := D.skew t x y
    unfold b
    omega
  · intro x y e
    have hpar (p : Polygon V) (hp : p.Legal G) : t p % 2 = u p % 2 :=
      (ht p hp).2.trans (reference_parity num inj p hp).symm
    have ht' : D.labels t x y % 2 = integral (D.pieces x y) f % 2 :=
      parity_eval t u _ (D.valid x y) hpar
    rw [hh x y e] at ht'
    have ho : f x y % 2 = 1 := reference_odd num inj x y (Graph.distinct e)
    unfold b
    omega

end Expansion
end UP0511
