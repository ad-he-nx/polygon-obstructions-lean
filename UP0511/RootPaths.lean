module

public import UP0511.Decomposition

@[expose] public section

/-! # Relations from rooted paths

Choose one base vertex per connected component and any path to each vertex.
For an edge xy close the walk from the base to x, across xy, and back from y.
The boundary of its decomposition differs from xy by a potential difference,
which telescopes on every polygon. For the characterization without bounds
the paths need not be shortest paths or paths in a tree.
-/
namespace UP0511
variable {V : Type} {G : Graph V}

inductive Steps (G : Graph V) : V → List (V × V) → V → Prop where
  | nil (x : V) : Steps G x [] x
  | cons {x y z : V} {es : List (V × V)} (e : G.adj x y = true)
      (p : Steps G y es z) : Steps G x ((x,y) :: es) z

def revSides (es : List (V × V)) := es.reverse.map Prod.swap

theorem along_rev (es : List (V × V)) (f : V → V → Int) (hf : Skew f) :
    along f (revSides es) = -along f es := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    rcases a with ⟨x,y⟩
    have eq : revSides ((x,y)::es) = revSides es ++ [(y,x)] := by simp [revSides]
    rw [eq,along_append,ih]
    simp only [along]
    have := hf x y
    omega

namespace Steps
variable {x y z : V} {es fs : List (V × V)}

theorem append (p : Steps G x es y) (q : Steps G y fs z) :
    Steps G x (es ++ fs) z := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

theorem reverse (p : Steps G x es y) : Steps G y (revSides es) x := by
  induction p with
  | nil => exact .nil _
  | @cons x y z es e _ ih =>
    have eq : revSides ((x,y)::es) = revSides es ++ [(y,x)] := by simp [revSides]
    rw [eq]
    exact ih.append (.cons (Graph.flip e) (.nil _))

theorem as_route (p : Steps G x es y) :
    (x = y ∧ es = []) ∨ ∃ m, Arc G x m y ∧ es = route x m y := by
  induction p with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | @cons x y z es e _ ih =>
    right
    rcases ih with ⟨rfl,rfl⟩ | ⟨m,hm,rfl⟩
    · exact ⟨[],(arc_nil _ _).mpr e,rfl⟩
    · exact ⟨y :: m,(arc_split x [] y m z).mpr ⟨(arc_nil _ _).mpr e,hm⟩,rfl⟩

theorem closed (p : Steps G x es x) : Decomposes G es := by
  rcases p.as_route with ⟨_,rfl⟩ | ⟨m,hm,rfl⟩
  · exact ⟨[],by simp [LegalChain],Nat.zero_le _,fun _ _ => rfl⟩
  · exact decompose_route _ _ hm
end Steps

structure RootPaths (G : Graph V) where
  base : V → V
  path : V → List (V × V)
  valid : ∀ x, Steps G (base x) (path x) x
  same : ∀ x y, G.adj x y = true → base x = base y

private def connected (G : Graph V) (x y : V) : Prop := ∃ es, Steps G y es x

theorem rootPaths_exist (G : Graph V) : Nonempty (RootPaths G) := by
  have hex (x : V) : ∃ y, connected G x y := ⟨x,[],.nil x⟩
  let base (x : V) := Classical.choose (hex x)
  have path (x : V) : ∃ es, Steps G (base x) es x := Classical.choose_spec (hex x)
  refine ⟨⟨base,fun x => Classical.choose (path x),fun x => Classical.choose_spec (path x),?_⟩⟩
  intro x y he
  have h : connected G x = connected G y := by
    funext z
    apply propext
    constructor
    · rintro ⟨es,p⟩
      exact ⟨_,p.append (.cons he (.nil _))⟩
    · rintro ⟨es,p⟩
      exact ⟨_,p.append (.cons (Graph.flip he) (.nil _))⟩
  have choose_eq (P Q : V → Prop) (hP : ∃ z, P z) (hQ : ∃ z, Q z) (e : P = Q) :
      Classical.choose hP = Classical.choose hQ := by subst Q; rfl
  exact choose_eq _ _ _ _ h

/-- A signed list of polygons for each edge. Reversing the edge changes the sign of
its value for every assignment t. -/
structure Expansion (G : Graph V) where
  pieces : V → V → Chain V
  valid : ∀ x y, LegalChain G (pieces x y)
  skew : ∀ t, Skew (fun x y => evalChain t (pieces x y))
  boundary : ∀ f, Skew f → ∃ h : V → Int, ∀ x y, G.adj x y = true →
    integral (pieces x y) f = f x y + (h x - h y)

namespace RootPaths

theorem close_edge_budget (R : RootPaths G) (x y : V) :
    ∃ L, LegalChain G L ∧ budget L ≤ (R.path x).length + (R.path y).length ∧
      ∀ f, Skew f → G.adj x y = true →
      integral L f = f x y + (along f (R.path x) - along f (R.path y)) := by
  cases he : G.adj x y with
  | false => exact ⟨[],by simp [LegalChain],Nat.zero_le _,by simp [he]⟩
  | true =>
    have p := R.valid x
    have q := (R.valid y).reverse
    rw [← R.same x y he] at q
    obtain ⟨L,hl,hc,hf⟩ := (p.append (.cons he q)).closed
    refine ⟨L,hl,?_,?_⟩
    · simp only [List.length_append,List.length_cons,revSides,List.length_map,
        List.length_reverse] at hc
      omega
    intro f hs _
    rw [hf f hs,along_append,along,along_rev _ f hs]
    dsimp
    omega

/-- A vertex numbering fixes which direction of each edge to expand. -/
theorem expansion_budget (R : RootPaths G) (num : V → Nat)
    (inj : ∀ x y, num x = num y → x = y) :
    ∃ D : Expansion G, ∀ x y, budget (D.pieces x y) ≤
      (R.path x).length + (R.path y).length := by
  let A (x y : V) := Classical.choose (R.close_edge_budget x y)
  have spec (x y : V) : LegalChain G (A x y) ∧
      budget (A x y) ≤ (R.path x).length + (R.path y).length ∧ ∀ f, Skew f → G.adj x y = true →
      integral (A x y) f = f x y + (along f (R.path x) - along f (R.path y)) :=
    Classical.choose_spec (R.close_edge_budget x y)
  let D (x y : V) : Chain V :=
    if num x < num y then A x y else if num y < num x then negate (A y x) else []
  refine ⟨⟨D,?_,?_,?_⟩,?_⟩
  · intro x y
    unfold D
    split
    · exact (spec x y).1
    split
    · exact (spec y x).1.neg
    · simp [LegalChain]
  · intro t x y
    by_cases h : num x < num y
    · simp [D,h,show ¬ num y < num x by omega,eval_negate]
    by_cases k : num y < num x
    · simp [D,h,k,eval_negate]
    · simp [D,h,k,evalChain]
  · intro f hf
    refine ⟨fun x => along f (R.path x),?_⟩
    intro x y e
    unfold D
    split
    · exact (spec x y).2.2 f hf e
    split
    · have h₁ := (spec y x).2.2 f hf (Graph.flip e)
      unfold integral at h₁ ⊢
      rw [eval_negate,h₁]
      have := hf x y
      dsimp
      omega
    · exact False.elim (Graph.distinct e (inj _ _ (by omega)))

  · intro x y
    change budget (D x y) ≤ _
    unfold D
    split
    · exact (spec x y).2.1
    split
    · rw [budget_negate,Nat.add_comm]
      exact (spec y x).2.1
    · exact Nat.zero_le _

theorem close_edge (R : RootPaths G) (x y : V) :
    ∃ L, LegalChain G L ∧ ∀ f, Skew f → G.adj x y = true →
      integral L f = f x y + (along f (R.path x) - along f (R.path y)) := by
  obtain ⟨L,hl,_,he⟩ := R.close_edge_budget x y
  exact ⟨L,hl,he⟩

theorem expansion (R : RootPaths G) (num : V → Nat)
    (inj : ∀ x y, num x = num y → x = y) : Nonempty (Expansion G) := by
  obtain ⟨D,_⟩ := R.expansion_budget num inj
  exact ⟨D⟩

end RootPaths
end UP0511
