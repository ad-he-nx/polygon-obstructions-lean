module

public import UP0511.Bound.Representatives

@[expose] public section

/-! # Short paths and the cost of a relation

Deleting initial segments up to repeated vertices gives paths with at most
n edges. The closed walk used for an edge therefore costs at most 2n under
the length-minus-two budget. A polygon and all its edge expansions together
cost at most n + 2n² ≤ n³ for n ≥ 3.
-/
namespace UP0511.Bound
variable {V : Type} {G : Graph V}

private theorem suffix_at {u v : V} {es : List (V × V)} (p : Steps G u es v)
    (hd : (es.map Prod.fst).Nodup) {x : V} (hx : x ∈ es.map Prod.fst) :
    ∃ fs, Steps G x fs v ∧ (fs.map Prod.fst).Nodup := by
  induction p with
  | nil => simp at hx
  | @cons a b z l e path ih =>
    rw [List.map_cons,List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨_,.cons e path,hd⟩
    · exact ih (List.nodup_cons.mp hd).2 hx

private theorem shorten [DecidableEq V] {u v : V} {es : List (V × V)} (p : Steps G u es v) :
    ∃ fs, Steps G u fs v ∧ (fs.map Prod.fst).Nodup := by
  induction p with
  | nil => exact ⟨[],.nil _,by simp⟩
  | @cons a b z l e path ih =>
    obtain ⟨fs,q,hd⟩ := ih
    by_cases h : a ∈ fs.map Prod.fst
    · exact suffix_at q hd h
    · exact ⟨_,.cons e q,List.nodup_cons.mpr ⟨h,hd⟩⟩

theorem short_paths [DecidableEq V] (G : Graph V) (vs : List V) (hall : ∀ x, x ∈ vs) :
    ∃ R : RootPaths G, ∀ x, (R.path x).length ≤ vs.length := by
  obtain ⟨R⟩ := rootPaths_exist G
  let path (x : V) := Classical.choose (shorten (R.valid x))
  have spec (x : V) : Steps G (R.base x) (path x) x ∧ ((path x).map Prod.fst).Nodup :=
    Classical.choose_spec (shorten (R.valid x))
  refine ⟨⟨R.base,path,fun x => (spec x).1,R.same⟩,?_⟩
  intro x
  have h := length_le_cover _ vs (spec x).2 (fun a _ => hall a)
  rwa [List.length_map] at h

theorem expansion_small [DecidableEq V] (G : Graph V) (vs : List V)
    (hall : ∀ x, x ∈ vs) (num : V → Nat) (inj : ∀ x y, num x = num y → x = y) :
    ∃ D : Expansion G, ∀ x y, budget (D.pieces x y) ≤ 2 * vs.length := by
  obtain ⟨R,hr⟩ := short_paths G vs hall
  obtain ⟨D,hd⟩ := R.expansion_budget num inj
  exact ⟨D,fun x y => by have := hr x; have := hr y; have := hd x y; omega⟩

theorem relation_small {n : Nat} (hn : 3 ≤ n) (D : Expansion G)
    (hd : ∀ x y, budget (D.pieces x y) ≤ 2*n)
    (p : Polygon V) (hp : p.vertices.length ≤ n) : budget (D.relation p) ≤ n^3 := by
  have exp (es : List (V × V)) : budget (D.expand es) ≤ es.length * (2*n) := by
    induction es with
    | nil => simp [Expansion.expand,budget]
    | cons a es ih =>
      unfold Expansion.expand at *
      rw [List.flatMap_cons, budget_append,List.length_cons,Nat.succ_mul]
      have := hd a.1 a.2
      omega
  have he := exp p.sides
  rw [p.length_sides] at he
  have hfull := Nat.le_trans he (Nat.mul_le_mul_right _ hp)
  have hc : 1+2*n ≤ n^2 := by
    have := Nat.mul_le_mul_right n hn
    rw [Nat.pow_two]
    omega
  have hc' := Nat.mul_le_mul_left n hc
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm n (n^2),← Nat.pow_succ] at hc'
  change n + n * (2*n) ≤ n^3 at hc'
  rw [Expansion.relation,budget,budget_negate,Int.natAbs_one,Nat.one_mul]
  omega

end UP0511.Bound
