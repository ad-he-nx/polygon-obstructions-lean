module

public import UP0511.Realization

@[expose] public section

/-! # UP0511. The forbidden induced subgraph characterization

Main statements:
* `characterization` for any vertex type covered by a finite list
* `theorem1` for graphs on Fin n, including the empty graph
* `certificate_iff` for a signed certificate directly on the host graph

These statements concern the equivalence. The additional numerical bound
is proved in `UP0511.Bound.Theorem` using this equivalence and estimates
on rooted paths. The combined statement is `theorem1_full`.
-/
namespace UP0511

variable {V : Type} [DecidableEq V] {G : Graph V}

theorem numbering (vs : List V) (hall : ∀ x, x ∈ vs) :
    ∃ num : V → Nat, ∀ x y, num x = num y → x = y := by
  refine ⟨fun x => vs.idxOf x,?_⟩
  have aux (l : List V) (x : V) (hx : x ∈ l) : l[l.idxOf x]? = some x := by
    induction l with
    | nil => cases hx
    | cons a l ih =>
      by_cases h : a = x
      · subst a
        simp
      · have hx' := (List.mem_cons.mp hx).resolve_left (Ne.symm h)
        rw [List.idxOf_cons, beq_eq_false_iff_ne.mpr h]; simpa using ih hx'
  intro x y he
  have hx := aux vs x (hall x)
  have hy := aux vs y (hall y)
  change vs.idxOf x = vs.idxOf y at he
  rw [he,hy] at hx
  exact Option.some.inj hx.symm

/-- Absence of a forbidden induced copy supplies a common odd edge labelling. -/
theorem AvoidsFamily.oddTest (h : AvoidsFamily G) (vs : List V)
    (hall : ∀ x, x ∈ vs) : ∃ b, OddTest G b := by
  obtain ⟨num,inj⟩ := numbering vs hall
  obtain ⟨C⟩ := catalogue_exists G vs hall
  obtain ⟨R⟩ := rootPaths_exist G
  obtain ⟨D⟩ := R.expansion num inj
  obtain ⟨t,ht,he⟩ := C.solve_chains h (C.ps.map D.relation) (by
    intro L hL
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hL
    have hl := (C.exactList p).mp hp
    exact ⟨D.legal_relation p hl,D.balanced_relation p hl⟩)
  obtain ⟨b,hb,_⟩ := D.realize num inj t ht (fun p hp =>
    he _ (List.mem_map_of_mem ((C.exactList p).mpr hp)))
  exact ⟨b,hb⟩

theorem theorem1_reverse (vs : List V) (hall : ∀ x, x ∈ vs) (h : AvoidsFamily G) :
    WordRepresentable G :=
  (word_iff_oddTest G vs hall).mpr (h.oddTest vs hall)

/-- The characterization for an arbitrary finite vertex type. The list may contain
repeats. -/
theorem characterization (G : Graph V) (vs : List V) (hall : ∀ x, x ∈ vs) :
    WordRepresentable G ↔ AvoidsFamily G :=
  ⟨theorem1_forward,theorem1_reverse vs hall⟩

/-- The equivalence in Theorem 1 of the paper, for every n. -/
theorem theorem1 {n : Nat} (G : Graph (Fin n)) :
    WordRepresentable G ↔ AvoidsFamily G :=
  characterization G (List.ofFn (fun x : Fin n => x))
    (fun x => List.mem_ofFn.mpr ⟨x,rfl⟩)

/-- The host may contain extra vertices outside the certificate. -/
theorem certificate_iff {n : Nat} (G : Graph (Fin n)) :
    ¬ WordRepresentable G ↔ ∃ L, check G L = true := by
  rw [theorem1,avoids_iff,Classical.not_not]
  exact ⟨fun ⟨L,h⟩ => ⟨L,check_iff.mpr h⟩,fun ⟨L,h⟩ => ⟨L,check_iff.mp h⟩⟩

end UP0511
