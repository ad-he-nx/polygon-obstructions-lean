module

public import Std

@[expose] public section

/-! # UP0511. Words and prefix counts

A word is a finite list of vertices. Two letters may alternate with either of
them in front, and both cases are used. The lemma on prefix counts is the
connection to the sums along polygons. The vertex type is arbitrary.
-/
namespace UP0511

variable {V U : Type}

/-- Undirected simple graph with decidable adjacency. -/
structure Graph (V : Type) where
  adj : V → V → Bool
  symm : ∀ x y, adj x y = adj y x
  loopless : ∀ x, adj x x = false

def Graph.ofEdges [DecidableEq V] (es : List (V × V)) : Graph V where
  adj x y := decide (x ≠ y ∧ ((x,y) ∈ es ∨ (y,x) ∈ es))
  symm x y := by simp [ne_comm, or_comm]
  loopless x := by simp

/-- An induced copy preserves both the edges and the missing edges. -/
structure Induced (H : Graph V) (G : Graph U) where
  f : V → U
  inj : ∀ ⦃x y⦄, f x = f y → x = y
  adj : ∀ x y, H.adj x y = G.adj (f x) (f y)

/-- Every successive letter must equal the currently expected one. -/
def Starts (x y : V) : List V → Prop
  | [] => True
  | a :: w => a = x ∧ Starts y x w

section Words
variable [DecidableEq V]

def project (x y : V) (w : List V) : List V :=
  w.filter (fun a => a == x || a == y)

def Alternates (x y : V) (w : List V) : Prop :=
  Starts x y (project x y w) ∨ Starts y x (project y x w)

def Represents (G : Graph V) (w : List V) : Prop :=
  (∀ x, x ∈ w) ∧ ∀ x y, x ≠ y → (G.adj x y = true ↔ Alternates x y w)

def WordRepresentable (G : Graph V) : Prop := ∃ w, Represents G w

/-- In every prefix, the leading letter is either tied or ahead by one. -/
def Ahead (x y : V) (w : List V) : Prop :=
  ∀ p t : List V, w = p ++ t → p.count y ≤ p.count x ∧ p.count x ≤ p.count y + 1

theorem starts_iff_ahead {x y : V} (hne : x ≠ y) (w : List V) :
    Starts x y (project x y w) ↔ Ahead x y w := by
  induction w generalizing x y with
  | nil =>
    simp [project, Starts, Ahead]
  | cons a w ih =>
    by_cases hax : a = x
    · subst a
      simp only [project, List.filter_cons, beq_self_eq_true, Bool.true_or,
        if_true, Starts, true_and]
      have hs : project x y w = project y x w := by simp [project, Bool.or_comm]
      change Starts y x (project x y w) ↔ _
      rw [hs]
      rw [ih hne.symm]
      constructor
      · intro h p t hp
        cases p with
        | nil => simp
        | cons b p =>
          obtain ⟨rfl, ht⟩ := List.cons.inj hp
          rw [List.count_cons_self, List.count_cons_of_ne hne]
          have := h p t ht
          omega
      · intro h p t hp
        have := h (x :: p) t (by simp [hp])
        rw [List.count_cons_self, List.count_cons_of_ne hne] at this
        omega
    · by_cases hay : a = y
      · subst a
        have hn : ¬ Ahead x y (y :: w) := by
          intro h
          have := h [y] w rfl
          simp [List.count_cons_of_ne hax] at this
        simp [project, Starts, hax, hn]
      · simp only [project, List.filter_cons, beq_eq_false_iff_ne.mpr hax,
          beq_eq_false_iff_ne.mpr hay, Bool.false_or, Bool.false_eq_true, if_false]
        change Starts x y (project x y w) ↔ _
        rw [ih hne]
        constructor
        · intro h p t hp
          cases p with
          | nil => simp
          | cons b p =>
            obtain ⟨rfl, ht⟩ := List.cons.inj hp
            rw [List.count_cons_of_ne hax, List.count_cons_of_ne hay]
            exact h p t ht
        · intro h p t hp
          have := h (a :: p) t (by simp [hp])
          rwa [List.count_cons_of_ne hax, List.count_cons_of_ne hay] at this

theorem prefix_separates {x y : V} {w : List V} (h : x ∈ w) (hne : x ≠ y) :
    ∃ p t : List V, w = p ++ t ∧ p.count x ≠ p.count y := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    by_cases hx : a = x
    · subst a
      exact ⟨[x], w, rfl, by simp [List.count_cons_of_ne hne]⟩
    by_cases hy : a = y
    · subst a
      exact ⟨[y], w, rfl, by simp [List.count_cons_of_ne hne.symm]⟩
    obtain ⟨p,t,hp,hd⟩ := ih ((List.mem_cons.mp h).resolve_left (Ne.symm hx))
    exact ⟨a :: p, t, by simp [hp], by
      rwa [List.count_cons_of_ne hx, List.count_cons_of_ne hy]⟩
end Words

/-- A family of occurrence counts. In the application, indices are word prefixes. -/
def Leads {S : Type} (c : S → V → Nat) (x y : V) : Prop :=
  ∀ i, c i y ≤ c i x ∧ c i x ≤ c i y + 1

structure Profile (G : Graph V) where
  S : Type
  c : S → V → Nat
  sep : ∀ x y, x ≠ y → ∃ i, c i x ≠ c i y
  edge : ∀ x y, x ≠ y → (G.adj x y = true ↔ Leads c x y ∨ Leads c y x)

theorem WordRepresentable.profile [DecidableEq V] {G : Graph V}
    (h : WordRepresentable G) : Nonempty (Profile G) := by
  obtain ⟨w, hw, he⟩ := h
  let S := {p : List V // ∃ t, w = p ++ t}
  let c : S → V → Nat := fun p x => p.val.count x
  have hc (x y : V) : Ahead x y w ↔ Leads c x y := by
    constructor
    · intro a p
      obtain ⟨t, ht⟩ := p.property
      exact a p.val t ht
    · intro a p t ht
      exact a ⟨p,t,ht⟩
  refine ⟨⟨S, c, ?_, ?_⟩⟩
  · intro x y hne
    obtain ⟨p,t,hp,hd⟩ := prefix_separates (hw x) hne
    exact ⟨⟨p,t,hp⟩,hd⟩
  · intro x y hne
    rw [he x y hne, Alternates, starts_iff_ahead hne, starts_iff_ahead hne.symm,
      hc, hc]

/-- Pull counts back to an induced copy. This avoids renumbering the word. -/
def Profile.restrict {H : Graph V} {G : Graph U} (d : Profile G)
    (e : Induced H G) : Profile H where
  S := d.S
  c i x := d.c i (e.f x)
  sep x y h := d.sep _ _ (fun h' => h (e.inj h'))
  edge x y h := by rw [e.adj]; exact d.edge _ _ (fun h' => h (e.inj h'))

end UP0511
