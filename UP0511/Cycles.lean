module

public import UP0511.WalkCriterion

@[expose] public section

/-! # From polygon tests to arbitrary closed walks

The first step is to describe a shortest counterexample. It has distinct
corners. Changing its starting point preserves its cost and its minimality.
-/
namespace UP0511
variable {V : Type} {G : Graph V} {c : V → V → Int}

structure PolygonTest (G : Graph V) (c : V → V → Int) : Prop where
  opposite : ∀ x y, G.adj x y = true → c x y + c y x = 1
  bound : ∀ p : Polygon V, p.Legal G →
    (if p.vertices.length = 3 then (1 : Int) else 2) ≤ along c p.sides

def Arc (G : Graph V) (x : V) (m : List V) (y : V) : Prop :=
  ∀ e ∈ route x m y, G.adj e.1 e.2 = true

theorem route_split (x : V) (a : List V) (y : V) (b : List V) (z : V) :
    route x (a ++ y :: b) z = route x a y ++ route y b z := by
  induction a generalizing x with
  | nil => rfl
  | cons u a ih => simp only [List.cons_append,route,ih]

theorem arc_split (x : V) (a : List V) (y : V) (b : List V) (z : V) :
    Arc G x (a ++ y :: b) z ↔ Arc G x a y ∧ Arc G y b z := by
  unfold Arc
  rw [route_split,List.forall_mem_append]

@[simp] theorem arc_nil (x y : V) : Arc G x [] y ↔ G.adj x y = true := by
  simp [Arc,route]

theorem Graph.distinct {x y : V} (he : G.adj x y = true) : x ≠ y := by
  intro h
  subst y
  simp [G.loopless] at he

theorem Graph.flip {x y : V} (he : G.adj x y = true) : G.adj y x = true := by
  rwa [G.symm]

def Clique (G : Graph V) (vs : List V) : Prop :=
  ∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → G.adj x y = true

def Good (G : Graph V) (c : V → V → Int) (x : V) (m : List V) : Prop :=
  1 ≤ along c (route x m x) ∧ (along c (route x m x) ≤ 1 → Clique G (x :: m))

/-- The parameter n is the length of the list after the initial corner. -/
structure Bad (G : Graph V) (c : V → V → Int) (n : Nat) (x : V) (m : List V) : Prop where
  len : m.length = n
  edges : Arc G x m x
  fails : ¬ Good G c x m
  shorter : ∀ u l, l.length < n → Arc G u l u → Good G c u l

namespace Bad
variable {n : Nat} {x y : V} {a b m : List V}

theorem small (h : Bad G c n x m) : along c (route x m x) ≤ 1 := by
  by_cases hs : along c (route x m x) ≤ 1
  · exact hs
  · exact False.elim (h.fails ⟨by omega, fun hle => False.elim (hs hle)⟩)

theorem rotate (h : Bad G c n x (a ++ y :: b)) :
    Bad G c n y (b ++ x :: a) := by
  have he := (arc_split _ _ _ _ _).mp h.edges
  have hlen := h.len
  refine ⟨?_,(arc_split _ _ _ _ _).mpr he.symm,?_,h.shorter⟩
  · simp only [List.length_append,List.length_cons] at hlen ⊢
    omega
  · intro hn
    apply h.fails
    have hc : along c (route x (a ++ y :: b) x) =
        along c (route y (b ++ x :: a) y) := by
      rw [route_split,route_split y,along_append,along_append,Int.add_comm]
    unfold Good
    rw [hc]
    have hm (u : V) : u ∈ x :: (a ++ y :: b) ↔ u ∈ y :: (b ++ x :: a) := by
      simp only [List.mem_cons,List.mem_append]
      exact ⟨by rintro (e|e|e|e) <;> simp [e], by rintro (e|e|e|e) <;> simp [e]⟩
    exact ⟨hn.1,fun hs u hu v hv => hn.2 hs u ((hm u).mp hu) v ((hm v).mp hv)⟩

theorem rebase (h : Bad G c n x m) {u : V} (hu : u ∈ x :: m) :
    ∃ t, Bad G c n u t ∧ (∀ v, v ∈ x :: m ↔ v ∈ u :: t) ∧
      ∀ e, e ∈ route x m x ↔ e ∈ route u t u := by
  rcases List.mem_cons.mp hu with rfl | hm
  · exact ⟨m,h,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hm
  refine ⟨_,h.rotate,?_,?_⟩
  · intro v
    simp only [List.mem_cons,List.mem_append]
    exact ⟨by rintro (e|e|e|e) <;> simp [e], by rintro (e|e|e|e) <;> simp [e]⟩
  · intro e
    rw [route_split,route_split u,List.mem_append,List.mem_append,or_comm]

theorem root_not_mem (h : Bad G c n x m) : x ∉ m := by
  intro hm
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hm
  obtain ⟨ha,hb⟩ := (arc_split _ _ _ _ _).mp h.edges
  have hl := h.len
  simp only [List.length_append,List.length_cons] at hl
  have h₁ := (h.shorter x a (by omega) ha).1
  have h₂ := (h.shorter x b (by omega) hb).1
  have := h.small
  rw [route_split,along_append] at this
  omega

private theorem nodup_of_split (l : List V)
    (h : ∀ a y b, l = a ++ y :: b → y ∉ b) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    exact List.nodup_cons.mpr ⟨h [] x xs rfl,ih
      (fun a y b he => h (x :: a) y b (by simp [he]))⟩

theorem simple (h : Bad G c n x m) : (x :: m).Nodup := by
  refine List.nodup_cons.mpr ⟨h.root_not_mem,nodup_of_split _ ?_⟩
  rintro a y b rfl hy
  exact h.rotate.root_not_mem (List.mem_append_left _ hy)

/-- A shorter arc with adjacent ends costs at least the direct edge. -/
theorem shortcut (h : Bad G c n x m) (test : PolygonTest G c)
    {u v : V} {l : List V} (hp : Arc G u l v) (he : G.adj u v = true)
    (hl : l.length + 1 < n) :
    c u v ≤ along c (route u l v) ∧
      (along c (route u l v) ≤ c u v → Clique G (u :: (l ++ [v]))) := by
  have back : Arc G v [] u := (arc_nil _ _).mpr (Graph.flip he)
  have short := h.shorter u (l ++ [v]) (by simpa using hl)
    ((arc_split _ _ _ _ _).mpr ⟨hp,back⟩)
  unfold Good at short
  rw [route_split,along_append] at short
  have one : along c (route v [] u) = c v u := by simp [along,route]
  rw [one] at short
  have := test.opposite _ _ he
  exact ⟨by omega,fun ht => short.2 (by omega)⟩

end Bad
end UP0511
