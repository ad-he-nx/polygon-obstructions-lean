module

public import UP0511.Bound.Theorem

@[expose] public section

/-! # Some statements in Section 1

Representability passes to induced copies. For the ordinary subgraph
relation every finite graph sits in a representable complete graph.
The last part is about lists of numbers that cannot be divided into two parts
with equal sums.
-/
namespace UP0511
variable {V U : Type} [DecidableEq V] [DecidableEq U]

theorem hereditary {H : Graph V} {G : Graph U} (e : Induced H G)
    (w : WordRepresentable G) : WordRepresentable H := by
  classical
  obtain ⟨p⟩ := w.profile
  obtain ⟨l,hl,_⟩ := w
  let pick (y : U) : Option V :=
    if h : ∃ x, e.f x = y then some (Classical.choose h) else none
  have hall (x : V) : x ∈ l.filterMap pick := by
    have h : ∃ y, e.f y = e.f x := ⟨x,rfl⟩
    have he : Classical.choose h = x := e.inj (Classical.choose_spec h)
    exact List.mem_filterMap.mpr ⟨_,hl (e.f x),by simp [pick,h,he]⟩
  exact (word_iff_profile _ _ hall).mpr ⟨p.restrict e⟩

def completeGraph (V : Type) [DecidableEq V] : Graph V :=
  ⟨fun x y => decide (x ≠ y),fun x y => by simp [ne_comm],fun _ => by simp⟩

theorem subgraph_complete (G : Graph V) (vs : List V) (hall : ∀ x, x ∈ vs) :
    WordRepresentable (completeGraph V) ∧
    ∀ x y, G.adj x y = true → (completeGraph V).adj x y = true := by
  refine ⟨?_,fun _ _ h => decide_eq_true (Graph.distinct h)⟩
  obtain ⟨f,hf⟩ := numbering vs hall
  let c (i : Nat) (x : V) := if f x ≤ i then 1 else 0
  have lead (x y) (hle : f x ≤ f y) : Leads c x y := by
    intro i
    unfold c
    split <;> split <;> omega
  apply (word_iff_profile _ vs hall).mpr
  refine ⟨⟨Nat,c,?_,?_⟩⟩
  · intro x y h
    have : f x ≠ f y := fun he => h (hf _ _ he)
    by_cases hlt : f x < f y
    · exact ⟨f x,by simp [c,show ¬ f y ≤ f x by omega]⟩
    · exact ⟨f y,by simp [c,show ¬ f x ≤ f y by omega]⟩
  intro x y h
  exact ⟨fun _ => (Nat.le_total (f x) (f y)).imp (lead x y) (lead y x),
    fun _ => decide_eq_true h⟩

theorem possible_perm {l m : List Nat} (h : l.Perm m) (z : Int) :
    possible l z = possible m z := by
  induction h generalizing z with
  | nil => rfl
  | cons a _ ih => rw [possible,possible,ih,ih]
  | swap a b l =>
    simp only [possible]
    rw [show z - b - a = z - a - b by omega,
        show z - b + a = z + a - b by omega,
        show z + b - a = z - a + b by omega,
        show z + b + a = z + a + b by omega]
    simp only [Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]
  | trans _ _ ih ig => exact (ih z).trans (ig z)

def SignedMagnitude (l : List Nat) (a : Nat) :=
  ∃ x y, Split l x y ∧ ((x : Int)-y).natAbs = a

theorem outside_signed_sums (l : List Nat) (a : Nat) :
    ¬ EqualPartition (a :: l) ↔ ¬ SignedMagnitude l a := by
  rw [equalPartition_iff,possible,Bool.or_eq_true,possible_iff,possible_iff]
  apply not_congr
  constructor
  · rintro (⟨x,y,h,he⟩|⟨x,y,h,he⟩) <;> exact ⟨x,y,h,by omega⟩
  · rintro ⟨x,y,h,he⟩
    by_cases hle : x ≤ y
    · exact .inl ⟨x,y,h,by omega⟩
    exact .inr ⟨x,y,h,by omega⟩

theorem any_entry {a : Nat} {l : List Nat} (h : a ∈ l) :
    ¬ EqualPartition l ↔ ¬ SignedMagnitude (l.erase a) a := by
  rw [← outside_signed_sums,equalPartition_iff,equalPartition_iff,
    possible_perm (List.perm_cons_erase h)]

theorem append_entry (a : Nat) (l : List Nat) :
    ¬ EqualPartition (l ++ [a]) ↔ ¬ SignedMagnitude l a := by
  rw [← outside_signed_sums,equalPartition_iff,equalPartition_iff,
    possible_perm (List.perm_append_comm (l₁ := l) (l₂ := [a]))]
  rfl

theorem certificate_nonempty {G : Graph V} {L : Chain V} (h : Certificate G L) :
    weights L ≠ [] := by
  intro he
  exact h.obstruction (by rw [he]; exact ⟨0,.nil⟩)

end UP0511
