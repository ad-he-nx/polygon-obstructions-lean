module

public import UP0511.Bound.FiniteSearch

@[expose] public section

/-! # Finite witnesses for minimality

The rows for deletion x list count vectors on the original vertex labels.
Ignore column x. The test only needs to separate each surviving pair and
to realize its correct adjacency by the two possible prefix inequalities.
Restricting to any induced copy that omits x then supplies a profile, from
which the word construction produces a representing word.
-/
namespace UP0511.Search

variable {n : Nat}

def entry (r : List Nat) (x : Fin n) : Nat := r[x.val]?.getD 0

def leadsOn (rs : List (List Nat)) (u v : Fin n) : Prop :=
  ∀ r ∈ rs, entry r v ≤ entry r u ∧ entry r u ≤ entry r v + 1

instance (rs : List (List Nat)) (u v : Fin n) : Decidable (leadsOn rs u v) := by
  unfold leadsOn
  infer_instance

def Deletion (G : Graph (Fin n)) (x : Fin n) (rs : List (List Nat)) : Prop :=
  ∀ u v : Fin n, u ≠ x → v ≠ x → u ≠ v →
    (∃ r ∈ rs, entry r u ≠ entry r v) ∧
    (G.adj u v = true ↔ leadsOn rs u v ∨ leadsOn rs v u)

instance (G : Graph (Fin n)) (x : Fin n) (rs : List (List Nat)) :
    Decidable (Deletion G x rs) := by
  unfold Deletion
  infer_instance

def AllDeletions (G : Graph (Fin n)) (data : List (List (List Nat))) : Prop :=
  ∀ x, Deletion G x (data[x.val]?.getD [])

instance (G : Graph (Fin n)) (data : List (List (List Nat))) :
    Decidable (AllDeletions G data) := by
  unfold AllDeletions
  infer_instance

theorem deletion_word {G : Graph (Fin n)} {x : Fin n} {rs : List (List Nat)}
    (h : Deletion G x rs) {V : Type} [DecidableEq V] {H : Graph V}
    (e : Induced H G) (hx : ∀ u, e.f u ≠ x) : WordRepresentable H := by
  obtain ⟨vs,_,hall⟩ := cover_induced e
  let S := {r // r ∈ rs}
  let c (r : S) (u : V) := entry r.val (e.f u)
  have he (u v : V) : leadsOn rs (e.f u) (e.f v) ↔ Leads c u v :=
    ⟨fun a r => a _ r.property,fun a r hr => a ⟨r,hr⟩⟩
  apply (word_iff_profile H vs hall).mpr
  refine ⟨⟨S,c,?_,?_⟩⟩
  · intro u v hn
    obtain ⟨r,hr,hne⟩ := (h _ _ (hx u) (hx v) (fun eq => hn (e.inj eq))).1
    exact ⟨⟨r,hr⟩,hne⟩
  · intro u v hn
    rw [e.adj,← he,← he]
    exact (h _ _ (hx u) (hx v) (fun eq => hn (e.inj eq))).2

theorem minimal_of_deletions {G : Graph (Fin n)} (h : ¬ WordRepresentable G)
    {data : List (List (List Nat))} (hd : AllDeletions G data) : Minimal G := by
  refine ⟨h,?_⟩
  rintro V inst H e ⟨x,hx⟩
  exact deletion_word (hd x) e hx

end UP0511.Search
