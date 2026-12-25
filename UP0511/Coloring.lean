module

public import UP0511.Orientation

@[expose] public section

/-! # Three colours suffice

Along a directed path colours increase strictly. If a pair on it lacks
an edge, their colours must differ by two, so they are the two endpoints.
-/
namespace UP0511
variable {V : Type} {G : Graph V}

structure ThreeColor (G : Graph V) where
  c : V → Nat
  small : ∀ x, c x ≤ 2
  proper : ∀ x y, G.adj x y = true → c x ≠ c y

namespace ThreeColor
variable (a : ThreeColor G)

theorem orientation : Orientation G (reference a.c) := by
  refine ⟨reference_skew _,?_⟩
  intro x y he
  have := a.proper _ _ he
  unfold reference
  split <;> (try split) <;> omega

theorem path {x y k} (p : Travel G (price (reference a.c)) x y k) (hk : k = 0) :
    x = y ∨ (a.c x < a.c y ∧
      (G.adj x y = true ∨ a.c x + 2 ≤ a.c y)) := by
  induction p with
  | nil => exact .inl rfl
  | @cons x u y n e p ih =>
    have := a.orientation.nonneg p
    have := a.orientation.charges e
    have h : reference a.c x u = 1 := by omega
    have lt : a.c x < a.c u := by unfold reference at h; split at h <;> (try split at h) <;> omega
    rcases ih (by omega) with rfl|⟨hlt,_⟩
    · exact .inr ⟨lt,.inl e⟩
    exact .inr ⟨by omega,.inr (by omega)⟩

theorem semitransitive : Semitransitive G (reference a.c) := by
  refine ⟨a.orientation,?_,?_⟩
  · intro x y he h p
    have := ((a.path p rfl).resolve_left (Graph.distinct he).symm).1
    unfold reference at h
    split at h <;> (try split at h) <;> omega
  · intro x y u v e p q r hn
    obtain ⟨hlt,h⟩ := (a.path q rfl).resolve_left hn
    refine ⟨?_,by rw [reference,if_pos hlt]⟩
    rcases h with hu|hu
    · exact hu
    have := a.small y
    have := a.small v
    rcases a.path p rfl with rfl|⟨h,_⟩ <;>
      rcases a.path r rfl with rfl|⟨h',_⟩ <;> first | exact e | omega

theorem word [DecidableEq V] (vs : List V) (hall : ∀ x, x ∈ vs) (a : ThreeColor G) :
    WordRepresentable G := a.semitransitive.bounds.word vs hall

end ThreeColor
end UP0511
