module

public import UP0511.Boundary

@[expose] public section

/-! # Theorem 1, forward implication

We describe a gluing by its final corner names. Equal names record all
identifications. The signed multiplicities encode the copies. Matching
opposite sides amounts to equality of their counts for every edge.
Only members of the family need to use every vertex. Certificates in a
host graph can leave vertices unused.
-/
namespace UP0511
variable {V U : Type} [DecidableEq V] [DecidableEq U]

structure Certificate (G : Graph V) (L : Chain V) : Prop where
  valid : ∀ a ∈ L, a.1.Legal G ∧ a.2 ≠ 0
  balance : Balanced L
  obstruction : ¬ EqualPartition (weights L)

/-- The final graph has exactly the corner classes as vertices. -/
def Family (H : Graph V) : Prop :=
  ∃ L : Chain V, Certificate H L ∧ ∀ x : V, ∃ a ∈ L, x ∈ a.1.vertices

def AvoidsFamily (G : Graph V) : Prop :=
  ∀ {W : Type} [DecidableEq W] (H : Graph W), Family H → Induced H G → False

/-- All legal polygon values in a profile satisfy every zero-boundary relation. -/
theorem Profile.partition {G : Graph V} (d : Profile G) {L : Chain V}
    (hv : ∀ a ∈ L, a.1.Legal G) (hb : Balanced L) : EqualPartition (weights L) := by
  let t (p : Polygon V) := p.imbalance d.sign
  have ht := possible_eval L t (fun a h => d.polygon_domain (hv a h))
  have hz : evalChain t L = 0 := hb.cancel d.sign d.skew
  exact (equalPartition_iff _).mpr (hz ▸ ht)

theorem Certificate.noProfile {G : Graph V} {L : Chain V}
    (h : Certificate G L) (d : Profile G) : False :=
  h.obstruction (d.partition (fun a ha => (h.valid a ha).1) h.balance)

/-- A single valid certificate, even on a subset of vertices, is enough. -/
theorem Certificate.not_wordRepresentable {G : Graph V} {L : Chain V}
    (h : Certificate G L) : ¬ WordRepresentable G := by
  intro hw
  obtain ⟨d⟩ := hw.profile
  exact h.noProfile d

theorem Certificate.excludes_induced {H : Graph V} {G : Graph U} {L : Chain V}
    (h : Certificate H L) (e : Induced H G) : ¬ WordRepresentable G := by
  intro hw
  obtain ⟨d⟩ := hw.profile
  exact h.noProfile (d.restrict e)

/-- The forward direction of Theorem 1. The theorem on semitransitive orientations
is not used. -/
theorem theorem1_forward {G : Graph V} (hw : WordRepresentable G) : AvoidsFamily G := by
  intro W inst H hH e
  obtain ⟨L,cert,_⟩ := hH
  exact cert.excludes_induced e hw

/-- A finite decision procedure for the certificate conditions on numbered graphs. -/
def check {n : Nat} (G : Graph (Fin n)) (L : Chain (Fin n)) : Bool :=
  decide (∀ a ∈ L, a.1.Legal G ∧ a.2 ≠ 0) &&
  decide (∀ x y, integral L (probe x y) = 0) &&
  !(possible (weights L) 0)

theorem check_iff {n : Nat} {G : Graph (Fin n)} {L : Chain (Fin n)} :
    check G L = true ↔ Certificate G L := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hv,hb⟩,hp⟩
    exact ⟨hv,hb,fun h => by have := (equalPartition_iff _).mp h; simp_all⟩
  · intro h
    exact ⟨⟨h.valid,h.balance⟩,by
      have hn := mt (equalPartition_iff _).mpr h.obstruction
      exact Bool.eq_false_iff.mpr hn⟩

end UP0511
