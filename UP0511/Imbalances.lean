module

public import UP0511.Orientation

@[expose] public section

/-! # Lemma 3

The potential correction preserves every circulation. In particular it
preserves the value on each polygon individually. The equations below
use one traversal per eligible vertex set with all coefficients collected.
-/
namespace UP0511
open Bound
variable {V : Type} [DecidableEq V] {G : Graph V} {n : Nat}

theorem OddTest.orient {b : V → V → Int} (hb : OddTest G b)
    (vs : List V) (hall : ∀ x, x ∈ vs) :
    ∃ d, Semitransitive G d ∧ ∀ p : Polygon V, p.Legal G → p.imbalance d = p.imbalance b := by
  obtain ⟨f,hf⟩ := hb.costs.walkBounds.potential vs hall
  let d (x y : V) := b x y - (2*f x - 2*f y)
  have he (p : Polygon V) (hp : p.Legal G) : p.imbalance d = p.imbalance b :=
    polygon_telescope d b (fun x => -(2*f x)) (G := G)
      (by intro x y _; unfold d; omega) p hp
  have ho : Orientation G d := by
    refine ⟨?_,?_⟩
    · intro x y
      have := hb.skew x y
      unfold d
      omega
    · intro x y h
      have := hf x y _ (.edge h)
      have := hf y x _ (.edge (Graph.flip h))
      have := hb.skew x y
      have := hb.odd x y h
      unfold d
      omega
  exact ⟨d,ho.of_polygons (fun p hp => by rw [he p hp]; exact (hb.domain p hp).1),he⟩

/-- Lemma 2 with exactly the chosen representatives. -/
theorem lemma2_representatives {C : Representatives G n} (S : Selection C)
    {d : V → V → Int} (o : Orientation G d) :
    Semitransitive G d ↔ ∀ p ∈ C.ps, (p.imbalance d).natAbs ≤ p.radius := by
  rw [lemma2 o]
  refine ⟨fun h p hp => h _ (C.legal _ hp),?_⟩
  intro h p hp
  obtain ⟨hm,hs,hu,he⟩ := S.spec _ hp
  rw [he d o.skew,Int.natAbs_mul,hu,Nat.one_mul]
  have hr : (S.rep p).radius = p.radius := by
    unfold Polygon.radius
    rw [hs.length (C.legal _ hm) hp]
  exact hr ▸ h _ hm

theorem lemma3 {C : Representatives G n} (S : Selection C) (D : Expansion G)
    (vs : List V) (hall : ∀ x, x ∈ vs) (t : Row V) (ht : Admissible C.ps t) :
    (∃ d, Semitransitive G d ∧ ∀ p ∈ C.ps, p.imbalance d = t p) ↔
      ∀ r ∈ S.equations D, dot C.ps r t = 0 := by
  constructor
  · rintro ⟨d,hs,hv⟩ r hr
    rw [dot_congr C.ps r t (fun p => p.imbalance d) (fun p hp => (hv _ hp).symm)]
    exact (S.rows_balanced D _ hr).cancel _ hs.skew
  · intro h
    obtain ⟨num,inj⟩ := numbering vs hall
    obtain ⟨b,hb,he⟩ := D.realize num inj (S.extend t) (S.admissible ht)
      (S.from_rep_equations D t h)
    obtain ⟨d,hs,hv⟩ := hb.orient vs hall
    refine ⟨d,hs,?_⟩
    intro p hp
    rw [hv p (C.legal p hp),he p (C.legal p hp),S.at_rep t p hp]

theorem equations_iff_word {C : Representatives G n} (S : Selection C) (D : Expansion G)
    (vs : List V) (hall : ∀ x, x ∈ vs) :
    (∃ t, Admissible C.ps t ∧ ∀ r ∈ S.equations D, dot C.ps r t = 0) ↔
      WordRepresentable G := by
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨d,hs,_⟩ := (lemma3 S D vs hall t ht).mpr h
    exact hs.bounds.word vs hall
  · intro hw
    exact equations_of_word hw C.ps _ C.legal (S.rows_balanced D)

end UP0511
