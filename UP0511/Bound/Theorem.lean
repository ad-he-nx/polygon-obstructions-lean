module

public import UP0511.Bound.Rows

@[expose] public section

/-! # The uniform bounds in Theorem 1

The proof constructs a finite family of zero-boundary rows on at most
2^n coordinates. A partition of the single compressed relation would solve
all these equations and produce a word. The bounds of the theorem follow from
the estimates for the coefficients and for the evaluations.
-/
namespace UP0511.Bound
variable {V : Type} [DecidableEq V] {G : Graph V} {n : Nat}

namespace Selection
variable {C : Representatives G n} (S : Selection C)

theorem rows_balanced (D : Expansion G) :
    ∀ r ∈ S.equations D, Balanced (retain r C.ps) := by
  intro r hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have hl := C.legal p hp
  exact S.balanced _ (D.legal_relation p hl) (D.balanced_relation p hl)

theorem rows_small (D : Expansion G) (hn : 3 ≤ n)
    (hd : ∀ x y, budget (D.pieces x y) ≤ 2*n) :
    ∀ r ∈ S.equations D, (∀ p, (r p).natAbs < n^3+1) ∧
      ∀ t, Admissible C.ps t → (dot C.ps r t).natAbs < n^3+1 := by
  intro r hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have hl := D.legal_relation p (C.legal p hp)
  have he := relation_small hn D hd p (C.short p hp)
  exact ⟨fun q => Nat.lt_succ_of_le (Nat.le_trans (S.coeff_le _ hl q) he),
    fun t ht => Nat.lt_succ_of_le (Nat.le_trans (S.eval_le _ hl t ht) he)⟩

def compressed (D : Expansion G) : Chain V :=
  retain (combine (n^3 + 1) (S.equations D)) C.ps

theorem size (D : Expansion G) (hn : 3 ≤ n)
    (hd : ∀ x y, budget (D.pieces x y) ≤ 2*n) :
    SizeBound n (S.compressed D) := by
  refine ⟨Nat.le_trans (retain_length _ _) C.num,?_⟩
  intro a ha
  obtain ⟨hp,he,_⟩ := mem_retain ha
  refine ⟨C.short _ hp,?_⟩
  rw [he]
  have hrows : (S.equations D).length ≤ 2^n := by
    rw [equations,List.length_map]
    exact C.num
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by omega) hrows)
  exact combine_bound _ _ (fun r hr => (S.rows_small D hn hd r hr).1 _)

theorem partition_yields_word (D : Expansion G) (hn : 3 ≤ n)
    (hd : ∀ x y, budget (D.pieces x y) ≤ 2*n)
    (vs : List V) (hall : ∀ x, x ∈ vs)
    (num : V → Nat) (inj : ∀ x y, num x = num y → x = y)
    (part : EqualPartition (weights (S.compressed D))) : WordRepresentable G := by
  obtain ⟨t,ht,he⟩ := decode _ _ _ C.distinct ((equalPartition_iff _).mp part)
  have digits : ∀ r ∈ S.equations D, (dot C.ps r t).natAbs < n^3+1 :=
    fun r hr => (S.rows_small D hn hd r hr).2 t ht
  have hz := (combine_zero_iff (by omega) _ _ _ digits).mp he
  obtain ⟨b,hb,_⟩ := D.realize num inj (S.extend t) (S.admissible ht)
    (S.from_rep_equations D t hz)
  exact (word_iff_oddTest G vs hall).mpr ⟨b,hb⟩

end Selection
end UP0511.Bound

namespace UP0511
open Bound
variable {n : Nat}

/-- The list version also works on induced copies without reindexing them.
A graph with fewer than three vertices cannot carry a certificate. -/
theorem covered_obstruction {V : Type} [DecidableEq V] (G : Graph V)
    (vs : List V) (hall : ∀ x, x ∈ vs) (h : ¬ WordRepresentable G) :
    ∃ L, Certificate G L ∧ SizeBound vs.length L := by
  have hn : 3 ≤ vs.length := by
    have hex : ∃ L, Certificate G L := by
      apply Classical.byContradiction
      intro hno
      exact h (theorem1_reverse vs hall ((avoids_iff G).mpr hno))
    obtain ⟨L,hL⟩ := hex
    cases L with
    | nil => exact False.elim (hL.obstruction ⟨0,.nil⟩)
    | cons a L =>
      have hp := (hL.valid a List.mem_cons_self).1
      exact Nat.le_trans hp.1 (length_le_cover _ vs hp.2.1 (fun x _ => hall x))
  obtain ⟨num,inj⟩ := numbering vs hall
  obtain ⟨C⟩ := representatives G vs hall
  obtain ⟨S⟩ := selection_exists C
  obtain ⟨D,hd⟩ := expansion_small G vs hall num inj
  refine ⟨S.compressed D,?_,S.size D hn hd⟩
  constructor
  · intro a ha
    obtain ⟨hp,_,hne⟩ := mem_retain ha
    exact ⟨C.legal _ hp,hne⟩
  · exact combine_balanced _ _ _ (S.rows_balanced D)
  · exact fun part => h (S.partition_yields_word D hn hd vs hall num inj part)

/-- Every graph on n vertices that is not word-representable has a certificate that
meets all three bounds. -/
theorem bounded_obstruction (G : Graph (Fin n)) (h : ¬ WordRepresentable G) :
    ∃ L, Certificate G L ∧ SizeBound n L := by
  have he := covered_obstruction G (List.ofFn (fun x : Fin n => x))
    (fun x => List.mem_ofFn.mpr ⟨x,rfl⟩) h
  rwa [List.length_ofFn] at he

/-- The host may have extra vertices. The checker uses signed integer weights
without expanding the copies. -/
theorem bounded_check_iff (G : Graph (Fin n)) :
    ¬ WordRepresentable G ↔ ∃ L, check G L = true ∧ SizeBound n L := by
  constructor
  · intro h
    obtain ⟨L,hL,hb⟩ := bounded_obstruction G h
    exact ⟨L,check_iff.mpr hL,hb⟩
  · rintro ⟨L,hL,_⟩
    exact (check_iff.mp hL).not_wordRepresentable

/-- A gluing that uses all its vertices and meets the three bounds. The bounds are
required for the same chain whose sides are paired. -/
def BoundedGluing (n : Nat) {W : Type} (H : Graph W) : Prop :=
  ∃ L : Chain W, (∀ a ∈ L, a.1.Legal H ∧ a.2 ≠ 0) ∧ Paired (expanded L) ∧
    ¬ EqualPartition (weights L) ∧ (∀ x, Used L x) ∧ SizeBound n L

theorem bounded_gluing_iff (G : Graph (Fin n)) :
    WordRepresentable G ↔
      ∀ {W : Type} [DecidableEq W] (H : Graph W), BoundedGluing n H → Induced H G → False := by
  constructor
  · intro hw W inst H hg e
    obtain ⟨L,hv,hp,ho,hc,_⟩ := hg
    exact (finite_gluing_iff G).mp hw H ⟨L,hv,hp,ho,hc⟩ e
  · intro h
    apply Classical.byContradiction
    intro hnw
    obtain ⟨L,hcert,hsize⟩ := bounded_obstruction G hnw
    have hc := hcert.on_corners
    have hl : LegalChain (onCorners G L) (liftChain L) := fun a ha => (hc.valid a ha).1
    have hp := (balanced_iff_paired hl).mp hc.balance
    have hs : SizeBound n (liftChain L) := by
      apply (sizeBound_map_iff Subtype.val (liftChain L) n).mp
      rwa [liftChain_map]
    exact h _ ⟨liftChain L,hc.valid,hp,hc.obstruction,liftChain_covers L,hs⟩ (inclusion G L)

/-- Theorem 1 in full. The first equivalence holds for all n. The second
uses at most 2^n polygons, each of length at most n, with positive
multiplicities strictly below (n³+1)^(2^n). -/
theorem theorem1_full (G : Graph (Fin n)) :
    (WordRepresentable G ↔
      ∀ {W : Type} [DecidableEq W] (H : Graph W), Gluing H → Induced H G → False) ∧
    (3 ≤ n → (WordRepresentable G ↔
      ∀ {W : Type} [DecidableEq W] (H : Graph W), BoundedGluing n H → Induced H G → False)) :=
  ⟨finite_gluing_iff G,fun _ => bounded_gluing_iff G⟩

end UP0511
