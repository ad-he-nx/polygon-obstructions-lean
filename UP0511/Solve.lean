module

public import UP0511.Enumeration
public import UP0511.Induced
public import UP0511.Decomposition

@[expose] public section

/-! # Simultaneous solution in the absence of an obstruction

Collect equal polygons before taking a partition. The base may depend on the
rows here, so the rows need not be short. For the sharper estimate with short
rows see `System.compress`.
-/
namespace UP0511
variable {V : Type} [DecidableEq V] {G : Graph V} {n : Nat}

def coeff : Chain V → Row V
  | [] => fun _ => 0
  | (p,w) :: ps => fun q => (if q = p then w else 0) + coeff ps q

omit [DecidableEq V] in
theorem dot_add (ps : List (Polygon V)) (r s t : Row V) :
    dot ps (fun q => r q + s q) t = dot ps r t + dot ps s t := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [dot_cons,ih,dot_cons,dot_cons,Int.add_mul]
    omega

omit [DecidableEq V] in
theorem dot_zero (ps : List (Polygon V)) (r t : Row V) (h : ∀ p ∈ ps, r p = 0) :
    dot ps r t = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [dot_cons,h p List.mem_cons_self,ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    simp

theorem dot_single (ps : List (Polygon V)) (p : Polygon V) (w : Int) (t : Row V)
    (hd : ps.Nodup) (hp : p ∈ ps) :
    dot ps (fun q => if q = p then w else 0) t = w * t p := by
  induction ps with
  | nil => cases hp
  | cons a ps ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp hd
    rw [dot_cons]
    rcases List.mem_cons.mp hp with rfl | hm
    · have h (q : Polygon V) (hq : q ∈ ps) : (if q = p then w else 0) = 0 := by
        have hne : q ≠ p := fun e => hn (e ▸ hq)
        simp [hne]
      rw [dot_zero ps _ _ h]
      simp
    · have hne : a ≠ p := fun e => hn (e.symm ▸ hm)
      rw [ih hs hm]
      simp [hne]

namespace Catalogue
variable (C : Catalogue G n)

theorem dot_coeff (L : Chain V) (hl : LegalChain G L) (t : Row V) :
    dot C.ps (coeff L) t = evalChain t L := by
  induction L with
  | nil => exact dot_zero _ _ _ (by intro p _; rfl)
  | cons a ps ih =>
    rcases a with ⟨p,w⟩
    have hm : p ∈ C.ps := (C.exactList _).mpr (hl (p,w) List.mem_cons_self)
    rw [coeff,evalChain,dot_add,dot_single _ _ _ _ C.distinct hm,
      ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))]

theorem balanced_coeff (L : Chain V) (hl : LegalChain G L) (hb : Balanced L) :
    Balanced (retain (coeff L) C.ps) := by
  intro x y
  exact (C.dot_coeff L hl (fun p => p.imbalance (probe x y))).trans (hb x y)

omit [DecidableEq V] in
theorem eval_le (r t : Row V) (ht : Admissible C.ps t) :
    (dot C.ps r t).natAbs ≤ mass r C.ps * n := by
  apply dot_bound
  intro p hp
  have h := (ht p hp).1
  have := C.short p hp
  unfold Polygon.radius at h
  split at h <;> omega

/-- Solve any finite family of zero-boundary equations. -/
theorem solve (h : AvoidsFamily G) (rs : List (Row V))
    (hb : ∀ r ∈ rs, Balanced (retain r C.ps)) :
    ∃ t, Admissible C.ps t ∧ ∀ r ∈ rs, dot C.ps r t = 0 := by
  have bound (rows : List (Row V)) : ∃ k : Nat, ∀ r ∈ rows, mass r C.ps * n ≤ k := by
    induction rows with
    | nil => exact ⟨0,by simp⟩
    | cons r rs ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨max (mass r C.ps * n) k,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (hk q hq) (Nat.le_max_right _ _)
  obtain ⟨k,hk⟩ := bound rs
  let L := retain (combine (k+1) rs) C.ps
  have part : EqualPartition (weights L) := by
    apply Classical.byContradiction
    intro hn
    apply (avoids_iff G).mp h
    refine ⟨L,?_,combine_balanced _ _ _ hb,hn⟩
    intro a ha
    obtain ⟨hp,_,hne⟩ := mem_retain ha
    exact ⟨(C.exactList _).mp hp,hne⟩
  obtain ⟨t,ht,he⟩ := decode _ _ _ C.distinct ((equalPartition_iff _).mp part)
  refine ⟨t,ht,?_⟩
  apply (combine_zero_iff (B := k+1) (by omega) C.ps rs t ?_).mp he
  intro r hr
  exact Nat.lt_succ_of_le (Nat.le_trans (C.eval_le r t ht) (hk r hr))

include C in
theorem solve_chains (h : AvoidsFamily G) (rels : List (Chain V))
    (hr : ∀ L ∈ rels, LegalChain G L ∧ Balanced L) :
    ∃ t, (∀ p : Polygon V, p.Legal G → InDomain p.radius (t p)) ∧
      ∀ L ∈ rels, evalChain t L = 0 := by
  obtain ⟨t,ht,he⟩ := C.solve h (rels.map coeff) (by
    intro r hm
    obtain ⟨L,hL,rfl⟩ := List.mem_map.mp hm
    exact C.balanced_coeff _ (hr L hL).1 (hr L hL).2)
  refine ⟨t,fun p hp => ht p ((C.exactList _).mpr hp),?_⟩
  intro L hL
  rw [← C.dot_coeff L (hr L hL).1 t]
  exact he _ (List.mem_map_of_mem hL)

end Catalogue
end UP0511
