module

public import UP0511.Bound.ShortPaths

@[expose] public section

/-! # Collecting polygons without increasing the bounds

Each eligible vertex set contributes a single coordinate. Repeated terms
are collected with the correct traversal sign. We estimate the absolute
value of every coordinate and every allowed evaluation against the same
length-minus-two bound.
-/
namespace UP0511.Bound
variable {V : Type} [DecidableEq V] {G : Graph V} {n : Nat}

structure Selection (C : Representatives G n) where
  rep : Polygon V → Polygon V
  sign : Polygon V → Int
  spec : ∀ p : Polygon V, p.Legal G →
    rep p ∈ C.ps ∧ Same (rep p) p ∧ (sign p).natAbs = 1 ∧
    ∀ f, Skew f → p.imbalance f = sign p * (rep p).imbalance f
  fixed : ∀ p ∈ C.ps, rep p = p ∧ sign p = 1

theorem selection_exists (C : Representatives G n) : Nonempty (Selection C) := by
  classical
  have choose (p : Polygon V) : ∃ a : Polygon V × Int,
      (p.Legal G → a.1 ∈ C.ps ∧ Same a.1 p ∧ a.2.natAbs = 1 ∧
        ∀ f, Skew f → p.imbalance f = a.2 * a.1.imbalance f) ∧
      (p ∈ C.ps → a.1 = p ∧ a.2 = 1) := by
    by_cases hm : p ∈ C.ps
    · exact ⟨(p,1),fun _ => ⟨hm,fun _ => Iff.rfl,rfl,fun _ _ => (Int.one_mul _).symm⟩,
        fun _ => ⟨rfl,rfl⟩⟩
    by_cases hp : p.Legal G
    · obtain ⟨q,hq,hs⟩ := C.cover p hp
      obtain ⟨s,hn,he⟩ := same_sign (C.legal _ hq) hp hs
      exact ⟨(q,s),fun _ => ⟨hq,hs,hn,he⟩,fun h => False.elim (hm h)⟩
    · exact ⟨(p,1),fun h => False.elim (hp h),fun _ => ⟨rfl,rfl⟩⟩
  exact ⟨⟨fun p => (Classical.choose (choose p)).1,fun p => (Classical.choose (choose p)).2,
    fun p => (Classical.choose_spec (choose p)).1,fun p => (Classical.choose_spec (choose p)).2⟩⟩

namespace Selection
variable {C : Representatives G n} (S : Selection C)

def extend (t : Row V) (p : Polygon V) : Int := S.sign p * t (S.rep p)

omit [DecidableEq V] in
theorem at_rep (t : Row V) (p : Polygon V) (h : p ∈ C.ps) : S.extend t p = t p := by
  rw [extend,(S.fixed p h).1,(S.fixed p h).2,Int.one_mul]

theorem admissible {t : Row V} (ht : Admissible C.ps t) (p : Polygon V) (h : p.Legal G) :
    InDomain p.radius (S.extend t p) := by
  obtain ⟨hm,hs,hn,_⟩ := S.spec _ h
  have he : (S.rep p).radius = p.radius := by
    unfold Polygon.radius
    rw [hs.length (C.legal _ hm) h]
  have hv := ht _ hm
  rw [he] at hv
  unfold InDomain at hv ⊢
  unfold extend
  rcases Int.natAbs_eq_iff.mp hn with a | a
  · simpa [a] using hv
  · simp only [a,Int.natCast_one,Int.neg_mul,Int.one_mul,Int.natAbs_neg]
    omega

/-- Each occurrence contributes its signed coefficient to a single column. -/
def row : Chain V → Row V
  | [] => fun _ => 0
  | (p,w) :: L => fun q => (if q = S.rep p then w * S.sign p else 0) + row L q

theorem evaluate (L : Chain V) (hl : LegalChain G L) (t : Row V) :
    dot C.ps (S.row L) t = evalChain (S.extend t) L := by
  induction L with
  | nil => exact dot_zero _ _ _ (by intro p _; rfl)
  | cons a L ih =>
    obtain ⟨p,w⟩ := a
    have h := (S.spec p (hl (p,w) List.mem_cons_self)).1
    rw [row,evalChain,dot_add,dot_single _ _ _ _ C.distinct h,
      ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)),extend,Int.mul_assoc]

theorem balanced (L : Chain V) (hl : LegalChain G L) (hb : Balanced L) :
    Balanced (retain (S.row L) C.ps) := by
  intro x y
  let t (p : Polygon V) := p.imbalance (probe x y)
  have he (A : Chain V) (ha : LegalChain G A) : evalChain (S.extend t) A = evalChain t A := by
    induction A with
    | nil => rfl
    | cons a A ih =>
      obtain ⟨p,w⟩ := a
      have h : t p = S.extend t p :=
        (S.spec p (ha (p,w) List.mem_cons_self)).2.2.2 _ (probe_skew x y)
      rw [evalChain,evalChain,ih (fun a hm => ha a (List.mem_cons_of_mem _ hm)),h]
  change dot C.ps (S.row L) t = 0
  rw [S.evaluate _ hl,he L hl]
  exact hb x y

theorem coeff_le (L : Chain V) (hl : LegalChain G L) (q : Polygon V) :
    (S.row L q).natAbs ≤ budget L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    obtain ⟨p,w⟩ := a
    have hp : p.Legal G := hl (p,w) List.mem_cons_self
    have hu := (S.spec p hp).2.2.1
    have hm : 1 ≤ p.vertices.length - 2 := by have := hp.1; omega
    rw [row,budget]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    apply Nat.add_le_add _ (ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)))
    split
    · rw [Int.natAbs_mul,hu]
      exact Nat.mul_le_mul_left _ hm
    · exact Nat.zero_le _

theorem eval_le (L : Chain V) (hl : LegalChain G L) (t : Row V) (ht : Admissible C.ps t) :
    (dot C.ps (S.row L) t).natAbs ≤ budget L := by
  rw [S.evaluate L hl]
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    obtain ⟨p,w⟩ := a
    have hp : p.Legal G := hl (p,w) List.mem_cons_self
    have hu := (S.admissible ht p hp).1
    have hlen := hp.1
    have hm : (S.extend t p).natAbs ≤ p.vertices.length - 2 := by
      unfold Polygon.radius at hu
      split at hu <;> omega
    rw [evalChain,budget]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hm) (ih (fun a ha =>
      hl a (List.mem_cons_of_mem _ ha)))

def equations (D : Expansion G) : List (Row V) :=
  C.ps.map (fun p => S.row (D.relation p))

theorem from_rep_equations (D : Expansion G) (t : Row V)
    (he : ∀ r ∈ S.equations D, dot C.ps r t = 0) :
    ∀ p : Polygon V, p.Legal G → evalChain (S.extend t) (D.relation p) = 0 := by
  intro p hp
  obtain ⟨hm,_,_,hs⟩ := S.spec p hp
  have hr := he (S.row (D.relation (S.rep p))) (List.mem_map_of_mem hm)
  rw [S.evaluate _ (D.legal_relation _ (C.legal _ hm)),D.eval_relation,S.at_rep t _ hm] at hr
  have eq : t (S.rep p) = (S.rep p).imbalance (D.labels (S.extend t)) := by omega
  rw [D.eval_relation,hs (D.labels (S.extend t)) (D.skew _),← eq,extend,Int.sub_self]

end Selection
end UP0511.Bound
