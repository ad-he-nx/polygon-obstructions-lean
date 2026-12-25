module

public import UP0511.Quotient.Circulations

@[expose] public section

/-! # Parity, integral lifts and representability

We use the residues 0 and 1 for the parity map. Summing reference
directions modulo two is independent of every orientation choice.
-/
namespace UP0511.Cycle
variable {n : Nat} {G : Graph (Fin n)}

private theorem quad_eval {q : Sum G} (hq : q.Quad) {d : Fin n → Fin n → Int}
    (h : ∀ p : Polygon (Fin n), p.Legal G → p.vertices.length = 4 → p.imbalance d = 0) :
    q.val d = 0 := by
  obtain ⟨L,hl⟩ := q
  change ∀ a ∈ L, a.1.vertices.length = 4 at hq
  change integral L d = 0
  unfold integral
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨p,w⟩ := a
    rw [evalChain,h p (hl (p,w) List.mem_cons_self) (hq _ List.mem_cons_self),
      Int.mul_zero,Int.zero_add]
    exact ih (fun a ha => hl _ (List.mem_cons_of_mem _ ha))
      (fun a ha => hq _ (List.mem_cons_of_mem _ ha))

theorem ref_parity (p : Polygon (Fin n)) (hp : p.Legal G) :
    p.imbalance (reference Fin.val) % 2 = (p.radius : Int) % 2 :=
  reference_parity _ (fun _ _ h => Fin.ext h) p hp

private theorem ref_even {q : Sum G} (hq : q.Quad) :
    q.val (reference Fin.val) % 2 = 0 := by
  obtain ⟨L,hl⟩ := q
  change ∀ a ∈ L, a.1.vertices.length = 4 at hq
  change integral L (reference Fin.val) % 2 = 0
  unfold integral
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨p,w⟩ := a
    have hr : p.vertices.length = 4 := hq (p,w) List.mem_cons_self
    have hp := ref_parity p (hl (p,w) List.mem_cons_self)
    simp [Polygon.radius,hr] at hp
    have ht := ih (fun a ha => hl _ (List.mem_cons_of_mem _ ha))
      (fun a ha => hq _ (List.mem_cons_of_mem _ ha))
    rw [evalChain,Int.add_emod,Int.mul_emod,hp,ht]
    simp

def epsilon (x : A G) : Int :=
  Quotient.lift (fun p : Sum G => p.val (reference Fin.val) % 2) (by
    rintro a b ⟨q,hq,he⟩
    have := he _ (reference_skew Fin.val)
    have := ref_even hq
    omega) x

theorem epsilon_vector (x : Sum G) (es : List (Fin n × Fin n)) (hc : Circulation G es)
    (he : ∀ d, Skew d → x.val d = along d es) :
    epsilon (cls x) = (es.length : Int) % 2 := by
  change x.val (reference Fin.val) % 2 = _
  rw [he _ (reference_skew Fin.val)]
  exact reference_edges (fun _ _ h => Fin.ext h) es hc.edges

theorem epsilon_mod (x : A G) : epsilon x % 2 = epsilon x := by
  induction x using Quotient.inductionOn with
  | _ p => change p.val (reference Fin.val) % 2 % 2 = p.val (reference Fin.val) % 2; omega

theorem epsilon_add (x y : A G) : epsilon (add x y) = (epsilon x + epsilon y) % 2 := by
  induction x, y using Quotient.inductionOn₂ with
  | _ p q =>
    let d := reference (@Fin.val n)
    change (p.plus q).val d % 2 = (p.val d % 2 + q.val d % 2) % 2
    exact (congrArg (fun z : Int => z % 2) (Sum.val_plus p q d)).trans (Int.add_emod _ _ _)

theorem epsilon_scale (k : Int) (x : A G) : epsilon (scale k x) = (k * epsilon x) % 2 := by
  induction x using Quotient.inductionOn with
  | _ p =>
    let d := reference (@Fin.val n)
    change (p.mul k).val d % 2 = (k * (p.val d % 2)) % 2
    rw [Sum.val_mul,Int.mul_emod,Int.mul_emod k (p.val d % 2)]
    rw [show p.val d % 2 % 2 = p.val d % 2 by omega]

theorem epsilon_polygon (p : Polygon (Fin n)) (hp : p.Legal G) :
    epsilon (polygon p hp) = (p.radius : Int) % 2 := by
  change (Sum.one p hp).val (reference Fin.val) % 2 = _
  rw [Sum.val_one,ref_parity p hp]

def Bounded (f : Hom G) : Prop :=
  ∀ p : Polygon (Fin n), ∀ hp : p.Legal G, (f.f (polygon p hp)).natAbs ≤ p.radius

def Lifts (f : Hom G) : Prop := ∀ x, f.f x % 2 = epsilon x

def fromOrientation {d : Fin n → Fin n → Int} (s : Semitransitive G d) : Hom G where
  f := Quotient.lift (fun p : Sum G => p.val d) (by
    rintro a b ⟨q,hq,he⟩
    have hz := quad_eval hq (d := d) (by
      intro p hp h4
      have hh := (s.domain p hp).1
      simp [Polygon.radius,h4] at hh
      omega)
    have := he _ s.skew
    omega)
  plus x y := by
    induction x, y using Quotient.inductionOn₂ with
    | _ p q => exact Sum.val_plus p q d
  mul k x := by
    induction x using Quotient.inductionOn with
    | _ p => exact Sum.val_mul k p d

theorem orient_lift {d : Fin n → Fin n → Int} (s : Semitransitive G d) :
    Lifts (fromOrientation s) ∧ Bounded (fromOrientation s) := by
  constructor
  · intro x
    induction x using Quotient.inductionOn with
    | _ p =>
      exact parity_eval (fun q => q.imbalance d) (fun q => q.imbalance (reference Fin.val))
        _ p.legal (fun q h => (s.domain q h).2.trans (ref_parity q h).symm)
  intro p hp
  change ((Sum.one p hp).val d).natAbs ≤ _
  rw [Sum.val_one]
  exact (s.domain p hp).1

theorem hom_eval (f : Hom G) (t : Row (Fin n))
    (ht : ∀ p, ∀ hp : p.Legal G, t p = f.f (polygon p hp)) (x : Sum G) :
    f.f (cls x) = evalChain t x.raw := by
  obtain ⟨L,hl⟩ := x
  induction L with
  | nil => exact f.at_zero
  | cons a L ih =>
    obtain ⟨p,w⟩ := a
    have hp := hl (p,w) List.mem_cons_self
    change p.Legal G at hp
    have hL : LegalChain G L := fun a ha => hl _ (List.mem_cons_of_mem _ ha)
    have eq : cls (G := G) ⟨(p,w)::L,hl⟩ =
        add (scale w (polygon p hp)) (cls ⟨L,hL⟩) := by
      apply (cls_eq (G := G) (x := ⟨(p,w)::L,hl⟩) (y := ((Sum.one p hp).mul w).plus ⟨L,hL⟩)).mpr
      apply Sum.same
      intro d _
      rw [Sum.val_plus,Sum.val_mul,Sum.val_one]
      rfl
    change f.f (cls (G := G) ⟨(p,w)::L,hl⟩) = evalChain t ((p,w)::L)
    rw [eq,f.plus,f.mul,ih hL,evalChain,ht p hp]

theorem lift_iff (G : Graph (Fin n)) :
    WordRepresentable G ↔ ∃ f : Hom G, Lifts f ∧ Bounded f := by
  let vs := List.ofFn (id : Fin n → Fin n)
  have hall (x) : x ∈ vs := List.mem_ofFn.mpr ⟨x,rfl⟩
  constructor
  · intro hw
    obtain ⟨d,s⟩ := (word_iff_semitransitive G vs hall).mp hw
    exact ⟨_,orient_lift s⟩
  rintro ⟨f,hf,hb⟩
  let t (p : Polygon (Fin n)) := if h : p.Legal G then f.f (polygon p h) else 0
  have ht (p) (hp : p.Legal G) : t p = f.f (polygon p hp) := dif_pos hp
  have hd (p) (hp : p.Legal G) : InDomain p.radius (t p) := by
    rw [ht p hp]
    exact ⟨hb p hp,(hf _).trans (epsilon_polygon _ hp)⟩
  obtain ⟨R⟩ := rootPaths_exist G
  obtain ⟨D⟩ := R.expansion Fin.val (fun _ _ h => Fin.ext h)
  obtain ⟨b,hb,_⟩ := D.realize Fin.val (fun _ _ h => Fin.ext h) t hd (by
    intro p hp
    let x : Sum G := ⟨D.relation p,D.legal_relation p hp⟩
    have hz : cls x = zero G := balanced_zero (D.balanced_relation p hp)
    exact (hom_eval f t ht x).symm.trans ((congrArg f.f hz).trans f.at_zero))
  exact hb.costs.word vs hall

end UP0511.Cycle
