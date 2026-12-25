module

public import UP0511.Main

@[expose] public section

/-! # Opposite-side pairs in the gluing construction

Expand signed weights into individual perimeter sides only for this
equivalence proof. The checker itself never performs the expansion.
A permutation into successive pairs accounts for every side occurrence,
even when two or more occurrences have the same endpoints.
-/
namespace UP0511
variable {V : Type} {G : Graph V}

def repeatedSides (es : List (V × V)) (n : Nat) := (List.replicate n es).flatten

def copies (p : Polygon V) (w : Int) : List (V × V) :=
  repeatedSides (if w < 0 then revSides p.sides else p.sides) w.natAbs

def expanded (L : Chain V) : List (V × V) := L.flatMap (fun a => copies a.1 a.2)

def Paired (es : List (V × V)) : Prop :=
  ∃ reps : List (V × V), es.Perm (reps.flatMap (fun e => [e,e.swap]))

private theorem along_repeat (f : V → V → Int) (es : List (V × V)) (n : Nat) :
    along f (repeatedSides es n) = n * along f es := by
  induction n with
  | zero => simp [repeatedSides,along]
  | succ n ih =>
    unfold repeatedSides at *
    rw [List.replicate_succ,List.flatten_cons,along_append,ih,
      Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

theorem along_expanded (L : Chain V) (f : V → V → Int) (hf : Skew f) :
    along f (expanded L) = integral L f := by
  unfold expanded integral
  induction L with
  | nil => rfl
  | cons a L ih =>
    rcases a with ⟨p,w⟩
    rw [List.flatMap_cons,along_append,ih,evalChain]
    change along f (copies p w) + _ = w * along f p.sides + _
    rw [copies,along_repeat]
    split
    · have h : (w.natAbs : Int) = -w := by omega
      rw [along_rev _ f hf,h,Int.neg_mul,Int.mul_neg,Int.neg_neg]
    · have h : (w.natAbs : Int) = w := by omega
      rw [h]

private theorem along_perm (f : V → V → Int) {es fs : List (V × V)} (h : es.Perm fs) :
    along f es = along f fs := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [along,along,ih]
  | swap => simp only [along]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Paired.cancel {es : List (V × V)} (h : Paired es) (f : V → V → Int)
    (hf : Skew f) : along f es = 0 := by
  obtain ⟨reps,perm⟩ := h
  rw [along_perm _ perm]
  clear perm
  induction reps with
  | nil => rfl
  | cons a reps ih =>
    rcases a with ⟨x,y⟩
    change f x y + (f y x + along f (reps.flatMap (fun e => [e,e.swap]))) = 0
    rw [ih]
    have := hf x y
    omega

private theorem along_probe [DecidableEq V] (x y : V) (es : List (V × V)) :
    along (probe x y) es = (es.count (x,y) : Int) - es.count (y,x) := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    rcases a with ⟨u,v⟩
    rw [along,ih,List.count_cons,List.count_cons]
    simp only [probe,beq_iff_eq,Prod.mk.injEq,Int.natCast_add,apply_ite Int.ofNat,
      Int.ofNat_one,Int.ofNat_zero]
    split <;> split <;> omega

/-- Remove one occurrence and one opposite occurrence, then recurse. -/
theorem paired_of_cancel [DecidableEq V] (es : List (V × V))
    (hne : ∀ e ∈ es, e.1 ≠ e.2)
    (h : ∀ f, Skew f → along f es = 0) : Paired es := by
  suffices ∀ n : Nat, ∀ l : List (V × V), l.length = n →
      (∀ e ∈ l, e.1 ≠ e.2) → (∀ f, Skew f → along f l = 0) → Paired l from
    this _ es rfl hne h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro (_ | ⟨⟨x,y⟩,l⟩) len hn hc
    · exact ⟨[],.nil⟩
    have hxy : x ≠ y := hn (x,y) List.mem_cons_self
    have he := hc _ (probe_skew x y)
    rw [along_probe,List.count_cons_self,List.count_cons_of_ne
      (show (x,y) ≠ (y,x) by simp [hxy])] at he
    have hm : (y,x) ∈ l := List.count_pos_iff.mp (by omega)
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hm
    have hp : ((x,y) :: (a ++ (y,x) :: b)).Perm ((x,y) :: (y,x) :: (a ++ b)) :=
      .cons _ List.perm_middle
    have hl : (a ++ b).length < n := by
      simp only [List.length_cons,List.length_append] at len ⊢
      omega
    have hn' (e : V × V) (h : e ∈ a ++ b) : e.1 ≠ e.2 :=
      hn e (hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
    have hc' (f : V → V → Int) (hf : Skew f) : along f (a ++ b) = 0 := by
      have h := hc f hf
      rw [along_perm f hp,along,along] at h
      dsimp at h
      have := hf x y
      omega
    obtain ⟨reps,perm⟩ := ih _ hl _ rfl hn' hc'
    exact ⟨(x,y) :: reps,hp.trans (.cons _ (.cons _ perm))⟩

theorem LegalChain.no_loops {L : Chain V} (h : LegalChain G L) :
    ∀ e ∈ expanded L, e.1 ≠ e.2 := by
  intro e he
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp he
  obtain ⟨s,hs,hes⟩ := List.mem_flatten.mp hm
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs
  have adj := (h a ha).2.2.1
  split at hes
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hes
    exact (Graph.distinct (adj r (List.mem_reverse.mp hr))).symm
  · exact Graph.distinct (adj e hes)

section
variable [DecidableEq V]

theorem balanced_iff_paired {L : Chain V} (h : LegalChain G L) :
    Balanced L ↔ Paired (expanded L) := by
  rw [balanced_iff]
  constructor
  · intro hb
    exact paired_of_cancel _ h.no_loops (fun f hf => (along_expanded _ f hf).trans (hb f hf))
  · intro hp f hf
    exact (along_expanded _ f hf).symm.trans (hp.cancel f hf)

/-- The construction of the paper, where the corners already have their final names.
Adjacencies that are not prescribed are free. -/
def Gluing (H : Graph V) : Prop :=
  ∃ L : Chain V, (∀ a ∈ L, a.1.Legal H ∧ a.2 ≠ 0) ∧ Paired (expanded L) ∧
    ¬ EqualPartition (weights L) ∧ ∀ x, Used L x

theorem family_iff_gluing (H : Graph V) : Family H ↔ Gluing H := by
  constructor
  · rintro ⟨L,h,hc⟩
    have hl : LegalChain H L := fun a ha => (h.valid a ha).1
    exact ⟨L,h.valid,(balanced_iff_paired hl).mp h.balance,h.obstruction,hc⟩
  · rintro ⟨L,hv,hp,hn,hc⟩
    have hl : LegalChain H L := fun a ha => (hv a ha).1
    exact ⟨L,⟨hv,(balanced_iff_paired hl).mpr hp,hn⟩,hc⟩

/-- The characterization stated with pairs of opposite sides. -/
theorem up0511 (G : Graph V) (vs : List V) (hall : ∀ x, x ∈ vs) :
    WordRepresentable G ↔
      ∀ {W : Type} [DecidableEq W] (H : Graph W), Gluing H → Induced H G → False := by
  rw [characterization G vs hall]
  exact ⟨fun h _ _ H hg => h H ((family_iff_gluing H).mpr hg),
         fun h _ _ H hf => h H ((family_iff_gluing H).mp hf)⟩

end

/-- The same for graphs on n numbered vertices. -/
theorem finite_gluing_iff {n : Nat} (G : Graph (Fin n)) :
    WordRepresentable G ↔
      ∀ {W : Type} [DecidableEq W] (H : Graph W), Gluing H → Induced H G → False :=
  up0511 G (List.ofFn (fun x : Fin n => x)) (fun x => List.mem_ofFn.mpr ⟨x,rfl⟩)

end UP0511
