module

public import UP0511.Bound.Deletion

@[expose] public section

/-! # Isomorphism and a distinguishing invariant

For graphs of the same finite order, an induced embedding is bijective.
We prove this directly and use it to transport sums, representability
and induced minimality. The numerical invariant below does not separate all
graphs. For each list in the census it is checked that its values are
strictly increasing, and so it separates the graphs in the list.
-/
namespace UP0511.Census
open Search
variable {n m : Nat} {G H K : Graph (Fin n)}

def Iso (G H : Graph (Fin n)) : Prop := Nonempty (Induced G H)

theorem nodup_nums (n : Nat) : (numbers n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj h
  simp only [numbers,List.getElem_ofFn]
  intro eq
  have : i = j := congrArg Fin.val eq
  omega

theorem image_nodup (f : Fin n → Fin n) (inj : ∀ ⦃x y⦄, f x = f y → x = y) :
    ((numbers n).map f).Nodup :=
  List.pairwise_map.mpr ((nodup_nums n).imp fun hn e => hn (inj e))

theorem onto (e : Induced G H) (y : Fin n) : ∃ x, e.f x = y := by
  apply Classical.byContradiction
  intro hn
  have h : (y :: (numbers n).map e.f).Nodup := List.nodup_cons.mpr
    ⟨fun hm => hn (by obtain ⟨x,_,hx⟩ := List.mem_map.mp hm; exact ⟨_,hx⟩),
     image_nodup _ e.inj⟩
  have := length_le_cover _ (numbers n) h (fun x _ => mem_numbers x)
  simp at this
  omega

theorem Iso.refl (G : Graph (Fin n)) : Iso G G := ⟨⟨id,fun _ _ h => h,fun _ _ => rfl⟩⟩

theorem Iso.symm (h : Iso G H) : Iso H G := by
  obtain ⟨e⟩ := h
  let f (y : Fin n) := Classical.choose (onto e y)
  have he (y) : e.f (f y) = y := Classical.choose_spec (onto e y)
  refine ⟨⟨f,fun x y h => (he x).symm.trans ((congrArg e.f h).trans (he y)),?_⟩⟩
  intro x y
  rw [e.adj,he,he]

def comp {V U W : Type} {A : Graph V} {B : Graph U} {C : Graph W}
    (e : Induced A B) (d : Induced B C) : Induced A C :=
  ⟨fun x => d.f (e.f x),fun _ _ h => e.inj (d.inj h),
    fun x y => (e.adj x y).trans (d.adj _ _)⟩

theorem Iso.trans (h : Iso G H) (k : Iso H K) : Iso G K := by
  obtain ⟨e⟩ := h
  obtain ⟨d⟩ := k
  exact ⟨comp e d⟩

theorem restrictWord {V : Type} [DecidableEq V] {A : Graph V}
    (e : Induced A G) (h : WordRepresentable G) : WordRepresentable A := by
  obtain ⟨vs,_,hv⟩ := cover_induced e
  apply (characterization A vs hv).mpr
  exact fun B hf d => (theorem1 G).mp h _ hf (comp d e)

theorem Iso.word (h : Iso G H) : WordRepresentable G ↔ WordRepresentable H :=
  ⟨fun hw => restrictWord (Classical.choice h.symm) hw,
   fun hw => restrictWord (Classical.choice h) hw⟩

theorem Iso.minimal (h : Iso G H) (hm : Minimal G) : Minimal H := by
  refine ⟨fun w => hm.1 (h.word.mpr w),?_⟩
  obtain ⟨e⟩ := h.symm
  rintro V inst A d ⟨x,hx⟩
  exact hm.2 A (comp d e) ⟨e.f x,fun y eq => hx y (e.inj eq)⟩

private theorem count_one {l : List (Fin n)} (hd : l.Nodup) {x : Fin n} (hx : x ∈ l) :
    l.count x = 1 := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    obtain ⟨hne,hd⟩ := List.nodup_cons.mp hd
    by_cases h : y = x
    · subst y
      rw [List.count_cons_self,List.count_eq_zero.mpr hne]
    · rw [List.count_cons_of_ne h]
      exact ih hd ((List.mem_cons.mp hx).resolve_left (Ne.symm h))

private theorem sum_perm {l r : List Nat} (h : l.Perm r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

def total (f : Fin n → Nat) := ((numbers n).map f).sum

theorem total_iso (e : Induced G H) (f g : Fin n → Nat)
    (h : ∀ x, f x = g (e.f x)) : total f = total g := by
  have hp : ((numbers n).map e.f).Perm (numbers n) := by
    apply List.perm_iff_count.mpr
    intro x
    obtain ⟨y,hy⟩ := onto e x
    rw [count_one (image_nodup _ e.inj) (List.mem_map.mpr ⟨y,mem_numbers y,hy⟩),
        count_one (nodup_nums _) (mem_numbers x)]
  unfold total
  have he : f = g ∘ e.f := funext h
  rw [he,← List.map_map]
  exact sum_perm (hp.map g)

def deg (G : Graph (Fin n)) (x : Fin n) :=
  total fun y => if G.adj x y then 1 else 0

def color (G : Graph (Fin n)) (x : Fin n) :=
  total fun y => if G.adj x y then
    8 ^ deg G y + 4194304 * (total fun z => if G.adj x z && G.adj y z then 1 else 0)
    else 0

/-- At each vertex combine the degrees of neighbours with the number of
ordered triangles through that vertex. Sum a shifted cube over the graph. -/
def signature (G : Graph (Fin n)) := total fun x => (color G x + 53)^3

theorem signature_eq (h : Iso G H) : signature G = signature H := by
  obtain ⟨e⟩ := h
  have hd (x) : deg G x = deg H (e.f x) := by
    apply total_iso e
    intro y
    rw [e.adj]
  have hc (x) : color G x = color H (e.f x) := by
    apply total_iso e
    intro y
    have hu : (total fun z => if G.adj x z && G.adj y z then 1 else 0) =
        (total fun z => if H.adj (e.f x) z && H.adj (e.f y) z then 1 else 0) := by
      apply total_iso e
      intro z
      rw [e.adj,e.adj]
    rw [hu,hd,e.adj]
  apply total_iso e
  intro x
  rw [hc]

end UP0511.Census
