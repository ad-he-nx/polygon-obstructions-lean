module

public import UP0511.Equations

@[expose] public section

/-! # Finiteness of the polygon tests

For this proof it is convenient to keep all presentations, including rotations
and reversals. The list is used only as a finite index set, not as an
efficient enumeration algorithm.
-/
namespace UP0511
variable {V : Type} [DecidableEq V]

theorem length_le_cover (l vs : List V) (hd : l.Nodup) (hs : ∀ x ∈ l, x ∈ vs) :
    l.length ≤ vs.length := by
  induction l generalizing vs with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hn,hd'⟩ := List.nodup_cons.mp hd
    have ha := hs a List.mem_cons_self
    have h := ih (vs.erase a) hd' (by
      intro x hx
      have hne : x ≠ a := fun e => hn (e ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hs x (List.mem_cons_of_mem _ hx)))
    rw [List.length_erase_of_mem ha] at h
    have := List.ne_nil_iff_length_pos.mp (List.ne_nil_of_mem ha)
    rw [List.length_cons]
    omega

def uniqueList : List V → List V
  | [] => []
  | a :: xs => let ys := uniqueList xs; if a ∈ ys then ys else a :: ys

theorem uniqueList_spec (l : List V) :
    (uniqueList l).Nodup ∧ ∀ x, x ∈ uniqueList l ↔ x ∈ l := by
  induction l with
  | nil => simp [uniqueList]
  | cons a xs ih =>
    rw [uniqueList]
    split
    · rename_i h
      refine ⟨ih.1,?_⟩
      intro x
      rw [List.mem_cons,← ih.2]
      exact ⟨Or.inr,fun h' => h'.elim (fun e => e.symm ▸ h) id⟩
    · rename_i h
      exact ⟨List.nodup_cons.mpr ⟨h,ih.1⟩,fun x => by simp only [List.mem_cons,ih.2]⟩

omit [DecidableEq V] in
private def words (vs : List V) : Nat → List (List V)
  | 0 => [[]]
  | k+1 => [] :: vs.flatMap (fun x => (words vs k).map (fun l => x :: l))

omit [DecidableEq V] in
private theorem mem_words (vs : List V) (hall : ∀ x, x ∈ vs) (k : Nat)
    (l : List V) (h : l.length ≤ k) : l ∈ words vs k := by
  induction k generalizing l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this,words]
  | succ k ih =>
    cases l with
    | nil => simp [words]
    | cons x l =>
      rw [words]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,hall x,
        List.mem_map.mpr ⟨l,ih _ (by simp at h; omega),rfl⟩⟩)

structure Catalogue (G : Graph V) (n : Nat) where
  ps : List (Polygon V)
  distinct : ps.Nodup
  exactList : ∀ p, p ∈ ps ↔ p.Legal G
  short : ∀ p ∈ ps, p.vertices.length ≤ n

theorem catalogue_exists (G : Graph V) (vs : List V) (hall : ∀ x, x ∈ vs) :
    Nonempty (Catalogue G vs.length) := by
  let ws := words vs vs.length
  let all : List (Polygon V) := vs.flatMap (fun x => vs.flatMap (fun y =>
    ws.flatMap (fun a => ws.map (fun b => ⟨x,a,y,b⟩))))
  let valid := all.filter (fun p => decide (p.Legal G))
  have hs (p : Polygon V) (h : p.Legal G) : p.vertices.length ≤ vs.length :=
    length_le_cover _ _ h.2.1 (fun x _ => hall x)
  obtain ⟨nd,hm⟩ := uniqueList_spec valid
  have he (p : Polygon V) : p ∈ uniqueList valid ↔ p.Legal G := by
    rw [hm]
    unfold valid
    rw [List.mem_filter,decide_eq_true_eq]
    constructor
    · exact And.right
    intro h
    have len := hs p h
    simp only [Polygon.vertices,List.length_cons,List.length_append] at len
    have ha : p.outMid ∈ ws := mem_words vs hall _ _ (by omega)
    have hb : p.backMid ∈ ws := mem_words vs hall _ _ (by omega)
    exact ⟨List.mem_flatMap.mpr ⟨p.x,hall _,List.mem_flatMap.mpr ⟨p.y,hall _,
      List.mem_flatMap.mpr ⟨p.outMid,ha,List.mem_map.mpr ⟨p.backMid,hb,rfl⟩⟩⟩⟩,h⟩
  exact ⟨⟨_,nd,he,fun p hp => hs p ((he p).mp hp)⟩⟩

end UP0511
