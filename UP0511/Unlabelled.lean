module

public import UP0511.Census.Iso

@[expose] public section

/-! # Corollary 4 up to graph isomorphism

Enumerate maps between finite vertex sets, decide isomorphism by an
induced embedding of equal-order graphs, and discard isomorphic copies.
The predicate used to find the minimal graphs is the bounded polygon test
with a test that every passing chain covers the vertices.
-/
namespace UP0511.Search
open Census
variable {n m : Nat}

def functions (n : Nat) : (k : Nat) → List (Fin k → Fin n)
  | 0 => [fun i => Fin.elim0 i]
  | k+1 => (numbers n).flatMap (fun x => (functions n k).map fun f =>
      Fin.cases (motive := fun _ => Fin n) x f)

theorem mem_functions (f : Fin m → Fin n) : f ∈ functions n m := by
  induction m with
  | zero =>
    rw [functions,List.mem_singleton]
    exact funext fun i => Fin.elim0 i
  | succ k ih =>
    rw [functions]
    refine List.mem_flatMap.mpr ⟨f 0,mem_numbers _,List.mem_map.mpr
      ⟨fun i => f i.succ,ih _,?_⟩⟩
    funext i
    induction i using Fin.cases <;> simp

def isIso (G H : Graph (Fin n)) :=
  (functions n n).any (fun f => decide (∀ x y,
    (f x = f y → x = y) ∧ G.adj x y = H.adj (f x) (f y)))

theorem isIso_iff (G H : Graph (Fin n)) : isIso G H = true ↔ Iso G H := by
  simp only [isIso,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨f,_,h⟩
    exact ⟨⟨f,fun x y => (h x y).1,fun x y => (h x y).2⟩⟩
  · rintro ⟨e⟩
    exact ⟨e.f,mem_functions _,fun x y => ⟨fun he => e.inj he,e.adj x y⟩⟩

def unlabel : List (Graph (Fin n)) → List (Graph (Fin n))
  | [] => []
  | g :: gs =>
    let us := unlabel gs
    if us.any (isIso g) then us else g :: us

theorem unlabel_spec (l : List (Graph (Fin n))) :
    (unlabel l).Pairwise (fun g h => ¬ Iso g h) ∧
    (∀ g ∈ unlabel l, g ∈ l) ∧ ∀ g ∈ l, ∃ h ∈ unlabel l, Iso g h := by
  induction l with
  | nil => simp [unlabel]
  | cons g l ih =>
    obtain ⟨hd,hs,hc⟩ := ih
    rw [unlabel]
    split
    · rename_i h
      simp only [List.any_eq_true,isIso_iff] at h
      exact ⟨hd,fun x hx => List.mem_cons_of_mem _ (hs _ hx),List.forall_mem_cons.mpr ⟨h,hc⟩⟩
    · rename_i h
      simp only [List.any_eq_true,isIso_iff] at h
      refine ⟨.cons (fun x hx he => h ⟨x,hx,he⟩) hd,
        List.forall_mem_cons.mpr ⟨List.mem_cons_self,fun x hx => List.mem_cons_of_mem _ (hs _ hx)⟩,
        List.forall_mem_cons.mpr ⟨⟨g,List.mem_cons_self,Iso.refl _⟩,?_⟩⟩
      intro x hx
      obtain ⟨y,hy,hi⟩ := hc x hx
      exact ⟨y,List.mem_cons_of_mem _ hy,hi⟩

def minimalClasses (n : Nat) := unlabel (minimalGraphs n)

theorem minimal_gluing {G : Graph (Fin n)} (h : Minimal G) : BoundedGluing n G := by
  obtain ⟨L,hc,hs⟩ := bounded_obstruction G h.1
  have hp := List.mem_filter.mpr (And.intro (mem_candidates hs) (check_iff.mpr hc))
  have hl : LegalChain G L := fun a ha => (hc.valid a ha).1
  exact ⟨L,hc.valid,(balanced_iff_paired hl).mp hc.balance,hc.obstruction,
    ((minimal_iff G).mp h).2 L hp,hs⟩

theorem corollary4 (n : Nat) :
    (minimalClasses n).Pairwise (fun g h => ¬ Iso g h) ∧
    (∀ G ∈ minimalClasses n, Minimal G ∧ BoundedGluing n G) ∧
    (∀ G : Graph (Fin n), Minimal G ↔ ∃ H ∈ minimalClasses n, Iso G H) := by
  obtain ⟨hd,hs,hc⟩ := unlabel_spec (minimalGraphs n)
  have ok (G) (h : G ∈ minimalClasses n) := ((minimalGraphs_spec n).2 G).mp (hs G h)
  refine ⟨hd,fun G h => ⟨ok G h,minimal_gluing (ok G h)⟩,?_⟩
  intro G
  constructor
  · intro hm
    exact hc G (((minimalGraphs_spec n).2 G).mpr hm)
  · rintro ⟨H,hH,hi⟩
    exact hi.symm.minimal (ok H hH)

theorem below_three (hn : n < 3) : minimalClasses n = [] := by
  apply Classical.byContradiction
  intro h
  obtain ⟨G,hG⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨L,hc,hs⟩ := bounded_obstruction G (((corollary4 n).2.1 G hG).1.1)
  cases L with
  | nil => exact hc.obstruction ⟨0,.nil⟩
  | cons a L =>
    have := (hc.valid a List.mem_cons_self).1.1
    have := (hs.2 a List.mem_cons_self).1
    omega

end UP0511.Search
