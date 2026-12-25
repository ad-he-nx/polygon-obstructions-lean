module

public import UP0511.Census.Enumeration

@[expose] public section

/-! # Check the three parts of an enumeration

Each positive row gives compressed prefix counts. Each minimal row is
transported from an explicit polygon certificate and its deletion data.
Each remaining negative row exhibits a smaller induced obstruction.
-/
namespace UP0511.Census
open Search
variable {n m : Nat}

def cnt (r i : Nat) := (r >>> (2*i)) &&& 3

def ahead (rs : List Nat) (i j : Nat) :=
  rs.all fun r => decide (cnt r j ≤ cnt r i) && decide (cnt r i ≤ cnt r j + 1)

def goodRows (n c : Nat) (rs : List Nat) :=
  every (fun j => every (fun i =>
    rs.any (fun r => cnt r i != cnt r j) &&
      (cell c i j == (ahead rs i j || ahead rs j i))) j) n

theorem goodRows_word {c : Nat} {rs : List Nat} (h : goodRows n c rs = true) :
    WordRepresentable (graph n c) := by
  let S := {r // r ∈ rs}
  let f (r : S) (x : Fin n) := cnt r.val x.val
  have ha (x y : Fin n) : ahead rs x.val y.val = true ↔ Leads f x y := by
    simp only [ahead,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun h r => h r.val r.property,fun h r hr => h ⟨r,hr⟩⟩
  have step (x y : Fin n) (lt : x.val < y.val) :
      (∃ r, f r x ≠ f r y) ∧
        ((graph n c).adj x y = true ↔ Leads f x y ∨ Leads f y x) := by
    have hi := every_ok (every_ok h _ y.isLt) _ lt
    rw [Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at hi
    obtain ⟨⟨r,hr,he⟩,ht⟩ := hi
    refine ⟨⟨⟨r,hr⟩,bne_iff_ne.mp he⟩,?_⟩
    simp only [graph,build,square,lt,if_true,ht,Bool.or_eq_true,ha]
  have both (x y : Fin n) (hn : x ≠ y) :
      (∃ r, f r x ≠ f r y) ∧
        ((graph n c).adj x y = true ↔ Leads f x y ∨ Leads f y x) := by
    by_cases hlt : x.val < y.val
    · exact step x y hlt
    obtain ⟨⟨r,hr⟩,he⟩ := step y x (by omega)
    exact ⟨⟨r,Ne.symm hr⟩,by rw [Graph.symm,he,or_comm]⟩
  exact (word_iff_profile _ (numbers n) mem_numbers).mpr
    ⟨⟨S,f,fun x y h => (both x y h).1,fun x y h => (both x y h).2⟩⟩

theorem positive {cs : List Nat} (rs : List (List Nat))
    (h : withRows (goodRows n) cs rs = true) :
    ∀ c ∈ cs, WordRepresentable (graph n c) := by
  intro c hc
  obtain ⟨r,hr⟩ := withRows_ok h c hc
  exact goodRows_word hr

def Larger (G : Graph (Fin n)) := ¬ WordRepresentable G ∧ ¬ Minimal G

theorem larger {b c w : Nat} (h : ¬ WordRepresentable (graph m b))
    (ht : isMap m n (cell b) (cell c) w = true)
    (x : Fin n) (hx : every (fun i => digit w i != x.val) m = true) :
    Larger (graph n c) := by
  obtain ⟨e,he⟩ := map_ok ht
  refine ⟨fun hw => h (restrictWord e hw),fun hm => h (hm.2 _ e ⟨x,?_⟩)⟩
  intro i hi
  exact bne_iff_ne.mp (every_ok hx _ i.isLt) ((he i).symm.trans (congrArg Fin.val hi))

/-- The extra recursion argument makes the merge reducible by the kernel.
Even if the fuel runs out, the result is still a permutation. -/
def weave : Nat → List Nat → List Nat → List Nat
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | k+1, x::l, y::r =>
    if x < y then x :: weave k l (y::r) else y :: weave k (x::l) r

theorem weave_perm (k : Nat) (l r : List Nat) : (weave k l r).Perm (l ++ r) := by
  induction k generalizing l r with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    cases l with
    | nil => cases r <;> simp [weave]
    | cons x l =>
      cases r with
      | nil => simp [weave]
      | cons y r =>
        rw [weave]
        split
        · exact .cons _ (ih _ _)
        · exact (List.Perm.cons _ (ih _ _)).trans List.perm_middle.symm

def keys (n : Nat) (cs : List Nat) := cs.map fun c => signature (graph n c)

theorem join_keys {a b x y : List Nat} (h : keys n a = x) (g : keys n b = y) :
    keys n (a ++ b) = x ++ y := by rw [← h,← g,keys,List.map_append]; rfl

theorem distinct_keys {a b c x y z : List Nat} (h : keys n a = x)
    (g : keys n b = y) (f : keys n c = z)
    (ht : increasing (weave 1100 x (weave 50 y z)) = true) :
    Distinct n (a ++ b ++ c) := by
  have hp := (weave_perm 1100 x (weave 50 y z)).trans
    ((List.Perm.refl x).append (weave_perm 50 y z))
  have hd : (keys n (a ++ b ++ c)).Nodup := by
    rw [List.append_assoc,join_keys h (join_keys g f)]
    exact hp.nodup ((increasing_ok ht).imp fun lt => Nat.ne_of_lt lt)
  exact (List.pairwise_map.mp hd).imp (fun hne hi => hne (signature_eq hi))

/-- One row of the table. There is a complete list of pairwise nonisomorphic graphs
that is divided into the three classes. -/
def Counts (n all excluded minimal : Nat) : Prop :=
  ∃ ps ms os : List (Graph (Fin n)),
    (ps ++ ms ++ os).length = all ∧ (ms ++ os).length = excluded ∧ ms.length = minimal ∧
    (∀ G : Graph (Fin n), ∃ H ∈ ps ++ ms ++ os, Iso G H) ∧
    (ps ++ ms ++ os).Pairwise (fun G H => ¬ Iso G H) ∧
    (∀ G ∈ ps, WordRepresentable G) ∧
    (∀ G ∈ ms, Minimal G) ∧ (∀ G ∈ os, Larger G)

theorem table {ps ms os : List Nat} {a e k : Nat}
    (hc : Covers n (ps ++ ms ++ os)) (hd : Distinct n (ps ++ ms ++ os))
    (hp : ∀ c ∈ ps, WordRepresentable (graph n c))
    (hm : ∀ c ∈ ms, Minimal (graph n c))
    (ho : ∀ c ∈ os, Larger (graph n c))
    (ha : (ps ++ ms ++ os).length = a) (he : (ms ++ os).length = e) (hk : ms.length = k) :
    Counts n a e k := by
  refine ⟨ps.map (graph n),ms.map (graph n),os.map (graph n),?_⟩
  rw [← List.map_append,← List.map_append,← List.map_append,List.length_map,
    List.length_map,List.length_map,List.pairwise_map]
  refine ⟨ha,he,hk,?_,hd,?_,?_,?_⟩
  · intro G
    obtain ⟨c,hc,hi⟩ := hc G
    exact ⟨_,List.mem_map_of_mem hc,hi⟩
  · exact List.forall_mem_map.mpr hp
  · exact List.forall_mem_map.mpr hm
  · exact List.forall_mem_map.mpr ho

end UP0511.Census
