module

public import UP0511.Census.Iso

@[expose] public section

/-! # Small graph records and verified maps

Vertex j owns j bits starting at j(j−1)/2. A permutation witness packs
three bits per vertex. No bound on n is needed for soundness. A bad digit
or an insufficient number of bits simply cannot witness an embedding.
-/
namespace UP0511.Census
variable {n m : Nat}

def cell (c x y : Nat) := c.testBit (y * (y-1) / 2 + x)

def square (t : Nat → Nat → Bool) (x y : Nat) :=
  if x < y then t x y else if y < x then t y x else false

def build (n : Nat) (t : Nat → Nat → Bool) : Graph (Fin n) where
  adj x y := square t x.val y.val
  loopless x := by simp [square]
  symm x y := by unfold square; split <;> split <;> first | rfl | omega

def graph (n c : Nat) := build n (cell c)

def extend (n c s : Nat) :=
  build (n+1) (fun x y => if y == n then s.testBit x else cell c x y)

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => p k && every p k

theorem every_ok {p : Nat → Bool} (h : every p n = true) :
    ∀ x, x < n → p x = true := by
  induction n with
  | zero => intro x hx; omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    intro x hx
    by_cases he : x = n
    · exact he.symm ▸ h.1
    exact ih h.2 x (by omega)

def digit (w i : Nat) := (w >>> (3*i)) &&& 7

def isMap (m n : Nat) (a b : Nat → Nat → Bool) (w : Nat) :=
  every (fun j => decide (digit w j < n) &&
    every (fun i => (digit w i != digit w j) &&
      (a i j == square b (digit w i) (digit w j))) j) m

theorem map_ok {a b : Nat → Nat → Bool} {w : Nat}
    (h : isMap m n a b w = true) :
    ∃ e : Induced (build m a) (build n b), ∀ i, (e.f i).val = digit w i.val := by
  have hw (i : Fin m) := Bool.and_eq_true_iff.mp (every_ok h _ i.isLt)
  let f (i : Fin m) : Fin n := ⟨digit w i.val,of_decide_eq_true (hw i).1⟩
  have step (i j : Fin m) (lt : i.val < j.val) :
      f i ≠ f j ∧ (build m a).adj i j = (build n b).adj (f i) (f j) := by
    obtain ⟨hne,he⟩ := Bool.and_eq_true_iff.mp (every_ok (hw j).2 _ lt)
    refine ⟨fun eq => (bne_iff_ne.mp hne) (congrArg Fin.val eq),?_⟩
    change square a i.val j.val = square b (digit w i.val) (digit w j.val)
    exact (if_pos lt).trans (beq_iff_eq.mp he)
  refine ⟨⟨f,?_,?_⟩,fun i => rfl⟩
  · intro i j he
    rcases Nat.lt_trichotomy i.val j.val with h|h|h
    · exact False.elim ((step i j h).1 he)
    · exact Fin.ext h
    · exact False.elim ((step j i h).1 he.symm)
  · intro i j
    rcases Nat.lt_trichotomy i.val j.val with h|h|h
    · exact (step i j h).2
    · have he := Fin.ext h
      rw [he,Graph.loopless,Graph.loopless]
    · rw [Graph.symm,Graph.symm (build n b)]
      exact (step j i h).2

theorem code_iso {a b w : Nat} (h : isMap n n (cell a) (cell b) w = true) :
    Iso (graph n a) (graph n b) := by
  obtain ⟨e,_⟩ := map_ok h
  exact ⟨e⟩

private theorem bits (n : Nat) (p : Nat → Bool) :
    ∃ s < 2 ^ n, ∀ i < n, s.testBit i = p i := by
  induction n with
  | zero => exact ⟨0,by decide,by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨s,hs,h⟩ := ih
    have hh : 2^n < 2^(n+1) := by rw [Nat.pow_succ]; omega
    cases he : p n with
    | false =>
      refine ⟨s,Nat.lt_trans hs hh,?_⟩
      intro i hi
      by_cases hn : i = n
      · subst i; exact (Nat.testBit_lt_two_pow hs).trans he.symm
      exact h i (by omega)
    | true =>
      refine ⟨s ||| 2^n,Nat.or_lt_two_pow (Nat.lt_trans hs hh) hh,?_⟩
      intro i hi
      rw [Nat.testBit_or,Nat.testBit_two_pow]
      by_cases hn : n = i
      · subst i; simp [he]
      simp [hn,h i (by omega)]

def initial (G : Graph (Fin (n+1))) : Graph (Fin n) :=
  ⟨fun i j => G.adj i.castSucc j.castSucc,fun _ _ => G.symm _ _,fun _ => G.loopless _⟩

theorem lift_vertex (G : Graph (Fin (n+1))) (c : Nat)
    (e : Induced (graph n c) (initial G)) :
    ∃ s < 2^n, Iso (extend n c s) G := by
  let f : Fin (n+1) → Fin (n+1) :=
    Fin.lastCases (motive := fun _ => Fin (n+1)) (Fin.last n) (fun i => (e.f i).castSucc)
  obtain ⟨s,hs,h⟩ := bits n (fun i =>
    if hi : i < n then G.adj (e.f ⟨i,hi⟩).castSucc (Fin.last n) else false)
  have old (i : Fin n) : f i.castSucc = (e.f i).castSucc := Fin.lastCases_castSucc _
  have last : f (Fin.last n) = Fin.last n := Fin.lastCases_last
  have neq (i : Fin n) : (e.f i).castSucc ≠ Fin.last n := by
    intro hh
    have he := congrArg Fin.val hh
    change (e.f i).val = n at he
    omega
  have cross (i : Fin n) :
      (extend n c s).adj i.castSucc (Fin.last n) = G.adj (f i.castSucc) (f (Fin.last n)) := by
    rw [old,last]
    simp [extend,build,square,i.isLt,h i.val i.isLt]
  refine ⟨s,hs,⟨⟨f,?_,?_⟩⟩⟩
  · intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact fun _ => rfl
    · rw [last,old]
      exact fun he => False.elim (neq _ he.symm)
    · rw [last,old]
      exact fun he => False.elim (neq _ he)
    · rw [old,old]
      intro he
      exact congrArg Fin.castSucc (e.inj (Fin.ext (congrArg (@Fin.val (n+1)) he)))
  · intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · rw [Graph.loopless,Graph.loopless]
    · rw [Graph.symm,Graph.symm G]
      exact cross _
    · exact cross _
    · rename_i i j
      rw [old,old]
      have he := e.adj i j
      simp only [initial,graph,build,square] at he
      simpa [extend,build,square,Nat.ne_of_lt i.isLt,Nat.ne_of_lt j.isLt] using he

end UP0511.Census
