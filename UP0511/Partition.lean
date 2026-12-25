module

public import UP0511.Polygons

@[expose] public section

/-! # Equal sums and polygon domains

Each entry of a weight list is assigned independently to the left or right.
The computable test `possible` and the inductive split relation agree.
-/
namespace UP0511

/-- Assign all entries to two parts, accumulating the two sums. -/
inductive Split : List Nat → Nat → Nat → Prop where
  | nil : Split [] 0 0
  | left {w a b : Nat} {xs : List Nat} : Split xs a b → Split (w :: xs) (a + w) b
  | right {w a b : Nat} {xs : List Nat} : Split xs a b → Split (w :: xs) a (b + w)

def EqualPartition (xs : List Nat) : Prop := ∃ n, Split xs n n

/-- Can the signed sum of these weights equal z? -/
def possible : List Nat → Int → Bool
  | [], z => z == 0
  | n :: ns, z => possible ns (z - n) || possible ns (z + n)

theorem possible_iff (xs : List Nat) (z : Int) :
    possible xs z = true ↔ ∃ a b, Split xs a b ∧ (a : Int) - b = z := by
  induction xs generalizing z with
  | nil =>
    constructor
    · intro h
      simp only [possible, beq_iff_eq] at h
      exact ⟨0,0,.nil,by omega⟩
    · rintro ⟨a,b,h,hz⟩
      cases h
      simp only [possible, beq_iff_eq]; omega
  | cons n xs ih =>
    rw [possible, Bool.or_eq_true, ih, ih]
    constructor
    · rintro (⟨a,b,h,hz⟩ | ⟨a,b,h,hz⟩)
      · exact ⟨_,_,.left h, by omega⟩
      · exact ⟨_,_,.right h, by omega⟩
    · rintro ⟨a,b,h,hz⟩
      cases h with
      | left h => exact Or.inl ⟨_,_,h,by omega⟩
      | right h => exact Or.inr ⟨_,_,h,by omega⟩

theorem equalPartition_iff (xs : List Nat) :
    EqualPartition xs ↔ possible xs 0 = true := by
  rw [possible_iff]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,a,h,by omega⟩
  · rintro ⟨a,b,h,hz⟩
    have hab : a = b := by omega
    subst b
    exact ⟨a,h⟩

private theorem possible_cons (w : Int) (ns : List Nat) (z : Int) :
    possible (w.natAbs :: ns) z = true ↔
    possible ns (z - w) = true ∨ possible ns (z + w) = true := by
  rw [possible, Bool.or_eq_true]
  rcases Int.natAbs_eq w with h | h
  · rw [← h]
  · have a : z - w = z + (w.natAbs : Int) := by omega
    have b : z + w = z - (w.natAbs : Int) := by omega
    rw [a, b, or_comm]

/-- A packet of r equal entries gives exactly the r+1 choices in I_P.
Using |w| also handles reversing the polygon when w is negative. -/
theorem packet_iff (w : Int) (r : Nat) (ns : List Nat) (z : Int) :
    possible (List.replicate r w.natAbs ++ ns) z = true ↔
      ∃ t : Int, InDomain r t ∧ possible ns (z - w*t) = true := by
  induction r generalizing z with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    constructor
    · exact fun h => ⟨0,by unfold InDomain; omega,by simpa using h⟩
    · rintro ⟨t,ht,h⟩
      have : t = 0 := by unfold InDomain at ht; omega
      simpa [this] using h
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, possible_cons, ih, ih]
    constructor
    · rintro (⟨t,ht,h⟩ | ⟨t,ht,h⟩)
      · refine ⟨t+1, by unfold InDomain at *; omega, ?_⟩
        rwa [show z - w*(t+1) = z - w - w*t by rw [Int.mul_add, Int.mul_one]; omega]
      · refine ⟨t-1, by unfold InDomain at *; omega, ?_⟩
        rwa [show z - w*(t-1) = z + w - w*t by rw [Int.mul_sub, Int.mul_one]; omega]
    · rintro ⟨t,ht,h⟩
      by_cases hpos : 0 < t
      · left
        refine ⟨t-1, by unfold InDomain at *; omega, ?_⟩
        rwa [show z - w - w*(t-1) = z - w*t by rw [Int.mul_sub, Int.mul_one]; omega]
      · right
        refine ⟨t+1, by unfold InDomain at *; omega, ?_⟩
        rwa [show z + w - w*(t+1) = z - w*t by rw [Int.mul_add, Int.mul_one]; omega]

end UP0511
