module

public import UP0511.Equations

@[expose] public section

/-! # Compressing the compatibility equations (paper, §4)

The low digit of a zero evaluation must be divisible by the base.
Its strict absolute bound then forces that digit to vanish, even though
the coefficients and the evaluated digits may have either sign.
-/
namespace UP0511
variable {V : Type}

def combine (B : Nat) : List (Row V) → Row V
  | [] => fun _ => 0
  | r :: rs => fun p => r p + B * combine B rs p

theorem dot_combine_nil (B : Nat) (ps : List (Polygon V)) (t : Row V) :
    dot ps (combine B []) t = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [dot_cons, ih]; simp [combine]

theorem dot_combine_cons (B : Nat) (ps : List (Polygon V)) (r : Row V)
    (rs : List (Row V)) (t : Row V) :
    dot ps (combine B (r :: rs)) t = dot ps r t + B * dot ps (combine B rs) t := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [dot_cons, ih, dot_cons, dot_cons, combine, Int.add_mul, Int.mul_assoc, Int.mul_add]
    omega

theorem combine_zero (B : Nat) (ps : List (Polygon V)) (rows : List (Row V))
    (t : Row V) (h : ∀ r ∈ rows, dot ps r t = 0) : dot ps (combine B rows) t = 0 := by
  induction rows with
  | nil => exact dot_combine_nil _ _ _
  | cons r rs ih =>
    rw [dot_combine_cons, h r List.mem_cons_self,
      ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]
    simp

theorem combine_balanced [DecidableEq V] (B : Nat) (ps : List (Polygon V))
    (rows : List (Row V)) (h : ∀ r ∈ rows, Balanced (retain r ps)) :
    Balanced (retain (combine B rows) ps) := by
  intro x y
  exact combine_zero B ps rows (fun p => p.imbalance (probe x y))
    (fun r hr => h r hr x y)

/-- No signed digit with absolute value strictly below B can hide a nonzero
residual in the remaining equations. -/
theorem combine_zero_iff {B : Nat} (hB : 0 < B) (ps : List (Polygon V))
    (rows : List (Row V)) (t : Row V)
    (hd : ∀ r ∈ rows, (dot ps r t).natAbs < B) :
    dot ps (combine B rows) t = 0 ↔ ∀ r ∈ rows, dot ps r t = 0 := by
  refine ⟨?_,combine_zero B ps rows t⟩
  induction rows with
  | nil => simp
  | cons r rs ih =>
    rw [dot_combine_cons]
    intro h
    have div : (B : Int) ∣ dot ps r t :=
      ⟨-dot ps (combine B rs) t, by rw [Int.mul_neg]; omega⟩
    have head := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div
      (by rw [Int.natAbs_natCast]; exact hd r List.mem_cons_self)
    rw [head, Int.zero_add] at h
    have tail := (Int.mul_eq_zero.mp h).resolve_left (by omega)
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact head
    · exact ih (fun a ha => hd a (List.mem_cons_of_mem _ ha)) tail s hs

/-- A direct induction gives the strict weight bound, without division. -/
theorem combine_bound {B : Nat} (rows : List (Row V)) (p : Polygon V)
    (hd : ∀ r ∈ rows, (r p).natAbs < B) :
    (combine B rows p).natAbs < B ^ rows.length := by
  induction rows with
  | nil => simp [combine]
  | cons r rs ih =>
    have tail := ih (fun s hs => hd s (List.mem_cons_of_mem _ hs))
    have step := Nat.mul_le_mul_left B (Nat.succ_le_of_lt tail)
    rw [Nat.mul_succ] at step
    rw [combine, List.length_cons, Nat.pow_succ, Nat.mul_comm _ B]
    apply Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have := hd r List.mem_cons_self
    omega

def SizeBound (n : Nat) (L : Chain V) : Prop :=
  L.length ≤ 2^n ∧ ∀ a ∈ L,
    a.1.vertices.length ≤ n ∧ a.2.natAbs < (n^3 + 1)^(2^n)

/-- The polygons and the short relations of §3. The structure does not say whether
the relations have a common solution. -/
structure System [DecidableEq V] (G : Graph V) (n : Nat) where
  polygons : List (Polygon V)
  rows : List (Row V)
  distinct : polygons.Nodup
  numPolygons : polygons.length ≤ 2^n
  numRows : rows.length ≤ 2^n
  legal : ∀ p ∈ polygons, p.Legal G
  short : ∀ p ∈ polygons, p.vertices.length ≤ n
  boundary : ∀ r ∈ rows, Balanced (retain r polygons)
  small : ∀ r ∈ rows, mass r polygons ≤ (n-1)^2

namespace System
variable [DecidableEq V] {G : Graph V} {n : Nat} (S : System G n)

def Feasible : Prop :=
  ∃ t, Admissible S.polygons t ∧ ∀ r ∈ S.rows, dot S.polygons r t = 0

def obstructionChain : Chain V := retain (combine (n^3+1) S.rows) S.polygons

theorem necessary (h : WordRepresentable G) : S.Feasible :=
  equations_of_word h S.polygons S.rows S.legal S.boundary

private theorem sq_le (n : Nat) : (n-1)^2 ≤ n^2 := by
  rw [Nat.pow_two,Nat.pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem eval_small (t : Row V) (ht : Admissible S.polygons t) :
    ∀ r ∈ S.rows, (dot S.polygons r t).natAbs < n^3+1 := by
  intro r hr
  have ht' : ∀ p ∈ S.polygons, (t p).natAbs ≤ n := by
    intro p hp
    have h := (ht p hp).1
    have hl := S.short p hp
    unfold Polygon.radius at h
    split at h <;> omega
  have h := Nat.le_trans (dot_bound r t S.polygons n ht')
    (Nat.mul_le_mul_right n (Nat.le_trans (S.small r hr) (sq_le n)))
  rw [show n^3 = n^2*n from Nat.pow_succ _ _]
  omega

/-- If the relations have no admissible common solution, then the compressed
relation gives a certificate that meets the bounds of Theorem 1. -/
theorem compress (hn : 3 ≤ n) (h : ¬ S.Feasible) :
    Certificate G S.obstructionChain ∧ SizeBound n S.obstructionChain := by
  constructor
  · constructor
    · intro a ha
      obtain ⟨hp,_,hne⟩ := mem_retain ha
      exact ⟨S.legal _ hp,hne⟩
    · exact combine_balanced _ _ _ S.boundary
    · intro hpart
      obtain ⟨t,ht,he⟩ := decode _ _ _ S.distinct ((equalPartition_iff _).mp hpart)
      exact h ⟨t,ht,(combine_zero_iff (by omega) _ _ _ (S.eval_small t ht)).mp he⟩
  · refine ⟨Nat.le_trans (retain_length _ _) S.numPolygons, ?_⟩
    intro a ha
    obtain ⟨hp,he,_⟩ := mem_retain ha
    refine ⟨S.short _ hp,?_⟩
    rw [he]
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by omega) S.numRows)
    apply combine_bound
    intro r hr
    have h₁ := Nat.le_trans (coeff_le_mass r _ _ hp) (S.small r hr)
    have h₂ : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
    have := sq_le n
    omega

end System
end UP0511
