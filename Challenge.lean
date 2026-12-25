module

public import Std

/-! # Induced gluings of polygons

A gluing is described on the final vertex set. Opposite sides are paired
with multiplicity. Distinct polygons may share vertices, and unused edges
are unrestricted except for the chord conditions in each polygon.
-/

@[expose] public section

namespace UP0511

variable {V U : Type}

/-- Undirected simple graph with decidable adjacency. -/
structure Graph (V : Type) where
  adj : V → V → Bool
  symm : ∀ x y, adj x y = adj y x
  loopless : ∀ x, adj x x = false

/-- An induced copy preserves both the edges and the missing edges. -/
structure Induced (H : Graph V) (G : Graph U) where
  f : V → U
  inj : ∀ ⦃x y⦄, f x = f y → x = y
  adj : ∀ x y, H.adj x y = G.adj (f x) (f y)

/-- Every successive letter must equal the currently expected one. -/
def Starts (x y : V) : List V → Prop
  | [] => True
  | a :: w => a = x ∧ Starts y x w

section Words
variable [DecidableEq V]

/-- Keep only the occurrences of x and y. -/
def project (x y : V) (w : List V) : List V :=
  w.filter (fun a => a == x || a == y)

/-- The two letters alternate, starting with either one. -/
def Alternates (x y : V) (w : List V) : Prop :=
  Starts x y (project x y w) ∨ Starts y x (project y x w)

/-- Every vertex occurs, and precisely the adjacent pairs alternate. -/
def Represents (G : Graph V) (w : List V) : Prop :=
  (∀ x, x ∈ w) ∧ ∀ x y, x ≠ y → (G.adj x y = true ↔ Alternates x y w)

/-- Existence of a finite representing word. -/
def WordRepresentable (G : Graph V) : Prop := ∃ w, Represents G w

end Words

/-- Consecutive directed sides, with the two endpoints supplied separately. -/
def route (x : V) : List V → V → List (V × V)
  | [], y => [(x,y)]
  | a :: xs, y => (x,a) :: route a xs y

/-- A cyclic list cut at x and y into two directed paths. -/
structure Polygon (V : Type) where
  x : V
  outMid : List V
  y : V
  backMid : List V

namespace Polygon

/-- Vertices in cyclic order, without repeating the starting vertex. -/
def vertices (p : Polygon V) : List V := p.x :: (p.outMid ++ p.y :: p.backMid)

/-- Ordered sides of the two paths around the polygon. -/
def sides (p : Polygon V) : List (V × V) :=
  route p.x p.outMid p.y ++ route p.y p.backMid p.x

/-- Number of copies of the weight contributed to the partition problem. -/
def radius (p : Polygon V) : Nat :=
  if p.vertices.length = 3 then 1 else p.vertices.length - 4

/-- At four vertices the second diagonal is optional. At larger orders forbid
every chord. For the triangle the two cut points may be any distinct corners. -/
def Legal (G : Graph V) (p : Polygon V) : Prop :=
  3 ≤ p.vertices.length ∧ p.vertices.Nodup ∧
  (∀ e ∈ p.sides, G.adj e.1 e.2 = true) ∧
  (p.vertices.length = 3 ∨
    (G.adj p.x p.y = false ∧
      (p.vertices.length = 4 ∨
       ∀ a ∈ p.vertices, ∀ b ∈ p.vertices, G.adj a b = true →
         (a,b) ∈ p.sides ∨ (b,a) ∈ p.sides)))

end Polygon

/-- Assign all entries to two parts, accumulating the two sums. -/
inductive Split : List Nat → Nat → Nat → Prop where
  | nil : Split [] 0 0
  | left {w a b : Nat} {xs : List Nat} : Split xs a b → Split (w :: xs) (a + w) b
  | right {w a b : Nat} {xs : List Nat} : Split xs a b → Split (w :: xs) a (b + w)

/-- The entries can be split into two parts with equal sums. -/
def EqualPartition (xs : List Nat) : Prop := ∃ n, Split xs n n

/-- A finite list of polygons with signed multiplicities. -/
abbrev Chain (V : Type) := List (Polygon V × Int)

/-- Evaluate a signed list of polygons. Defining this fold first keeps the
pattern matcher shared with the weight list, as in the proof library. -/
def evalChain (t : Polygon V → Int) : Chain V → Int
  | [] => 0
  | (p,w) :: ps => w * t p + evalChain t ps

/-- List of positive weights for a chain with nonzero multiplicities. -/
def weights : Chain V → List Nat
  | [] => []
  | (p,w) :: ps => List.replicate p.radius w.natAbs ++ weights ps

/-- Traverse the polygon in reverse order and reverse every side. -/
def revSides (es : List (V × V)) := es.reverse.map Prod.swap

/-- Concatenate n copies of the list of sides. -/
def repeatedSides (es : List (V × V)) (n : Nat) := (List.replicate n es).flatten

/-- Expand a signed multiplicity, reversing the orientation for a negative sign. -/
def copies (p : Polygon V) (w : Int) : List (V × V) :=
  repeatedSides (if w < 0 then revSides p.sides else p.sides) w.natAbs

/-- All side occurrences, with their multiplicities. -/
def expanded (L : Chain V) : List (V × V) := L.flatMap (fun a => copies a.1 a.2)

/-- Every side occurrence belongs to a pair traversed in opposite directions. -/
def Paired (es : List (V × V)) : Prop :=
  ∃ reps : List (V × V), es.Perm (reps.flatMap (fun e => [e,e.swap]))

/-- The vertex occurs as a corner of at least one polygon. -/
def Used (L : Chain V) (x : V) : Prop := ∃ a ∈ L, x ∈ a.1.vertices

/-- The construction of the paper, where the corners already have their final names.
Adjacencies that are not prescribed are free. -/
def Gluing (H : Graph V) : Prop :=
  ∃ L : Chain V, (∀ a ∈ L, a.1.Legal H ∧ a.2 ≠ 0) ∧ Paired (expanded L) ∧
    ¬ EqualPartition (weights L) ∧ ∀ x, Used L x

/-- The bounds on the number, lengths and multiplicities of polygons. -/
def SizeBound (n : Nat) (L : Chain V) : Prop :=
  L.length ≤ 2^n ∧ ∀ a ∈ L,
    a.1.vertices.length ≤ n ∧ a.2.natAbs < (n^3 + 1)^(2^n)

/-- A gluing that uses all its vertices and meets the three bounds. The bounds are
required for the same chain whose sides are paired. -/
def BoundedGluing (n : Nat) {W : Type} (H : Graph W) : Prop :=
  ∃ L : Chain W, (∀ a ∈ L, a.1.Legal H ∧ a.2 ≠ 0) ∧ Paired (expanded L) ∧
    ¬ EqualPartition (weights L) ∧ (∀ x, Used L x) ∧ SizeBound n L

variable {n : Nat}

/-- Theorem 1 in full. The first equivalence holds for all n. The second
uses at most 2^n polygons, each of length at most n, with positive
multiplicities strictly below (n³+1)^(2^n). -/
theorem theorem1_full (G : Graph (Fin n)) :
    (WordRepresentable G ↔
      ∀ {W : Type} [DecidableEq W] (H : Graph W), Gluing H → Induced H G → False) ∧
    (3 ≤ n → (WordRepresentable G ↔
      ∀ {W : Type} [DecidableEq W] (H : Graph W), BoundedGluing n H → Induced H G → False)) := by
  sorry

end UP0511
