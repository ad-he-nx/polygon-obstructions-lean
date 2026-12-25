module

public import UP0511.Words

@[expose] public section

/-! # Polygon imbalances (paper, §2)

Cut the perimeter at two distinct corners x and y. For a non-triangle we
choose a missing diagonal xy. This only changes where we start reading the
perimeter. On each arc, twice the change in prefix counts differs from the
signed sum by at most the length of the arc. Intersect the two resulting
intervals. A width below four would force x and y to alternate.
-/
namespace UP0511

variable {V : Type}

/-- Consecutive directed sides, with the two endpoints supplied separately. -/
def route (x : V) : List V → V → List (V × V)
  | [], y => [(x,y)]
  | a :: xs, y => (x,a) :: route a xs y

structure Polygon (V : Type) where
  x : V
  outMid : List V
  y : V
  backMid : List V
  deriving Repr, DecidableEq

namespace Polygon
def vertices (p : Polygon V) : List V := p.x :: (p.outMid ++ p.y :: p.backMid)
def sides (p : Polygon V) : List (V × V) :=
  route p.x p.outMid p.y ++ route p.y p.backMid p.x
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

instance [DecidableEq V] (G : Graph V) (p : Polygon V) : Decidable (p.Legal G) := by
  unfold Legal
  infer_instance

theorem Legal.distinct {G : Graph V} {p : Polygon V} (hp : p.Legal G) : p.x ≠ p.y := by
  have hn := (List.nodup_cons.mp hp.2.1).1
  intro h
  exact hn (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl h))))

end Polygon

/-- Evaluate a list of sides on an integer edge labelling. -/
def along (f : V → V → Int) : List (V × V) → Int
  | [] => 0
  | e :: es => f e.1 e.2 + along f es

theorem along_append (f : V → V → Int) (a b : List (V × V)) :
    along f (a ++ b) = along f a + along f b := by
  induction a with
  | nil => simp [along]
  | cons e es ih => simp only [List.cons_append, along, ih, Int.add_assoc]

def Skew (f : V → V → Int) : Prop := ∀ x y, f x y = -f y x

/-- The arithmetic progression -r, -r+2, ..., r. -/
def InDomain (r : Nat) (z : Int) : Prop :=
  z.natAbs ≤ r ∧ z % 2 = (r : Int) % 2

def Polygon.imbalance (p : Polygon V) (f : V → V → Int) : Int := along f p.sides

namespace Profile
variable {G : Graph V} (d : Profile G)

open Classical in
noncomputable def sign (x y : V) : Int :=
  (if Leads d.c x y then 1 else 0) - (if Leads d.c y x then 1 else 0)

theorem skew : Skew d.sign := by
  intro x y
  unfold sign
  omega

def gap (i : d.S) (x y : V) : Int := (d.c i x : Int) - d.c i y

theorem step {x y : V} (he : G.adj x y = true) :
    (d.sign x y = 1 ∧ Leads d.c x y) ∨ (d.sign x y = -1 ∧ Leads d.c y x) := by
  have hn : x ≠ y := by
    intro h
    subst y
    simp [G.loopless] at he
  have excl : ¬ (Leads d.c x y ∧ Leads d.c y x) := by
    rintro ⟨a,b⟩
    obtain ⟨i,hi⟩ := d.sep x y hn
    exact hi (Nat.le_antisymm (b i).1 (a i).1)
  rcases (d.edge x y hn).mp he with a | b
  · have hb : ¬ Leads d.c y x := fun b => excl ⟨a,b⟩
    exact Or.inl ⟨by simp [sign,a,hb],a⟩
  · have ha : ¬ Leads d.c x y := fun a => excl ⟨a,b⟩
    exact Or.inr ⟨by simp [sign,b,ha],b⟩

/-- Edgewise inequalities telescope along an arc. -/
theorem arc (x : V) (m : List V) (y : V)
    (he : ∀ e ∈ route x m y, G.adj e.1 e.2 = true) :
    let s := along d.sign (route x m y);
    let k : Int := (m.length : Int) + 1;
    -k ≤ s ∧ s ≤ k ∧ s % 2 = k % 2 ∧
    ∀ i, s - k ≤ 2 * d.gap i x y ∧ 2 * d.gap i x y ≤ s + k := by
  induction m generalizing x with
  | nil =>
    simp only [route, along, List.length_nil, Int.ofNat_zero, Int.zero_add, Int.add_zero]
    rcases d.step (x := x) (y := y) (he (x,y) (by simp [route])) with ⟨h,a⟩ | ⟨h,a⟩
    all_goals
      refine ⟨by omega, by omega, by omega, ?_⟩
      intro i
      have := a i
      unfold gap
      omega
  | cons z zs ih =>
    have hz := d.step (x := x) (y := z) (he (x,z) (by simp [route]))
    obtain ⟨hl,hu,hp,hg⟩ := ih z (fun e h => he e (List.mem_cons_of_mem _ h))
    simp only [route, along, List.length_cons, Int.natCast_add, Int.natCast_one]
    rcases hz with ⟨h,a⟩ | ⟨h,a⟩
    all_goals
      refine ⟨by omega, by omega, by omega, ?_⟩
      intro i
      have hi := hg i
      have := a i
      unfold gap at hi ⊢
      omega

/-- The two relevant lower bounds on the width of an interval containing
all doubled gaps as well as zero. -/
private theorem width (x y : V) (hn : x ≠ y) (a b : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : ∀ i, -a ≤ 2 * d.gap i x y ∧ 2 * d.gap i x y ≤ b) :
    2 ≤ a + b ∧ (G.adj x y = false → 4 ≤ a + b) := by
  constructor
  · obtain ⟨i,h⟩ := d.sep x y hn
    have := hg i
    unfold gap at this
    omega
  · intro hm
    by_cases hw : 4 ≤ a + b
    · exact hw
    have he : G.adj x y = true := by
      apply (d.edge x y hn).mpr
      by_cases h : a < 2
      · left
        intro i
        have := hg i
        unfold gap at this
        omega
      · right
        intro i
        have := hg i
        unfold gap at this
        omega
    simp [hm] at he

/-- The polygon test for the forward direction, with the statement about parity. -/
theorem polygon_domain {p : Polygon V} (hp : p.Legal G) :
    InDomain p.radius (p.imbalance d.sign) := by
  obtain ⟨l₁,u₁,e₁,g₁⟩ := d.arc p.x p.outMid p.y
    (fun e h => hp.2.2.1 e (List.mem_append.mpr (Or.inl h)))
  obtain ⟨l₂,u₂,e₂,g₂⟩ := d.arc p.y p.backMid p.x
    (fun e h => hp.2.2.1 e (List.mem_append.mpr (Or.inr h)))
  let s := along d.sign (route p.x p.outMid p.y)
  let t := along d.sign (route p.y p.backMid p.x)
  let m := (p.outMid.length : Int) + 1
  let n := (p.backMid.length : Int) + 1
  have upper := d.width p.x p.y hp.distinct (m - s) (n - t)
    (by omega) (by omega) (by
      intro i
      have a := g₁ i
      have b := g₂ i
      unfold gap at a b ⊢
      omega)
  have lower := d.width p.x p.y hp.distinct (n + t) (m + s)
    (by omega) (by omega) (by
      intro i
      have a := g₁ i
      have b := g₂ i
      unfold gap at a b ⊢
      omega)
  have len : (p.vertices.length : Int) = m + n := by
    simp only [Polygon.vertices, List.length_cons, List.length_append]
    omega
  unfold InDomain Polygon.radius Polygon.imbalance Polygon.sides
  rw [along_append]
  split
  · omega
  · have hmiss := (hp.2.2.2.resolve_left (by assumption)).1
    have := upper.2 hmiss
    have := lower.2 hmiss
    omega

end Profile
end UP0511
