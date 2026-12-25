module

public import UP0511.Polygons
public import UP0511.RealizeWord

@[expose] public section

/-! # Integer costs and directed walks

We use costs (1 + b)/2 on ordered edges. This amounts to reversing the
two arcs in the paper's convention. A potential satisfies h(x)-h(y) ≤ c(x,y).
The extra unit of round-trip cost at a missing edge will prevent alternation.
-/
namespace UP0511
variable {V : Type}

/-- Finite walks, including the empty walk, indexed by total integer cost. -/
inductive Travel (G : Graph V) (c : V → V → Int) : V → V → Int → Prop where
  | nil (x : V) : Travel G c x x 0
  | cons {x y z : V} {k : Int} (e : G.adj x y = true)
      (p : Travel G c y z k) : Travel G c x z (c x y + k)

namespace Travel
variable {G : Graph V} {c : V → V → Int} {x y z : V} {a b : Int}

theorem edge (e : G.adj x y = true) : Travel G c x y (c x y) := by
  simpa using (cons (c := c) e (nil y))

theorem append (p : Travel G c x y a) (q : Travel G c y z b) :
    Travel G c x z (a + b) := by
  induction p with
  | nil => simpa using q
  | cons e _ ih =>
    rw [Int.add_assoc]
    exact .cons e (ih q)

theorem back (p : Travel G c x y a) : ∃ k, Travel G c y x k := by
  induction p with
  | nil x => exact ⟨_,.nil x⟩
  | @cons x y z k e _ ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨_,hb.append (edge (by rwa [G.symm]))⟩

end Travel

/-- Two directed paths between distinct corners have combined cost at least
one, or at least two when their endpoints are not adjacent. -/
structure WalkBounds (G : Graph V) (c : V → V → Int) : Prop where
  opposite : ∀ x y, G.adj x y = true → c x y + c y x = 1
  roundTrip : ∀ {x y a b}, x ≠ y → Travel G c x y a → Travel G c y x b →
    1 ≤ a+b ∧ (G.adj x y = false → 2 ≤ a+b)

theorem WalkBounds.closed {G : Graph V} {c : V → V → Int} (hc : WalkBounds G c)
    {x : V} {a : Int} (p : Travel G c x x a) : 0 ≤ a := by
  cases p with
  | nil => omega
  | @cons _ y _ k e q =>
    have hn : x ≠ y := by
      intro he
      subst y
      simp [G.loopless] at e
    have := (hc.roundTrip hn (.edge e) q).1
    omega

namespace Profile
variable {G : Graph V} (d : Profile G)

noncomputable def cost (x y : V) : Int := (1 + d.sign x y) / 2

theorem travel_gap {x y a} (p : Travel G d.cost x y a) :
    0 ≤ a ∧ ∀ i, d.gap i x y ≤ a := by
  induction p with
  | nil => simp [gap]
  | @cons x y z k e _ ih =>
    obtain ⟨hk,hi⟩ := ih
    rcases d.step e with ⟨hs,ha⟩ | ⟨hs,ha⟩
    all_goals
      unfold cost
      refine ⟨by omega,?_⟩
      intro i
      have := ha i
      have h := hi i
      unfold gap at h ⊢
      omega

theorem walkBounds : WalkBounds G d.cost := by
  constructor
  · intro x y he
    unfold cost
    have := d.skew x y
    rcases d.step he with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  · intro x y a b hn p q
    obtain ⟨ha,hp⟩ := d.travel_gap p
    obtain ⟨hb,hq⟩ := d.travel_gap q
    constructor
    · obtain ⟨i,hi⟩ := d.sep x y hn
      have u := hp i
      have v := hq i
      unfold gap at u v
      omega
    · intro he
      by_cases hw : 2 ≤ a + b
      · exact hw
      have hadj : G.adj x y = true := by
        apply (d.edge x y hn).mpr
        by_cases h : a = 0
        · right
          intro i
          have u := hp i
          have v := hq i
          unfold gap at u v
          omega
        · left
          intro i
          have u := hp i
          have v := hq i
          unfold gap at u v
          omega
      simp [he] at hadj
end Profile
end UP0511
