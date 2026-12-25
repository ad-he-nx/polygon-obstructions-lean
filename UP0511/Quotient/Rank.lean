module

public import UP0511.Quotient.Lift

@[expose] public section

/-! # Torsion and Corollary 5

Rank at most one means any two elements are integrally dependent.
A surjective integer map with torsion kernel identifies the quotient by
torsion with the infinite cyclic group. We construct the primitive map
from a nonzero lift by dividing by the least positive value in its image.
-/
namespace UP0511.Cycle
variable {n : Nat} {G : Graph (Fin n)}

def Torsion (x : A G) := ∃ k : Int, k ≠ 0 ∧ scale k x = zero G
def RankLEOne (G : Graph (Fin n)) :=
  ∀ x y : A G, ∃ k l : Int, (k ≠ 0 ∨ l ≠ 0) ∧ scale k x = scale l y
def Even (G : Graph (Fin n)) := ∀ x : A G, epsilon x = 0
def KillsTorsion (G : Graph (Fin n)) := ∀ x : A G, Torsion x → epsilon x = 0

structure Projection (p : Hom G) : Prop where
  onto : ∀ k : Int, ∃ x, p.f x = k
  kernel : ∀ x, p.f x = 0 ↔ Torsion x

def RankOne (G : Graph (Fin n)) := ∃ p : Hom G, Projection p

theorem Hom.kill (f : Hom G) {x : A G} (h : Torsion x) : f.f x = 0 := by
  obtain ⟨k,hk,hx⟩ := h
  have he := f.mul k x
  rw [hx,f.at_zero] at he
  exact (Int.mul_eq_zero.mp he.symm).resolve_left hk

theorem word_kills (w : WordRepresentable G) : KillsTorsion G := by
  obtain ⟨f,h,_⟩ := (lift_iff _).mp w
  intro x hx
  rw [← h,f.kill hx]
  rfl

theorem odd_torsion {x : A G} (ht : Torsion x) (h : epsilon x ≠ 0) :
    ¬ WordRepresentable G := fun w => h (word_kills w x ht)

theorem even_word (h : Even G) : WordRepresentable G := by
  let f : Hom G := ⟨fun _ => 0,fun _ _ => rfl,fun _ _ => (Int.mul_zero _).symm⟩
  exact (lift_iff _).mpr ⟨f,fun x => (h x).symm,fun _ _ => Nat.zero_le _⟩

private theorem least_positive (f : Hom G) (h : ∃ x, f.f x ≠ 0) :
    ∃ a, 0 < f.f a ∧ ∀ x, 0 < f.f x → f.f a ≤ f.f x := by
  obtain ⟨x,hx⟩ := h
  have pos : ∃ y, 0 < f.f y := by
    by_cases h : 0 < f.f x
    · exact ⟨x,h⟩
    exact ⟨scale (-1) x,by rw [f.mul]; omega⟩
  obtain ⟨y,hy⟩ := pos
  suffices ∀ b : Nat, ∀ u, 0 < f.f u → f.f u ≤ b →
      ∃ a, 0 < f.f a ∧ ∀ z, 0 < f.f z → f.f a ≤ f.f z from
    this (f.f y).toNat y hy (by omega)
  intro b
  induction b with
  | zero => intro u h h'; omega
  | succ b ih =>
    intro u h hu
    by_cases hn : ∃ v, 0 < f.f v ∧ f.f v < f.f u
    · obtain ⟨v,hv,hlt⟩ := hn
      exact ih v hv (by omega)
    exact ⟨u,h,fun z hz => by
      by_cases hl : f.f z < f.f u
      · exact False.elim (hn ⟨z,hz,hl⟩)
      omega⟩

theorem primitive (hr : RankLEOne G) (f : Hom G) (h : ∃ x, f.f x ≠ 0) :
    ∃ p : Hom G, Projection p := by
  obtain ⟨a,ha,hmin⟩ := least_positive f h
  let k := f.f a
  have hk : 0 < k := ha
  have hn : k ≠ 0 := by omega
  let q (x) := f.f x / k
  have val (x) : k * q x = f.f x := by
    let y := sub x (scale (q x) a)
    have hrem : f.f y = f.f x % k := by
      unfold y
      rw [f.diff,f.mul,Int.mul_comm]
      have he := Int.mul_ediv_add_emod (f.f x) k
      change f.f x - k * (f.f x / k) = _
      omega
    have hu := Int.emod_lt_of_pos (f.f x) hk
    have hl := Int.emod_nonneg (f.f x) hn
    have hz : f.f y = 0 := by
      by_cases h : 0 < f.f y
      · have : k ≤ f.f y := hmin _ h
        omega
      omega
    have := Int.mul_ediv_add_emod (f.f x) k
    unfold q
    omega
  let p : Hom G := {
    f := q
    plus := by
      intro x y
      apply Int.eq_of_mul_eq_mul_left hn
      rw [val,Int.mul_add,val,val,f.plus]
    mul := by
      intro l x
      apply Int.eq_of_mul_eq_mul_left hn
      rw [val,← Int.mul_assoc,Int.mul_comm k l,Int.mul_assoc,val,f.mul] }
  have one : p.f a = 1 := by
    apply Int.eq_of_mul_eq_mul_left hn
    rw [Int.mul_one]
    exact val a
  refine ⟨p,fun l => ⟨scale l a,by rw [p.mul,one,Int.mul_one]⟩,?_⟩
  intro x
  refine ⟨?_,fun h => p.kill h⟩
  intro hx
  obtain ⟨i,j,hij,he⟩ := hr x a
  have := congrArg p.f he
  rw [p.mul,p.mul,hx,one,Int.mul_zero,Int.mul_one] at this
  subst j
  exact ⟨i,hij.resolve_right (by simp),he.trans (scale_zero _)⟩

theorem factor {p : Hom G} (hp : Projection p) (f : Hom G)
    {a : A G} (ha : p.f a = 1) (x : A G) : f.f x = p.f x * f.f a := by
  have ht := (hp.kernel (sub x (scale (p.f x) a))).mp (by
    rw [p.diff,p.mul,ha,Int.mul_one,Int.sub_self])
  have := f.kill ht
  rw [f.diff,f.mul] at this
  omega

theorem projection_lifts {p : Hom G} (hp : Projection p)
    (ht : KillsTorsion G) (hn : ¬ Even G) : Lifts p := by
  obtain ⟨a,ha⟩ := hp.onto 1
  have fact (x : A G) : epsilon x = (p.f x * epsilon a) % 2 := by
    have hx := (hp.kernel (sub x (scale (p.f x) a))).mp (by
      rw [p.diff,p.mul,ha,Int.mul_one,Int.sub_self])
    have he := ht _ hx
    rw [sub,epsilon_add,epsilon_scale,epsilon_scale] at he
    have := epsilon_mod x
    omega
  have odd : epsilon a = 1 := by
    have := epsilon_mod a
    by_cases h : epsilon a = 0
    · exact False.elim (hn (fun x => by rw [fact,h,Int.mul_zero]; rfl))
    omega
  intro x
  rw [fact x,odd,Int.mul_one]

theorem projection_bound {p : Hom G} (hp : Projection p) (hn : ¬ Even G)
    (hw : WordRepresentable G) : Bounded p := by
  obtain ⟨f,hf,hb⟩ := (lift_iff _).mp hw
  obtain ⟨a,ha⟩ := hp.onto 1
  have hodd : f.f a % 2 = 1 := by
    rw [hf,← projection_lifts hp (word_kills hw) hn a,ha]; rfl
  have hpos : 1 ≤ (f.f a).natAbs := by omega
  intro q hq
  have h := hb q hq
  rw [factor hp f ha,Int.natAbs_mul] at h
  exact Nat.le_trans (by simpa using Nat.mul_le_mul_left ((p.f (polygon q hq)).natAbs) hpos) h

/-- Corollary 5. The bound is valid for either choice of sign of the
infinite cyclic quotient map. Existence is asserted separately. -/
theorem corollary5 (hr : RankLEOne G) :
    (Even G → WordRepresentable G) ∧
    (¬ Even G → (WordRepresentable G ↔ KillsTorsion G ∧ RankOne G ∧
      ∀ p : Hom G, Projection p → Bounded p)) := by
  refine ⟨even_word,?_⟩
  intro hn
  constructor
  · intro hw
    obtain ⟨f,hf,_⟩ := (lift_iff _).mp hw
    have h : ∃ x, f.f x ≠ 0 := by
      apply Classical.byContradiction
      intro hz
      apply hn
      intro x
      have hh : f.f x = 0 := Classical.byContradiction (fun h => hz ⟨x,h⟩)
      rw [← hf,hh]; rfl
    exact ⟨word_kills hw,primitive hr f h,fun _ hp => projection_bound hp hn hw⟩
  · rintro ⟨ht,⟨p,hp⟩,hb⟩
    exact (lift_iff _).mpr ⟨p,projection_lifts hp ht hn,hb p hp⟩

end UP0511.Cycle
