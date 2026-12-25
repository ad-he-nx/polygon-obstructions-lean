module

public import UP0511.Walks

@[expose] public section

/-! # Extending integral potentials

Between two assigned endpoints we impose the inequality for every walk,
including walks through unassigned vertices. Concatenation then guarantees
that all lower bounds at a new vertex are below every upper bound. Reversal
ensures that if there is no upper bound, there is no lower bound either.
This handles disconnected graphs without adding a source.
-/
namespace UP0511
variable {V : Type}

/-- Attainment of a minimum for a nonempty lower-bounded set of integers. -/
private theorem leastInt (P : Int → Prop) (b : Int) (lower : ∀ a, P a → b ≤ a)
    (nonempty : ∃ a, P a) : ∃ a, P a ∧ ∀ k, P k → a ≤ k := by
  obtain ⟨a,ha⟩ := nonempty
  suffices ∀ n : Nat, ∀ v, P v → v - b ≤ n → ∃ a, P a ∧ ∀ k, P k → a ≤ k from
    this (a-b).toNat _ ha (by omega)
  intro n
  induction n with
  | zero =>
    intro v hv h
    exact ⟨v,hv,fun k hk => by have := lower k hk; omega⟩
  | succ n ih =>
    intro v hv h
    by_cases hsm : ∃ k, P k ∧ k < v
    · obtain ⟨k,hk,hkv⟩ := hsm
      exact ih _ hk (by omega)
    · exact ⟨v,hv,fun k hk => Int.le_of_not_gt (fun h => hsm ⟨k,hk,h⟩)⟩

def Fits (G : Graph V) (c : V → V → Int) (f : V → Int) (vs : List V) : Prop :=
  ∀ x ∈ vs, ∀ y ∈ vs, ∀ k, Travel G c x y k → f x - f y ≤ k

def Potential (G : Graph V) (c : V → V → Int) (f : V → Int) : Prop :=
  ∀ x y k, Travel G c x y k → f x - f y ≤ k

namespace WalkBounds
variable {G : Graph V} {c : V → V → Int} (hc : WalkBounds G c)

include hc

private theorem extend_one [DecidableEq V] (f : V → Int) (vs : List V)
    (hf : Fits G c f vs) (x : V) :
    ∃ g, Fits G c g (x :: vs) ∧ ∀ y ∈ vs, g y = f y := by
  by_cases hx : x ∈ vs
  · refine ⟨f,?_,fun _ _ => rfl⟩
    intro u hu v hv
    have sub : ∀ a ∈ x :: vs, a ∈ vs := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact hx
      · exact h
    exact hf u (sub _ hu) v (sub _ hv)
  let U := fun a : Int => ∃ y ∈ vs, ∃ k, Travel G c x y k ∧ a = f y + k
  let L := fun b : Int => ∃ y ∈ vs, ∃ k, Travel G c y x k ∧ b = f y - k
  have cmp (b : Int) (hb : L b) (a : Int) (ha : U a) : b ≤ a := by
    obtain ⟨u,hu,i,pi,rfl⟩ := hb
    obtain ⟨v,hv,j,pj,rfl⟩ := ha
    have := hf u hu v hv _ (pi.append pj)
    omega
  have mid : ∃ m : Int, (∀ b, L b → b ≤ m) ∧ (∀ a, U a → m ≤ a) := by
    by_cases hu : ∃ a, U a
    · obtain ⟨a,ha⟩ := hu
      obtain ⟨u,h,i,p,_⟩ := ha
      obtain ⟨j,q⟩ := p.back
      have hl : L (f u - j) := ⟨u,h,j,q,rfl⟩
      obtain ⟨m,hm,hm'⟩ := leastInt U _ (cmp _ hl) ⟨_,u,h,i,p,rfl⟩
      exact ⟨m,fun b hb => cmp _ hb _ hm,hm'⟩
    · refine ⟨0,?_,fun a ha => False.elim (hu ⟨a,ha⟩)⟩
      rintro b ⟨u,h,i,p,_⟩
      obtain ⟨j,q⟩ := p.back
      exact False.elim (hu ⟨_,u,h,j,q,rfl⟩)
  obtain ⟨m,ml,mu⟩ := mid
  let g := fun y => if y = x then m else f y
  have ge (y : V) (hy : y ∈ vs) : g y = f y := by
    have hn : y ≠ x := fun he => hx (he ▸ hy)
    simp [g,hn]
  have gx : g x = m := by simp [g]
  refine ⟨g,?_,ge⟩
  intro u hu v hv k p
  rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
  · have := hc.closed p
    omega
  · rw [gx,ge _ hv']
    have := mu _ ⟨_,hv',k,p,rfl⟩
    omega
  · rw [ge _ hu',gx]
    have := ml _ ⟨_,hu',k,p,rfl⟩
    omega
  · rw [ge _ hu',ge _ hv']
    exact hf _ hu' _ hv' k p

theorem extend [DecidableEq V] (allV : List V) (hall : ∀ x, x ∈ allV)
    (f : V → Int) (vs : List V) (hf : Fits G c f vs) :
    ∃ g, Potential G c g ∧ ∀ y ∈ vs, g y = f y := by
  have aux (xs : List V) (u : V → Int) (ys : List V) (hu : Fits G c u ys) :
      ∃ g, Fits G c g (xs ++ ys) ∧ ∀ y ∈ ys, g y = u y := by
    induction xs generalizing u ys with
    | nil => exact ⟨u,hu,fun _ _ => rfl⟩
    | cons x xs ih =>
      obtain ⟨v,hv,he⟩ := ih u ys hu
      obtain ⟨g,hg,hge⟩ := hc.extend_one v _ hv x
      exact ⟨g,hg,fun y hy => (hge y (List.mem_append.mpr (Or.inr hy))).trans (he y hy)⟩
  obtain ⟨g,hg,he⟩ := aux allV f vs hf
  exact ⟨g,fun x y => hg x (List.mem_append.mpr (Or.inl (hall x))) y
    (List.mem_append.mpr (Or.inl (hall y))),he⟩

theorem potential [DecidableEq V] (vs : List V) (hall : ∀ x, x ∈ vs) :
    ∃ f, Potential G c f := by
  obtain ⟨f,hf,_⟩ := hc.extend vs hall (fun _ => 0) [] (by simp [Fits])
  exact ⟨f,hf⟩

/-- Prescribe the difference at two vertices before extending. -/
theorem prescribe [DecidableEq V] (vs : List V) (hall : ∀ x, x ∈ vs) {x y : V}
    (hne : x ≠ y) (a : Int) (hu : ∀ k, Travel G c x y k → a ≤ k)
    (hl : ∀ k, Travel G c y x k → -a ≤ k) :
    ∃ f, Potential G c f ∧ f x - f y = a := by
  let t (v : V) := if v = x then a else 0
  have tx : t x = a := by simp [t]
  have ty : t y = 0 := by simp [t,hne.symm]
  have ht : Fits G c t [x,y] := by
    intro u hm v hn k p
    simp at hm hn
    rcases hm with rfl | rfl <;> rcases hn with rfl | rfl
    · have := hc.closed p
      omega
    · have := hu k p
      omega
    · have := hl k p
      omega
    · have := hc.closed p
      omega
  obtain ⟨f,hf,he⟩ := hc.extend vs hall t _ ht
  exact ⟨f,hf,by rw [he x (by simp),he y (by simp),tx,ty,Int.sub_zero]⟩

/-- Realize a gap of width δ at x,y. In separate components the choice is free. -/
theorem spread [DecidableEq V] (vs : List V) (hall : ∀ x, x ∈ vs)
    {x y : V} (hne : x ≠ y) (δ : Int) (hδ : 0 ≤ δ)
    (hr : ∀ a b, Travel G c x y a → Travel G c y x b → δ ≤ a + b) :
    ∃ f g, Potential G c f ∧ Potential G c g ∧
      g x - g y + δ ≤ f x - f y := by
  have bound : ∃ a : Int, (∀ k, Travel G c x y k → a ≤ k) ∧
      (∀ k, Travel G c y x k → δ - a ≤ k) := by
    by_cases hp : ∃ k, Travel G c x y k
    · obtain ⟨k,pk⟩ := hp
      obtain ⟨b,pb⟩ := pk.back
      obtain ⟨a,pa,ha⟩ := leastInt (Travel G c x y) (δ - b)
        (fun i pi => by have := hr i b pi pb; omega) ⟨k,pk⟩
      exact ⟨a,ha,fun j pj => by have := hr a j pa pj; omega⟩
    · refine ⟨0,fun k pk => False.elim (hp ⟨k,pk⟩),?_⟩
      intro k pk
      exact False.elim (hp pk.back)
  obtain ⟨a,ha,hb⟩ := bound
  obtain ⟨f,hf,ef⟩ := hc.prescribe vs hall hne a ha
    (fun k pk => by have := hb k pk; omega)
  obtain ⟨g,hg,eg⟩ := hc.prescribe vs hall hne (a-δ)
    (fun k pk => by have := ha k pk; omega) (fun k pk => by have := hb k pk; omega)
  exact ⟨f,g,hf,hg,by omega⟩
end WalkBounds
end UP0511
