module

public import UP0511.Words

@[expose] public section

/-! # Constructing a word from a separating family of count vectors

Given count vectors, we only need to visit one witness for each ordered pair
that fails the leading-letter test. Adding a constant makes the next vector
reachable from the current counts. The greedy step below preserves every
required alternation while adding a single letter.
-/
namespace UP0511

variable {V : Type}

/-- A finite nonempty subset of a strict partial order has a minimal element. -/
theorem minimal_in_list (R : V → V → Prop) (irr : ∀ a, ¬ R a a)
    (tr : ∀ a b c, R a b → R b c → R a c) (P : V → Prop) (vs : List V)
    (h : ∃ v ∈ vs, P v) :
    ∃ v, P v ∧ ∀ u ∈ vs, P u → ¬ R u v := by
  induction vs with
  | nil => simp at h
  | cons a vs ih =>
    by_cases hvs : ∃ v ∈ vs, P v
    · obtain ⟨v,hv,hm⟩ := ih hvs
      by_cases ha : P a ∧ R a v
      · refine ⟨a,ha.1,?_⟩
        intro u hu hp
        rcases List.mem_cons.mp hu with rfl | hu
        · exact irr _
        · exact fun hr => hm u hu hp (tr u a v hr ha.2)
      · refine ⟨v,hv,?_⟩
        intro u hu hp
        rcases List.mem_cons.mp hu with rfl | hu
        · exact fun hr => ha ⟨hp,hr⟩
        · exact hm u hu hp
    · obtain ⟨v,hv,hp⟩ := h
      have : v = a := (List.mem_cons.mp hv).resolve_right (fun h => hvs ⟨v,h,hp⟩)
      subst v
      refine ⟨a,hp,?_⟩
      intro u hu hpu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact irr _
      · exact False.elim (hvs ⟨u,hu,hpu⟩)

namespace Profile
variable {G : Graph V} (d : Profile G)

/-- Prefer the lowest current count. Break ties in favor of a vertex
with componentwise greater profile counts. -/
private def Before (b : V → Nat) (u v : V) : Prop :=
  b u < b v ∨ (b u = b v ∧ u ≠ v ∧ ∀ i, d.c i v ≤ d.c i u)

private theorem before_trans (b : V → Nat) (x y z : V) :
    d.Before b x y → d.Before b y z → d.Before b x z := by
  rintro (hxy | ⟨hxy,nxy,axy⟩) (hyz | ⟨hyz,nyz,ayz⟩)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · refine Or.inr ⟨hxy.trans hyz, ?_, fun i => Nat.le_trans (ayz i) (axy i)⟩
    intro he
    subst z
    obtain ⟨i,hi⟩ := d.sep x y nxy
    exact hi (Nat.le_antisymm (ayz i) (axy i))

/-- The count vector respects all the desired leading-letter relations. -/
def Valid (b : V → Nat) : Prop :=
  ∀ x y, x ≠ y → Leads d.c x y → b y ≤ b x ∧ b x ≤ b y + 1

variable [DecidableEq V]

def Safe (w : List V) : Prop :=
  ∀ x y, x ≠ y → Leads d.c x y → Ahead x y w

private theorem next (vs : List V) (hall : ∀ x, x ∈ vs) (t : V → Nat)
    (ht : d.Valid t) (w : List V) (hs : d.Safe w)
    (hne : ∃ v, w.count v < t v) :
    ∃ v, w.count v < t v ∧ d.Safe (w ++ [v]) := by
  let b := fun x => w.count x
  obtain ⟨u,hu⟩ := hne
  obtain ⟨v,hv,hm⟩ := minimal_in_list (d.Before b)
    (by intro a; simp [Before]) (d.before_trans b) (fun x => b x < t x) vs
    ⟨u,hall u,hu⟩
  refine ⟨v,hv,?_⟩
  intro x y hn hl p s hps
  have ha := hs x y hn hl
  have hpre : List.IsPrefix p (w ++ [v]) := ⟨s,hps.symm⟩
  rcases List.prefix_concat_iff.mp hpre with rfl | ⟨a,he⟩
  · have hb : b y ≤ b x ∧ b x ≤ b y + 1 := ha w [] (by simp)
    have h := ht x y hn hl
    by_cases hx : v = x
    · subst v
      have hy : ¬ b y < b x := fun hy =>
        hm y (hall y) (by omega) (Or.inl hy)
      simp only [List.count_append, List.count_cons_self, List.count_cons_of_ne hn,
        List.count_nil]
      unfold b at *
      omega
    by_cases hy : v = y
    · subst v
      have hxy : b x ≠ b y := fun hxy =>
        hm x (hall x) (by omega) (Or.inr ⟨hxy,hn,fun i => (hl i).1⟩)
      simp only [List.count_append, List.count_cons_self, List.count_cons_of_ne hn.symm,
        List.count_nil]
      unfold b at *
      omega
    · simp only [List.count_append, List.count_cons_of_ne hx, List.count_cons_of_ne hy,
        List.count_nil, Nat.add_zero]
      exact hb
  · exact ha p a he.symm

private def remaining (t : V → Nat) (w : List V) : List V → Nat
  | [] => 0
  | x :: xs => (t x - w.count x) + remaining t w xs

private theorem decrease (t : V → Nat) (w : List V) (v : V)
    (hv : w.count v < t v) (vs : List V) :
    remaining t (w ++ [v]) vs ≤ remaining t w vs ∧
    (v ∈ vs → remaining t (w ++ [v]) vs < remaining t w vs) := by
  induction vs with
  | nil => simp [remaining]
  | cons x xs ih =>
    simp only [remaining,List.count_append,List.mem_cons]
    by_cases hx : v = x
    · subst x
      simp only [List.count_cons_self,List.count_nil]
      omega
    · simp only [List.count_cons_of_ne hx,List.count_nil]
      exact ⟨by omega, fun h => by have := ih.2 (h.resolve_left hx); omega⟩

/-- Move from the current prefix to a componentwise larger valid target. -/
theorem extend (vs : List V) (hall : ∀ x, x ∈ vs) (t : V → Nat) (ht : d.Valid t)
    (w : List V) (hs : d.Safe w) (hle : ∀ x, w.count x ≤ t x) :
    ∃ w' : List V, List.IsPrefix w w' ∧ d.Safe w' ∧ ∀ x, w'.count x = t x := by
  suffices ∀ k : Nat, ∀ u : List V, d.Safe u → (∀ x, u.count x ≤ t x) →
      remaining t u vs ≤ k → ∃ w' : List V,
        List.IsPrefix u w' ∧ d.Safe w' ∧ ∀ x, w'.count x = t x from
    this _ w hs hle (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro u hu he hk
    refine ⟨u,List.prefix_rfl,hu,?_⟩
    intro x
    have := he x
    by_cases hx : u.count x < t x
    · have := (decrease t u x hx vs).2 (hall x)
      omega
    · omega
  | succ k ih =>
    intro u hu he hk
    by_cases hne : ∃ v, u.count v < t v
    · obtain ⟨v,hv,hv'⟩ := d.next vs hall t ht u hu hne
      have hle' : ∀ x, (u ++ [v]).count x ≤ t x := by
        intro x
        rw [List.count_append]
        by_cases hx : v = x
        · subst x
          simp [hv]
          omega
        · simp [List.count_cons_of_ne hx, he x]
      have hrem := (decrease t u v hv vs).2 (hall v)
      obtain ⟨w',hp,hs',he'⟩ := ih _ hv' hle' (by omega)
      exact ⟨w',(List.prefix_append _ _).trans hp,hs',he'⟩
    · exact ⟨u,List.prefix_rfl,hu,fun x =>
        Nat.le_antisymm (he x) (Nat.le_of_not_lt (fun h => hne ⟨x,h⟩))⟩

/-- Visit a counterexample to each unwanted ordering. Earlier witnesses
remain prefixes, and translating all counts by a constant preserves gaps. -/
private theorem visit (vs : List V) (hall : ∀ x, x ∈ vs) (pairs : List (V × V)) :
    ∃ w : List V, (∀ x, x ∈ w) ∧ d.Safe w ∧
      ∀ a ∈ pairs, Ahead a.1 a.2 w → Leads d.c a.1 a.2 := by
  induction pairs with
  | nil =>
    obtain ⟨w,_,hs,he⟩ := d.extend vs hall (fun _ => 1)
      (by intro x y _ _; simp) [] (by intro x y _ _; simp [Ahead]) (by simp)
    exact ⟨w,fun x => List.count_pos_iff.mp (by rw [he]; decide),hs,by simp⟩
  | cons a pairs ih =>
    obtain ⟨w,ha,hs,hpairs⟩ := ih
    by_cases hl : Leads d.c a.1 a.2
    · refine ⟨w,ha,hs,?_⟩
      intro b hb h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hl
      · exact hpairs b hb h
    · unfold Leads at hl
      obtain ⟨i,hi⟩ := Classical.not_forall.mp hl
      let t := fun x => d.c i x + w.length
      have ht : d.Valid t := by
        intro x y _ h
        have := h i
        unfold t
        omega
      obtain ⟨u,hp,hs',he⟩ := d.extend vs hall t ht w hs
        (fun x => Nat.le_trans List.count_le_length (Nat.le_add_left _ _))
      refine ⟨u,fun x => hp.mem (ha x),hs',?_⟩
      intro b hb h
      rcases List.mem_cons.mp hb with rfl | hb
      · have ht' := h u [] (by simp)
        rw [he, he] at ht'
        unfold t at ht'
        omega
      · apply hpairs b hb
        intro p s hps
        obtain ⟨q,hq⟩ := hp
        exact h p (s ++ q) (by rw [← hq,hps,List.append_assoc])

theorem word (vs : List V) (hall : ∀ x, x ∈ vs) (profile : Profile G) :
    WordRepresentable G := by
  let pairs := vs.flatMap (fun x => vs.map (fun y => (x,y)))
  have hp (x y : V) : (x,y) ∈ pairs :=
    List.mem_flatMap.mpr ⟨x,hall x,List.mem_map.mpr ⟨y,hall y,rfl⟩⟩
  obtain ⟨w,ha,hs,hp'⟩ := profile.visit vs hall pairs
  refine ⟨w,ha,?_⟩
  intro x y hn
  rw [profile.edge x y hn,Alternates,starts_iff_ahead hn,starts_iff_ahead hn.symm]
  exact ⟨Or.imp (hs x y hn) (hs y x hn.symm),
    Or.imp (hp' _ (hp x y)) (hp' _ (hp y x))⟩

end Profile

theorem word_iff_profile [DecidableEq V] (G : Graph V) (vs : List V)
    (hall : ∀ x, x ∈ vs) : WordRepresentable G ↔ Nonempty (Profile G) :=
  ⟨WordRepresentable.profile,fun ⟨d⟩ => d.word vs hall⟩

end UP0511
