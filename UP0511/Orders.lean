module

public import UP0511.Imbalances
public import UP0511.Unlabelled

@[expose] public section

/-! # Vertex orders and the comparison in the finite verification

Every semitransitive orientation has a topological ordering. The two
existence tests in the paper agree at every finite order.
-/
namespace UP0511
open Bound Search
variable {V : Type} {n : Nat}

theorem linear_extension [DecidableEq V] (R : V → V → Prop) (hi : ∀ a, ¬ R a a)
    (ht : ∀ a b c, R a b → R b c → R a c) (l : List V) :
    ∃ f : V → Nat, (∀ a ∈ l, f a < l.length) ∧
      (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) ∧
      ∀ a ∈ l, ∀ b ∈ l, R a b → f a < f b := by
  suffices ∀ k : Nat, ∀ l : List V, l.length ≤ k →
      ∃ f : V → Nat, (∀ a ∈ l, f a < l.length) ∧
        (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) ∧
        ∀ a ∈ l, ∀ b ∈ l, R a b → f a < f b from this _ l (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro l hl
    have := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    exact ⟨fun _ => 0,by simp⟩
  | succ k ih =>
    intro l hl
    by_cases h : l = []
    · subst l; exact ⟨fun _ => 0,by simp⟩
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨u,hu,hm⟩ := minimal_in_list R hi ht (fun x => x ∈ l) l ⟨a,ha,ha⟩
    have hlen := List.length_erase_of_mem hu
    obtain ⟨f,hf,hj,hr⟩ := ih (l.erase u) (by omega)
    have mem {x} (hx : x ∈ l) (hne : x ≠ u) := (List.mem_erase_of_ne hne).mpr hx
    refine ⟨fun x => if x = u then 0 else f x + 1,?_,?_,?_⟩
    all_goals dsimp only
    · intro x hx
      have := List.length_pos_of_mem hx
      split
      · omega
      · rename_i hn; have := hf _ (mem hx hn); omega
    · intro x hx y hy
      by_cases hxu : x = u
      · subst x
        rw [if_pos rfl]
        split
        · intro _; exact (by assumption : y = u).symm
        · omega
      by_cases hyu : y = u
      · rw [if_neg hxu,if_pos hyu]; omega
      rw [if_neg hxu,if_neg hyu]
      exact fun he => hj _ (mem hx hxu) _ (mem hy hyu) (Nat.add_right_cancel he)
    · intro x hx y hy he
      have hyu : y ≠ u := fun h => hm x hx hx (h ▸ he)
      rw [if_neg hyu]
      split
      · omega
      · rename_i hx'
        exact Nat.add_lt_add_right (hr _ (mem hx hx') _ (mem hy hyu) he) _

def HasOrder (G : Graph (Fin n)) :=
  ∃ f : Fin n → Fin n, (∀ x y, f x = f y → x = y) ∧
    Semitransitive G (reference fun x => (f x).val)

theorem order_iff (G : Graph (Fin n)) : HasOrder G ↔ WordRepresentable G := by
  constructor
  · rintro ⟨f,_,h⟩
    exact h.bounds.word (numbers n) mem_numbers
  intro hw
  obtain ⟨d,s⟩ := (word_iff_semitransitive G (numbers n) mem_numbers).mp hw
  let R (x y) := x ≠ y ∧ Directed G d x y
  have ht (x y z) (h : R x y) (g : R y z) : R x z := by
    refine ⟨?_,by simpa [Directed] using Travel.append h.2 g.2⟩
    intro he
    subst z
    have := (s.bounds.roundTrip h.1 h.2 g.2).1
    omega
  obtain ⟨f,hf,hj,hr⟩ := linear_extension R (fun _ h => h.1 rfl) ht (numbers n)
  let t (x : Fin n) : Fin n := ⟨f x,by simpa [numbers] using hf x (mem_numbers x)⟩
  have inj (x y) := hj x (mem_numbers _) y (mem_numbers _)
  have orient (x y) (he : G.adj x y = true) (h : d x y = 1) : f x < f y := by
    have hz : price d x y = 0 := by rw [price,h]; rfl
    apply hr _ (mem_numbers _) _ (mem_numbers _)
    exact ⟨Graph.distinct he,by unfold Directed; rw [← hz]; exact .edge he⟩
  have agree (x y) (he : G.adj x y = true) : reference f x y = d x y := by
    rcases s.unit x y he with h|h
    · rw [reference,if_pos (orient x y he h),h]
    have lt := orient y x (Graph.flip he) (by rw [s.skew y x,h]; rfl)
    rw [reference,if_neg (by omega),if_pos lt,h]
  have o : Orientation G (reference f) :=
    ⟨reference_skew _,fun x y he => by rw [agree x y he]; exact s.unit _ _ he⟩
  refine ⟨t,fun x y he => inj _ _ (congrArg Fin.val he),o.of_polygons ?_⟩
  intro p hp
  rw [polygon_telescope _ d (fun _ => 0) (G := G)
    (fun x y he => by simpa using agree x y he) p hp]
  exact (s.domain p hp).1

theorem equations_iff_orders {G : Graph (Fin n)} {C : Representatives G n}
    (S : Selection C) (D : Expansion G) :
    (∃ t, Admissible C.ps t ∧ ∀ r ∈ S.equations D, dot C.ps r t = 0) ↔ HasOrder G :=
  (equations_iff_word S D (numbers n) mem_numbers).trans (order_iff G).symm

end UP0511
