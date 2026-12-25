module

public import UP0511.Forest

@[expose] public section

/-! # The spanning-forest version of the construction

This gives the estimate (n−1)² for the ℓ¹ norm of a relation, where the
leading polygon of the relation contributes one.
-/
namespace UP0511
open Bound
variable {V : Type} [DecidableEq V] {F G : Graph V} {n : Nat}

theorem Forest.expansion (hf : Forest.Spanning F G) (vs : List V) (hall : ∀ x, x ∈ vs) :
    ∃ D : Expansion G, ∀ x y, budget (D.pieces x y) ≤ vs.length - 2 ∧
      (F.adj x y = true → D.pieces x y = []) := by
  obtain ⟨num,inj⟩ := numbering vs hall
  let A (x y : V) := Classical.choose (Forest.fundamental hf vs hall x y)
  have spec (x y : V) : LegalChain G (A x y) ∧ budget (A x y) ≤ vs.length - 2 ∧
      (F.adj x y = true → A x y = []) ∧
      ∀ b, Skew b → ∀ h : V → Int, (∀ u v, F.adj u v = true → b u v = h u - h v) →
       G.adj x y = true → integral (A x y) b = b x y + ((-h x) - (-h y)) :=
    Classical.choose_spec (Forest.fundamental hf vs hall x y)
  let L (x y : V) := if num x < num y then A x y
    else if num y < num x then negate (A y x) else []
  refine ⟨⟨L,?_,?_,?_⟩,?_⟩
  · intro x y
    unfold L
    split
    · exact (spec x y).1
    split
    · exact (spec y x).1.neg
    simp [LegalChain]
  · intro t x y
    by_cases h : num x < num y
    · simp [L,h,show ¬ num y < num x by omega,eval_negate]
    by_cases k : num y < num x
    · simp [L,h,k,eval_negate]
    simp [L,h,k,evalChain]
  · intro b hb
    obtain ⟨f,hf'⟩ := hf.exactness _ hb
    refine ⟨fun x => -f x,?_⟩
    intro x y he
    unfold L
    split
    · exact (spec x y).2.2.2 b hb f hf' he
    split
    · have h := (spec y x).2.2.2 b hb f hf' (Graph.flip he)
      unfold integral at h ⊢
      rw [eval_negate,h,hb y x]
      dsimp only
      omega
    exact False.elim (Graph.distinct he (inj _ _ (by omega)))
  · intro x y
    change budget (L x y) ≤ _ ∧ (F.adj x y = true → L x y = [])
    unfold L
    split
    · exact ⟨(spec x y).2.1,(spec x y).2.2.1⟩
    split
    · rw [budget_negate]
      exact ⟨(spec y x).2.1,fun e => by rw [(spec y x).2.2.1 (Graph.flip e)]; rfl⟩
    exact ⟨Nat.zero_le _,fun _ => rfl⟩

omit [DecidableEq V] in
private theorem mass_eval (r : Row V) (ps : List (Polygon V)) :
    ∃ t : Row V, (∀ p, (t p).natAbs = 1) ∧ dot ps r t = (mass r ps : Int) := by
  let t (p : Polygon V) : Int := if 0 ≤ r p then 1 else -1
  refine ⟨t,fun p => by unfold t; split <;> rfl,?_⟩
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [dot_cons,mass,ih]
    by_cases h : 0 ≤ r p
    · rw [show t p = 1 from if_pos h,Int.mul_one]; omega
    · rw [show t p = -1 from if_neg h,Int.mul_neg,Int.mul_one]; omega

omit [DecidableEq V] in
private theorem unit_budget (L : Chain V) (hl : LegalChain G L) (t : Row V)
    (ht : ∀ p : Polygon V, p.Legal G → (t p).natAbs = 1) :
    (evalChain t L).natAbs ≤ budget L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    obtain ⟨p,w⟩ := a
    have hp := hl (p,w) List.mem_cons_self
    change p.Legal G at hp
    rw [evalChain,budget]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul,ht p hp]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by have := hp.1; omega))
      (ih fun a ha => hl _ (List.mem_cons_of_mem _ ha))

theorem sharp_mass {C : Representatives G n} (S : Selection C) (D : Expansion G)
    (hd : ∀ x y, budget (D.pieces x y) ≤ n-2) (p : Polygon V) (hp : p ∈ C.ps) :
    mass (S.row (D.relation p)) C.ps ≤ (n-1)^2 := by
  obtain ⟨t,ht,he⟩ := mass_eval (S.row (D.relation p)) C.ps
  have hu (q : Polygon V) (hq : q.Legal G) : (S.extend t q).natAbs = 1 := by
    rw [Selection.extend,Int.natAbs_mul,ht,(S.spec _ hq).2.2.1]
  have hw (es : List (V × V)) :
      (evalChain (S.extend t) (D.expand es)).natAbs ≤ es.length * (n-2) := by
    induction es with
    | nil => simp [Expansion.expand,evalChain]
    | cons a es ih =>
      unfold Expansion.expand at *
      rw [List.flatMap_cons,eval_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add
        (Nat.le_trans (unit_budget _ (D.valid _ _) _ hu) (hd _ _)) ih)
  have hb := hw p.sides
  rw [p.length_sides] at hb
  have hn := C.short p hp
  have hz := (C.legal _ hp).1
  have hsq : 1 + n*(n-2) = (n-1)^2 := by
    suffices ∀ m : Nat, 1 + (m+2) * m = (m+1)^2 by
      have hh := this (n-2)
      rwa [show n-2+2 = n by omega,show n-2+1 = n-1 by omega] at hh
    intro m
    rw [Nat.pow_two,Nat.add_mul,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.two_mul]
    omega
  rw [S.evaluate _ (D.legal_relation _ (C.legal _ hp)),Expansion.relation,evalChain,
    Int.one_mul,eval_negate] at he
  have ha := Nat.le_trans hb (Nat.mul_le_mul_right (n-2) hn)
  have hi := Int.natAbs_add_le (S.extend t p) (-evalChain (S.extend t) (D.expand p.sides))
  rw [he,hu p (C.legal _ hp),Int.natAbs_neg] at hi
  rw [← hsq]
  exact Nat.le_trans hi (Nat.add_le_add_left ha 1)

theorem short_system (G : Graph V) (vs : List V) (hall : ∀ x, x ∈ vs) :
    ∃ S : System G vs.length, S.Feasible ↔ WordRepresentable G := by
  obtain ⟨F,hF⟩ := Forest.exists_spanning G vs hall
  obtain ⟨D,hD⟩ := Forest.expansion hF vs hall
  obtain ⟨C⟩ := representatives G vs hall
  obtain ⟨S⟩ := selection_exists C
  have hr : (S.equations D).length ≤ 2^vs.length := by
    rw [Selection.equations,List.length_map]; exact C.num
  refine ⟨⟨C.ps,S.equations D,C.distinct,C.num,hr,C.legal,C.short,S.rows_balanced D,?_⟩,
    equations_iff_word S D vs hall⟩
  intro r hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  exact sharp_mass S D (fun x y => (hD x y).1) p hp

/-- The three bounds, proved with the row norm that is used in the paper. -/
theorem forest_obstruction (G : Graph (Fin n)) (hn : 3 ≤ n) (h : ¬ WordRepresentable G) :
    ∃ L, Certificate G L ∧ SizeBound n L := by
  obtain ⟨S,hs⟩ := short_system G (List.ofFn id) (fun x => List.mem_ofFn.mpr ⟨x,rfl⟩)
  have eq : (List.ofFn (id : Fin n → Fin n)).length = n := List.length_ofFn
  have hb := S.compress (by omega) (fun he => h (hs.mp he))
  have he := hb.2
  rw (occs := .pos [1]) [eq] at he
  exact ⟨S.obstructionChain,hb.1,he⟩

end UP0511
