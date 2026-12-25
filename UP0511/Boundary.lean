module

public import UP0511.Partition

@[expose] public section

/-! # Weighted perimeters and cancellation

An integer coefficient records a positive number of copies and a choice of
traversal direction. The boundary at x,y counts copies of x→y minus copies of
y→x, with signs. The proof below derives cancellation for an arbitrary skew
labelling from these individual counts. It never has to expand a weight.
-/

namespace UP0511
variable {V : Type}

abbrev Chain (V : Type) := List (Polygon V × Int)

def evalChain (t : Polygon V → Int) : Chain V → Int
  | [] => 0
  | (p,w) :: ps => w * t p + evalChain t ps

def weights : Chain V → List Nat
  | [] => []
  | (p,w) :: ps => List.replicate p.radius w.natAbs ++ weights ps

/-- All assigned polygon values can be realized by signing the entries. -/
theorem possible_eval (L : Chain V) (t : Polygon V → Int)
    (ht : ∀ a ∈ L, InDomain a.1.radius (t a.1)) :
    possible (weights L) (evalChain t L) = true := by
  induction L with
  | nil => rfl
  | cons a ps ih =>
    rcases a with ⟨p,w⟩
    rw [weights, packet_iff, evalChain]
    refine ⟨t p, ht (p,w) (by simp), ?_⟩
    rw [show w * t p + evalChain t ps - w * t p = evalChain t ps by omega]
    exact ih (fun a h => ht a (List.mem_cons_of_mem _ h))

def integral (L : Chain V) (f : V → V → Int) : Int :=
  evalChain (fun p => p.imbalance f) L

private theorem along_sub_mul (es : List (V × V)) (f g : V → V → Int) (k : Int) :
    along (fun x y => f x y - k*g x y) es = along f es - k * along g es := by
  induction es with
  | nil => simp [along]
  | cons e es ih =>
    rw [along, ih, along, along, Int.mul_add]
    omega

theorem integral_sub_mul (L : Chain V) (f g : V → V → Int) (k : Int) :
    integral L (fun x y => f x y - k*g x y) = integral L f - k * integral L g := by
  unfold integral
  induction L with
  | nil => simp [evalChain]
  | cons a ps ih =>
    rcases a with ⟨p,w⟩
    simp only [evalChain, Polygon.imbalance] at ih ⊢
    rw [ih, along_sub_mul, Int.mul_sub, Int.mul_add, ← Int.mul_assoc w k,
      Int.mul_comm w k, Int.mul_assoc]
    omega

private theorem along_zero (es : List (V × V)) (f : V → V → Int)
    (h : ∀ e ∈ es, f e.1 e.2 = 0) : along f es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [along, h e (by simp), ih (fun e he => h e (List.mem_cons_of_mem _ he)), Int.zero_add]

def supportSides (L : Chain V) : List (V × V) := L.flatMap (fun a => a.1.sides)

theorem integral_zero (L : Chain V) (f : V → V → Int)
    (h : ∀ e ∈ supportSides L, f e.1 e.2 = 0) : integral L f = 0 := by
  unfold integral
  induction L with
  | nil => rfl
  | cons a ps ih =>
    rcases a with ⟨p,w⟩
    change ∀ e ∈ p.sides ++ supportSides ps, f e.1 e.2 = 0 at h
    rw [evalChain, Polygon.imbalance, along_zero _ f (fun e he => h e
      (List.mem_append.mpr (Or.inl he))), ih (fun e he => h e
      (List.mem_append.mpr (Or.inr he)))]
    simp

section
variable [DecidableEq V]

/-- The oriented coordinate of the undirected edge xy. -/
def probe (x y u v : V) : Int :=
  (if u = x ∧ v = y then 1 else 0) - (if u = y ∧ v = x then 1 else 0)

theorem probe_skew (x y : V) : Skew (probe x y) := by
  intro u v
  unfold probe
  simp only [and_comm]
  omega

def Balanced (L : Chain V) : Prop := ∀ x y, integral L (probe x y) = 0

/-- Eliminate one coordinate at a time, keeping skew symmetry intact. -/
theorem Balanced.cancel {L : Chain V} (h : Balanced L) (f : V → V → Int)
    (hf : Skew f) : integral L f = 0 := by
  suffices ∀ (es : List (V × V)) (g : V → V → Int), Skew g →
      (∀ e ∈ supportSides L, g e.1 e.2 ≠ 0 → e ∈ es) → integral L g = 0 from
    this (supportSides L) f hf (fun _ he _ => he)
  intro es
  induction es with
  | nil =>
    intro g _ hs
    apply integral_zero
    intro e he
    by_cases hz : g e.1 e.2 = 0
    · exact hz
    · cases hs e he hz
  | cons a es ih =>
    obtain ⟨x,y⟩ := a
    intro g hg hs
    let r := fun u v => g u v - g x y * probe x y u v
    have hr : Skew r := by
      intro u v
      unfold r
      rw [hg u v, probe_skew x y u v, Int.mul_neg]
      omega
    have hxy : r x y = 0 := by
      by_cases hn : x = y
      · subst y
        have h0 := hg x x
        have : g x x = 0 := by omega
        simp [r,this]
      · simp [r,probe,hn]
    have hz : integral L r = 0 := by
      apply ih r hr
      rintro ⟨u,v⟩ he hne
      by_cases ha : (u,v) = (x,y)
      · cases ha
        exact False.elim (hne hxy)
      by_cases hb : (v,u) = (x,y)
      · cases hb
        exact False.elim (hne (by change r y x = 0; rw [hr y x,hxy]; rfl))
      have h₁ : ¬ (u = x ∧ v = y) := by simpa using ha
      have h₂ : ¬ (u = y ∧ v = x) := by simpa [and_comm] using hb
      have hne' : g u v ≠ 0 := by simpa [r,probe,h₁,h₂] using hne
      exact (List.mem_cons.mp (hs (u,v) he hne')).resolve_left ha
    unfold r at hz
    simpa [integral_sub_mul, h x y] using hz

theorem balanced_iff (L : Chain V) :
    Balanced L ↔ ∀ f : V → V → Int, Skew f → integral L f = 0 :=
  ⟨fun h => h.cancel, fun h x y => h _ (probe_skew x y)⟩
end

end UP0511
