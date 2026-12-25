module

public import UP0511.PolygonCriterion
public import UP0511.Boundary

@[expose] public section

/-! # Splitting closed walks into legal polygons

Only the signed boundary matters. Closed walks with repeated corners split
at a repeat. A chord introduces two opposite copies of one edge, which cancel.
Two-edge returns have zero boundary. This version does not require the
original walk to come from a spanning tree. The sum of length minus two
over all the pieces is bounded throughout the induction.
-/
namespace UP0511
variable {V : Type} {G : Graph V}

def LegalChain (G : Graph V) (L : Chain V) : Prop := ∀ a ∈ L, a.1.Legal G

theorem eval_append (t : Polygon V → Int) (A B : Chain V) :
    evalChain t (A ++ B) = evalChain t A + evalChain t B := by
  induction A with
  | nil => simp [evalChain]
  | cons a A ih =>
    rcases a with ⟨p,w⟩
    simp only [List.cons_append,evalChain,ih,Int.add_assoc]

def negate (L : Chain V) : Chain V := L.map (fun a => (a.1,-a.2))

theorem eval_negate (t : Polygon V → Int) (L : Chain V) :
    evalChain t (negate L) = -evalChain t L := by
  unfold negate
  induction L with
  | nil => rfl
  | cons a L ih =>
    rcases a with ⟨p,w⟩
    simp only [List.map_cons,evalChain,Int.neg_mul,ih]
    omega

theorem LegalChain.neg {L : Chain V} (h : LegalChain G L) :
    LegalChain G (negate L) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact h b hb

theorem LegalChain.append {A B : Chain V} (a : LegalChain G A) (b : LegalChain G B) :
    LegalChain G (A ++ B) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (a p) (b p)

/-- The factor |w| counts copies. Each legal piece uses at least one unit
and its radius is at most its length minus two. -/
def budget : Chain V → Nat
  | [] => 0
  | (p,w) :: ps => w.natAbs * (p.vertices.length - 2) + budget ps

theorem budget_append (A B : Chain V) : budget (A ++ B) = budget A + budget B := by
  induction A with
  | nil => simp [budget]
  | cons a A ih =>
    rcases a with ⟨p,w⟩
    simp only [List.cons_append,budget,ih,Nat.add_assoc]

theorem budget_negate (A : Chain V) : budget (negate A) = budget A := by
  unfold negate
  induction A with
  | nil => rfl
  | cons a A ih =>
    rcases a with ⟨p,w⟩
    simp only [List.map_cons,budget,Int.natAbs_neg,ih]

def Decomposes (G : Graph V) (es : List (V × V)) : Prop :=
  ∃ L, LegalChain G L ∧ budget L ≤ es.length - 2 ∧ ∀ f, Skew f → integral L f = along f es

theorem Decomposes.of_polygon {p : Polygon V} (hp : p.Legal G) :
    Decomposes G p.sides := by
  refine ⟨[(p,1)],?_,by simp [budget,p.length_sides],?_⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact hp
  · intro f _
    simp [integral,evalChain,Polygon.imbalance]

theorem Decomposes.join {A B E : List (V × V)} (a : Decomposes G A)
    (b : Decomposes G B)
    (hlen : (A.length - 2) + (B.length - 2) ≤ E.length - 2)
    (he : ∀ f, Skew f → along f A + along f B = along f E) : Decomposes G E := by
  obtain ⟨P,hP,h₁,p⟩ := a
  obtain ⟨Q,hQ,h₂,q⟩ := b
  refine ⟨P ++ Q,hP.append hQ,by rw [budget_append]; omega,?_⟩
  intro f hf
  unfold integral
  rw [eval_append]
  change integral P f + integral Q f = _
  rw [p f hf,q f hf,he f hf]

private structure Unsplit (G : Graph V) (n : Nat) (x : V) (m : List V) : Prop where
  len : m.length = n
  edges : Arc G x m x
  fails : ¬ Decomposes G (route x m x)
  shorter : ∀ u l, l.length < n → Arc G u l u → Decomposes G (route u l u)

namespace Unsplit
variable {n : Nat} {x y : V} {a b m : List V}

private theorem rotate (h : Unsplit G n x (a ++ y :: b)) :
    Unsplit G n y (b ++ x :: a) := by
  have he := (arc_split _ _ _ _ _).mp h.edges
  have hlen := h.len
  refine ⟨?_,(arc_split _ _ _ _ _).mpr he.symm,?_,h.shorter⟩
  · simp only [List.length_append,List.length_cons] at hlen ⊢
    omega
  · rintro ⟨L,hl,hc,hf⟩
    apply h.fails
    refine ⟨L,hl,?_,?_⟩
    · simp only [length_route,List.length_append,List.length_cons] at hc ⊢
      omega
    intro f hs
    rw [hf f hs,route_split,route_split x,along_append,along_append,Int.add_comm]

private theorem root_not_mem (h : Unsplit G n x m) : x ∉ m := by
  intro hm
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hm
  obtain ⟨ha,hb⟩ := (arc_split _ _ _ _ _).mp h.edges
  have hl := h.len
  simp only [List.length_append,List.length_cons] at hl
  exact h.fails ((h.shorter x a (by omega) ha).join (h.shorter x b (by omega) hb)
    (by simp only [length_route,List.length_append,List.length_cons]; omega)
    (by intro f _; rw [route_split,along_append]))

private theorem simple (h : Unsplit G n x m) : (x :: m).Nodup := by
  refine List.nodup_cons.mpr ⟨h.root_not_mem,?_⟩
  have aux (l : List V) (hl : ∀ a y b, l = a ++ y :: b → y ∉ b) : l.Nodup := by
    induction l with
    | nil => simp
    | cons u l ih =>
      exact List.nodup_cons.mpr ⟨hl [] u l rfl,
        ih (fun a y b he => hl (u :: a) y b (by simp [he]))⟩
  apply aux
  rintro a y b rfl hy
  exact h.rotate.root_not_mem (List.mem_append_left _ hy)

private theorem no_chord (h : Unsplit G n x (a ++ y :: b))
    (ha : a ≠ []) (hb : b ≠ []) : G.adj x y = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  have hl := h.len
  simp only [List.length_append,List.length_cons] at hl
  have hla := List.ne_nil_iff_length_pos.mp ha
  have hlb := List.ne_nil_iff_length_pos.mp hb
  obtain ⟨pa,pb⟩ := (arc_split _ _ _ _ _).mp h.edges
  have A := h.shorter x (a ++ [y]) (by simp; omega)
    ((arc_split _ _ _ _ _).mpr ⟨pa,(arc_nil _ _).mpr (Graph.flip he)⟩)
  have B := h.shorter y (b ++ [x]) (by simp; omega)
    ((arc_split _ _ _ _ _).mpr ⟨pb,(arc_nil _ _).mpr he⟩)
  apply h.fails
  apply A.join B
  · simp only [length_route,List.length_append,List.length_cons,List.length_nil]
    omega
  intro f hf
  rw [route_split, route_split y, route_split x a y b]
  simp only [along_append,route,along,Int.add_zero]
  have := hf x y
  omega

private theorem chordless (h : Unsplit G n x m)
    (u : V) (hu : u ∈ x :: m) (v : V) (hv : v ∈ x :: m) (he : G.adj u v = true) :
    (u,v) ∈ route x m x ∨ (v,u) ∈ route x m x := by
  have aux (s : V) (t : List V) (hs : Unsplit G n s t)
      (hv' : v ∈ s :: t) (e : G.adj s v = true) :
      (s,v) ∈ route s t s ∨ (v,s) ∈ route s t s := by
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp
      ((List.mem_cons.mp hv').resolve_left (Graph.distinct e).symm)
    rw [route_split]
    by_cases ha : a = []
    · left; simp [ha,route]
    by_cases hb : b = []
    · right; simp [hb,route]
    simp [hs.no_chord ha hb] at e
  rcases List.mem_cons.mp hu with rfl | hu
  · exact aux _ _ h hv he
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hu
  have hv' : v ∈ u :: (b ++ x :: a) := by
    simp only [List.mem_cons,List.mem_append] at hv ⊢
    rcases hv with e | e | e | e <;> simp [e]
  have hh := aux _ _ h.rotate hv' he
  rw [route_split] at hh ⊢
  simpa only [List.mem_append,or_comm] using hh

private theorem impossible (h : Unsplit G n x m) : False := by
  apply h.fails
  match m with
  | [] =>
    have := h.edges
    simp [G.loopless] at this
  | [y] =>
    refine ⟨[],by simp [LegalChain],Nat.zero_le _,?_⟩
    intro f hf
    simp [integral,evalChain,route,along,hf x y]
    omega
  | [y,z] =>
    let p : Polygon V := ⟨x,[],y,[z]⟩
    have hl : p.Legal G := ⟨by change 3 ≤ 3; decide,h.simple,h.edges,Or.inl rfl⟩
    exact Decomposes.of_polygon hl
  | a :: y :: z :: zs =>
    let p : Polygon V := ⟨x,[a],y,z :: zs⟩
    have h' : Unsplit G n x ([a] ++ y :: z :: zs) := h
    have hxy := h'.no_chord (by simp) (by simp)
    have hl : p.Legal G := by
      refine ⟨?_,h.simple,?_,Or.inr ⟨hxy,Or.inr ?_⟩⟩
      · simp [p,Polygon.vertices]
      · change ∀ e ∈ route x [a] y ++ route y (z :: zs) x, _
        rw [← route_split]
        exact h.edges
      · unfold Polygon.sides
        rw [← route_split]
        exact h.chordless
    have hd := Decomposes.of_polygon hl
    rw [Polygon.sides,← route_split] at hd
    exact hd

end Unsplit

theorem decompose_route (x : V) (m : List V) (e : Arc G x m x) :
    Decomposes G (route x m x) := by
  suffices ∀ n : Nat, ∀ u l, l.length = n → Arc G u l u →
      Decomposes G (route u l u) from this m.length x m rfl e
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u l hl he
    apply Classical.byContradiction
    intro hn
    have hb : Unsplit G n u l := ⟨hl,he,hn,fun v t ht => ih _ ht v t rfl⟩
    exact hb.impossible

end UP0511
