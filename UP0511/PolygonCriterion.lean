module

public import UP0511.Chords

@[expose] public section

/-! # The polygon criterion in integer edge labels

On finite graphs we obtain the word directly from local tests on costs.
The theorem on semitransitive orientations is not needed for this.
The equivalent version with odd edge labels is used for the relations in §3.
-/
namespace UP0511
variable {V : Type} {G : Graph V} {c : V → V → Int}

theorem PolygonTest.good (h : PolygonTest G c) (x : V) (m : List V) (e : Arc G x m x) :
    Good G c x m := by
  suffices ∀ n : Nat, ∀ u l, l.length = n → Arc G u l u → Good G c u l from
    this m.length x m rfl e
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u l hl he
    apply Classical.byContradiction
    intro hn
    have hb : Bad G c n u l := ⟨hl,he,hn,fun v t ht => ih _ ht v t rfl⟩
    exact hb.impossible h

theorem Travel.to_route {x y k} (h : Travel G c x y k) :
    (x = y ∧ k = 0) ∨ ∃ m, Arc G x m y ∧ along c (route x m y) = k := by
  induction h with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | @cons x y z k e p ih =>
    right
    rcases ih with ⟨rfl,rfl⟩ | ⟨m,hm,hc⟩
    · exact ⟨[],(arc_nil _ _).mpr e,rfl⟩
    · refine ⟨y :: m,?_,?_⟩
      · exact (arc_split x [] y m z).mpr ⟨(arc_nil _ _).mpr e,hm⟩
      · simp only [route,along,hc]

theorem PolygonTest.walkBounds (h : PolygonTest G c) : WalkBounds G c := by
  refine ⟨h.opposite,?_⟩
  intro x y a b hn p q
  obtain ⟨l,hl,rfl⟩ := p.to_route.resolve_left (fun h => hn h.1)
  obtain ⟨m,hm,rfl⟩ := q.to_route.resolve_left (fun h => hn.symm h.1)
  have hc := h.good x (l ++ y :: m) ((arc_split _ _ _ _ _).mpr ⟨hl,hm⟩)
  unfold Good at hc
  rw [route_split,along_append] at hc
  refine ⟨hc.1,?_⟩
  intro he
  have hn' : ¬ Clique G (x :: (l ++ y :: m)) :=
    fun ht => by have := ht x (by simp) y (by simp) hn; simp [he] at this
  have := mt hc.2 hn'
  omega

theorem PolygonTest.word [DecidableEq V] (h : PolygonTest G c)
    (vs : List V) (hall : ∀ x, x ∈ vs) : WordRepresentable G :=
  h.walkBounds.word vs hall

/-- In the notation of §3, b is skew, odd on edges, and has the prescribed
range on every admissible polygon. -/
structure OddTest (G : Graph V) (b : V → V → Int) : Prop where
  skew : Skew b
  odd : ∀ x y, G.adj x y = true → b x y % 2 = 1
  domain : ∀ p : Polygon V, p.Legal G → InDomain p.radius (p.imbalance b)

theorem Profile.oddTest (d : Profile G) : OddTest G d.sign := by
  refine ⟨d.skew,?_,fun _ h => d.polygon_domain h⟩
  intro x y he
  rcases d.step he with ⟨hs,_⟩ | ⟨hs,_⟩ <;> omega

theorem length_route (x : V) (m : List V) (y : V) :
    (route x m y).length = m.length + 1 := by
  induction m generalizing x with
  | nil => rfl
  | cons a m ih => simp [route,ih]

theorem Polygon.length_sides (p : Polygon V) : p.sides.length = p.vertices.length := by
  simp only [sides,vertices,List.length_append,List.length_cons,length_route]
  omega

theorem OddTest.costs {b : V → V → Int} (h : OddTest G b) :
    PolygonTest G (fun x y => (1 + b x y)/2) := by
  let f := fun x y => (1 + b x y)/2
  have total (es : List (V × V)) (he : ∀ e ∈ es, G.adj e.1 e.2 = true) :
      2 * along f es = (es.length : Int) + along b es := by
    induction es with
    | nil => simp [along]
    | cons a es ih =>
      have hs := ih (fun e he' => he e (List.mem_cons_of_mem _ he'))
      have ho := h.odd _ _ (he a List.mem_cons_self)
      rw [along,along,List.length_cons]
      unfold f at hs ⊢
      omega
  constructor
  · intro x y he
    have := h.odd _ _ he
    have := h.skew x y
    omega
  · intro p hl
    have hs := total p.sides hl.2.2.1
    rw [p.length_sides] at hs
    have hb := (h.domain p hl).1
    unfold Polygon.radius Polygon.imbalance at hb
    have := hl.1
    change _ ≤ along f p.sides
    split <;> split at hb <;> omega

theorem word_iff_oddTest [DecidableEq V] (G : Graph V) (vs : List V)
    (hall : ∀ x, x ∈ vs) : WordRepresentable G ↔ ∃ b, OddTest G b := by
  constructor
  · intro hw
    obtain ⟨d⟩ := hw.profile
    exact ⟨d.sign,d.oddTest⟩
  · rintro ⟨b,hb⟩
    exact hb.costs.word vs hall

end UP0511
