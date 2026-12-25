module

public import UP0511.Potentials

@[expose] public section

/-! # A walk criterion for word-representability

An integral potential lies in an interval of width one on every edge.
Translate relative to a fixed potential, then shift each vector to nonnegative
coordinates. The available differences on a nonedge have width at least two.
The vectors obtained in this way are used to build a representing word.
-/
namespace UP0511
variable {V : Type} [DecidableEq V] {G : Graph V}

private def offset (f : V → Int) : List V → Int
  | [] => 0
  | x :: xs => max (-f x) (offset f xs)

omit [DecidableEq V] in
private theorem offset_spec (f : V → Int) (vs : List V) (x : V) (hx : x ∈ vs) :
    0 ≤ f x + offset f vs := by
  induction vs with
  | nil => cases hx
  | cons a vs ih =>
    rw [offset]
    rcases List.mem_cons.mp hx with rfl | hx
    · have := Int.le_max_left (-f x) (offset f vs)
      omega
    · have := Int.le_max_right (-f a) (offset f vs)
      have := ih hx
      omega

theorem WalkBounds.profile {c : V → V → Int} (hc : WalkBounds G c)
    (vs : List V) (hall : ∀ x, x ∈ vs) : Nonempty (Profile G) := by
  obtain ⟨b,hb⟩ := hc.potential vs hall
  let S := {f // Potential G c f}
  let raw (s : S) (x : V) := s.val x - b x
  let counts (s : S) (x : V) := (raw s x + offset (raw s) vs).toNat
  have igap (s : S) (x y : V) :
      (counts s x : Int) - counts s y =
        (s.val x - s.val y) - (b x - b y) := by
    unfold counts
    rw [Int.toNat_of_nonneg (offset_spec _ _ _ (hall x)),
        Int.toNat_of_nonneg (offset_spec _ _ _ (hall y))]
    unfold raw
    omega
  have width (x y : V) (hn : x ≠ y) (δ : Int) (hd : 0 ≤ δ)
      (hr : ∀ a b, Travel G c x y a → Travel G c y x b → δ ≤ a+b) :
      ∃ s t : S, (counts t x : Int) - counts t y + δ ≤
        (counts s x : Int) - counts s y := by
    obtain ⟨f,g,hf,hg,h⟩ := hc.spread vs hall hn δ hd hr
    refine ⟨⟨f,hf⟩,⟨g,hg⟩,?_⟩
    rw [igap,igap]
    dsimp
    omega
  refine ⟨⟨S,counts,?_,?_⟩⟩
  · intro x y hn
    obtain ⟨s,t,h⟩ := width x y hn 1 (by decide)
      (fun _ _ p q => (hc.roundTrip hn p q).1)
    by_cases hs : counts s x = counts s y
    · exact ⟨t,by omega⟩
    · exact ⟨s,hs⟩
  · intro x y hn
    constructor
    · intro he
      have rev : G.adj y x = true := by rwa [G.symm]
      have hsum := hc.opposite _ _ he
      have u := hb _ _ _ (.edge he)
      have l := hb _ _ _ (.edge rev)
      by_cases h : b x - b y = c x y
      · right
        intro s
        have h₁ := s.property _ _ _ (.edge he)
        have h₂ := s.property _ _ _ (.edge rev)
        have := igap s x y
        omega
      · left
        intro s
        have h₁ := s.property _ _ _ (.edge he)
        have h₂ := s.property _ _ _ (.edge rev)
        have := igap s x y
        omega
    · intro halt
      cases he : G.adj x y with
      | true => rfl
      | false =>
        obtain ⟨s,t,h⟩ := width x y hn 2 (by decide)
          (fun _ _ p q => (hc.roundTrip hn p q).2 he)
        rcases halt with hxy | hyx
        · have := hxy s
          have := hxy t
          omega
        · have := hyx s
          have := hyx t
          omega

theorem WalkBounds.word {c : V → V → Int} (hc : WalkBounds G c)
    (vs : List V) (hall : ∀ x, x ∈ vs) : WordRepresentable G :=
  (word_iff_profile G vs hall).mpr (hc.profile vs hall)

/-- A finite graph is word-representable exactly when it admits these costs. -/
theorem word_iff_walkBounds (G : Graph V) (vs : List V) (hall : ∀ x, x ∈ vs) :
    WordRepresentable G ↔ ∃ c, WalkBounds G c := by
  constructor
  · intro hw
    obtain ⟨d⟩ := hw.profile
    exact ⟨d.cost,d.walkBounds⟩
  · rintro ⟨c,hc⟩
    exact hc.word vs hall

end UP0511
