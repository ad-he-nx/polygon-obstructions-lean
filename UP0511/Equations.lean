module

public import UP0511.Soundness

@[expose] public section

/-! # Polygon equations

Fix a list of polygon representatives. A row is an integer coefficient
function indexed by these polygons. We separate the arithmetic of §4 from
the construction and realization of the particular rows in §3.
-/
namespace UP0511
variable {V : Type}

abbrev Row (V : Type) := Polygon V → Int

/-- Drop the zero coefficients. Negative coefficients specify reversed traversals. -/
def retain (r : Row V) : List (Polygon V) → Chain V
  | [] => []
  | p :: ps => if r p = 0 then retain r ps else (p,r p) :: retain r ps

theorem retain_length (r : Row V) (ps : List (Polygon V)) :
    (retain r ps).length ≤ ps.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [retain, List.length_cons]
    split <;> (try simp only [List.length_cons]) <;> omega

theorem mem_retain {r : Row V} {ps : List (Polygon V)} {a : Polygon V × Int}
    (h : a ∈ retain r ps) : a.1 ∈ ps ∧ a.2 = r a.1 ∧ a.2 ≠ 0 := by
  induction ps with
  | nil => cases h
  | cons p ps ih =>
    rw [retain] at h
    split at h
    · obtain ⟨hp,he,hn⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hp,he,hn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨List.mem_cons_self,rfl,by assumption⟩
      · obtain ⟨hp,he,hn⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hp,he,hn⟩

def dot (ps : List (Polygon V)) (r t : Row V) : Int :=
  evalChain t (retain r ps)

@[simp] theorem dot_nil (r t : Row V) : dot [] r t = 0 := rfl

theorem dot_cons (p : Polygon V) (ps : List (Polygon V)) (r t : Row V) :
    dot (p :: ps) r t = r p * t p + dot ps r t := by
  unfold dot
  rw [retain]
  split <;> simp_all [evalChain]

theorem dot_congr (ps : List (Polygon V)) (r t u : Row V) (h : ∀ p ∈ ps, t p = u p) :
    dot ps r t = dot ps r u := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [dot_cons, dot_cons, h p List.mem_cons_self,
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

def Admissible (ps : List (Polygon V)) (t : Row V) : Prop :=
  ∀ p ∈ ps, InDomain p.radius (t p)

/-- A partition gives one value for each polygon. Since the representatives are
distinct, no polygon receives two values. -/
theorem decode [DecidableEq V] (ps : List (Polygon V)) (r : Row V) (z : Int)
    (hd : ps.Nodup) (h : possible (weights (retain r ps)) z = true) :
    ∃ t, Admissible ps t ∧ dot ps r t = z := by
  induction ps generalizing z with
  | nil =>
    simp [retain,weights,possible] at h
    exact ⟨fun _ => 0, by simp [Admissible],h.symm⟩
  | cons p ps ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp hd
    have step : ∃ v, InDomain p.radius v ∧
        possible (weights (retain r ps)) (z - r p * v) = true := by
      rw [retain] at h
      split at h
      · rename_i he
        exact ⟨p.radius,by unfold InDomain; omega,by simpa [he] using h⟩
      · rw [weights] at h
        exact (packet_iff _ _ _ _).mp h
    obtain ⟨v,hv,hs⟩ := step
    obtain ⟨t,ht,he⟩ := ih _ hnd hs
    let u : Row V := fun q => if q = p then v else t q
    have hu : ∀ q ∈ ps, u q = t q := by
      intro q hq
      have hne : q ≠ p := fun e => hn (e ▸ hq)
      simp [u,hne]
    have hup : u p = v := by simp [u]
    refine ⟨u,?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · rwa [hup]
      · rw [hu q hq]
        exact ht q hq
    · rw [dot_cons, hup, dot_congr ps r u t hu, he]
      omega

/-- Necessary part of Lemma 3 for *any* collection of zero-boundary rows. -/
theorem equations_of_word [DecidableEq V] {G : Graph V}
    (hw : WordRepresentable G) (ps : List (Polygon V)) (rows : List (Row V))
    (hl : ∀ p ∈ ps, p.Legal G) (hb : ∀ r ∈ rows, Balanced (retain r ps)) :
    ∃ t, Admissible ps t ∧ ∀ r ∈ rows, dot ps r t = 0 := by
  obtain ⟨d⟩ := hw.profile
  exact ⟨fun p => p.imbalance d.sign,
    fun p hp => d.polygon_domain (hl p hp), fun r hr => (hb r hr).cancel _ d.skew⟩

/-- Row ℓ¹ norm on the listed coordinates. -/
def mass (r : Row V) : List (Polygon V) → Nat
  | [] => 0
  | p :: ps => (r p).natAbs + mass r ps

theorem coeff_le_mass (r : Row V) (ps : List (Polygon V)) (p : Polygon V) (h : p ∈ ps) :
    (r p).natAbs ≤ mass r ps := by
  induction ps with
  | nil => cases h
  | cons a ps ih =>
    rw [mass]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := ih hm
      omega

theorem dot_bound (r t : Row V) (ps : List (Polygon V)) (n : Nat)
    (h : ∀ p ∈ ps, (t p).natAbs ≤ n) : (dot ps r t).natAbs ≤ mass r ps * n := by
  induction ps with
  | nil => simp [mass]
  | cons p ps ih =>
    rw [dot_cons, mass, Nat.add_mul]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h p List.mem_cons_self))
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

end UP0511
