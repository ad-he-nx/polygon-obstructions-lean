module

public import UP0511.Imbalances

@[expose] public section

/-! # Spanning forests and short relations

We use the integral potential property of a forest. Every skew edge
labelling restricts to differences of vertex values. The proof constructs
such a forest by adding edges between distinct components, and produces
an expansion using the simple forest path back from each non-forest edge.
-/
namespace UP0511.Forest
variable {V : Type} {F G : Graph V} {x y : V}

def Sub (F G : Graph V) := ∀ x y, F.adj x y = true → G.adj x y = true
def Joined (F : Graph V) (x y : V) := ∃ es, Steps F x es y
def Exact (F : Graph V) := ∀ b : V → V → Int, Skew b →
  ∃ h : V → Int, ∀ x y, F.adj x y = true → b x y = h x - h y

structure Spanning (F G : Graph V) : Prop where
  sub : Sub F G
  exactness : Exact F
  spans : ∀ x y, G.adj x y = true → Joined F x y

theorem mono {es} (p : Steps F x es y) (h : Sub F G) : Steps G x es y := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (h _ _ e) ih

private theorem join_edge (h : Exact F) (e : G.adj x y = true) (hs : Sub F G) :
    ∃ T, Sub F T ∧ Sub T G ∧ Exact T ∧ Joined T x y := by
  classical
  by_cases hj : Joined F x y
  · exact ⟨F,fun _ _ h => h,hs,h,hj⟩
  let R (u v : V) := F.adj u v = true ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
  let T : Graph V := {
    adj := fun u v => decide (R u v)
    symm := by
      intro u v
      have hh : R u v ↔ R v u := by
        unfold R
        rw [F.symm,and_comm (a := u = x),and_comm (a := u = y),or_comm (a := v = y ∧ u = x)]
      simp [hh]
    loopless := by
      intro u
      apply decide_eq_false
      rintro (he|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · simp [F.loopless] at he
      · exact Graph.distinct e rfl
      · exact Graph.distinct e rfl }
  have rel (u v) : T.adj u v = true ↔ R u v := decide_eq_true_eq |>.to_iff
  refine ⟨T,fun u v h => (rel u v).mpr (.inl h),?_,?_,
    ⟨_,.cons ((rel x y).mpr (.inr (.inl ⟨rfl,rfl⟩))) (.nil y)⟩⟩
  · intro u v h
    rcases (rel u v).mp h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hs _ _ h
    · exact e
    · exact Graph.flip e
  intro b hb
  obtain ⟨f,hf⟩ := h b hb
  let shift (u) := if Joined F x u then b x y - (f x - f y) else 0
  have hx : Joined F x x := ⟨[],.nil _⟩
  have eq : b x y = (f x + shift x) - (f y + shift y) := by
    simp only [shift,if_pos hx,if_neg hj]
    omega
  refine ⟨fun u => f u + shift u,?_⟩
  intro u v he
  change b u v = (f u + shift u) - (f v + shift v)
  rcases (rel u v).mp he with he | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hh : Joined F x u ↔ Joined F x v := by
      constructor
      · rintro ⟨_,p⟩
        exact ⟨_,p.append (.cons he (.nil _))⟩
      · rintro ⟨_,p⟩
        exact ⟨_,p.append (.cons (Graph.flip he) (.nil _))⟩
    have hs : shift u = shift v := by simp only [shift,hh]
    rw [hf _ _ he,hs]
    omega
  · exact eq
  · rw [hb u v]; omega

theorem exists_spanning (G : Graph V) (vs : List V) (hall : ∀ x, x ∈ vs) :
    ∃ F, Spanning F G := by
  have aux (l : List (V × V)) :
      ∃ F, Sub F G ∧ Exact F ∧ ∀ a ∈ l, G.adj a.1 a.2 = true → Joined F a.1 a.2 := by
    induction l with
    | nil =>
      exact ⟨⟨fun _ _ => false,fun _ _ => rfl,fun _ => rfl⟩,
        fun _ _ he => by contradiction,
        fun _ _ => ⟨fun _ => 0,fun _ _ he => by contradiction⟩,by simp⟩
    | cons a l ih =>
      obtain ⟨F,hs,hh,hj⟩ := ih
      cases he : G.adj a.1 a.2 with
      | false =>
        exact ⟨F,hs,hh,List.forall_mem_cons.mpr ⟨fun h => by simp [he] at h,hj⟩⟩
      | true =>
        obtain ⟨T,ht,hg,hex,hk⟩ := join_edge hh he hs
        refine ⟨T,hg,hex,List.forall_mem_cons.mpr ⟨fun _ => hk,?_⟩⟩
        intro z hz h
        obtain ⟨es,p⟩ := hj _ hz h
        exact ⟨es,mono p ht⟩
  obtain ⟨F,hs,hh,hj⟩ := aux (vs.flatMap fun x => vs.map fun y => (x,y))
  exact ⟨F,hs,hh,fun x y => hj (x,y) (List.mem_flatMap.mpr
    ⟨x,hall _,List.mem_map.mpr ⟨y,hall _,rfl⟩⟩)⟩

private def Simple (es : List (V × V)) (v : V) :=
  (es.map Prod.fst ++ [v]).Nodup

private theorem tail_path {es} {u : V} (p : Steps F x es y) (hd : Simple es y)
    (hu : u ∈ es.map Prod.fst ++ [y]) : ∃ fs, Steps F u fs y ∧ Simple fs y := by
  induction p with
  | nil => simp at hu; subst u; exact ⟨_,.nil _,hd⟩
  | cons e p ih =>
    rw [List.map_cons,List.cons_append,List.mem_cons] at hu
    rcases hu with rfl|hu
    · exact ⟨_,.cons e p,hd⟩
    · exact ih (List.nodup_cons.mp hd).2 hu

private theorem simple_path {es} (p : Steps F x es y) :
    ∃ fs, Steps F x fs y ∧ Simple fs y := by
  induction p with
  | nil => exact ⟨[],.nil _,by simp [Simple]⟩
  | @cons a b z es e _ ih =>
    obtain ⟨fs,p,hd⟩ := ih
    by_cases h : a ∈ fs.map Prod.fst ++ [z]
    · exact tail_path p hd h
    exact ⟨_,.cons e p,List.nodup_cons.mpr ⟨h,hd⟩⟩

theorem path_sum {es} (p : Steps F x es y) {b : V → V → Int} {h : V → Int}
    (hb : ∀ u v, F.adj u v = true → b u v = h u - h v) :
    along b es = h x - h y := by
  induction p with
  | nil => simp [along]
  | cons e _ ih => rw [along,hb _ _ e,ih]; omega

theorem fundamental [DecidableEq V] (hf : Spanning F G) (vs : List V)
    (hall : ∀ x, x ∈ vs) (x y : V) :
    ∃ L, LegalChain G L ∧ budget L ≤ vs.length - 2 ∧
      (F.adj x y = true → L = []) ∧
      ∀ b, Skew b → ∀ h : V → Int, (∀ u v, F.adj u v = true → b u v = h u - h v) →
      G.adj x y = true → integral L b = b x y + ((-h x) - (-h y)) := by
  cases hxy : F.adj x y with
  | true =>
    refine ⟨[],by simp [LegalChain],Nat.zero_le _,fun _ => rfl,?_⟩
    intro b _ h hb _
    rw [hb _ _ hxy]
    change 0 = _
    omega
  | false =>
    cases e : G.adj x y with
    | false => exact ⟨[],by simp [LegalChain],Nat.zero_le _,by simp,by simp [e]⟩
    | true =>
      obtain ⟨es,p⟩ := hf.spans y x (Graph.flip e)
      obtain ⟨fs,q,hd⟩ := simple_path p
      have hlen := length_le_cover _ vs hd (fun v _ => hall v)
      simp only [List.length_append,List.length_map,List.length_cons,List.length_nil] at hlen
      obtain ⟨L,hl,hb,he⟩ := (Steps.cons e (mono q hf.sub)).closed
      refine ⟨L,hl,Nat.le_trans hb (Nat.sub_le_sub_right hlen 2),by simp,?_⟩
      intro b hs h hh _
      rw [he _ hs,along,path_sum q hh]
      dsimp only
      omega

end UP0511.Forest
