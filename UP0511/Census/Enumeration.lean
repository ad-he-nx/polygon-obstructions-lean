module

public import UP0511.Census.Bits

@[expose] public section

/-! # Enumeration by adjoining one vertex

A binary tree makes the lookup fast. Every successful lookup returns a member
of the new list. For each graph in the list of the previous order and each
possible neighbourhood of the new vertex, one extension is checked.
-/
namespace UP0511.Census
variable {n : Nat}

inductive Index where
  | empty
  | branch (c : Nat) (left right : Index)
namespace Index

def codes : Index → List Nat
  | .empty => []
  | .branch c l r => l.codes ++ c :: r.codes

def lookup : Index → Nat → Option Nat
  | .empty, _ => none
  | .branch c l r, k => if k == 1 then some c
      else if k.testBit 0 then r.lookup (k >>> 1) else l.lookup (k >>> 1)

theorem member {t : Index} {k d : Nat} (h : t.lookup k = some d) : d ∈ t.codes := by
  induction t generalizing k with
  | empty => cases h
  | branch c l r il ir =>
    rw [lookup] at h
    rw [codes,List.mem_append,List.mem_cons]
    split at h
    · exact .inr (.inl (Option.some.inj h).symm)
    split at h
    · exact .inr (.inr (ir h))
    exact .inl (il h)
end Index

def trial (n c s : Nat) (t : Index) (w : Nat) :=
  match t.lookup (w >>> 21) with
  | none => false
  | some d => isMap (n+1) (n+1)
      (fun x y => if y == n then s.testBit x else cell c x y) (cell d) w

def row (n : Nat) (t : Index) (c : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | _+1, [] => false
  | k+1, w :: ws => trial n c k t w && row n t c k ws

def Supports (n : Nat) (t : Index) (c : Nat) :=
  ∀ s < 2^n, ∃ d ∈ t.codes, Iso (extend n c s) (graph (n+1) d)

theorem row_ok {t : Index} {c : Nat} {ws : List Nat} (h : row n t c (2^n) ws = true) :
    Supports n t c := by
  unfold Supports
  generalize 2^n = k at *
  induction k generalizing ws with
  | zero => intro s hs; omega
  | succ k ih =>
    cases ws with
    | nil => cases h
    | cons w ws =>
      rw [row,Bool.and_eq_true] at h
      intro s hs
      by_cases he : s = k
      · subst s
        have ht := h.1
        unfold trial at ht
        split at ht
        · contradiction
        · rename_i d hd
          obtain ⟨e,_⟩ := map_ok ht
          exact ⟨d,Index.member hd,⟨e⟩⟩
      exact ih h.2 s (by omega)

def withRows {α : Type} (p : Nat → α → Bool) : List Nat → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | c :: cs, r :: rs => p c r && withRows p cs rs

theorem withRows_ok {α : Type} {p : Nat → α → Bool} {cs : List Nat} {rs : List α}
    (h : withRows p cs rs = true) : ∀ c ∈ cs, ∃ r, p c r = true := by
  induction cs generalizing rs with
  | nil => simp
  | cons c cs ih =>
    cases rs with
    | nil => cases h
    | cons r rs =>
      rw [withRows,Bool.and_eq_true] at h
      exact List.forall_mem_cons.mpr ⟨⟨r,h.1⟩,ih h.2⟩

theorem rows_ok {t : Index} {cs : List Nat} (rs : List (List Nat))
    (h : withRows (fun c r => row n t c (2^n) r) cs rs = true) :
    ∀ c ∈ cs, Supports n t c := by
  intro c hc
  obtain ⟨r,hr⟩ := withRows_ok h c hc
  exact row_ok hr

def Covers (n : Nat) (cs : List Nat) :=
  ∀ G : Graph (Fin n), ∃ c ∈ cs, Iso G (graph n c)

theorem empty_covers : Covers 0 [0] := by
  intro G
  exact ⟨0,List.mem_cons_self,⟨⟨id,fun _ _ h => h,fun x _ => Fin.elim0 x⟩⟩⟩

theorem covers_succ {prev cs : List Nat} {t : Index} (h : Covers n prev)
    (ht : t.codes = cs) (hs : ∀ c ∈ prev, Supports n t c) : Covers (n+1) cs := by
  intro G
  obtain ⟨c,hc,hi⟩ := h (initial G)
  obtain ⟨e⟩ := hi.symm
  obtain ⟨s,hlt,hiso⟩ := lift_vertex G c e
  obtain ⟨d,hd,hd'⟩ := hs c hc s hlt
  exact ⟨d,ht ▸ hd,hiso.symm.trans hd'⟩

def increasing : List Nat → Bool
  | [] | [_] => true
  | x :: y :: xs => decide (x < y) && increasing (y :: xs)

theorem increasing_ok {l : List Nat} (h : increasing l = true) :
    l.Pairwise (· < ·) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y ys =>
      rw [increasing,Bool.and_eq_true,decide_eq_true_eq] at h
      have hp := ih h.2
      refine .cons ?_ hp
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact h.1
      exact Nat.lt_trans h.1 ((List.pairwise_cons.mp hp).1 z hz)

def separate (n : Nat) (cs : List Nat) :=
  increasing ((cs.map (fun c => signature (graph n c))).mergeSort)

def Distinct (n : Nat) (cs : List Nat) :=
  cs.Pairwise (fun c d => ¬ Iso (graph n c) (graph n d))

theorem separate_ok {cs : List Nat} (h : separate n cs = true) : Distinct n cs := by
  have hn := (List.mergeSort_perm _ _).nodup
    ((increasing_ok h).imp (fun lt => Nat.ne_of_lt lt))
  exact (List.pairwise_map.mp hn).imp (fun hne hi => hne (signature_eq hi))

end UP0511.Census
