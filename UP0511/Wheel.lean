module

public import UP0511.Quotient.Rank
public import UP0511.Coloring
public import UP0511.Bound.Deletion

@[expose] public section

/-! # Odd wheels of arbitrary rim length, Section 6

The vertices 0 through q−1 form the rim and vertex q is the hub.
An alternating sum of q diamonds cancels every triangle but the first,
which occurs twice. All index arithmetic includes the wrap around the rim.
-/
namespace UP0511
structure Wheel where
  q : Nat
  large : 5 ≤ q
  odd : q % 2 = 1

namespace Wheel
variable (r : Wheel)

def hub : Fin (r.q+1) := Fin.last _
def rim (i : Nat) : Fin (r.q+1) :=
  ⟨i % r.q,Nat.lt_trans (Nat.mod_lt i (by have := r.large; omega)) (Nat.lt_succ_self _)⟩

def Adj (x y : Fin (r.q+1)) : Prop :=
  x ≠ y ∧ (x.val = r.q ∨ y.val = r.q ∨ x.val+1 = y.val ∨ y.val+1 = x.val ∨
    (x.val = 0 ∧ y.val+1 = r.q) ∨ (y.val = 0 ∧ x.val+1 = r.q))

instance (x y : Fin (r.q+1)) : Decidable (r.Adj x y) := by unfold Adj; infer_instance

def graph : Graph (Fin (r.q+1)) where
  adj x y := decide (r.Adj x y)
  symm x y := by
    have h : r.Adj x y ↔ r.Adj y x := by unfold Adj; omega
    simp [h]
  loopless x := by simp [Adj]

theorem edge (x y) : r.graph.adj x y = true ↔ r.Adj x y := by simp [graph]

theorem rim_lt (i : Nat) : (r.rim i).val < r.q :=
  Nat.mod_lt _ (by have := r.large; omega)

theorem spoke (i : Nat) : r.graph.adj r.hub (r.rim i) = true := by
  rw [edge,Adj]
  have := r.rim_lt i
  have hh : r.hub.val = r.q := rfl
  omega

theorem rim_next (i : Nat) : (r.rim (i+1)).val = (r.rim i).val+1 ∨
    ((r.rim i).val+1 = r.q ∧ (r.rim (i+1)).val = 0) := by
  have h := r.large
  have hv := r.rim_lt i
  change (i+1) % r.q = i % r.q + 1 ∨ (i % r.q + 1 = r.q ∧ (i+1) % r.q = 0)
  rw [Nat.add_mod i 1,Nat.mod_eq_of_lt (show 1 < r.q by omega)]
  change i % r.q < r.q at hv
  by_cases hs : i % r.q + 1 = r.q
  · exact .inr ⟨hs,by rw [hs,Nat.mod_self]⟩
  exact .inl (Nat.mod_eq_of_lt (by omega))

theorem consecutive (i : Nat) : r.graph.adj (r.rim i) (r.rim (i+1)) = true := by
  rw [edge,Adj]
  have := r.rim_next i
  have := r.large
  omega

theorem gap (i : Nat) : r.rim i ≠ r.rim (i+2) ∧ r.graph.adj (r.rim i) (r.rim (i+2)) = false := by
  have := r.rim_next i
  have h2 := r.rim_next (i+1)
  rw [show i+1+1 = i+2 from rfl] at h2
  have := r.rim_lt i
  have := r.rim_lt (i+2)
  have := r.large
  simp only [Bool.eq_false_iff, ne_eq, edge,Adj]
  omega

def tri (i : Nat) : Polygon (Fin (r.q+1)) := ⟨r.hub,[],r.rim i,[r.rim (i+1)]⟩
def diamond (i : Nat) : Polygon (Fin (r.q+1)) :=
  ⟨r.rim i,[r.rim (i+1)],r.rim (i+2),[r.hub]⟩

theorem tri_legal (i : Nat) : (r.tri i).Legal r.graph := by
  have ha := r.spoke i
  have hb := r.spoke (i+1)
  have hc := r.consecutive i
  simp [tri,Polygon.Legal,Polygon.vertices,Polygon.sides,route,ha,hc,Graph.flip hb,
    Graph.distinct ha,Graph.distinct hb,Graph.distinct hc]

theorem diamond_legal (i : Nat) : (r.diamond i).Legal r.graph := by
  have ha := r.consecutive i
  have hb := r.consecutive (i+1)
  have hc := Graph.flip (r.spoke (i+2))
  have hd := r.spoke i
  simp [diamond,Polygon.Legal,Polygon.vertices,Polygon.sides,route,ha,hb,hc,hd,
    Graph.distinct ha,Graph.distinct hb,Graph.distinct hc,(Graph.distinct hd).symm,
    (Graph.distinct (r.spoke (i+1))).symm,(r.gap i).1,(r.gap i).2]

theorem diamond_sum (d : Fin (r.q+1) → Fin (r.q+1) → Int) (hd : Skew d) (i : Nat) :
    (r.diamond i).imbalance d = (r.tri i).imbalance d + (r.tri (i+1)).imbalance d := by
  simp only [diamond,tri,Polygon.imbalance,Polygon.sides,route,List.cons_append,
    List.nil_append,along,show i+1+1 = i+2 from rfl]
  have := hd r.hub (r.rim (i+1))
  omega

def alt (k : Nat) : Int := if k%2 = 0 then 1 else -1
def diamonds : Nat → Chain (Fin (r.q+1))
  | 0 => []
  | k+1 => (r.diamond k,alt k) :: diamonds k
def chain := (r.tri 0,(-2 : Int)) :: r.diamonds r.q

theorem telescoping (d : Fin (r.q+1) → Fin (r.q+1) → Int) (hd : Skew d) (k : Nat) :
    integral (r.diamonds k) d =
      (r.tri 0).imbalance d - alt k * (r.tri k).imbalance d := by
  unfold integral
  induction k with
  | zero => simp [diamonds,evalChain,alt]
  | succ k ih =>
    rw [diamonds,evalChain,ih,r.diamond_sum d hd k]
    have ha : alt (k+1) = -alt k := by unfold alt; split <;> split <;> omega
    rw [ha,Int.neg_mul,Int.mul_add]
    omega

theorem twice (d : Fin (r.q+1) → Fin (r.q+1) → Int) (hd : Skew d) :
    integral (r.diamonds r.q) d = 2 * (r.tri 0).imbalance d := by
  have ht : r.tri r.q = r.tri 0 := by
    have h0 : r.rim r.q = r.rim 0 := Fin.ext (by simp [rim])
    have h1 : r.rim (r.q+1) = r.rim 1 := Fin.ext (Nat.add_mod_left _ _)
    simp [tri,h0,h1]
  rw [r.telescoping _ hd,ht,show alt r.q = -1 by simp [alt,r.odd]]
  omega

theorem packet (k : Nat) :
    (∀ a ∈ r.diamonds k, a.1.Legal r.graph ∧ a.2 ≠ 0 ∧ a.1.vertices.length = 4) ∧
    weights (r.diamonds k) = [] := by
  induction k with
  | zero => simp [diamonds,weights]
  | succ k ih =>
    rw [diamonds,weights,ih.2]
    exact ⟨List.forall_mem_cons.mpr ⟨⟨r.diamond_legal _,by change alt k ≠ 0; unfold alt; split <;> decide,rfl⟩,ih.1⟩,rfl⟩

theorem singleton : weights r.chain = [2] := by
  rw [chain,weights,(r.packet _).2]
  rfl

theorem verified : Certificate r.graph r.chain := by
  constructor
  · refine List.forall_mem_cons.mpr ⟨⟨r.tri_legal _,by change (-2:Int) ≠ 0; decide⟩,?_⟩
    exact fun a h => ⟨((r.packet _).1 a h).1,((r.packet _).1 a h).2.1⟩
  · intro x y
    have he := r.twice (probe x y) (probe_skew _ _)
    unfold integral at *
    rw [chain,evalChain,he]
    omega
  · rw [r.singleton,equalPartition_iff]; decide

theorem contains (k i : Nat) (h : i < k) : (r.diamond i,alt i) ∈ r.diamonds k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [diamonds,List.mem_cons]
    by_cases he : i = k
    · exact .inl (by rw [he])
    exact .inr (ih (by omega))

theorem gluing : Gluing r.graph := by
  apply (family_iff_gluing _).mp
  refine ⟨r.chain,r.verified,?_⟩
  intro x
  by_cases h : x.val < r.q
  · have eq : r.rim x.val = x := Fin.ext (Nat.mod_eq_of_lt h)
    exact ⟨_,List.mem_cons_of_mem _ (r.contains _ _ h),
      List.mem_cons.mpr (.inl eq.symm)⟩
  have eq : x = r.hub := Fin.ext (by change x.val = r.q; omega)
  exact ⟨_,List.mem_cons_self,List.mem_cons.mpr (.inl eq)⟩

theorem torsion :
    let a := Cycle.polygon _ (r.tri_legal 0)
    Cycle.scale 2 a = Cycle.zero r.graph ∧ Cycle.epsilon a = 1 := by
  dsimp only
  let q : Cycle.Sum r.graph :=
    ⟨r.diamonds r.q,fun a ha => ((r.packet _).1 a ha).1⟩
  constructor
  · apply (Cycle.cls_eq (x := (Cycle.Sum.one _ (r.tri_legal 0)).mul 2)
      (y := Cycle.Sum.nil r.graph)).mpr
    refine ⟨q,fun a ha => ((r.packet _).1 a ha).2.2,?_⟩
    intro d hd
    rw [Cycle.Sum.val_mul,Cycle.Sum.val_one,Cycle.Sum.val_nil,Int.sub_zero]
    exact (r.twice d hd).symm
  · rw [Cycle.epsilon_polygon]; rfl

end Wheel
end UP0511
