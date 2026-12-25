module

public import Checks.Seven
public import Checks.Wheel5
public import UP0511.Infinite

@[expose] public section

/-! # The two drawings in Section 6 -/
namespace UP0511

theorem Wheel5.figure : Wheel5.graph = (Wheel.mk 5 (by decide) (by decide)).graph := by
  let r : Wheel := ⟨5,by decide,by decide⟩
  have he : ∀ i j, Wheel5.graph.adj i j = r.graph.adj i j := by
    unfold r
    decide +kernel
  have eq : Wheel5.graph.adj = r.graph.adj := funext (fun x => funext (he x))
  have ext {m : Nat} {G H : Graph (Fin m)} (h : G.adj = H.adj) : G = H := by
    cases G; cases H; cases h; rfl
  exact ext eq

namespace Seven
open Cycle

def triangle : Polygon (Fin 7) := ⟨4,[],5,[6]⟩

def rightSide : Chain (Fin 7) :=
  [(⟨0,[1],4,[2]⟩,1), (⟨0,[1],5,[3]⟩,-1), (⟨0,[2],6,[3]⟩,1),
   (⟨1,[4],6,[5]⟩,-1), (⟨2,[4],5,[6]⟩,1), (⟨3,[5],4,[6]⟩,-1)]

theorem triangle_legal : triangle.Legal graph := by decide +kernel

theorem six_quads : ∀ a ∈ rightSide, a.1.Legal graph ∧ a.1.vertices.length = 4 := by
  decide +kernel

/-- Adjacency of the second diagonal distinguishes the three holes
from the three diamonds with diagonals 45, 46 and 56. -/
theorem diagonals :
    graph.adj 1 2 = false ∧ graph.adj 1 3 = false ∧ graph.adj 2 3 = false ∧
    graph.adj 4 5 = true ∧ graph.adj 4 6 = true ∧ graph.adj 5 6 = true := by
  decide +kernel

theorem twice (d : Fin 7 → Fin 7 → Int) (hd : Skew d) :
    2 * triangle.imbalance d = integral rightSide d := by
  have he := verified.balance.cancel d hd
  change integral ((triangle,2) :: negate rightSide) d = 0 at he
  unfold integral at *
  rw [evalChain,eval_negate] at he
  omega

theorem torsion :
    let a := polygon triangle triangle_legal
    scale 2 a = zero graph ∧ epsilon a = 1 := by
  dsimp only
  constructor
  · apply (cls_eq (x := (Cycle.Sum.one triangle triangle_legal).mul 2)
      (y := Cycle.Sum.nil graph)).mpr
    refine ⟨⟨rightSide,fun a ha => (six_quads _ ha).1⟩,
      fun a ha => (six_quads _ ha).2,?_⟩
    intro d hd
    rw [Cycle.Sum.val_mul,Cycle.Sum.val_one,Cycle.Sum.val_nil,Int.sub_zero]
    exact twice d hd
  · rw [epsilon_polygon]; rfl

theorem singleton : weights chain = [2] := by decide +kernel

theorem no_universal : ∀ x : Fin 7, ∃ y, x ≠ y ∧ graph.adj x y = false := by
  have he : ∀ x : Fin 7, ∃ y ∈ Search.numbers 7, x ≠ y ∧ graph.adj x y = false := by
    decide +kernel
  intro x
  obtain ⟨y,_,h⟩ := he x
  exact ⟨y,h⟩

end Seven
end UP0511
