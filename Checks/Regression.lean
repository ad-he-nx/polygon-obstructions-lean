module

public import Checks.Wheel5
public import Checks.Seven

@[expose] public section

/-! Small tests of the checker: cases that must be rejected, signs, and the
conditions on polygons. -/
namespace UP0511.Regression

-- A cancelled pair of triangles admits an equal partition.
def triangle : Graph (Fin 3) := Graph.ofEdges [(0,1),(1,2),(2,0)]
def face : Polygon (Fin 3) := ⟨0,[],1,[2]⟩
example : check triangle [(face,1),(face,-1)] = false := by decide +kernel
example : check triangle [(face,1)] = false := by decide +kernel
example : check triangle [] = false := by decide +kernel

-- Removing the triangle term destroys the short wheel certificate.
example : check Wheel5.graph Wheel5.chain.tail = false := by decide +kernel

-- A five-cycle with a chord fails the induced-polygon condition.
def chorded : Graph (Fin 5) := Graph.ofEdges [(0,1),(1,2),(2,3),(3,4),(4,0),(1,3)]
def five : Polygon (Fin 5) := ⟨0,[1],2,[3,4]⟩
example : ¬ five.Legal chorded := by decide +kernel

-- A complete four-vertex graph cannot supply a diamond perimeter.
def complete : Graph (Fin 4) := Graph.ofEdges [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def four : Polygon (Fin 4) := ⟨0,[1],2,[3]⟩
example : ¬ four.Legal complete := by decide +kernel

example : weights Seven.chain = [2] := by decide +kernel
example : weights Wheel5.chain = [2] := by decide +kernel
example : possible [1,2,3] 0 = true := by decide +kernel
example : possible [2,2,2] 0 = false := by decide +kernel

-- The zero-vertex case uses the empty word.
example (G : Graph (Fin 0)) : WordRepresentable G := by
  exact ⟨[],fun x => Fin.elim0 x,fun x => Fin.elim0 x⟩

-- A zero weight is not allowed, even on a quadrilateral of radius zero.
example : check Seven.graph ((⟨0,[1],4,[2]⟩,0) :: Seven.chain) = false := by decide +kernel

-- The main statements applied to the examples.
example : ∃ L, check Seven.graph L = true ∧ SizeBound 7 L :=
  (bounded_check_iff _).mp Seven.excluded

example : Wheel5.graph ∈ Search.minimalGraphs 6 :=
  (Search.minimalGraphs_spec _).2 _ |>.mpr Wheel5.minimal

example : Search.minimalGraphs 0 = [] := by decide +kernel

end UP0511.Regression
