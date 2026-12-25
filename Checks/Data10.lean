module

public import UP0511.Bound.Deletion

@[expose] public section

/-! Entry 10 of the certificates array in the accompanying certificates.json.
The cut points are a missing diagonal for each non-triangle. -/

namespace UP0511.Data10

def graph : Graph (Fin 7) :=
  Graph.ofEdges [(0,4), (0,5), (1,2), (1,4), (1,6), (2,5), (2,6), (3,4), (3,5), (3,6), (4,5), (4,6), (5,6)]

def chain : Chain (Fin 7) :=
  [(⟨0, [], 4, [5]⟩, -40825920),
   (⟨1, [], 2, [6]⟩, 67652933944443315482625),
   (⟨1, [], 4, [6]⟩, -67653505651311803527169),
   (⟨2, [], 5, [6]⟩, 1),
   (⟨3, [], 4, [5]⟩, -196095460708571820136),
   (⟨3, [], 4, [6]⟩, 196097117815967055528),
   (⟨3, [], 5, [6]⟩, 344),
   (⟨4, [], 5, [6]⟩, -570049761052220249),
   (⟨0, [4], 3, [5]⟩, 118336),
   (⟨0, [4], 6, [5]⟩, 40707584),
   (⟨1, [2], 5, [4]⟩, -67652933949274491551745),
   (⟨2, [6], 4, [1]⟩, 14003408896),
   (⟨1, [2], 5, [6]⟩, 4817172660224),
   (⟨1, [4], 3, [6]⟩, 1657107395117056),
   (⟨1, [4], 5, [6]⟩, 570044943920267264),
   (⟨2, [5], 3, [6]⟩, 196095460708571938816),
   (⟨2, [5], 4, [6]⟩, 67456838483748746952704)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem verified : Certificate graph chain := by
  apply check_iff.mp
  decide +kernel

theorem member : Family graph := by
  refine ⟨chain,verified,?_⟩
  decide +kernel

theorem excluded : ¬ WordRepresentable graph := verified.not_wordRepresentable

/-- The block at position x witnesses representability after deleting x. -/
def deletionRows : List (List (List Nat)) :=
  [
    [[0, 2, 1, 1, 1, 0, 1], [0, 0, 0, 1, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0]],
    [[2, 0, 1, 1, 1, 1, 0], [0, 0, 1, 1, 0, 0, 0], [1, 0, 0, 1, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0]],
    [[2, 1, 0, 1, 1, 1, 0], [0, 1, 0, 1, 0, 0, 0], [1, 0, 0, 1, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0]],
    [[2, 1, 0, 0, 1, 1, 0], [1, 1, 1, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0]],
    [[0, 2, 1, 1, 0, 0, 1], [1, 0, 0, 1, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0]],
    [[2, 1, 0, 1, 1, 0, 0], [0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]],
    [[1, 2, 1, 1, 1, 0, 0], [1, 0, 0, 1, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 1, 1, 0, 0]]]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem deletions : Search.AllDeletions graph deletionRows := by
  decide +kernel

theorem minimal : Search.Minimal graph :=
  Search.minimal_of_deletions excluded deletions

end UP0511.Data10
