module

public import UP0511.Bound.Deletion

@[expose] public section

/-! Entry 4 of the certificates array in the accompanying certificates.json.
The cut points are a missing diagonal for each non-triangle. -/

namespace UP0511.Data04

def graph : Graph (Fin 7) :=
  Graph.ofEdges [(0,1), (0,2), (0,3), (1,4), (1,5), (2,4), (2,6), (3,5), (3,6), (4,5), (4,6), (5,6)]

def chain : Chain (Fin 7) :=
  [(⟨1, [], 4, [5]⟩, -1657093432416088),
   (⟨2, [], 4, [6]⟩, -4831176187112),
   (⟨3, [], 5, [6]⟩, 1),
   (⟨4, [], 5, [6]⟩, 344),
   (⟨0, [1], 4, [2]⟩, 1652276259637528),
   (⟨0, [1], 5, [3]⟩, -1657093391708159),
   (⟨0, [2], 6, [3]⟩, -4831176069121),
   (⟨1, [4], 6, [5]⟩, 118336),
   (⟨2, [4], 5, [6]⟩, 40707584),
   (⟨3, [5], 4, [6]⟩, 14003408896),
   (⟨0, [1], 5, [6, 2]⟩, -40589593),
   (⟨0, [1], 4, [6, 3]⟩, 4817172660224),
   (⟨0, [2], 4, [5, 3]⟩, 1657107395117056)]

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
    [[0, 2, 1, 0, 1, 1, 0], [0, 1, 0, 1, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0]],
    [[2, 0, 1, 1, 0, 0, 0], [1, 0, 1, 0, 1, 0, 0], [2, 0, 2, 1, 1, 0, 1], [1, 0, 0, 1, 0, 0, 0]],
    [[2, 1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 1, 0, 0], [2, 2, 0, 1, 1, 1, 0], [1, 0, 0, 1, 0, 0, 0]],
    [[2, 1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 1, 0], [2, 2, 1, 0, 1, 1, 0], [1, 0, 1, 0, 0, 0, 0]],
    [[2, 1, 1, 1, 0, 0, 0], [1, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 0, 0, 0], [2, 2, 1, 1, 0, 1, 0], [1, 0, 0, 1, 0, 0, 0]],
    [[2, 1, 1, 1, 0, 0, 0], [1, 1, 1, 0, 1, 0, 0], [1, 0, 0, 1, 0, 0, 0], [2, 2, 1, 1, 1, 0, 0], [1, 0, 1, 0, 0, 0, 0]],
    [[2, 1, 1, 1, 0, 0, 0], [1, 1, 1, 0, 1, 0, 0], [1, 0, 0, 1, 0, 0, 0], [2, 1, 2, 1, 1, 0, 0], [1, 1, 0, 0, 0, 0, 0]]]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem deletions : Search.AllDeletions graph deletionRows := by
  decide +kernel

theorem minimal : Search.Minimal graph :=
  Search.minimal_of_deletions excluded deletions

end UP0511.Data04
