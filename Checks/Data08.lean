module

public import UP0511.Bound.Deletion

@[expose] public section

/-! Entry 8 of the certificates array in the accompanying certificates.json.
The cut points are a missing diagonal for each non-triangle. -/

namespace UP0511.Data08

def graph : Graph (Fin 7) :=
  Graph.ofEdges [(0,3), (0,6), (1,4), (1,6), (2,5), (2,6), (3,4), (3,5), (3,6), (4,5), (4,6), (5,6)]

def chain : Chain (Fin 7) :=
  [(⟨0, [], 3, [6]⟩, -118680),
   (⟨1, [], 4, [6]⟩, -14044116480),
   (⟨2, [], 5, [6]⟩, -1661924567777280),
   (⟨3, [], 4, [5]⟩, 1),
   (⟨3, [], 4, [6]⟩, 40707239),
   (⟨3, [], 5, [6]⟩, 4817172541889),
   (⟨4, [], 5, [6]⟩, 1657093391708159),
   (⟨0, [3], 4, [6]⟩, 344),
   (⟨0, [3], 5, [6]⟩, 118336),
   (⟨1, [4], 3, [6]⟩, 40707584),
   (⟨1, [4], 5, [6]⟩, 14003408896),
   (⟨2, [5], 3, [6]⟩, 4817172660224),
   (⟨2, [5], 4, [6]⟩, 1657107395117056)]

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
    [[0, 2, 1, 1, 1, 0, 1], [0, 0, 1, 1, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0]],
    [[2, 0, 1, 1, 0, 0, 1], [1, 0, 2, 1, 0, 1, 1], [1, 0, 0, 1, 0, 0, 0]],
    [[2, 1, 0, 1, 0, 0, 1], [1, 2, 0, 1, 1, 0, 1], [1, 0, 0, 1, 0, 0, 0]],
    [[2, 2, 1, 0, 1, 0, 1], [0, 1, 1, 0, 1, 0, 0], [1, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0]],
    [[2, 2, 1, 1, 0, 0, 1], [1, 0, 1, 1, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0]],
    [[2, 1, 2, 1, 0, 0, 1], [1, 1, 0, 1, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0]],
    [[2, 2, 0, 1, 1, 0, 0], [2, 0, 1, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0]]]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem deletions : Search.AllDeletions graph deletionRows := by
  decide +kernel

theorem minimal : Search.Minimal graph :=
  Search.minimal_of_deletions excluded deletions

end UP0511.Data08
