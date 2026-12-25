module

public import UP0511.Bound.Deletion

@[expose] public section

/-! Entry 1 of the certificates array in the accompanying certificates.json.
The cut points are a missing diagonal for each non-triangle. -/

namespace UP0511.Data01

def graph : Graph (Fin 6) :=
  Graph.ofEdges [(0,1), (0,2), (0,5), (1,3), (1,5), (2,4), (2,5), (3,4), (3,5), (4,5)]

def chain : Chain (Fin 6) :=
  [(⟨0, [], 1, [5]⟩, -478952814241),
   (⟨0, [], 2, [5]⟩, 478942548839),
   (⟨1, [], 3, [5]⟩, -481170187945),
   (⟨2, [], 4, [5]⟩, -2227592235),
   (⟨3, [], 4, [5]⟩, 1),
   (⟨1, [5], 2, [0]⟩, 217),
   (⟨0, [1], 3, [5]⟩, 47089),
   (⟨0, [2], 4, [5]⟩, 10218313),
   (⟨1, [3], 4, [5]⟩, 2217373921),
   (⟨2, [4], 3, [5]⟩, 481170140857),
   (⟨0, [1], 3, [4, 2]⟩, 478952766935)]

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
    [[0, 2, 1, 1, 0, 1], [0, 0, 1, 0, 0, 0], [0, 1, 0, 1, 0, 0]],
    [[2, 0, 1, 1, 0, 1], [0, 0, 0, 1, 0, 0], [1, 0, 1, 0, 0, 0]],
    [[2, 1, 0, 0, 1, 1], [0, 0, 0, 0, 1, 0], [1, 1, 0, 0, 0, 0]],
    [[2, 2, 1, 0, 0, 1], [1, 0, 1, 0, 0, 0]],
    [[2, 1, 2, 0, 0, 1], [1, 1, 0, 0, 0, 0]],
    [[2, 1, 1, 0, 0, 0], [1, 1, 0, 1, 0, 0], [1, 0, 1, 0, 0, 0], [2, 2, 1, 1, 0, 0]]]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem deletions : Search.AllDeletions graph deletionRows := by
  decide +kernel

theorem minimal : Search.Minimal graph :=
  Search.minimal_of_deletions excluded deletions

end UP0511.Data01
