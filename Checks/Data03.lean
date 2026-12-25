module

public import UP0511.Bound.Deletion

@[expose] public section

/-! Entry 3 of the certificates array in the accompanying certificates.json.
The cut points are a missing diagonal for each non-triangle. -/

namespace UP0511.Data03

def graph : Graph (Fin 7) :=
  Graph.ofEdges [(0,1), (0,2), (0,3), (1,4), (1,5), (2,3), (2,4), (2,6), (3,5), (3,6), (4,5), (4,6), (5,6)]

def chain : Chain (Fin 7) :=
  [(⟨0, [], 2, [3]⟩, -67652935601578717535809),
   (⟨1, [], 4, [5]⟩, 195525415778655080104),
   (⟨2, [], 3, [6]⟩, 67652933939640146349633),
   (⟨2, [], 4, [6]⟩, -67652933939640186938536),
   (⟨3, [], 5, [6]⟩, 1),
   (⟨4, [], 5, [6]⟩, 344),
   (⟨0, [1], 4, [2]⟩, -67652363899527442740392),
   (⟨0, [1], 5, [3]⟩, 196097117829970464769),
   (⟨0, [2], 6, [3]⟩, 118336),
   (⟨1, [4], 6, [5]⟩, 40707584),
   (⟨2, [3], 5, [4]⟩, 14003408896),
   (⟨3, [6], 4, [2]⟩, 4817172660224),
   (⟨2, [3], 5, [6]⟩, 1657107395117056),
   (⟨2, [4], 5, [6]⟩, 570044943920267264),
   (⟨3, [5], 4, [6]⟩, 196095460708571938816),
   (⟨0, [1], 5, [6, 2]⟩, -571702051274677081),
   (⟨0, [1], 4, [6, 3]⟩, 67456838483748746952704)]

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
    [[0, 2, 1, 0, 1, 1, 0], [0, 1, 1, 1, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0]],
    [[2, 0, 1, 1, 0, 0, 0], [1, 0, 1, 0, 1, 0, 0], [2, 0, 2, 1, 1, 0, 1]],
    [[2, 1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 1, 0, 0], [2, 2, 0, 1, 1, 1, 0], [1, 0, 0, 1, 0, 0, 0]],
    [[2, 1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 1, 0], [2, 2, 1, 0, 1, 1, 0], [1, 0, 1, 0, 0, 0, 0]],
    [[2, 1, 1, 1, 0, 0, 0], [1, 0, 1, 1, 0, 0, 1], [1, 1, 0, 0, 0, 0, 0], [2, 1, 2, 1, 0, 0, 1]],
    [[2, 1, 1, 1, 0, 0, 0], [1, 1, 1, 0, 1, 0, 0], [1, 0, 1, 1, 0, 0, 0], [2, 2, 1, 1, 1, 0, 0]],
    [[2, 1, 1, 1, 0, 0, 0], [1, 1, 1, 0, 1, 0, 0], [1, 0, 1, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0], [2, 1, 2, 1, 1, 0, 0]]]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem deletions : Search.AllDeletions graph deletionRows := by
  decide +kernel

theorem minimal : Search.Minimal graph :=
  Search.minimal_of_deletions excluded deletions

end UP0511.Data03
