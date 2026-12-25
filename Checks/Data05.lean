module

public import UP0511.Bound.Deletion

@[expose] public section

/-! Entry 5 of the certificates array in the accompanying certificates.json.
The cut points are a missing diagonal for each non-triangle. -/

namespace UP0511.Data05

def graph : Graph (Fin 7) :=
  Graph.ofEdges [(0,3), (0,4), (0,5), (1,3), (1,4), (1,6), (2,4), (2,5), (2,6), (3,5), (3,6), (4,5), (4,6), (5,6)]

def chain : Chain (Fin 7) :=
  [(⟨0, [], 3, [5]⟩, -324003866392089793371111735228711016),
   (⟨0, [], 4, [5]⟩, 324003866392089792799409683872619112),
   (⟨1, [], 3, [6]⟩, 324948484078363911538710399076577729),
   (⟨1, [], 4, [6]⟩, -324951238065855498081814298985804225),
   (⟨2, [], 4, [5]⟩, 944625692119362354506348125562712),
   (⟨2, [], 4, [6]⟩, -944625692119166259045639512916312),
   (⟨2, [], 5, [6]⟩, 344),
   (⟨3, [], 5, [6]⟩, -2753987491389875941140022022040),
   (⟨4, [], 5, [6]⟩, 118336),
   (⟨0, [3], 1, [4]⟩, 324948492084208959628495436170441153),
   (⟨0, [4], 2, [5]⟩, 40707584),
   (⟨3, [5], 4, [0]⟩, 14003408896),
   (⟨0, [3], 6, [4]⟩, -944625692119166259040822340256089),
   (⟨0, [3], 6, [5]⟩, 1657107395117056),
   (⟨0, [4], 6, [5]⟩, 570044943920267264),
   (⟨1, [4], 2, [6]⟩, 196095460708571938816),
   (⟨1, [3], 5, [4]⟩, 67456838483748746952704),
   (⟨3, [6], 4, [1]⟩, 23205152438409568951730176),
   (⟨1, [3], 5, [6]⟩, 7982572438812891719395180544),
   (⟨1, [4], 5, [6]⟩, 2746004918951634751471942107136),
   (⟨2, [5], 3, [6]⟩, 944625692119362354506348084854784),
   (⟨3, [5], 4, [6]⟩, 324951238089060649950183741190045696)]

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
    [[0, 2, 1, 1, 1, 0, 1], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0], [0, 1, 1, 0, 1, 0, 0]],
    [[2, 0, 1, 1, 1, 1, 0], [0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0], [1, 0, 1, 0, 1, 0, 0]],
    [[2, 1, 0, 1, 1, 1, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0], [1, 1, 0, 0, 1, 1, 0], [1, 1, 0, 1, 0, 1, 0]],
    [[2, 1, 1, 0, 1, 1, 0], [0, 1, 1, 0, 0, 0, 0], [1, 0, 1, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0]],
    [[2, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0]],
    [[2, 1, 1, 1, 1, 0, 0], [0, 1, 1, 0, 0, 0, 0], [1, 1, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [1, 1, 1, 0, 1, 0, 0]],
    [[1, 2, 1, 1, 1, 0, 0], [1, 0, 1, 0, 0, 0, 0], [1, 1, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [1, 1, 1, 0, 1, 0, 0]]]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem deletions : Search.AllDeletions graph deletionRows := by
  decide +kernel

theorem minimal : Search.Minimal graph :=
  Search.minimal_of_deletions excluded deletions

end UP0511.Data05
