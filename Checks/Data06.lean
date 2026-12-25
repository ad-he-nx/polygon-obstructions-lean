module

public import UP0511.Bound.Deletion

@[expose] public section

/-! Entry 6 of the certificates array in the accompanying certificates.json.
The cut points are a missing diagonal for each non-triangle. -/

namespace UP0511.Data06

def graph : Graph (Fin 7) :=
  Graph.ofEdges [(0,3), (0,4), (0,6), (1,3), (1,5), (1,6), (2,4), (2,5), (2,6), (3,4), (3,5), (3,6), (4,5), (4,6), (5,6)]

def chain : Chain (Fin 7) :=
  [(⟨0, [], 3, [4]⟩, 112108174386738365581621067371698936088),
   (⟨0, [], 3, [6]⟩, -112108174386738365582192769437017729304),
   (⟨0, [], 4, [6]⟩, 112108174386738365385527258953349454104),
   (⟨1, [], 3, [5]⟩, 2745981781256034825651737329665),
   (⟨1, [], 3, [6]⟩, -2753987558847286126926080831489),
   (⟨1, [], 5, [6]⟩, 1),
   (⟨2, [], 4, [5]⟩, 111782281276944676763670216872543912280),
   (⟨2, [], 4, [6]⟩, -112108177140725856775974902144646152536),
   (⟨2, [], 5, [6]⟩, 344),
   (⟨3, [], 4, [5]⟩, -111782278530962963160567678570771064664),
   (⟨3, [], 4, [6]⟩, 118336),
   (⟨3, [], 5, [6]⟩, -196665505652532914009),
   (⟨4, [], 5, [6]⟩, 40707584),
   (⟨0, [3], 1, [6]⟩, 14003408896),
   (⟨0, [4], 2, [6]⟩, 4817172660224),
   (⟨0, [3], 5, [4]⟩, 1657107395117056),
   (⟨0, [3], 5, [6]⟩, 570044943920267264),
   (⟨0, [4], 5, [6]⟩, 196095460708571938816),
   (⟨1, [5], 2, [6]⟩, 67456838483748746952704),
   (⟨1, [3], 4, [5]⟩, 23205152438409568951730176),
   (⟨1, [3], 4, [6]⟩, 7982572438812891719395180544),
   (⟨1, [5], 4, [6]⟩, 2746004918951634751471942107136),
   (⟨2, [4], 3, [5]⟩, 944625692119362354506348084854784),
   (⟨2, [4], 3, [6]⟩, 324951238089060649950183741190045696),
   (⟨2, [5], 3, [6]⟩, 111783225902636863582863206969375719424)]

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
    [[0, 2, 1, 1, 0, 1, 1], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0], [0, 1, 1, 1, 0, 1, 0]],
    [[2, 0, 1, 1, 1, 0, 1], [0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0], [1, 0, 1, 1, 1, 0, 0]],
    [[2, 1, 0, 1, 1, 0, 1], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0], [1, 1, 0, 1, 1, 0, 0]],
    [[2, 1, 1, 0, 1, 0, 1], [0, 1, 1, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0]],
    [[2, 1, 1, 1, 0, 0, 1], [0, 1, 1, 0, 0, 0, 0], [1, 1, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0]],
    [[1, 2, 1, 1, 0, 0, 1], [1, 0, 1, 0, 0, 0, 0], [1, 1, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0]],
    [[2, 1, 0, 1, 1, 0, 0], [1, 0, 1, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0]]]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem deletions : Search.AllDeletions graph deletionRows := by
  decide +kernel

theorem minimal : Search.Minimal graph :=
  Search.minimal_of_deletions excluded deletions

end UP0511.Data06
