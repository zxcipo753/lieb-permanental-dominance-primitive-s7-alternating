module

public import LiebP1.PrimitiveCore
public import LiebP1.CamCerts.Grid9Data
public import LiebP1.CamCerts.Grid9P0
public import LiebP1.CamCerts.Grid9P1
public import LiebP1.CamCerts.Grid9P2
public import LiebP1.CamCerts.Grid9P3
public import LiebP1.CamCerts.Grid9P4
public import LiebP1.CamCerts.Grid9P5
public import LiebP1.CamCerts.Grid9MergeA
public import LiebP1.CamCerts.Grid9MergeB

@[expose] public section

namespace LiebP1.CamCerts

open LiebP1.SpecGate
open LiebP1.PrimitiveCore

private theorem gridHistPart_6_eq_5 (m : Nat) : gridHistPart m 6 = gridHistPart m 5 := by
  unfold gridHistPart; rfl
private theorem gridHistPart_7_eq_4 (m : Nat) : gridHistPart m 7 = gridHistPart m 4 := by
  unfold gridHistPart; rfl

private theorem gridHistFull_unfold (m : Nat) :
    gridHistFull m =
      mergeHist (gridHistPart m 7) (mergeHist (gridHistPart m 6)
        (mergeHist (gridHistPart m 5) (mergeHist (gridHistPart m 4)
          (mergeHist (gridHistPart m 3) (mergeHist (gridHistPart m 2)
            (mergeHist (gridHistPart m 1) (mergeHist (gridHistPart m 0) []))))))) := by
  unfold gridHistFull
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hr]; rfl

private theorem mergeStep {a a' b b' c : CycleHist} (ha : a = a') (hb : b = b') (hc : mergeHist a' b' = c) :
    mergeHist a b = c := by
  rw [ha, hb]; exact hc

private theorem grid9_full_eq : gridHistFull 9 = grid9MergeLit7 := by
  have h0 := mergeStep grid9_part_0_ok (rfl : ([] : CycleHist) = []) g9_m0
  have h1 := mergeStep grid9_part_1_ok h0 g9_m1
  have h2 := mergeStep grid9_part_2_ok h1 g9_m2
  have h3 := mergeStep grid9_part_3_ok h2 g9_m3
  have h4 := mergeStep grid9_part_4_ok h3 g9_m4
  have h5 := mergeStep grid9_part_5_ok h4 g9_m5
  have h6 := mergeStep ((gridHistPart_6_eq_5 9).trans grid9_part_5_ok) h5 g9_m6
  have h7 := mergeStep ((gridHistPart_7_eq_4 9).trans grid9_part_4_ok) h6 g9_m7
  exact (gridHistFull_unfold 9).trans h7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cam_grid_9_lit_ok : checkCameronAction 81 grid9MergeLit7 = true := by decide

theorem cam_grid_9_ok : checkCameronAction 81 (gridHistFull 9) = true := by
  rw [grid9_full_eq]; exact cam_grid_9_lit_ok

end LiebP1.CamCerts
