module

public import LiebP1.PrimitiveCore
public import LiebP1.CamCerts.Grid8Data
public import LiebP1.CamCerts.Grid8P0
public import LiebP1.CamCerts.Grid8P1
public import LiebP1.CamCerts.Grid8P2
public import LiebP1.CamCerts.Grid8P3
public import LiebP1.CamCerts.Grid8P4
public import LiebP1.CamCerts.Grid8P5

@[expose] public section

namespace LiebP1.CamCerts

open LiebP1.SpecGate
open LiebP1.PrimitiveCore

private theorem gridHistPart_6_eq_5 (m : Nat) : gridHistPart m 6 = gridHistPart m 5 := by
  unfold gridHistPart; rfl
private theorem gridHistPart_7_eq_4 (m : Nat) : gridHistPart m 7 = gridHistPart m 4 := by
  unfold gridHistPart; rfl

set_option maxRecDepth 4096 in
private theorem g8_m0 : mergeHist grid8PartLit0 [] = grid8MergeLit0 := by decide
set_option maxRecDepth 4096 in
private theorem g8_m1 : mergeHist grid8PartLit1 grid8MergeLit0 = grid8MergeLit1 := by decide
set_option maxRecDepth 4096 in
private theorem g8_m2 : mergeHist grid8PartLit2 grid8MergeLit1 = grid8MergeLit2 := by decide
set_option maxRecDepth 4096 in
private theorem g8_m3 : mergeHist grid8PartLit3 grid8MergeLit2 = grid8MergeLit3 := by decide
set_option maxRecDepth 4096 in
private theorem g8_m4 : mergeHist grid8PartLit4 grid8MergeLit3 = grid8MergeLit4 := by decide
set_option maxRecDepth 4096 in
private theorem g8_m5 : mergeHist grid8PartLit5 grid8MergeLit4 = grid8MergeLit5 := by decide
set_option maxRecDepth 4096 in
private theorem g8_m6 : mergeHist grid8PartLit5 grid8MergeLit5 = grid8MergeLit6 := by decide
set_option maxRecDepth 4096 in
private theorem g8_m7 : mergeHist grid8PartLit4 grid8MergeLit6 = grid8MergeLit7 := by decide

private theorem grid8_full_eq : gridHistFull 8 = grid8MergeLit7 := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  unfold gridHistFull
  rw [hr]
  simp only [List.foldl]
  rw [grid8_part_0_ok, g8_m0, grid8_part_1_ok, g8_m1, grid8_part_2_ok, g8_m2,
      grid8_part_3_ok, g8_m3, grid8_part_4_ok, g8_m4, grid8_part_5_ok, g8_m5,
      gridHistPart_6_eq_5 8, grid8_part_5_ok, g8_m6, gridHistPart_7_eq_4 8, grid8_part_4_ok, g8_m7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem cam_grid_8_lit_ok : checkCameronAction 64 grid8MergeLit7 = true := by decide

theorem cam_grid_8_ok : checkCameronAction 64 (gridHistFull 8) = true := by
  rw [grid8_full_eq]; exact cam_grid_8_lit_ok

end LiebP1.CamCerts
