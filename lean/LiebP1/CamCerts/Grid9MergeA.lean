module

public import LiebP1.CamCerts.Grid9Data

@[expose] public section

namespace LiebP1.CamCerts

open LiebP1.SpecGate

set_option maxRecDepth 4096 in
theorem g9_m0 : mergeHist grid9PartLit0 [] = grid9MergeLit0 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem g9_m1 : mergeHist grid9PartLit1 grid9MergeLit0 = grid9MergeLit1 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem g9_m2 : mergeHist grid9PartLit2 grid9MergeLit1 = grid9MergeLit2 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem g9_m3 : mergeHist grid9PartLit3 grid9MergeLit2 = grid9MergeLit3 := by decide

end LiebP1.CamCerts
