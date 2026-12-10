module

public import LiebP1.CamCerts.Grid9Data

@[expose] public section

namespace LiebP1.CamCerts

open LiebP1.SpecGate

set_option maxRecDepth 4096 in
theorem g9_m4 : mergeHist grid9PartLit4 grid9MergeLit3 = grid9MergeLit4 := by decide

set_option maxRecDepth 4096 in
theorem g9_m5 : mergeHist grid9PartLit5 grid9MergeLit4 = grid9MergeLit5 := by decide

set_option maxRecDepth 4096 in
theorem g9_m6 : mergeHist grid9PartLit5 grid9MergeLit5 = grid9MergeLit6 := by decide

set_option maxRecDepth 4096 in
theorem g9_m7 : mergeHist grid9PartLit4 grid9MergeLit6 = grid9MergeLit7 := by decide

end LiebP1.CamCerts
