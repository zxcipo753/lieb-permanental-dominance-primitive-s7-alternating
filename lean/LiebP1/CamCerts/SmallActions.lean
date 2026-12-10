module

public import LiebP1.PrimitiveCore

@[expose] public section

namespace LiebP1.CamCerts

open LiebP1.SpecGate
open LiebP1.PrimitiveCore

set_option maxRecDepth 4096 in
theorem cam_triples_7_ok : checkCameronAction (choose 7 3) (subsetsHist 7 3 false) = true := by decide

set_option maxRecDepth 4096 in
theorem cam_triples_8_ok : checkCameronAction (choose 8 3) (subsetsHist 8 3 false) = true := by decide

set_option maxRecDepth 4096 in
theorem cam_pairs_6_ok : checkCameronAction (choose 6 2) (subsetsHist 6 2 true) = true := by decide

set_option maxRecDepth 4096 in
theorem cam_pairs_7_ok : checkCameronAction (choose 7 2) (subsetsHist 7 2 true) = true := by decide

set_option maxRecDepth 4096 in
theorem cam_pairs_8_ok : checkCameronAction (choose 8 2) (subsetsHist 8 2 false) = true := by decide

set_option maxRecDepth 4096 in
theorem cam_pairs_9_ok : checkCameronAction (choose 9 2) (subsetsHist 9 2 false) = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem cam_pairs_10_ok : checkCameronAction (choose 10 2) (subsetsHist 10 2 false) = true := by decide

set_option maxRecDepth 4096 in
theorem cam_grid_5_ok : checkCameronAction 25 (gridHistFull 5) = true := by decide

set_option maxRecDepth 4096 in
theorem cam_grid_6_ok : checkCameronAction 36 (gridHistFull 6) = true := by decide

end LiebP1.CamCerts
