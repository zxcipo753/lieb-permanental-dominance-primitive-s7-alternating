module

public import LiebP1.PrimitiveCore

@[expose] public section

namespace LiebP1.CamCerts

open LiebP1.SpecGate
open LiebP1.PrimitiveCore

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem cam_grid_7_ok : checkCameronAction 49 (gridHistFull 7) = true := by decide

end LiebP1.CamCerts
