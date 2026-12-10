module

public import LiebP1.CamCerts.Grid9Data

@[expose] public section

namespace LiebP1.CamCerts

open LiebP1.SpecGate

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem grid9_part_0_ok : gridHistPart 9 0 = grid9PartLit0 := by decide

end LiebP1.CamCerts
