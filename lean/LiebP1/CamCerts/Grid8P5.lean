module

public import LiebP1.CamCerts.Grid8Data

@[expose] public section

namespace LiebP1.CamCerts

open LiebP1.SpecGate

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem grid8_part_5_ok : gridHistPart 8 5 = grid8PartLit5 := by decide

end LiebP1.CamCerts
