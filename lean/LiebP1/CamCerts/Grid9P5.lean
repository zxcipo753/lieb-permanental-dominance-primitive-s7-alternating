module

public import LiebP1.CamCerts.Grid9Data

@[expose] public section

namespace LiebP1.CamCerts

open LiebP1.SpecGate

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem grid9_part_5_ok : gridHistPart 9 5 = grid9PartLit5 := by decide

end LiebP1.CamCerts
