module

public import LiebP1.PSL27W4.Common

@[expose] public section

namespace LiebP1.PSL27W4

open LiebP1.SpecGate
open LiebP1.PSL27Certs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem w4_chunk_3 :
    ((w4Intervals.drop 12).take 4).all (checkW4Interval w4Tbl1Lit w4Tbl2Lit) = true := by
  decide

end LiebP1.PSL27W4
