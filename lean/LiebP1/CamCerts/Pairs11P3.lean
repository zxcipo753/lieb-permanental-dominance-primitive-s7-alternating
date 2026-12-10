module

public import LiebP1.CamCerts.Pairs11Data

@[expose] public section

namespace LiebP1.CamCerts

open LiebP1.SpecGate

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem pairs11_step_3_ok :
    (((intPartitions 11).drop 42).take 14).foldl (pairs11StepFn (combsGo 11 2 0)) pairs11Lit2 = pairs11Lit3 := by decide

end LiebP1.CamCerts
