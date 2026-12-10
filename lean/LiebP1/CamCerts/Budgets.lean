module

public import LiebP1.PrimitiveCore

@[expose] public section

namespace LiebP1.CamCerts

open LiebP1.SpecGate
open LiebP1.PrimitiveCore

theorem maroti_531_sharp : ¬ (maroti 531) ^ 2 ≤ 2 ^ ((531 + 2) / 3) := by decide

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 1024 in
theorem maroti_532_1023 :
    ((List.range 492).all fun d =>
      let n := 532 + d
      decide ((maroti n) ^ 2 ≤ 2 ^ ((n + 2) / 3))) = true := by decide

set_option maxRecDepth 4096 in
theorem derang_sum_ok :
    ((List.range 40).all fun m =>
      decide (sumNat ((List.range (m + 1)).map (movedCountFast m)) = fact m)) = true := by decide

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 2048 in
theorem pairTerms_ok :
    ((List.range 28).all fun d =>
      decide (upper52 (pairTermsFast (12 + d)) < 2 ^ 52)) = true := by decide

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 2048 in
theorem gridTerms_ok_0 :
    ((List.range 12).all fun d =>
      decide (upper52 (gridTermsFast (10 + d)) < 2 ^ 52)) = true := by decide

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 2048 in
set_option maxHeartbeats 800000 in
theorem gridTerms_ok_1 :
    ((List.range 10).all fun d =>
      decide (upper52 (gridTermsFast (22 + d)) < 2 ^ 52)) = true := by decide

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 2048 in
theorem pairTerms34_ok : 10 ^ 6 * upper52 (pairTermsFast 34) < 2 ^ 52 := by decide

theorem pairTerms12_pos : (pairTermsFast 12).all (fun vd => decide (vd.2 > 0)) = true := by decide
theorem gridTerms10_pos : (gridTermsFast 10).all (fun vd => decide (vd.2 > 0)) = true := by decide

end LiebP1.CamCerts
