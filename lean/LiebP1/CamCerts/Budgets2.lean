module

public import LiebP1.PrimitiveCore

@[expose] public section

namespace LiebP1.CamCerts

open LiebP1.SpecGate
open LiebP1.PrimitiveCore

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 2048 in
set_option maxHeartbeats 1200000 in
theorem gridTerms_ok_2 :
    ((List.range 8).all fun d =>
      decide (upper52 (gridTermsFast (32 + d)) < 2 ^ 52)) = true := by decide

set_option maxRecDepth 4096 in
theorem d8_meta_ok :
    d8Subgroups.length = 10 ∧
    d8Subgroups.Nodup ∧
    ((List.range 256).all fun mask =>
      let S := (List.range 8).filter (fun i => (mask / 2 ^ i) % 2 == 1)
      if isD8SubgroupBool S then d8Subgroups.contains S else true) = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem d8_subs_ok_0 : (d8Subgroups.take 5).all checkOneD8Sub = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem d8_subs_ok_1 : (d8Subgroups.drop 5).all checkOneD8Sub = true := by decide

end LiebP1.CamCerts
