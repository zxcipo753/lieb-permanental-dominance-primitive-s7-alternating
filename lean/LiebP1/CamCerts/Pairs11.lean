module

public import LiebP1.PrimitiveCore
public import LiebP1.CamCerts.Pairs11Data
public import LiebP1.CamCerts.Pairs11P0
public import LiebP1.CamCerts.Pairs11P1
public import LiebP1.CamCerts.Pairs11P2
public import LiebP1.CamCerts.Pairs11P3

@[expose] public section

namespace LiebP1.CamCerts

open LiebP1.SpecGate
open LiebP1.PrimitiveCore

private theorem intPartitions_11_len : (intPartitions 11).length = 56 := by decide

private theorem pairs11_hist_eq : subsetsHist 11 2 false = pairs11Lit3 := by
  have hsplit : intPartitions 11 =
      (intPartitions 11).take 14 ++
      ((intPartitions 11).drop 14).take 14 ++
      ((intPartitions 11).drop 28).take 14 ++
      ((intPartitions 11).drop 42).take 14 := by
    have h0 := (List.take_append_drop 14 (intPartitions 11)).symm
    have h1 := (List.take_append_drop 14 ((intPartitions 11).drop 14)).symm
    have h2 := (List.take_append_drop 14 ((intPartitions 11).drop 28)).symm
    have h3 := (List.take_append_drop 14 ((intPartitions 11).drop 42)).symm
    have d28 : ((intPartitions 11).drop 14).drop 14 = (intPartitions 11).drop 28 := by simp [List.drop_drop]
    have d42 : ((intPartitions 11).drop 28).drop 14 = (intPartitions 11).drop 42 := by simp [List.drop_drop]
    have d56 : ((intPartitions 11).drop 42).drop 14 = [] := by
      rw [List.drop_drop]
      exact List.drop_eq_nil_of_le (by rw [intPartitions_11_len]; omega)
    rw [d56, List.append_nil] at h3
    rw [d42, h3] at h2
    rw [d28, h2] at h1
    rw [h1] at h0
    simpa [List.append_assoc] using h0
  have hfn : subsetsHist 11 2 false =
      (intPartitions 11).foldl (pairs11StepFn (combsGo 11 2 0)) [] := rfl
  rw [hfn, hsplit, List.foldl_append, List.foldl_append, List.foldl_append]
  rw [pairs11_step_0_ok, pairs11_step_1_ok, pairs11_step_2_ok, pairs11_step_3_ok]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem cam_pairs_11_lit_ok : checkCameronAction (choose 11 2) pairs11Lit3 = true := by decide

theorem cam_pairs_11_ok : checkCameronAction (choose 11 2) (subsetsHist 11 2 false) = true := by
  rw [pairs11_hist_eq]; exact cam_pairs_11_lit_ok

end LiebP1.CamCerts
