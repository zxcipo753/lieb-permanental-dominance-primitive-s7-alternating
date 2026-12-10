module

public import LiebP1.SpecGate
public import LiebP1.PrimitiveCore
public import LiebP1.CamCerts.Budgets
public import LiebP1.CamCerts.Budgets2
public import LiebP1.CamCerts.SmallActions
public import LiebP1.CamCerts.Grid7
public import LiebP1.CamCerts.Pairs11
public import LiebP1.CamCerts.Grid8
public import LiebP1.CamCerts.Grid9

@[expose] public section

namespace LiebP1.PrimitiveCutoff

open LiebP1.SpecGate
open LiebP1.PrimitiveCore
open LiebP1.CamCerts

/-- Exact soundness of the 52-bit ceiling accumulator `upper52` for arbitrary positive-denominator lists. -/
theorem upper52_sound (terms : List (Nat × Nat)) (hpos : ∀ vd ∈ terms, vd.2 > 0)
    (hlt : upper52 terms < 2 ^ 52) : qLt (termsRatSum terms) (qOfNat 1) :=
  PrimitiveCore.upper52_sound terms hpos hlt

private theorem maroti_universal (n : Nat) (hn : n ≥ 532) : (maroti n) ^ 2 ≤ 2 ^ ((n + 2) / 3) :=
  maroti_universal_of_finite maroti_532_1023 n hn

set_option exponentiation.threshold 1024 in
theorem primitive_theorem_A_core : PrimitiveTheoremACoreStatement := by
  refine ⟨maroti_531_sharp, maroti_universal, j_quad_bound,
    by decide, by decide, fact_sq_choose_univ, by decide,
    six_fact_cube_univ, by decide, by decide, by decide,
    eight_m_pow4_univ, by decide,
    qLt_of_bool (by decide), qLt_of_bool (by decide),
    qLe_of_bool (by decide), qLe_of_bool (by decide),
    upper52_sound, ?_, ?_, ?_, (by rw [pairTerms_eq_fast 34]; exact pairTerms34_ok), ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- Derangement sum for m ≤ 39
    intro m hm
    have hmem : m ∈ List.range 40 := List.mem_range.mpr (by omega)
    have hck := List.all_eq_true.mp derang_sum_ok m hmem
    have hfun : movedCount m = movedCountFast m := funext (movedCount_eq_fast m)
    rw [hfun]
    simpa using hck
  · -- Pair terms upper52 for 12 ≤ m ≤ 39
    intro m hlo hhi
    rw [pairTerms_eq_fast m]
    have hmem : m - 12 ∈ List.range 28 := List.mem_range.mpr (by omega)
    have hck := List.all_eq_true.mp pairTerms_ok (m - 12) hmem
    have heq : 12 + (m - 12) = m := by omega
    simpa [heq] using hck
  · -- Grid terms upper52 for 10 ≤ m ≤ 39
    intro m hlo hhi
    rw [gridTerms_eq_fast m]
    by_cases h1 : m < 22
    · have hmem : m - 10 ∈ List.range 12 := List.mem_range.mpr (by omega)
      have heq : 10 + (m - 10) = m := by omega
      simpa [heq] using List.all_eq_true.mp gridTerms_ok_0 (m - 10) hmem
    · by_cases h2 : m < 32
      · have hmem : m - 22 ∈ List.range 10 := List.mem_range.mpr (by omega)
        have heq : 22 + (m - 22) = m := by omega
        simpa [heq] using List.all_eq_true.mp gridTerms_ok_1 (m - 22) hmem
      · have hmem : m - 32 ∈ List.range 8 := List.mem_range.mpr (by omega)
        have heq : 32 + (m - 32) = m := by omega
        simpa [heq] using List.all_eq_true.mp gridTerms_ok_2 (m - 32) hmem
  · -- Exact termsRatSum (pairTerms 12) < 1 via upper52_sound
    rw [pairTerms_eq_fast 12]
    apply upper52_sound
    · intro vd hvd; simpa using List.all_eq_true.mp pairTerms12_pos vd hvd
    · have hmem : 0 ∈ List.range 28 := List.mem_range.mpr (by omega)
      simpa using List.all_eq_true.mp pairTerms_ok 0 hmem
  · -- Exact termsRatSum (gridTerms 10) < 1 via upper52_sound
    rw [gridTerms_eq_fast 10]
    apply upper52_sound
    · intro vd hvd; simpa using List.all_eq_true.mp gridTerms10_pos vd hvd
    · have hmem : 0 ∈ List.range 12 := List.mem_range.mpr (by omega)
      simpa using List.all_eq_true.mp gridTerms_ok_0 0 hmem
  · -- Triples S_7
    intro P _
    have h := checkCameronAction_sound _ _ cam_triples_7_ok
    exact ⟨fun _ => h.1, fun h54 => h.2 P h54⟩
  · -- Triples S_8
    intro P _
    have h := checkCameronAction_sound _ _ cam_triples_8_ok
    exact ⟨fun _ => h.1, fun h54 => h.2 P h54⟩
  · -- Pairs m = 6..11
    intro m hlo hhi
    match m, hlo, hhi with
    | 6, _, _ => exact checkCameronAction_sound _ _ cam_pairs_6_ok
    | 7, _, _ => exact checkCameronAction_sound _ _ cam_pairs_7_ok
    | 8, _, _ => exact checkCameronAction_sound _ _ cam_pairs_8_ok
    | 9, _, _ => exact checkCameronAction_sound _ _ cam_pairs_9_ok
    | 10, _, _ => exact checkCameronAction_sound _ _ cam_pairs_10_ok
    | 11, _, _ => exact checkCameronAction_sound _ _ cam_pairs_11_ok
  · -- Grids m = 5..9
    intro m hlo hhi
    match m, hlo, hhi with
    | 5, _, _ => exact checkCameronAction_sound _ _ cam_grid_5_ok
    | 6, _, _ => exact checkCameronAction_sound _ _ cam_grid_6_ok
    | 7, _, _ => exact checkCameronAction_sound _ _ cam_grid_7_ok
    | 8, _, _ => exact checkCameronAction_sound _ _ cam_grid_8_ok
    | 9, _, _ => exact checkCameronAction_sound _ _ cam_grid_9_ok
  · -- All 10 subgroups of S_5 ≀ S_2 containing A_5^2
    rcases d8_meta_ok with ⟨hlen, hnd, hmask⟩
    refine ⟨d8Subgroups, hlen, hnd, ?_, ?_⟩
    · intro S hS
      have hck : checkOneD8Sub S = true := by
        have hsp : d8Subgroups = d8Subgroups.take 5 ++ d8Subgroups.drop 5 := (List.take_append_drop 5 d8Subgroups).symm
        rw [hsp] at hS
        rcases List.mem_append.mp hS with h1 | h2
        · exact List.all_eq_true.mp d8_subs_ok_0 S h1
        · exact List.all_eq_true.mp d8_subs_ok_1 S h2
      unfold checkOneD8Sub at hck
      dsimp only at hck
      simp only [Bool.and_eq_true] at hck
      rcases hck with ⟨⟨⟨⟨hd8, h81⟩, hlow⟩, hsw⟩, hobs⟩
      refine ⟨isD8SubgroupBool_sound S hd8,
        checkCameronLow_sound 25 (s5GridSubgroupHist S) hlow,
        checkCameronSweep_sound 25 (s5GridSubgroupHist S) hsw, ?_⟩
      rw [← fixedCostTermsFast_eq 25 (s5GridSubgroupHist S) h81]
      cases ho : ((S == [0, 1, 2, 3]) || (S.length == 8))
      · rw [ho] at hobs
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hobs
        have hlt := qSum_lt_one_of_scaled camS (by decide) (fixedCostTermsFast 25 (s5GridSubgroupHist S)) hobs
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at ho
        constructor
        · intro hge
          unfold qLe at hge; unfold qLt at hlt; omega
        · intro hdisj
          rcases hdisj with h1 | h2
          · exact absurd h1 ho.1
          · exact absurd h2 ho.2
      · rw [ho] at hobs
        simp only [↓reduceIte, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hobs
        have hge := one_le_qSum_of_scaled camS (by decide) (fixedCostTermsFast 25 (s5GridSubgroupHist S)) hobs.1 hobs.2
        simp only [Bool.or_eq_true, beq_iff_eq] at ho
        exact ⟨fun _ => ho, fun _ => hge⟩
    · intro mask hlt S hsub
      have hmem : mask ∈ List.range 256 := List.mem_range.mpr hlt
      have hck := List.all_eq_true.mp hmask mask hmem
      dsimp only at hck
      have hbool : isD8SubgroupBool S = true := isD8SubgroupBool_complete S hsub
      change (if isD8SubgroupBool S then d8Subgroups.contains S else true) = true at hck
      rw [hbool] at hck
      simpa [List.contains_eq_mem] using hck

end LiebP1.PrimitiveCutoff
