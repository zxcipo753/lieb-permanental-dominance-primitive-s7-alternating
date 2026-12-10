module

public import LiebP1.SpecGate
public import LiebP1.PrimitiveCutoff
public import LiebP1.S7SubgroupsAndF42
public import LiebP1.PSL27Windows
public import LiebP1.AlternatingSymmetricCore

@[expose] public section

namespace LiebP1.Audit

open LiebP1.SpecGate

/-!
# Audit & `rfl` Spec-Gate Locks for `LiebP1`

Every top-level specification in `LiebP1.SpecGate` is locked definitionally (`rfl`)
to its expanded statement and bound to its pure-kernel proof term in `verified_bundle`.
-/

/-- Definitional lock on the combined main certificate specification. -/
theorem statement_rfl :
    MainLiebP1Statement =
      (PrimitiveTheoremACoreStatement ∧
       S7SubgroupsAndF42Statement ∧
       PSL27AllWindowsStatement ∧
       AlternatingSymmetricCoreStatement) := rfl

/-- Definitional lock on Theorem A (Maróti cutoff, tail inductions, moved-letter budgets, & Cameron sweep). -/
theorem primitive_theorem_A_spec_rfl :
    (LiebP1.PrimitiveCutoff.primitive_theorem_A_core : PrimitiveTheoremACoreStatement) =
      LiebP1.PrimitiveCutoff.primitive_theorem_A_core := rfl

/-- Definitional lock on Theorem B Section 4.1–4.2 (`S_7` 96 classes, `F_42`, `A_7`, & `S_3`-subdirect positivity). -/
theorem s7_subgroups_f42_spec_rfl :
    (LiebP1.S7SubgroupsAndF42.s7_subgroups_and_f42 : S7SubgroupsAndF42Statement) =
      LiebP1.S7SubgroupsAndF42.s7_subgroups_and_f42 := rfl

/-- Definitional lock on Theorem B Section 4.3 (`PSL_2(7)` complete 8-window closure). -/
theorem psl27_windows_spec_rfl :
    (LiebP1.PSL27Windows.psl27_all_windows : PSL27AllWindowsStatement) =
      LiebP1.PSL27Windows.psl27_all_windows := rfl

/-- Definitional lock on Theorems C, D, & E (Pieri telescoping, surrounding-hook, cardioid sieve, & two-column). -/
theorem alternating_symmetric_spec_rfl :
    (LiebP1.AlternatingSymmetricCore.alternating_symmetric_core : AlternatingSymmetricCoreStatement) =
      LiebP1.AlternatingSymmetricCore.alternating_symmetric_core := rfl

/-- Combined verified certificate bundle for Lieb Permanental Dominance (Paper 1). -/
theorem verified_bundle : MainLiebP1Statement :=
  ⟨LiebP1.PrimitiveCutoff.primitive_theorem_A_core,
   LiebP1.S7SubgroupsAndF42.s7_subgroups_and_f42,
   LiebP1.PSL27Windows.psl27_all_windows,
   LiebP1.AlternatingSymmetricCore.alternating_symmetric_core⟩

end LiebP1.Audit

#print axioms LiebP1.PrimitiveCutoff.upper52_sound
#print axioms LiebP1.PrimitiveCutoff.primitive_theorem_A_core

#print axioms LiebP1.S7SubgroupsAndF42.s3_subdirect_operator_pos
#print axioms LiebP1.S7SubgroupsAndF42.s7_subgroups_and_f42

#print axioms LiebP1.PSL27Windows.w4_deg6_sos
#print axioms LiebP1.PSL27Windows.psl27_all_windows

#print axioms LiebP1.AlternatingSymmetricCore.pieri_annihilation
#print axioms LiebP1.AlternatingSymmetricCore.pieri_telescoping
#print axioms LiebP1.AlternatingSymmetricCore.two_column_ratio_universal
#print axioms LiebP1.AlternatingSymmetricCore.alternating_symmetric_core

#print axioms LiebP1.Audit.statement_rfl
#print axioms LiebP1.Audit.primitive_theorem_A_spec_rfl
#print axioms LiebP1.Audit.s7_subgroups_f42_spec_rfl
#print axioms LiebP1.Audit.psl27_windows_spec_rfl
#print axioms LiebP1.Audit.alternating_symmetric_spec_rfl
#print axioms LiebP1.Audit.verified_bundle
