module

public import LiebP1.SpecGate

@[expose] public section

namespace LiebP1.PrimitiveCore

open LiebP1.SpecGate

/-!
# Theorem A (Section 3): Maróti Cutoff (`n ≥ 532`), Universal Tail Inductions, Moved-Letter Budgets, & Universal Common-`P` Cameron Closure

Proves `primitive_theorem_A_core : PrimitiveTheoremACoreStatement` in pure Lean 4 kernel:
1. Sharpness of the Maróti bound at `n = 531` and universal closure for ALL `n ≥ 532`
   (finite certificate `532 ≤ n < 1024` + universal binary-bracket proof for all `n ≥ 1024`).
2. Universal wreath-product, subset-action, and large-degree tail inductions (`j ≥ 10`, `m ≥ 9`,
   `m ≥ 5`, `m ≥ 40`) plus all exact Section 3 base constants.
3. Soundness of `upper52` for arbitrary positive-denominator lists, exact derangement sums
   (`m ≤ 39`), and moved-letter budgets for pairs (`12 ≤ m ≤ 39`) and grids (`10 ≤ m ≤ 39`).
4. Universal common-`P` dominance (`∀ P > 1`) for all 13 finite Cameron actions (`S_7, S_8` on
   triples; `A_6, A_7, S_8..S_11` on pairs; `S_5..S_9 ≀ S_2` on grids) and all 10 subgroups of
   `S_5 ≀ S_2` containing `A_5^2` (with exact fixed-`P` obstruction characterization), certified
   via a zero-`gcd` fixed-scale integer upper-envelope sweep and exact quadratic convexity.
-/

/-! ## Section 1: Elementary `QRat` Algebra & Scaled Sum Bounds -/

theorem qLe_of_bool {a b : QRat} (h : qLeBool a b = true) : qLe a b := by
  simpa [qLeBool, qLe] using h

theorem qLt_of_bool {a b : QRat} (h : qLtBool a b = true) : qLt a b := by
  simpa [qLtBool, qLt] using h

private theorem qDen_pos (q : QRat) : 0 < (q.den : Int) := by
  unfold QRat.den; omega

private theorem qAdd_den (x y : QRat) : (qAdd x y).den = x.den * y.den :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos x.denPred) (Nat.succ_pos y.denPred))

private theorem qSub_den (x y : QRat) : (qSub x y).den = x.den * y.den :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos x.denPred) (Nat.succ_pos y.denPred))

private theorem qMul_den (x y : QRat) : (qMul x y).den = x.den * y.den :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos x.denPred) (Nat.succ_pos y.denPred))

private theorem qOfNat_den (n : Nat) : (qOfNat n).den = 1 := rfl
private theorem qOfNat_num (n : Nat) : (qOfNat n).num = (n : Int) := rfl
private theorem qAdd_num (x y : QRat) : (qAdd x y).num = x.num * (y.den : Int) + y.num * (x.den : Int) := rfl
private theorem qSub_num (x y : QRat) : (qSub x y).num = x.num * (y.den : Int) - y.num * (x.den : Int) := rfl
private theorem qMul_num (x y : QRat) : (qMul x y).num = x.num * y.num := rfl

private theorem mkQ_den (n : Int) (d : Nat) (hd : d > 0) : (mkQ n d).den = d :=
  Nat.sub_add_cancel hd

private theorem mkQ_num (n : Int) (d : Nat) : (mkQ n d).num = n := rfl

private theorem qLe_refl (a : QRat) : qLe a a := by unfold qLe; omega

private theorem qLe_trans {a b c : QRat} (hab : qLe a b) (hbc : qLe b c) : qLe a c := by
  unfold qLe at hab hbc ⊢
  have hb := qDen_pos b; have ha := qDen_pos a; have hc := qDen_pos c
  have h1 := Int.mul_le_mul_of_nonneg_right hab (show (0 : Int) ≤ (c.den : Int) by omega)
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (show (0 : Int) ≤ (a.den : Int) by omega)
  have e1 : (b.den : Int) * (a.num * (c.den : Int)) = a.num * (b.den : Int) * (c.den : Int) := by grind
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by grind
  have e3 : (b.den : Int) * (c.num * (a.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by grind
  by_cases hgt : a.num * (c.den : Int) > c.num * (a.den : Int)
  · have := Int.mul_lt_mul_of_pos_left hgt hb; omega
  · omega

private theorem qLe_lt_trans {a b c : QRat} (hab : qLe a b) (hbc : qLt b c) : qLt a c := by
  unfold qLe at hab; unfold qLt at hbc ⊢
  have hb := qDen_pos b; have ha := qDen_pos a; have hc := qDen_pos c
  have h1 := Int.mul_le_mul_of_nonneg_right hab (show (0 : Int) ≤ (c.den : Int) by omega)
  have h2 := Int.mul_lt_mul_of_pos_right hbc ha
  have e1 : (b.den : Int) * (a.num * (c.den : Int)) = a.num * (b.den : Int) * (c.den : Int) := by grind
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by grind
  have e3 : (b.den : Int) * (c.num * (a.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by grind
  by_cases hge : a.num * (c.den : Int) ≥ c.num * (a.den : Int)
  · have := Int.mul_le_mul_of_nonneg_left hge (show (0 : Int) ≤ (b.den : Int) by omega); omega
  · omega

private theorem qLt_le_trans {a b c : QRat} (hab : qLt a b) (hbc : qLe b c) : qLt a c := by
  unfold qLt at hab ⊢; unfold qLe at hbc
  have hb := qDen_pos b; have ha := qDen_pos a; have hc := qDen_pos c
  have h1 := Int.mul_lt_mul_of_pos_right hab hc
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (show (0 : Int) ≤ (a.den : Int) by omega)
  have e1 : (b.den : Int) * (a.num * (c.den : Int)) = a.num * (b.den : Int) * (c.den : Int) := by grind
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by grind
  have e3 : (b.den : Int) * (c.num * (a.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by grind
  by_cases hge : a.num * (c.den : Int) ≥ c.num * (a.den : Int)
  · have := Int.mul_le_mul_of_nonneg_left hge (show (0 : Int) ≤ (b.den : Int) by omega); omega
  · omega

private theorem qAdd_le_qAdd {a1 b1 a2 b2 : QRat} (h1 : qLe a1 b1) (h2 : qLe a2 b2) :
    qLe (qAdd a1 a2) (qAdd b1 b2) := by
  simp only [qLe, qAdd_num, qAdd_den] at h1 h2 ⊢
  have da1 := qDen_pos a1; have db1 := qDen_pos b1
  have da2 := qDen_pos a2; have db2 := qDen_pos b2
  have p1 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (by omega : (0 : Int) ≤ a2.den) (by omega : (0 : Int) ≤ b2.den))
  have p2 := Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (by omega : (0 : Int) ≤ a1.den) (by omega : (0 : Int) ≤ b1.den))
  have e1 : (a1.num * (a2.den : Int) + a2.num * (a1.den : Int)) * ↑(b1.den * b2.den) =
      a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) +
      a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by push_cast; grind
  have e2 : (b1.num * (b2.den : Int) + b2.num * (b1.den : Int)) * ↑(a1.den * a2.den) =
      b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) +
      b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by push_cast; grind
  omega

private theorem qMin_le_left (a b : QRat) : qLe (qMin a b) a := by
  unfold qMin
  cases h : qLeBool a b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold qLeBool at h
    simp only [decide_eq_false_iff_not] at h
    unfold qLe; omega
  · simp only [↓reduceIte]; exact qLe_refl a

private theorem qMin_le_right (a b : QRat) : qLe (qMin a b) b := by
  unfold qMin
  cases h : qLeBool a b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact qLe_refl b
  · simp only [↓reduceIte]; exact qLe_of_bool h

private theorem qMul_le_qMul_of_nonneg_left {c a b : QRat} (hc : 0 ≤ c.num) (hab : qLe a b) :
    qLe (qMul c a) (qMul c b) := by
  simp only [qLe, qMul_num, qMul_den] at hab ⊢
  have dc := qDen_pos c
  have h1 := Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hc (by omega : (0 : Int) ≤ c.den))
  have e1 : c.num * a.num * ↑(c.den * b.den) = c.num * (c.den : Int) * (a.num * (b.den : Int)) := by push_cast; grind
  have e2 : c.num * b.num * ↑(c.den * a.den) = c.num * (c.den : Int) * (b.num * (a.den : Int)) := by push_cast; grind
  omega

private theorem ceilDiv_mul_ge (a d : Nat) (hd : d > 0) : a ≤ ceilDiv a d * d := by
  unfold ceilDiv
  have hdm := Nat.div_add_mod (a + d - 1) d
  have hmod : (a + d - 1) % d < d := Nat.mod_lt _ hd
  have hcomm : d * ((a + d - 1) / d) = (a + d - 1) / d * d := Nat.mul_comm _ _
  omega

/-- Fast fixed-scale ceiling sum certifying `qSum qs < 1` with zero denominator growth. -/
def scaledCeilSum (S : Nat) (qs : List QRat) : Nat :=
  sumNat (qs.map fun q => if q.num ≤ 0 then 0 else ceilDiv (q.num.toNat * S) q.den)

/-- Fast fixed-scale floor sum certifying `1 ≤ qSum qs` with zero denominator growth (for `q.num ≥ 0`). -/
def scaledFloorSum (S : Nat) (qs : List QRat) : Nat :=
  sumNat (qs.map fun q => if q.num ≤ 0 then 0 else (q.num.toNat * S) / q.den)

private theorem qLe_mkQ_add (a b : Int) (S : Nat) (hS : S > 0) :
    qLe (qAdd (mkQ a S) (mkQ b S)) (mkQ (a + b) S) := by
  simp only [qLe, qAdd_num, qAdd_den, mkQ_num, mkQ_den _ S hS]
  push_cast; grind

private theorem mkQ_add_le (a b : Int) (S : Nat) (hS : S > 0) :
    qLe (mkQ (a + b) S) (qAdd (mkQ a S) (mkQ b S)) := by
  simp only [qLe, qAdd_num, qAdd_den, mkQ_num, mkQ_den _ S hS]
  push_cast; grind

private theorem qSum_le_scaledCeilSum (S : Nat) (hS : S > 0) :
    ∀ qs : List QRat, qLe (qSum qs) (mkQ (scaledCeilSum S qs : Int) S)
  | [] => by
    simp only [qSum, scaledCeilSum, List.map_nil, sumNat, qLe, qOfNat_num, qOfNat_den, mkQ_num, mkQ_den _ S hS]
    omega
  | q :: rest => by
    simp only [qSum, scaledCeilSum, List.map_cons, sumNat]
    have hq : qLe q (mkQ (if q.num ≤ 0 then (0 : Nat) else ceilDiv (q.num.toNat * S) q.den : Nat) S) := by
      simp only [qLe, mkQ_num, mkQ_den _ S hS]
      split
      · rename_i hneg
        have : (0 : Int) * (q.den : Int) = 0 := Int.zero_mul _
        have h1 : q.num * (S : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hneg (by omega)
        omega
      · rename_i hpos
        have htoNat : (q.num.toNat : Int) = q.num := by omega
        have hcd := ceilDiv_mul_ge (q.num.toNat * S) q.den (Nat.succ_pos q.denPred)
        have hcdI : ((q.num.toNat * S : Nat) : Int) ≤ ((ceilDiv (q.num.toNat * S) q.den * q.den : Nat) : Int) :=
          Int.ofNat_le.mpr hcd
        simp only [Int.natCast_mul] at hcdI
        rw [htoNat] at hcdI
        exact hcdI
    have hih := qSum_le_scaledCeilSum S hS rest
    have htot := qLe_trans (qAdd_le_qAdd hq hih) (qLe_mkQ_add _ _ S hS)
    rw [Int.natCast_add]; exact htot

private theorem scaledFloorSum_le_qSum (S : Nat) (hS : S > 0) :
    ∀ qs : List QRat, (∀ q ∈ qs, 0 ≤ q.num) →
      qLe (mkQ (scaledFloorSum S qs : Int) S) (qSum qs)
  | [], _ => by
    simp only [qSum, scaledFloorSum, List.map_nil, sumNat, qLe, qOfNat_num, qOfNat_den, mkQ_num, mkQ_den _ S hS]
    omega
  | q :: rest, hnn => by
    simp only [qSum, scaledFloorSum, List.map_cons, sumNat]
    have hq0 : 0 ≤ q.num := hnn q (List.mem_cons_self ..)
    have hq : qLe (mkQ (if q.num ≤ 0 then (0 : Nat) else (q.num.toNat * S) / q.den : Nat) S) q := by
      simp only [qLe, mkQ_num, mkQ_den _ S hS]
      split
      · rename_i hle
        have hqeq : q.num = 0 := by omega
        rw [hqeq]; simp
      · have htoNat : (q.num.toNat : Int) = q.num := by omega
        have hdiv : ((q.num.toNat * S) / q.den) * q.den ≤ q.num.toNat * S :=
          Nat.div_mul_le_self (q.num.toNat * S) q.den
        have hdivI : (((q.num.toNat * S) / q.den * q.den : Nat) : Int) ≤ ((q.num.toNat * S : Nat) : Int) :=
          Int.ofNat_le.mpr hdiv
        simp only [Int.natCast_mul] at hdivI
        rw [htoNat] at hdivI
        exact hdivI
    have hih := scaledFloorSum_le_qSum S hS rest (fun x hx => hnn x (List.mem_cons_of_mem q hx))
    have htot := qLe_trans (mkQ_add_le _ _ S hS) (qAdd_le_qAdd hq hih)
    rw [Int.natCast_add]; exact htot

theorem qSum_lt_one_of_scaled (S : Nat) (hS : S > 0) (qs : List QRat)
    (h : scaledCeilSum S qs < S) : qLt (qSum qs) (qOfNat 1) := by
  apply qLe_lt_trans (qSum_le_scaledCeilSum S hS qs)
  simp only [qLt, qOfNat_num, qOfNat_den, mkQ_num, mkQ_den _ S hS]; omega

theorem one_le_qSum_of_scaled (S : Nat) (hS : S > 0) (qs : List QRat)
    (hnn : ∀ q ∈ qs, 0 ≤ q.num) (h : S ≤ scaledFloorSum S qs) : qLe (qOfNat 1) (qSum qs) := by
  apply qLe_trans _ (scaledFloorSum_le_qSum S hS qs hnn)
  simp only [qLe, qOfNat_num, qOfNat_den, mkQ_num, mkQ_den _ S hS]; omega

/-! ## Section 2: Part (1) Maróti Cutoff & Part (2) Universal Tail Inductions -/

private theorem bitLenGo_le : ∀ (k fuel n : Nat), n < 2 ^ k → bitLenGo fuel n ≤ k
  | 0, fuel, n, hn => by
    have hn0 : n = 0 := by omega
    subst hn0; cases fuel <;> simp [bitLenGo]
  | k + 1, fuel, n, hn => by
    cases fuel with
    | zero => simp [bitLenGo]
    | succ fuel' =>
      simp only [bitLenGo]
      cases h0 : (n == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hdiv : n / 2 < 2 ^ k := by
          have hp : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
          omega
        have ih := bitLenGo_le k fuel' (n / 2) hdiv
        omega
      · simp only [↓reduceIte]; omega

private theorem marotiProd_le : ∀ (k n p2 : Nat), marotiProd n k p2 ≤ n ^ k
  | 0, _, _ => by simp [marotiProd]
  | k + 1, n, p2 => by
    simp only [marotiProd]
    have h1 : n - p2 ≤ n := Nat.sub_le n p2
    have h2 := marotiProd_le k n (2 * p2)
    have hm := Nat.mul_le_mul h1 h2
    have hp : n * n ^ k = n ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

private theorem exists_pow2_bracket : ∀ n : Nat, n ≥ 1 → ∃ j : Nat, 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)
  | 0, h => by omega
  | 1, _ => ⟨0, by decide, by decide⟩
  | n + 2, _ => by
    rcases exists_pow2_bracket (n + 1) (by omega) with ⟨j, hlo, hhi⟩
    by_cases hlt : n + 2 < 2 ^ (j + 1)
    · exact ⟨j, by omega, hlt⟩
    · have heq : n + 2 = 2 ^ (j + 1) := by omega
      have hpos : 2 ^ (j + 1) ≥ 1 := Nat.one_le_two_pow
      have hnext : 2 ^ (j + 1) < 2 ^ (j + 1) * 2 := by omega
      rw [← Nat.pow_succ] at hnext
      exact ⟨j + 1, by omega, by omega⟩

theorem j_quad_bound : ∀ j : Nat, j ≥ 10 → 6 * (j + 1) * (j + 2) ≤ 2 ^ j ∧ j + 3 < 2 * (j + 1)
  | j, hj => by
    induction j with
    | zero => omega
    | succ k ih =>
      by_cases hk : k ≥ 10
      · rcases ih hk with ⟨h1, h2⟩
        refine ⟨?_, by omega⟩
        have hstep : 6 * (k + 2) * (k + 3) ≤ 2 * (6 * (k + 1) * (k + 2)) := by
          have e2 : 2 * (6 * (k + 1) * (k + 2)) = (6 * (k + 2)) * (2 * (k + 1)) := by grind
          have hle : k + 3 ≤ 2 * (k + 1) := by omega
          have hm := Nat.mul_le_mul_left (6 * (k + 2)) hle
          omega
        have h21 : 2 * (6 * (k + 1) * (k + 2)) ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 h1
        have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        show 6 * (k + 2) * (k + 3) ≤ 2 ^ (k + 1)
        omega
      · have hkeq : k = 9 := by omega
        subst hkeq; decide

theorem maroti_universal_of_finite
    (hfin : ((List.range 492).all fun d =>
      let n := 532 + d
      decide ((maroti n) ^ 2 ≤ 2 ^ ((n + 2) / 3))) = true)
    (n : Nat) (hn : n ≥ 532) : (maroti n) ^ 2 ≤ 2 ^ ((n + 2) / 3) := by
  by_cases hlt : n < 1024
  · have hd : n - 532 < 492 := by omega
    have hmem : n - 532 ∈ List.range 492 := List.mem_range.mpr hd
    have hck := List.all_eq_true.mp hfin (n - 532) hmem
    have heq : 532 + (n - 532) = n := by omega
    simpa [heq] using hck
  · have hn1024 : n ≥ 1024 := by omega
    rcases exists_pow2_bracket n (by omega) with ⟨j, hlo, hhi⟩
    have hj10 : j ≥ 10 := by
      by_cases h : j < 10
      · have hpow : 2 ^ (j + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
        have : 2 ^ 10 = 1024 := by decide
        omega
      · omega
    have hbl : bitLen n ≤ j + 1 := bitLenGo_le (j + 1) n n hhi
    have hbl_pos : bitLen n ≥ 1 := by
      unfold bitLen
      cases hn' : n with
      | zero => omega
      | succ m =>
        simp only [bitLenGo]
        have hbf : (m + 1 == 0) = false := beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero m)
        rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    have hmar : maroti n ≤ n ^ (j + 1) := by
      unfold maroti
      have hbf : (n == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hmp := marotiProd_le (bitLen n - 1) n 1
      have h1 : n * marotiProd n (bitLen n - 1) 1 ≤ n * n ^ (bitLen n - 1) := Nat.mul_le_mul_left n hmp
      have h2 : n * n ^ (bitLen n - 1) = n ^ (bitLen n) := by
        have heq : bitLen n = (bitLen n - 1) + 1 := by omega
        calc n * n ^ (bitLen n - 1)
            = n ^ (bitLen n - 1) * n := Nat.mul_comm _ _
          _ = n ^ ((bitLen n - 1) + 1) := (Nat.pow_succ _ _).symm
          _ = n ^ bitLen n := by rw [← heq]
      have h3 : n ^ (bitLen n) ≤ n ^ (j + 1) := Nat.pow_le_pow_right (by omega) hbl
      omega
    have hmar2 : maroti n ≤ 2 ^ ((j + 1) * (j + 1)) := by
      have h1 : n ^ (j + 1) ≤ (2 ^ (j + 1)) ^ (j + 1) := Nat.pow_le_pow_left (by omega) (j + 1)
      rw [← Nat.pow_mul] at h1
      exact Nat.le_trans hmar h1
    have hsq : (maroti n) ^ 2 ≤ 2 ^ (2 * ((j + 1) * (j + 1))) := by
      have h1 : (maroti n) ^ 2 ≤ (2 ^ ((j + 1) * (j + 1))) ^ 2 := Nat.pow_le_pow_left hmar2 2
      rw [← Nat.pow_mul, Nat.mul_comm ((j + 1) * (j + 1)) 2] at h1
      exact h1
    have hjb := (j_quad_bound j hj10).1
    have hexp : 2 * ((j + 1) * (j + 1)) ≤ (n + 2) / 3 := by
      have h6 : 6 * ((j + 1) * (j + 1)) ≤ 6 * (j + 1) * (j + 2) := by
        have e1 : 6 * ((j + 1) * (j + 1)) = (6 * (j + 1)) * (j + 1) := by grind
        have := Nat.mul_le_mul_left (6 * (j + 1)) (show j + 1 ≤ j + 2 by omega)
        omega
      omega
    exact Nat.le_trans hsq (Nat.pow_le_pow_right (by omega) hexp)


private theorem choose_two_succ (n : Nat) : choose (n + 1) 2 = choose n 2 + n := by
  have hc1 : ∀ k : Nat, choose k 1 = k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      show choose (m + 1) (0 + 1) = m + 1
      simp only [choose, ih]; omega
  show choose (n + 1) (1 + 1) = choose n (1 + 1) + n
  simp only [choose, hc1]; omega

private theorem linear_le_pow2 : ∀ k : Nat, k ≥ 7 → k + 3 ≤ 2 ^ k
  | k, hk => by
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m ≥ 7
      · have h := ih hm
        rw [Nat.pow_succ]; omega
      · have : m = 6 := by omega
        subst this; decide

theorem fact_sq_choose_univ : ∀ m : Nat, m ≥ 9 → (fact m) ^ 2 ≤ 2 ^ (2 * choose (m - 2) 2)
  | m, hm => by
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k ≥ 9
      · have hih := ih hk
        have hch : choose (k + 1 - 2) 2 = choose (k - 2) 2 + (k - 2) := by
          have heq : k + 1 - 2 = (k - 2) + 1 := by omega
          rw [heq, choose_two_succ]
        rw [hch]
        have hlin : k + 1 ≤ 2 ^ (k - 2) := by
          have := linear_le_pow2 (k - 2) (by omega)
          omega
        have hsq : (k + 1) ^ 2 ≤ 2 ^ (2 * (k - 2)) := by
          have h1 := Nat.pow_le_pow_left hlin 2
          rw [← Nat.pow_mul, Nat.mul_comm (k - 2) 2] at h1
          exact h1
        have hfac : (fact (k + 1)) ^ 2 = (k + 1) ^ 2 * (fact k) ^ 2 := by
          simp only [fact]; grind
        rw [hfac]
        have hm2 := Nat.mul_le_mul hsq hih
        rw [← Nat.pow_add] at hm2
        have hexp : 2 * (k - 2) + 2 * choose (k - 2) 2 = 2 * (choose (k - 2) 2 + (k - 2)) := by omega
        rwa [hexp] at hm2
      · have : k = 8 := by omega
        subst this; decide

private theorem cube_le_pow2_odd : ∀ m : Nat, m ≥ 5 → (m + 1) ^ 3 ≤ 2 ^ (2 * m + 1)
  | m, hm => by
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k ≥ 5
      · have hih := ih hk
        have hratio : (k + 2) ^ 3 ≤ 4 * (k + 1) ^ 3 := by
          have hdiff : 4 * (k + 1) ^ 3 = (k + 2) ^ 3 + (3 * k ^ 3 + 6 * k ^ 2 - 4) := by
            have hk1 : k ≥ 1 := by omega
            have h3 : 3 * k ^ 3 + 6 * k ^ 2 ≥ 4 := by
              have : k ^ 2 ≥ 1 := Nat.pow_le_pow_left hk1 2
              omega
            grind
          omega
        have h4 := Nat.mul_le_mul_left 4 hih
        have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
          have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
          rw [this, Nat.pow_add]; grind
        show (k + 2) ^ 3 ≤ 2 ^ (2 * (k + 1) + 1)
        omega
      · have : k = 4 := by omega
        subst this; decide

theorem six_fact_cube_univ : ∀ m : Nat, m ≥ 5 → 6 * (fact m) ^ 3 ≤ 2 ^ (m * m)
  | m, hm => by
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k ≥ 5
      · have hih := ih hk
        have hcb := cube_le_pow2_odd k hk
        have hfac : 6 * (fact (k + 1)) ^ 3 = (k + 1) ^ 3 * (6 * (fact k) ^ 3) := by
          simp only [fact]; grind
        rw [hfac]
        have hm2 := Nat.mul_le_mul hcb hih
        rw [← Nat.pow_add] at hm2
        have hexp : 2 * k + 1 + k * k = (k + 1) * (k + 1) := by grind
        rwa [hexp] at hm2
      · have : k = 4 := by omega
        subst this; decide

theorem eight_m_pow4_univ : ∀ m : Nat, m ≥ 40 → (8 * m) ^ 4 ≤ 2 ^ (m - 2)
  | m, hm => by
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k ≥ 40
      · have hih := ih hk
        have hstep : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
          have h1 : k ^ 4 = k * k ^ 3 := by rw [Nat.pow_succ, Nat.mul_comm]
          have h2 : k ^ 3 = k * k ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
          have h3 : k ^ 2 = k * k := by rw [Nat.pow_succ, Nat.pow_one]
          have hge40 : k ^ 4 ≥ 40 * k ^ 3 := by rw [h1]; exact Nat.mul_le_mul_right _ hk
          have hge3 : k ^ 3 ≥ 40 * k ^ 2 := by rw [h2]; exact Nat.mul_le_mul_right _ hk
          have hge2 : k ^ 2 ≥ 40 * k := by rw [h3]; exact Nat.mul_le_mul_right _ hk
          have hexp : (k + 1) ^ 4 = k ^ 4 + 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 := by grind
          omega
        have h8 : (8 * (k + 1)) ^ 4 ≤ 2 * (8 * k) ^ 4 := by
          have e1 : (8 * (k + 1)) ^ 4 = 8 ^ 4 * (k + 1) ^ 4 := by grind
          have e2 : 2 * (8 * k) ^ 4 = 8 ^ 4 * (2 * k ^ 4) := by grind
          have := Nat.mul_le_mul_left (8 ^ 4) hstep
          omega
        have h2 := Nat.mul_le_mul_left 2 hih
        have hpow : 2 ^ (k + 1 - 2) = 2 * 2 ^ (k - 2) := by
          have heq : k + 1 - 2 = (k - 2) + 1 := by omega
          rw [heq, Nat.pow_succ, Nat.mul_comm]
        omega
      · have : k = 39 := by omega
        subst this; decide

/-! ## Section 3: Part (3) Moved-Letter Budgets & Soundness of `upper52` -/

private theorem upper52_le_termsRatSum_aux :
    ∀ terms : List (Nat × Nat), (∀ vd ∈ terms, vd.2 > 0) →
      qLe (termsRatSum terms) (mkQ (upper52 terms : Int) (2 ^ 52))
  | [], _ => by
    have h252 : (2 ^ 52 : Nat) > 0 := by decide
    simp only [termsRatSum, upper52, List.map_nil, qSum, sumNat, qLe, qOfNat_num, qOfNat_den,
      mkQ_num, mkQ_den _ _ h252]
    omega
  | (v, d) :: rest, hpos => by
    have hd : d > 0 := hpos (v, d) (List.mem_cons_self ..)
    have h252 : (2 ^ 52 : Nat) > 0 := by decide
    simp only [termsRatSum, upper52, List.map_cons, qSum, sumNat]
    have h1 : qLe (mkQ (v : Int) d) (mkQ (ceilDiv (v * 2 ^ 52) d : Int) (2 ^ 52)) := by
      simp only [qLe, mkQ_num, mkQ_den _ d hd, mkQ_den _ (2 ^ 52) h252]
      have hcd := ceilDiv_mul_ge (v * 2 ^ 52) d hd
      have hcdI : ((v * 2 ^ 52 : Nat) : Int) ≤ ((ceilDiv (v * 2 ^ 52) d * d : Nat) : Int) :=
        Int.ofNat_le.mpr hcd
      simp only [Int.natCast_mul] at hcdI
      exact hcdI
    have hih := upper52_le_termsRatSum_aux rest (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
    have htot := qLe_trans (qAdd_le_qAdd h1 hih) (qLe_mkQ_add _ _ (2 ^ 52) h252)
    rw [Int.natCast_add]; exact htot

theorem upper52_sound (terms : List (Nat × Nat)) (hpos : ∀ vd ∈ terms, vd.2 > 0)
    (hlt : upper52 terms < 2 ^ 52) : qLt (termsRatSum terms) (qOfNat 1) := by
  have h252 : (2 ^ 52 : Nat) > 0 := by decide
  apply qLe_lt_trans (upper52_le_termsRatSum_aux terms hpos)
  simp only [qLt, qOfNat_num, qOfNat_den, mkQ_num, mkQ_den _ (2 ^ 52) h252]; omega

private theorem fact_pos : ∀ n : Nat, fact n > 0
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

private theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [choose]
    rw [choose_eq_zero_of_lt (by omega : n < k), choose_eq_zero_of_lt (by omega : n < k + 1)]
  | _, 0, h => by omega

private theorem choose_mul_fact : ∀ (n k : Nat), k ≤ n → choose n k * (fact k * fact (n - k)) = fact n
  | n, 0, _ => by simp [choose, fact]
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    simp only [choose]
    by_cases hkn : k + 1 ≤ n
    · have ih1 := choose_mul_fact n k (by omega)
      have ih2 := choose_mul_fact n (k + 1) hkn
      have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
      have hf_sub : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
        calc fact (n - k) = fact ((n - (k + 1)) + 1) := by rw [hsub1]
          _ = (n - (k + 1) + 1) * fact (n - (k + 1)) := rfl
          _ = (n - k) * fact (n - (k + 1)) := by rw [← hsub1]
      have hf_k : fact (k + 1) = (k + 1) * fact k := rfl
      have hsub_eq : n + 1 - (k + 1) = n - k := by omega
      rw [hsub_eq, Nat.add_mul]
      have t1 : choose n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
        rw [hf_k]
        have hre : choose n k * ((k + 1) * fact k * fact (n - k)) =
            (k + 1) * (choose n k * (fact k * fact (n - k))) := by grind
        rw [hre, ih1]
      have t2 : choose n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
        rw [hf_sub]
        have hre : choose n (k + 1) * (fact (k + 1) * ((n - k) * fact (n - (k + 1)))) =
            (n - k) * (choose n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by grind
        rw [hre, ih2]
      rw [t1, t2]
      have hfn : fact (n + 1) = (n + 1) * fact n := rfl
      rw [hfn, ← Nat.add_mul]
      have : k + 1 + (n - k) = n + 1 := by omega
      rw [this]
    · have heq : n = k := by omega
      subst heq
      rw [choose_eq_zero_of_lt (by omega : n < n + 1), Nat.add_zero]
      have ih1 := choose_mul_fact n n (Nat.le_refl n)
      simp only [Nat.sub_self, fact, Nat.mul_one] at ih1 ⊢
      have hcn : choose n n = 1 := by
        have hp := fact_pos n
        have h1 : choose n n * fact n = 1 * fact n := by simpa using ih1
        exact Nat.eq_of_mul_eq_mul_right hp h1
      rw [hcn, Nat.one_mul]

/-- Fast `O(n)` binomial coefficient proved equal to `SpecGate.choose` for ALL `n, k`. -/
def chooseFast (n k : Nat) : Nat :=
  if k ≤ n then fact n / (fact k * fact (n - k)) else 0

private theorem choose_eq_chooseFast (n k : Nat) : choose n k = chooseFast n k := by
  unfold chooseFast
  split
  · rename_i hle
    have hmul := choose_mul_fact n k hle
    have hpos : fact k * fact (n - k) > 0 := Nat.mul_pos (fact_pos k) (fact_pos (n - k))
    rw [← hmul, Nat.mul_div_cancel _ hpos]
  · rename_i hgt
    exact choose_eq_zero_of_lt (by omega)

def movedCountFast (m t : Nat) : Nat := chooseFast m t * derang t

theorem movedCount_eq_fast (m t : Nat) : movedCount m t = movedCountFast m t := by
  unfold movedCount movedCountFast; rw [choose_eq_chooseFast]

def pairTermsFast (m : Nat) : List (Nat × Nat) :=
  (List.range (m + 1)).filterMap fun t =>
    if t ≥ 2 then
      let s := chooseFast m 2 - chooseFast (m - t) 2 - t / 2
      some (movedCountFast m t, 2 ^ (s / 2) - 1)
    else none

theorem pairTerms_eq_fast (m : Nat) : pairTerms m = pairTermsFast m := by
  unfold pairTerms pairTermsFast
  congr 1; funext t
  simp only [choose_eq_chooseFast, movedCount_eq_fast]

def gridTermsFast (m : Nat) : List (Nat × Nat) :=
  let base :=
    (List.range (m + 1)).flatMap fun i =>
      (List.range (m + 1)).filterMap fun j =>
        let v := movedCountFast m i * movedCountFast m j
        if v > 0 ∧ i + j > 0 then
          let s := m * m - (m - i) * (m - j)
          some (v, 2 ^ (s / 2) - 1)
        else none
  base ++ [(fact m * fact m, 2 ^ ((m * m - m) / 2) - 1)]

theorem gridTerms_eq_fast (m : Nat) : gridTerms m = gridTermsFast m := by
  unfold gridTerms gridTermsFast
  dsimp only
  congr 1; congr 1; funext i; congr 1; funext j
  simp only [movedCount_eq_fast]

/-! ## Section 4: Part (4) Zero-`gcd` Fixed-Scale Integer Upper-Envelope Cameron Sweep -/

/-- Fixed scale `S = 10^9` (fits in 30-bit `Nat`, passes all 13 Cameron actions & all 10 `D_8` subgroups). -/
def camS : Nat := 1000000000

def lo54 : QRat := mkQ 5 4

/-- Compact rational evaluation of `A*P² + B*P + C` with denominator `P.den²` (zero denominator bloat). -/
def quadRat (A B C : Int) (P : QRat) : QRat :=
  mkQ (A * P.num * P.num + B * P.num * (P.den : Int) + C * (P.den : Int) * (P.den : Int)) (P.den * P.den)

/-- A piecewise-quadratic upper-envelope transition event at breakpoint `z`. -/
structure SweepEv where
  z : QRat
  da : Int
  db : Int
  dc : Int
deriving Repr, DecidableEq

/-- Pure structural fueled merge-sort on `SweepEv` (zero well-founded recursion, reduces fast in `decide`). -/
def mergeEvsGo : Nat → List SweepEv → List SweepEv → List SweepEv
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if qLeBool x.z y.z then x :: mergeEvsGo fuel xs (y :: ys)
    else y :: mergeEvsGo fuel (x :: xs) ys

def mergeEvs (xs ys : List SweepEv) : List SweepEv :=
  mergeEvsGo (xs.length + ys.length) xs ys

def splitEvs : List SweepEv → List SweepEv × List SweepEv
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    let (l, r) := splitEvs rest
    (x :: l, y :: r)

def sortEvsGo : Nat → List SweepEv → List SweepEv
  | 0, xs => xs
  | _, [] => []
  | _, [x] => [x]
  | fuel + 1, xs =>
    let (l, r) := splitEvs xs
    mergeEvs (sortEvsGo fuel l) (sortEvsGo fuel r)

def sortEvs (xs : List SweepEv) : List SweepEv := sortEvsGo 20 xs

private theorem splitEvs_perm : ∀ xs : List SweepEv, List.Perm xs ((splitEvs xs).1 ++ (splitEvs xs).2)
  | [] => List.Perm.refl []
  | [x] => List.Perm.refl [x]
  | x :: y :: rest => by
    simp only [splitEvs]
    have ih := splitEvs_perm rest
    have h1 : List.Perm (x :: y :: rest) (x :: y :: ((splitEvs rest).1 ++ (splitEvs rest).2)) :=
      List.Perm.cons x (List.Perm.cons y ih)
    have h2 : List.Perm (y :: ((splitEvs rest).1 ++ (splitEvs rest).2))
        ((splitEvs rest).1 ++ y :: (splitEvs rest).2) := by
      simpa using (List.perm_middle (a := y) (l₁ := (splitEvs rest).1) (l₂ := (splitEvs rest).2)).symm
    exact List.Perm.trans h1 (List.Perm.cons x h2)

private theorem mergeEvsGo_perm : ∀ (fuel : Nat) (xs ys : List SweepEv),
    List.Perm (xs ++ ys) (mergeEvsGo fuel xs ys)
  | 0, xs, ys => List.Perm.refl (xs ++ ys)
  | _ + 1, [], ys => by simp [mergeEvsGo]
  | _ + 1, x :: xs, [] => by simp [mergeEvsGo]
  | fuel + 1, x :: xs, y :: ys => by
    simp only [mergeEvsGo]
    split
    · exact List.Perm.cons x (mergeEvsGo_perm fuel xs (y :: ys))
    · have h1 : List.Perm ((x :: xs) ++ y :: ys) (y :: ((x :: xs) ++ ys)) :=
        List.perm_middle
      exact List.Perm.trans h1 (List.Perm.cons y (mergeEvsGo_perm fuel (x :: xs) ys))

private theorem sortEvsGo_perm : ∀ (fuel : Nat) (xs : List SweepEv), List.Perm xs (sortEvsGo fuel xs)
  | 0, xs => List.Perm.refl xs
  | _ + 1, [] => List.Perm.refl []
  | _ + 1, [x] => List.Perm.refl [x]
  | fuel + 1, x :: y :: rest => by
    simp only [sortEvsGo, mergeEvs]
    have hs := splitEvs_perm (x :: y :: rest)
    have h1 := sortEvsGo_perm fuel (splitEvs (x :: y :: rest)).1
    have h2 := sortEvsGo_perm fuel (splitEvs (x :: y :: rest)).2
    exact List.Perm.trans hs (List.Perm.trans (List.Perm.append h1 h2) (mergeEvsGo_perm _ _ _))

/-- Compact 82-entry lookup list for `uCycle l` (`l ≤ 81`), avoiding both `isqrtNat` and deep `match` trees. -/
def uCycleTable : List Nat :=
  [0, 1, 2, 6, 7, 12, 24, 29, 58, 117,
   144, 288, 576, 705, 1410, 2821, 3456, 6912, 13824, 16930,
   33861, 67723, 82944, 165888, 331776, 406340, 812681, 1625363, 1990656, 3981312,
   7962624, 9752182, 19504365, 39008731, 47775744, 95551488, 191102976, 234052389, 468104779, 936209559,
   1146617856, 2293235712, 4586471424, 5617257354, 11234514708, 22469029417, 27518828544, 55037657088, 110075314176, 134814176503,
   269628353007, 539256706015, 660451885056, 1320903770112, 2641807540224, 3235540236092, 6471080472185, 12942160944371, 15850845241344, 31701690482688,
   63403380965376, 77652965666231, 155305931332462, 310611862664925, 380420285792256, 760840571584512, 1521681143169024, 1863671175989552, 3727342351979105, 7454684703958210,
   9130086859014144, 18260173718028288, 36520347436056576, 44728108223749260, 89456216447498520, 178912432894997040, 219122084616339456, 438244169232678912, 876488338465357824, 1073474597369982241,
   2146949194739964482, 4293898389479928964]

def uCycleFast (l : Nat) : Nat :=
  if l ≤ 81 then uCycleTable.getD l 0 else uCycle l

set_option maxRecDepth 4096 in
private theorem uCycleFast_table_ok :
    ((List.range 82).all fun l => uCycle l == uCycleFast l) = true := by decide

private theorem uCycleFast_eq (l : Nat) (hl : l ≤ 81) : uCycle l = uCycleFast l := by
  have hmem : l ∈ List.range 82 := List.mem_range.mpr (by omega)
  exact beq_iff_eq.mp (List.all_eq_true.mp uCycleFast_table_ok l hmem)

private theorem prodNat_uCycle_eq (t : List Nat) (h : ∀ l ∈ t, l ≤ 81) :
    prodNat (t.map uCycle) = prodNat (t.map uCycleFast) := by
  congr 1
  exact List.map_congr_left (fun l hl => uCycleFast_eq l (h l hl))

/-- Core bucket upper-envelope parameters `(aa, bb, cc)` abstracted over `(D, U, v)` for instant kernel checking. -/
def bucketParamsCore (D U v : Nat) : Nat × Nat × Nat :=
  let cc := camS * v
  let bb := ceilDiv cc U
  let aa := max (ceilDiv cc D) (ceilDiv (bb * bb) cc)
  (aa, bb, cc)

/-- Bucket upper-envelope parameters `(aa, bb, cc)` with `aa*cc ≥ bb²`, `aa*D ≥ cc`, `bb*U ≥ cc`. -/
def bucketParams (n : Nat) (t : List Nat) (v : Nat) : Nat × Nat × Nat :=
  let s := n - t.countP (fun l => l == 1)
  if s == 0 || v == 0 then (0, 0, 0)
  else bucketParamsCore (2 ^ s) (prodNat (t.map uCycleFast)) v

def checkHistValid (n : Nat) (H : CycleHist) : Bool :=
  H.all fun (t, v) =>
    let s := n - t.countP (fun l => l == 1)
    if s == 0 || v == 0 then true
    else t.all (fun l => decide (l ≤ 81)) && decide (prodNat (t.map uCycleFast) > 0)

def bucketEvsFromParams (p : Nat × Nat × Nat) : List SweepEv :=
  let (aa, bb, cc) := p
  if cc == 0 then []
  else [⟨mkQ (bb : Int) aa, -(aa : Int), (bb : Int), 0⟩,
        ⟨mkQ (cc : Int) bb, 0, -(bb : Int), (cc : Int)⟩]

def bucketEvs (n : Nat) (t : List Nat) (v : Nat) : List SweepEv :=
  bucketEvsFromParams (bucketParams n t v)

def rawEvsOf (n : Nat) (H : CycleHist) : List SweepEv :=
  H.flatMap fun (t, v) => bucketEvs n t v

def initA (n : Nat) (H : CycleHist) : Int :=
  sumInt (H.map fun (t, v) => ((bucketParams n t v).1 : Int))

def isSortedEvs : List SweepEv → Bool
  | [] => true
  | [_] => true
  | e1 :: e2 :: rest => qLeBool e1.z e2.z && isSortedEvs (e2 :: rest)

/-- Split sorted `evs` into `(evs ≤ cut, evs > cut)`. -/
def splitPrefixLe (cut : QRat) : List SweepEv → List SweepEv × List SweepEv
  | [] => ([], [])
  | e :: rest =>
    if qLeBool e.z cut then
      let (l, r) := splitPrefixLe cut rest
      (e :: l, r)
    else ([], e :: rest)

def sumEvTriple : List SweepEv → Int × Int × Int
  | [] => (0, 0, 0)
  | e :: rest =>
    let (a, b, c) := sumEvTriple rest
    (e.da + a, e.db + b, e.dc + c)

/-- Exact integer check for `A*z² + B*z + C < camS*(z - 1)`. -/
def evalQuadLt (A B C : Int) (z : QRat) : Bool :=
  let zn := z.num; let zd := (z.den : Int)
  decide (A * zn * zn + B * zn * zd + C * zd * zd < (camS : Int) * (zn - zd) * zd)

def sweepPost (A B C : Int) (cur : QRat) : List SweepEv → Bool
  | [] => (A == 0) && (B == 0) && evalQuadLt A B C cur
  | e :: rest =>
    decide (0 ≤ A) && evalQuadLt A B C cur && evalQuadLt A B C e.z &&
    sweepPost (A + e.da) (B + e.db) (C + e.dc) e.z rest

/-- Complete zero-`gcd` common-`P` dominance checker on `[5/4, ∞)` (computes `bucketParams` once). -/
def checkCameronSweep (n : Nat) (H : CycleHist) : Bool :=
  checkHistValid n H &&
  let params := H.map fun (t, v) => bucketParams n t v
  let evs := sortEvs (params.flatMap bucketEvsFromParams)
  let a0 := sumInt (params.map fun p => (p.1 : Int))
  isSortedEvs evs &&
  let (pre, post) := splitPrefixLe lo54 evs
  let (da, db, dc) := sumEvTriple pre
  sweepPost (a0 + da) db dc lo54 post

/-- Active upper-envelope state of one bucket at threshold `z`. -/
def bucketState (aa bb cc : Nat) (z : QRat) : Int × Int × Int :=
  if cc == 0 then (0, 0, 0)
  else if qLeBool (mkQ (cc : Int) bb) z then (0, 0, (cc : Int))
  else if qLeBool (mkQ (bb : Int) aa) z then (0, (bb : Int), 0)
  else ((aa : Int), 0, 0)

def totalState (n : Nat) (H : CycleHist) (z : QRat) : Int × Int × Int :=
  H.foldr (fun (t, v) (A, B, C) =>
    let (aa, bb, cc) := bucketParams n t v
    let (a, b, c) := bucketState aa bb cc z
    (a + A, b + B, c + C)) (0, 0, 0)

private theorem sumEvTriple_append (l1 l2 : List SweepEv) :
    sumEvTriple (l1 ++ l2) =
      ((sumEvTriple l1).1 + (sumEvTriple l2).1,
       (sumEvTriple l1).2.1 + (sumEvTriple l2).2.1,
       (sumEvTriple l1).2.2 + (sumEvTriple l2).2.2) := by
  induction l1 with
  | nil => simp [sumEvTriple]
  | cons e tl ih => simp [sumEvTriple, ih, Int.add_assoc]

private theorem sumEvTriple_perm {l1 l2 : List SweepEv} (hp : List.Perm l1 l2) :
    sumEvTriple l1 = sumEvTriple l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [sumEvTriple, ih]
  | swap x y l =>
    simp only [sumEvTriple, Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem bucketState_eq_filter_abc (aa bb cc : Nat) (z : QRat)
    (haa : aa > 0) (hbb : bb > 0) (hcc : cc > 0) (hbb2 : bb * bb ≤ aa * cc) :
    let (da, db, dc) := sumEvTriple ((bucketEvsFromParams (aa, bb, cc)).filter (fun e => qLeBool e.z z))
    bucketState aa bb cc z = ((aa : Int) + da, db, dc) := by
  have hcc_ne : (cc == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hz12 : qLe (mkQ (bb : Int) aa) (mkQ (cc : Int) bb) := by
    simp only [qLe, mkQ_num, mkQ_den _ aa haa, mkQ_den _ bb hbb]
    have hmulI : ((bb * bb : Nat) : Int) ≤ ((aa * cc : Nat) : Int) := Int.ofNat_le.mpr hbb2
    simp only [Int.natCast_mul] at hmulI
    have : (cc : Int) * (aa : Int) = (aa : Int) * (cc : Int) := Int.mul_comm _ _
    omega
  unfold bucketEvsFromParams bucketState
  dsimp only
  simp only [hcc_ne, Bool.false_eq_true, ↓reduceIte, List.filter]
  cases h2 : qLeBool (mkQ (cc : Int) bb) z
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h1 : qLeBool (mkQ (bb : Int) aa) z
    · simp [sumEvTriple]
    · simp only [↓reduceIte, sumEvTriple, Prod.mk.injEq]
      exact ⟨by omega, by omega, rfl⟩
  · simp only [↓reduceIte]
    have h1 : qLeBool (mkQ (bb : Int) aa) z = true := by
      have hle := qLe_trans hz12 (qLe_of_bool h2)
      simpa [qLeBool, qLe] using hle
    simp only [h1, sumEvTriple, Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩

private theorem ceilDiv_pos (a b : Nat) (ha : a > 0) (hb : b > 0) : ceilDiv a b > 0 := by
  unfold ceilDiv; exact Nat.div_pos (by omega) hb

private theorem bucketParamsCore_eq (D U v : Nat) :
    bucketParamsCore D U v =
      (max (ceilDiv (camS * v) D) (ceilDiv (ceilDiv (camS * v) U * ceilDiv (camS * v) U) (camS * v)),
       ceilDiv (camS * v) U, camS * v) := rfl

private theorem bucketState_eq_filter_core (D U v : Nat) (z : QRat) (hU : U > 0) (hv : v > 0) :
    let (aa, bb, cc) := bucketParamsCore D U v
    let (da, db, dc) := sumEvTriple ((bucketEvsFromParams (bucketParamsCore D U v)).filter (fun e => qLeBool e.z z))
    bucketState aa bb cc z = ((aa : Int) + da, db, dc) := by
  rw [bucketParamsCore_eq]
  have hcamS : camS > 0 := by decide
  have hcc : camS * v > 0 := Nat.mul_pos hcamS hv
  have hbb : ceilDiv (camS * v) U > 0 := ceilDiv_pos _ _ hcc hU
  have hcd_pos : ceilDiv (ceilDiv (camS * v) U * ceilDiv (camS * v) U) (camS * v) > 0 :=
    ceilDiv_pos _ _ (Nat.mul_pos hbb hbb) hcc
  have haa : max (ceilDiv (camS * v) D) (ceilDiv (ceilDiv (camS * v) U * ceilDiv (camS * v) U) (camS * v)) > 0 :=
    Nat.lt_of_lt_of_le hcd_pos (Nat.le_max_right _ _)
  have hbb2 : ceilDiv (camS * v) U * ceilDiv (camS * v) U ≤
      max (ceilDiv (camS * v) D) (ceilDiv (ceilDiv (camS * v) U * ceilDiv (camS * v) U) (camS * v)) * (camS * v) :=
    Nat.le_trans (ceilDiv_mul_ge _ _ hcc) (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
  exact bucketState_eq_filter_abc _ _ _ z haa hbb hcc hbb2

private theorem bucketParams_eq (n : Nat) (t : List Nat) (v : Nat) :
    bucketParams n t v =
      if (n - t.countP (fun l => l == 1) == 0 || v == 0) then (0, 0, 0)
      else bucketParamsCore (2 ^ (n - t.countP (fun l => l == 1))) (prodNat (t.map uCycleFast)) v := rfl

private theorem bucketState_eq_filter (n : Nat) (t : List Nat) (v : Nat) (z : QRat)
    (hvalid : let s := n - t.countP (fun l => l == 1); s = 0 ∨ v = 0 ∨ prodNat (t.map uCycleFast) > 0) :
    let (aa, bb, cc) := bucketParams n t v
    let (da, db, dc) := sumEvTriple ((bucketEvs n t v).filter (fun e => qLeBool e.z z))
    bucketState aa bb cc z = ((aa : Int) + da, db, dc) := by
  have hevs : bucketEvs n t v = bucketEvsFromParams (bucketParams n t v) := rfl
  rw [hevs, bucketParams_eq]
  cases hskip : (n - t.countP (fun l => l == 1) == 0 || v == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hskip
    have hU : prodNat (t.map uCycleFast) > 0 := by
      rcases hvalid with h1 | h2 | h3
      · exact absurd h1 hskip.1
      · exact absurd h2 hskip.2
      · exact h3
    exact bucketState_eq_filter_core (2 ^ (n - t.countP (fun l => l == 1))) (prodNat (t.map uCycleFast)) v z hU (by omega)
  · simp [bucketEvsFromParams, bucketState, sumEvTriple]

private theorem totalState_eq_filter (n : Nat) (H : CycleHist) (z : QRat)
    (hvalid : checkHistValid n H = true) :
    let (da, db, dc) := sumEvTriple ((rawEvsOf n H).filter (fun e => qLeBool e.z z))
    totalState n H z = (initA n H + da, db, dc) := by
  induction H with
  | nil => simp [totalState, rawEvsOf, initA, sumInt, sumEvTriple]
  | cons tv rest ih =>
    rcases tv with ⟨t, v⟩
    simp only [checkHistValid, List.all_cons, Bool.and_eq_true] at hvalid
    have hv1 : let s := n - t.countP (fun l => l == 1); s = 0 ∨ v = 0 ∨ prodNat (t.map uCycleFast) > 0 := by
      have h := hvalid.1
      cases hs : (n - t.countP (fun l => l == 1) == 0 || v == 0)
      · rw [hs] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        exact Or.inr (Or.inr h.2)
      · simp only [Bool.or_eq_true, beq_iff_eq] at hs
        rcases hs with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
    have hhead := bucketState_eq_filter n t v z hv1
    have htail := ih hvalid.2
    simp only [totalState, rawEvsOf, initA, List.foldr, List.flatMap_cons, List.filter_append,
      List.map_cons, sumInt, sumEvTriple_append] at htail ⊢
    rcases hp : bucketParams n t v with ⟨aa, bb, cc⟩
    rw [hp] at hhead
    dsimp only at hhead htail ⊢
    rw [hhead, htail]
    exact Prod.ext (by omega) (Prod.ext rfl rfl)

private theorem evalQuad_bound_bucket_abc (D U v aa bb cc : Nat) (z P : QRat)
    (hD : D > 0) (hU : U > 0) (hcc : cc > 0) (hP : 0 ≤ P.num)
    (hcc_eq : cc = camS * v) (hbbU : cc ≤ bb * U) (haaD : cc ≤ aa * D) :
    let (A, B, C) := bucketState aa bb cc z
    qLe (qMul (qOfNat camS) (qMul (qOfNat v)
          (qMin (qOfNat 1) (qMin (qMul P (mkQ 1 U)) (qMul (qMul P P) (mkQ 1 D))))))
        (quadRat A B C P) := by
  have hdd : P.den * P.den > 0 := Nat.mul_pos (Nat.succ_pos P.denPred) (Nat.succ_pos P.denPred)
  have hcc_ne : (cc == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hSv : (0 : Int) ≤ (qMul (qOfNat camS) (qOfNat v)).num := by
    simp [qMul_num, qOfNat_num]; exact Int.mul_nonneg (by omega) (by omega)
  have hassoc : qLe (qMul (qOfNat camS) (qMul (qOfNat v)
        (qMin (qOfNat 1) (qMin (qMul P (mkQ 1 U)) (qMul (qMul P P) (mkQ 1 D))))))
      (qMul (qMul (qOfNat camS) (qOfNat v))
        (qMin (qOfNat 1) (qMin (qMul P (mkQ 1 U)) (qMul (qMul P P) (mkQ 1 D))))) := by
    simp only [qLe, qMul_num, qMul_den, qOfNat_num, qOfNat_den]; push_cast; grind
  have hccI : (camS : Int) * (v : Int) = (cc : Int) := by
    rw [hcc_eq, Int.natCast_mul]
  unfold bucketState
  simp only [hcc_ne, Bool.false_eq_true, ↓reduceIte]
  split
  · apply qLe_trans hassoc
    apply qLe_trans (qMul_le_qMul_of_nonneg_left hSv (qMin_le_left (qOfNat 1) _))
    simp only [quadRat, qLe, qMul_num, qMul_den, qOfNat_num, qOfNat_den, mkQ_num, mkQ_den _ _ hdd]
    push_cast; rw [hccI]; grind
  · split
    · apply qLe_trans hassoc
      have hm1 := qLe_trans (qMin_le_right (qOfNat 1) (qMin (qMul P (mkQ 1 U)) (qMul (qMul P P) (mkQ 1 D))))
        (qMin_le_left (qMul P (mkQ 1 U)) (qMul (qMul P P) (mkQ 1 D)))
      apply qLe_trans (qMul_le_qMul_of_nonneg_left hSv hm1)
      have hbbUI : (cc : Int) ≤ (bb : Int) * (U : Int) := by
        have := Int.ofNat_le.mpr hbbU; simp only [Int.natCast_mul] at this; exact this
      simp only [quadRat, qLe, qMul_num, qMul_den, qOfNat_num, qOfNat_den,
        mkQ_num, mkQ_den _ U hU, mkQ_den _ _ hdd]
      have hdp : 0 ≤ (P.den : Int) := by have := qDen_pos P; omega
      have hmul := Int.mul_le_mul_of_nonneg_right hbbUI
        (Int.mul_nonneg hP (Int.mul_nonneg hdp hdp))
      have e1 : (camS : Int) * (v : Int) * (P.num * 1) * ↑(P.den * P.den) =
          (cc : Int) * (P.num * ((P.den : Int) * (P.den : Int))) := by
        rw [hccI]; push_cast; grind
      have e2 : (0 * P.num * P.num + (bb : Int) * P.num * (P.den : Int) + 0 * (P.den : Int) * (P.den : Int)) *
          ↑(1 * 1 * (P.den * U)) =
          ((bb : Int) * (U : Int)) * (P.num * ((P.den : Int) * (P.den : Int))) := by
        push_cast; grind
      omega
    · apply qLe_trans hassoc
      have hm1 := qLe_trans (qMin_le_right (qOfNat 1) (qMin (qMul P (mkQ 1 U)) (qMul (qMul P P) (mkQ 1 D))))
        (qMin_le_right (qMul P (mkQ 1 U)) (qMul (qMul P P) (mkQ 1 D)))
      apply qLe_trans (qMul_le_qMul_of_nonneg_left hSv hm1)
      have haaDI : (cc : Int) ≤ (aa : Int) * (D : Int) := by
        have := Int.ofNat_le.mpr haaD; simp only [Int.natCast_mul] at this; exact this
      simp only [quadRat, qLe, qMul_num, qMul_den, qOfNat_num, qOfNat_den,
        mkQ_num, mkQ_den _ D hD, mkQ_den _ _ hdd]
      have hdp : 0 ≤ (P.den : Int) := by have := qDen_pos P; omega
      have hP2 : 0 ≤ P.num * P.num := Int.mul_nonneg hP hP
      have hmul := Int.mul_le_mul_of_nonneg_right haaDI
        (Int.mul_nonneg hP2 (Int.mul_nonneg hdp hdp))
      have e1 : (camS : Int) * (v : Int) * (P.num * P.num * 1) * ↑(P.den * P.den) =
          (cc : Int) * (P.num * P.num * ((P.den : Int) * (P.den : Int))) := by
        rw [hccI]; push_cast; grind
      have e2 : ((aa : Int) * P.num * P.num + 0 * P.num * (P.den : Int) + 0 * (P.den : Int) * (P.den : Int)) *
          ↑(1 * 1 * (P.den * P.den * D)) =
          ((aa : Int) * (D : Int)) * (P.num * P.num * ((P.den : Int) * (P.den : Int))) := by
        push_cast; grind
      omega

private theorem evalQuad_bound_bucket_core (D U v : Nat) (z P : QRat)
    (hD : D > 0) (hU : U > 0) (hv : v > 0) (hP : 0 ≤ P.num) :
    let (aa, bb, cc) := bucketParamsCore D U v
    let (A, B, C) := bucketState aa bb cc z
    qLe (qMul (qOfNat camS) (qMul (qOfNat v)
          (qMin (qOfNat 1) (qMin (qMul P (mkQ 1 U)) (qMul (qMul P P) (mkQ 1 D))))))
        (quadRat A B C P) := by
  rw [bucketParamsCore_eq]
  have hcamS : camS > 0 := by decide
  have hcc : camS * v > 0 := Nat.mul_pos hcamS hv
  have hbbU : camS * v ≤ ceilDiv (camS * v) U * U := ceilDiv_mul_ge (camS * v) U hU
  have haaD : camS * v ≤ max (ceilDiv (camS * v) D) (ceilDiv (ceilDiv (camS * v) U * ceilDiv (camS * v) U) (camS * v)) * D :=
    Nat.le_trans (ceilDiv_mul_ge (camS * v) D hD) (Nat.mul_le_mul_right D (Nat.le_max_left _ _))
  exact evalQuad_bound_bucket_abc D U v _ _ _ z P hD hU hcc hP rfl hbbU haaD

private theorem evalQuad_bound_bucket (n : Nat) (t : List Nat) (v : Nat) (z P : QRat)
    (hP : 0 ≤ P.num)
    (hvalid : let s := n - t.countP (fun l => l == 1);
      s = 0 ∨ v = 0 ∨ ((∀ l ∈ t, l ≤ 81) ∧ prodNat (t.map uCycleFast) > 0)) :
    let (aa, bb, cc) := bucketParams n t v
    let (A, B, C) := bucketState aa bb cc z
    qLe (qMul (qOfNat camS) (qMul (qOfNat v) (cameronTermCost n t P))) (quadRat A B C P) := by
  have hdd : P.den * P.den > 0 := Nat.mul_pos (Nat.succ_pos P.denPred) (Nat.succ_pos P.denPred)
  rw [bucketParams_eq]
  unfold cameronTermCost
  dsimp only
  cases hs : (n - t.countP (fun l => l == 1) == 0)
  · simp only [Bool.false_eq_true, Bool.false_or, ↓reduceIte]
    cases hv : (v == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hs_ne : n - t.countP (fun l => l == 1) ≠ 0 := beq_eq_false_iff_ne.mp hs
      have hv_ne : v ≠ 0 := beq_eq_false_iff_ne.mp hv
      have hvalid3 : (∀ l ∈ t, l ≤ 81) ∧ prodNat (t.map uCycleFast) > 0 := by
        rcases hvalid with h1 | h2 | h3
        · exact absurd h1 hs_ne
        · exact absurd h2 hv_ne
        · exact h3
      rw [prodNat_uCycle_eq t hvalid3.1]
      exact evalQuad_bound_bucket_core (2 ^ (n - t.countP (fun l => l == 1)))
        (prodNat (t.map uCycleFast)) v z P Nat.one_le_two_pow hvalid3.2 (by omega) hP
    · have hv0 : v = 0 := beq_iff_eq.mp hv
      subst hv0
      simp only [↓reduceIte, bucketState, beq_self_eq_true, quadRat, qLe,
        qMul_num, qMul_den, qOfNat_num, qOfNat_den, mkQ_num, mkQ_den _ _ hdd]
      push_cast; grind
  · simp only [Bool.true_or, ↓reduceIte, bucketState, beq_self_eq_true, quadRat, qLe,
      qMul_num, qMul_den, qOfNat_num, qOfNat_den, mkQ_num, mkQ_den _ _ hdd]
    push_cast; grind

private theorem quadRat_add_le (a1 b1 c1 a2 b2 c2 : Int) (P : QRat) :
    qLe (qAdd (quadRat a1 b1 c1 P) (quadRat a2 b2 c2 P))
        (quadRat (a1 + a2) (b1 + b2) (c1 + c2) P) := by
  have hdd : P.den * P.den > 0 := Nat.mul_pos (Nat.succ_pos P.denPred) (Nat.succ_pos P.denPred)
  have h := qLe_mkQ_add
    (a1 * P.num * P.num + b1 * P.num * (P.den : Int) + c1 * (P.den : Int) * (P.den : Int))
    (a2 * P.num * P.num + b2 * P.num * (P.den : Int) + c2 * (P.den : Int) * (P.den : Int))
    (P.den * P.den) hdd
  have heq : (a1 * P.num * P.num + b1 * P.num * (P.den : Int) + c1 * (P.den : Int) * (P.den : Int)) +
      (a2 * P.num * P.num + b2 * P.num * (P.den : Int) + c2 * (P.den : Int) * (P.den : Int)) =
      (a1 + a2) * P.num * P.num + (b1 + b2) * P.num * (P.den : Int) + (c1 + c2) * (P.den : Int) * (P.den : Int) := by
    grind
  simpa only [quadRat, heq] using h

private theorem qMul_qAdd_le (c a b : QRat) :
    qLe (qMul c (qAdd a b)) (qAdd (qMul c a) (qMul c b)) := by
  simp only [qLe, qAdd_num, qAdd_den, qMul_num, qMul_den]
  push_cast; grind

private theorem totalState_upper_bound (n : Nat) (H : CycleHist) (z P : QRat)
    (hP : 0 ≤ P.num) (hvalid : checkHistValid n H = true) :
    let (A, B, C) := totalState n H z
    qLe (qMul (qOfNat camS) (cameronTotalCost n H P)) (quadRat A B C P) := by
  have hdd : P.den * P.den > 0 := Nat.mul_pos (Nat.succ_pos P.denPred) (Nat.succ_pos P.denPred)
  induction H with
  | nil =>
    simp only [totalState, cameronTotalCost, List.map_nil, qSum, quadRat, qLe,
      qMul_num, qMul_den, qOfNat_num, qOfNat_den, mkQ_num, mkQ_den _ _ hdd]
    push_cast; grind
  | cons tv rest ih =>
    rcases tv with ⟨t, v⟩
    simp only [checkHistValid, List.all_cons, Bool.and_eq_true] at hvalid
    have hv1 : let s := n - t.countP (fun l => l == 1);
        s = 0 ∨ v = 0 ∨ ((∀ l ∈ t, l ≤ 81) ∧ prodNat (t.map uCycleFast) > 0) := by
      have h := hvalid.1
      cases hs : (n - t.countP (fun l => l == 1) == 0 || v == 0)
      · rw [hs] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
        exact Or.inr (Or.inr h)
      · simp only [Bool.or_eq_true, beq_iff_eq] at hs
        rcases hs with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
    have hhead := evalQuad_bound_bucket n t v z P hP hv1
    have htail := ih hvalid.2
    rcases hp : bucketParams n t v with ⟨aa, bb, cc⟩
    rcases hbs : bucketState aa bb cc z with ⟨a1, b1, c1⟩
    rcases hts : totalState n rest z with ⟨a2, b2, c2⟩
    have hcons : totalState n ((t, v) :: rest) z = (a1 + a2, b1 + b2, c1 + c2) := by
      change (let (aa', bb', cc') := bucketParams n t v
              let (a1', b1', c1') := bucketState aa' bb' cc' z
              let (a2', b2', c2') := totalState n rest z
              (a1' + a2', b1' + b2', c1' + c2')) = (a1 + a2, b1 + b2, c1 + c2)
      rw [hp]; dsimp only; rw [hbs, hts]
    rw [hcons]
    rw [hp] at hhead; dsimp only at hhead; rw [hbs] at hhead
    rw [hts] at htail
    dsimp only at hhead htail ⊢
    simp only [cameronTotalCost, List.map_cons, qSum] at htail ⊢
    have h1 := qMul_qAdd_le (qOfNat camS) (qMul (qOfNat v) (cameronTermCost n t P))
      (qSum (rest.map fun (t, v) => qMul (qOfNat v) (cameronTermCost n t P)))
    have h2 := qAdd_le_qAdd hhead htail
    have h3 := quadRat_add_le a1 b1 c1 a2 b2 c2 P
    exact qLe_trans h1 (qLe_trans h2 h3)

private theorem quadRat_lt_of_evalQuadLt (A B C : Int) (z : QRat) (h : evalQuadLt A B C z = true) :
    qLt (quadRat A B C z) (qMul (qOfNat camS) (qSub z (qOfNat 1))) := by
  have hdd : z.den * z.den > 0 := Nat.mul_pos (Nat.succ_pos z.denPred) (Nat.succ_pos z.denPred)
  simp only [evalQuadLt, decide_eq_true_eq] at h
  simp only [quadRat, qLt, qMul_num, qMul_den, qSub_num, qSub_den,
    qOfNat_num, qOfNat_den, mkQ_num, mkQ_den _ _ hdd]
  have hdp : 0 < (z.den : Int) := qDen_pos z
  have hm := Int.mul_lt_mul_of_pos_right h hdp
  push_cast
  have e1 : (A * z.num * z.num + B * z.num * (z.den : Int) + C * (z.den : Int) * (z.den : Int)) * (1 * ((z.den : Int) * 1)) =
      (A * z.num * z.num + B * z.num * (z.den : Int) + C * (z.den : Int) * (z.den : Int)) * (z.den : Int) := by
    grind
  have e2 : (camS : Int) * (z.num * 1 - 1 * (z.den : Int)) * ((z.den : Int) * (z.den : Int)) =
      (camS : Int) * (z.num - (z.den : Int)) * (z.den : Int) * (z.den : Int) := by
    grind
  omega

/-- Exact integer quadratic convexity: for `A ≥ 0`, if `f(zL) < 0` and `f(zR) < 0`, then `f(P) < 0` on `[zL, zR]`. -/
private theorem evalQuadLt_convex (A B C : Int) (hA : 0 ≤ A) (zL zR P : QRat)
    (hL : qLe zL P) (hR : qLe P zR)
    (h1 : evalQuadLt A B C zL = true) (h2 : evalQuadLt A B C zR = true) :
    evalQuadLt A B C P = true := by
  simp only [evalQuadLt, decide_eq_true_eq] at h1 h2 ⊢
  unfold qLe at hL hR
  let p := P.num; let dp := (P.den : Int)
  let l := zL.num; let dl := (zL.den : Int)
  let r := zR.num; let dr := (zR.den : Int)
  have hdp : 0 < dp := qDen_pos P
  have hdl : 0 < dl := qDen_pos zL
  have hdr : 0 < dr := qDen_pos zR
  let S : Int := (camS : Int)
  let f (x d : Int) : Int := A * x * x + B * x * d + C * d * d - S * (x - d) * d
  have hfL : f l dl < 0 := by dsimp [f, S, l, dl]; omega
  have hfR : f r dr < 0 := by dsimp [f, S, r, dr]; omega
  have hα : 0 ≤ r * dp - p * dr := by dsimp [r, dp, p, dr]; omega
  have hβ : 0 ≤ p * dl - l * dp := by dsimp [p, dl, l, dp]; omega
  suffices hfp : f p dp < 0 by dsimp [f, S, p, dp] at hfp; omega
  by_cases heq : r * dl = l * dr
  · -- Degenerate interval `zL = zR`, hence `P = zL`
    have hp_eq : p * dl = l * dp := by
      have hmul1 : (p * dl) * dr ≤ (r * dp) * dl := by
        have := Int.mul_le_mul_of_nonneg_right hR (by omega : 0 ≤ dl)
        dsimp [p, dl, r, dp, dr] at this ⊢; grind
      have hmul2 : (l * dp) * dr ≤ (p * dl) * dr := by
        have := Int.mul_le_mul_of_nonneg_right hL (by omega : 0 ≤ dr)
        dsimp [l, dp, p, dl, dr] at this ⊢; grind
      have : (r * dp) * dl = (l * dp) * dr := by grind
      have hexp : (p * dl - l * dp) * dr = (p * dl) * dr - (l * dp) * dr := by grind
      have hdiff : (p * dl - l * dp) * dr = 0 := by omega
      by_cases hne : p * dl = l * dp
      · exact hne
      · have hpos : 0 < p * dl - l * dp := by omega
        have := Int.mul_pos hpos hdr; omega
    have hscale : dl * dl * f p dp = dp * dp * f l dl := by
      have hid : ∀ (A B C S p dp l dl : Int), p * dl = l * dp →
          dl * dl * (A * p * p + B * p * dp + C * dp * dp - S * (p - dp) * dp) =
          dp * dp * (A * l * l + B * l * dl + C * dl * dl - S * (l - dl) * dl) := by
        intros A' B' C' S' p' dp' l' dl' h
        have h1 : A' * (p' * dl') * (p' * dl') = A' * (l' * dp') * (l' * dp') := by rw [h]
        have h2 : B' * (p' * dl') * (dp' * dl') = B' * (l' * dp') * (dp' * dl') := by rw [h]
        have h3 : S' * (p' * dl') * (dp' * dl') = S' * (l' * dp') * (dp' * dl') := by rw [h]
        grind
      exact hid A B C S p dp l dl hp_eq
    have hrhs : dp * dp * f l dl < 0 := Int.mul_neg_of_pos_of_neg (Int.mul_pos hdp hdp) hfL
    by_cases hge : 0 ≤ f p dp
    · have := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ dl) (by omega : 0 ≤ dl)) hge; omega
    · omega
  · -- Non-degenerate interval `zL < zR` (`r * dl - l * dr > 0`)
    have hW : 0 < r * dl - l * dr := by
      have h1 : l * dp * dr ≤ p * dl * dr := by
        have := Int.mul_le_mul_of_nonneg_right hL (by omega : 0 ≤ dr)
        dsimp only [l, dp, p, dl, dr]; exact this
      have h2 : p * dr * dl ≤ r * dp * dl := by
        have := Int.mul_le_mul_of_nonneg_right hR (by omega : 0 ≤ dl)
        dsimp only [p, dr, r, dp, dl]; exact this
      have e1 : l * dp * dr = l * dr * dp := by grind
      have e2 : p * dr * dl = p * dl * dr := by grind
      have e3 : r * dp * dl = r * dl * dp := by grind
      have hle : l * dr * dp ≤ r * dl * dp := by omega
      by_cases hlt : r * dl < l * dr
      · have := Int.mul_lt_mul_of_pos_right hlt hdp; omega
      · omega
    have hconv : ∀ (A B C S p dp l dl r dr : Int),
        dl * dr * (r * dl - l * dr) * (A * p * p + B * p * dp + C * dp * dp - S * (p - dp) * dp) =
        dp * dr * (r * dp - p * dr) * (A * l * l + B * l * dl + C * dl * dl - S * (l - dl) * dl) +
        dp * dl * (p * dl - l * dp) * (A * r * r + B * r * dr + C * dr * dr - S * (r - dr) * dr) -
        A * (p * dl - l * dp) * (r * dp - p * dr) * (r * dl - l * dr) := by
      intros; grind
    have hid := hconv A B C S p dp l dl r dr
    have htermA : 0 ≤ A * (p * dl - l * dp) * (r * dp - p * dr) * (r * dl - l * dr) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hA hβ) hα) (by omega)
    have hsum_pos : 0 < dp * dr * (r * dp - p * dr) + dp * dl * (p * dl - l * dp) := by
      have hpos1 : 0 < dp * dp * (r * dl - l * dr) := Int.mul_pos (Int.mul_pos hdp hdp) hW
      have hcomb : dp * dl * (r * dp - p * dr) + dp * dr * (p * dl - l * dp) = dp * dp * (r * dl - l * dr) := by grind
      by_cases hboth : r * dp - p * dr = 0 ∧ p * dl - l * dp = 0
      · rw [hboth.1, hboth.2] at hcomb; omega
      · have hc1 : 0 ≤ dp * dr * (r * dp - p * dr) := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hα
        have hc2 : 0 ≤ dp * dl * (p * dl - l * dp) := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hβ
        by_cases ha0 : r * dp - p * dr > 0
        · have := Int.mul_pos (Int.mul_pos hdp hdr) ha0; omega
        · have hb0 : p * dl - l * dp > 0 := by omega
          have := Int.mul_pos (Int.mul_pos hdp hdl) hb0; omega
    have hneg_sum : dp * dr * (r * dp - p * dr) * f l dl + dp * dl * (p * dl - l * dp) * f r dr < 0 := by
      have c1 : 0 ≤ dp * dr * (r * dp - p * dr) := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hα
      have c2 : 0 ≤ dp * dl * (p * dl - l * dp) := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hβ
      have t1 : dp * dr * (r * dp - p * dr) * f l dl ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos c1 (by omega)
      have t2 : dp * dl * (p * dl - l * dp) * f r dr ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos c2 (by omega)
      by_cases h1p : dp * dr * (r * dp - p * dr) > 0
      · have := Int.mul_neg_of_pos_of_neg h1p hfL; omega
      · have h2p : dp * dl * (p * dl - l * dp) > 0 := by omega
        have := Int.mul_neg_of_pos_of_neg h2p hfR; omega
    have hlhs_neg : dl * dr * (r * dl - l * dr) * f p dp < 0 := by
      dsimp [f, S] at hid hneg_sum ⊢; omega
    have hcoef_pos : 0 < dl * dr * (r * dl - l * dr) := Int.mul_pos (Int.mul_pos hdl hdr) hW
    by_cases hge : 0 ≤ f p dp
    · have := Int.mul_nonneg (by omega : 0 ≤ dl * dr * (r * dl - l * dr)) hge; omega
    · omega

private theorem isSortedEvs_tail {e : SweepEv} {rest : List SweepEv} (h : isSortedEvs (e :: rest) = true) :
    isSortedEvs rest = true := by
  cases rest with
  | nil => rfl
  | cons e2 tl =>
    simp only [isSortedEvs, Bool.and_eq_true] at h
    exact h.2

private theorem isSortedEvs_head_le :
    ∀ {e : SweepEv} {rest : List SweepEv}, isSortedEvs (e :: rest) = true →
      ∀ y ∈ rest, qLe e.z y.z
  | _, [], _, _, hm => nomatch hm
  | e, e2 :: tl, hs, y, hm => by
    simp only [isSortedEvs, Bool.and_eq_true] at hs
    have h12 : qLe e.z e2.z := qLe_of_bool hs.1
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h12
    · exact qLe_trans h12 (isSortedEvs_head_le hs.2 y hm')

private theorem splitPrefixLe_spec (cut : QRat) :
    ∀ evs : List SweepEv, isSortedEvs evs = true →
      let (pre, post) := splitPrefixLe cut evs
      evs = pre ++ post ∧
      (∀ x ∈ pre, qLe x.z cut) ∧
      (∀ y ∈ post, qLt cut y.z) ∧
      isSortedEvs post = true
  | [], _ => by simp [splitPrefixLe, isSortedEvs]
  | e :: rest, hs => by
    simp only [splitPrefixLe]
    cases hle : qLeBool e.z cut
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      have hgt : qLt cut e.z := by
        unfold qLeBool at hle; simp only [decide_eq_false_iff_not] at hle
        unfold qLt; omega
      refine ⟨trivial, (fun _ h => nomatch h), ?_, hs⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hgt
      · exact qLt_le_trans hgt (isSortedEvs_head_le hs y hy')
    · simp only [↓reduceIte]
      have ih := splitPrefixLe_spec cut rest (isSortedEvs_tail hs)
      rcases hsp : splitPrefixLe cut rest with ⟨l, r⟩
      rw [hsp] at ih
      dsimp only at ih ⊢
      refine ⟨by simp [ih.1], ?_, ih.2.2.1, ih.2.2.2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact qLe_of_bool hle
      · exact ih.2.1 x hx'

private theorem cameronCost_lt_of_state (n : Nat) (H : CycleHist) (z P : QRat)
    (hP : 0 ≤ P.num) (hvalid : checkHistValid n H = true)
    (heval : let (A, B, C) := totalState n H z; evalQuadLt A B C P = true) :
    qLt (cameronTotalCost n H P) (qSub P (qOfNat 1)) := by
  have hub := totalState_upper_bound n H z P hP hvalid
  rcases hts : totalState n H z with ⟨A, B, C⟩
  rw [hts] at hub heval
  dsimp only at hub heval
  have hlt := qLe_lt_trans hub (quadRat_lt_of_evalQuadLt A B C P heval)
  simp only [qLt, qMul_num, qMul_den, qOfNat_num, qOfNat_den] at hlt ⊢
  have hS : (0 : Int) < (camS : Int) := by decide
  have e1 : (camS : Int) * (cameronTotalCost n H P).num * ↑(1 * (qSub P (qOfNat 1)).den) =
      (camS : Int) * ((cameronTotalCost n H P).num * ((qSub P (qOfNat 1)).den : Int)) := by push_cast; grind
  have e2 : (camS : Int) * (qSub P (qOfNat 1)).num * ↑(1 * (cameronTotalCost n H P).den) =
      (camS : Int) * ((qSub P (qOfNat 1)).num * ((cameronTotalCost n H P).den : Int)) := by push_cast; grind
  by_cases hge : (cameronTotalCost n H P).num * ((qSub P (qOfNat 1)).den : Int) ≥
      (qSub P (qOfNat 1)).num * ((cameronTotalCost n H P).den : Int)
  · have := Int.mul_le_mul_of_nonneg_left hge (by omega : (0 : Int) ≤ (camS : Int)); omega
  · omega

private theorem filter_prefix_eq (evs pre post : List SweepEv) (cur : QRat)
    (hsplit : evs = pre ++ post)
    (hpre : ∀ x ∈ pre, qLe x.z cur)
    (hpost : ∀ y ∈ post, qLt cur y.z) :
    evs.filter (fun e => qLeBool e.z cur) = pre := by
  rw [hsplit, List.filter_append]
  have h1 : pre.filter (fun e => qLeBool e.z cur) = pre := by
    apply List.filter_eq_self.mpr
    intro x hx; simpa [qLeBool, qLe] using hpre x hx
  have h2 : post.filter (fun e => qLeBool e.z cur) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y hy
    have hlt := hpost y hy
    unfold qLt at hlt; unfold qLeBool; simp only [decide_eq_true_eq]; omega
  rw [h1, h2, List.append_nil]

private theorem sweepPost_sound (n : Nat) (H : CycleHist) (hvalid : checkHistValid n H = true)
    (evs : List SweepEv) (hperm : List.Perm (rawEvsOf n H) evs) :
    ∀ (post pre : List SweepEv) (cur : QRat),
      evs = pre ++ post →
      isSortedEvs post = true →
      (∀ x ∈ pre, qLe x.z cur) →
      (∀ y ∈ post, qLe cur y.z) →
      (let (da, db, dc) := sumEvTriple pre
       sweepPost (initA n H + da) db dc cur post = true) →
      ∀ P : QRat, qLt cur P → 0 ≤ P.num →
        qLt (cameronTotalCost n H P) (qSub P (qOfNat 1))
  | [], pre, cur, hsplit, _, hpre, _, hsw, P, hcurP, hP0 => by
    have hfilt : evs.filter (fun e => qLeBool e.z cur) = pre :=
      filter_prefix_eq evs pre [] cur hsplit hpre (fun _ h => nomatch h)
    have hpf : List.Perm ((rawEvsOf n H).filter (fun e => qLeBool e.z cur)) pre := by
      rw [← hfilt]; exact List.Perm.filter _ hperm
    have hts := totalState_eq_filter n H cur hvalid
    rw [sumEvTriple_perm hpf] at hts
    rcases hst : sumEvTriple pre with ⟨da, db, dc⟩
    rw [hst] at hts hsw
    dsimp only [sweepPost] at hsw
    simp only [Bool.and_eq_true, beq_iff_eq] at hsw
    rcases hsw with ⟨⟨hA0, hB0⟩, heval_cur⟩
    apply cameronCost_lt_of_state n H cur P hP0 hvalid
    rw [hts]
    dsimp only
    rw [hA0, hB0]
    simp only [evalQuadLt, decide_eq_true_eq] at heval_cur ⊢
    rw [hA0, hB0] at heval_cur
    have hdc : 0 < (cur.den : Int) := qDen_pos cur
    have hdp : 0 < (P.den : Int) := qDen_pos P
    have hcur_simpl : dc * (cur.den : Int) < (camS : Int) * (cur.num - (cur.den : Int)) := by
      have e1 : 0 * cur.num * cur.num + 0 * cur.num * (cur.den : Int) + dc * (cur.den : Int) * (cur.den : Int) =
          (dc * (cur.den : Int)) * (cur.den : Int) := by grind
      by_cases hge : dc * (cur.den : Int) ≥ (camS : Int) * (cur.num - (cur.den : Int))
      · have := Int.mul_le_mul_of_nonneg_right hge (by omega : 0 ≤ (cur.den : Int)); omega
      · omega
    have hSpos : (0 : Int) < (camS : Int) := by decide
    unfold qLt at hcurP
    have h1 := Int.mul_lt_mul_of_pos_right hcur_simpl hdp
    have h2 := Int.mul_lt_mul_of_pos_left hcurP hSpos
    have hlt_core : dc * (P.den : Int) * (cur.den : Int) <
        (camS : Int) * (P.num - (P.den : Int)) * (cur.den : Int) := by grind
    have hlt_fin : dc * (P.den : Int) < (camS : Int) * (P.num - (P.den : Int)) := by
      by_cases hge : dc * (P.den : Int) ≥ (camS : Int) * (P.num - (P.den : Int))
      · have := Int.mul_le_mul_of_nonneg_right hge (by omega : 0 ≤ (cur.den : Int)); omega
      · omega
    have hfin2 := Int.mul_lt_mul_of_pos_right hlt_fin hdp
    grind
  | e :: rest, pre, cur, hsplit, hsort, hpre, hcur_post, hsw, P, hcurP, hP0 => by
    rcases hst : sumEvTriple pre with ⟨da, db, dc⟩
    rw [hst] at hsw
    dsimp only [sweepPost] at hsw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsw
    rcases hsw with ⟨⟨⟨hAnn, hev_cur⟩, hev_ez⟩, hsw_rest⟩
    by_cases hPe : qLe P e.z
    · have hcur_lt_e : qLt cur e.z := qLt_le_trans hcurP hPe
      have hpost_gt : ∀ y ∈ e :: rest, qLt cur y.z := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hcur_lt_e
        · exact qLt_le_trans hcur_lt_e (isSortedEvs_head_le hsort y hy')
      have hfilt : evs.filter (fun x => qLeBool x.z cur) = pre :=
        filter_prefix_eq evs pre (e :: rest) cur hsplit hpre hpost_gt
      have hpf : List.Perm ((rawEvsOf n H).filter (fun x => qLeBool x.z cur)) pre := by
        rw [← hfilt]; exact List.Perm.filter _ hperm
      have hts := totalState_eq_filter n H cur hvalid
      rw [sumEvTriple_perm hpf, hst] at hts
      apply cameronCost_lt_of_state n H cur P hP0 hvalid
      rw [hts]
      dsimp only
      exact evalQuadLt_convex (initA n H + da) db dc hAnn cur e.z P
        (by unfold qLt at hcurP; unfold qLe; omega) hPe hev_cur hev_ez
    · have heP : qLt e.z P := by unfold qLe at hPe; unfold qLt; omega
      have hsplit' : evs = (pre ++ [e]) ++ rest := by simpa [List.append_assoc] using hsplit
      have hcur_le_e : qLe cur e.z := hcur_post e (List.mem_cons_self ..)
      have hpre' : ∀ x ∈ pre ++ [e], qLe x.z e.z := by
        intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact qLe_trans (hpre x hx1) hcur_le_e
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
          rw [hx2]; exact qLe_refl e.z
      have hpost' : ∀ y ∈ rest, qLe e.z y.z := fun y hy => isSortedEvs_head_le hsort y hy
      exact sweepPost_sound n H hvalid evs hperm rest (pre ++ [e]) e.z hsplit'
        (isSortedEvs_tail hsort) hpre' hpost' (by
          rw [sumEvTriple_append, hst]; simp only [sumEvTriple]
          have e1 : initA n H + (da + (e.da + 0)) = initA n H + da + e.da := by omega
          have e2 : db + (e.db + 0) = db + e.db := by omega
          have e3 : dc + (e.dc + 0) = dc + e.dc := by omega
          rw [e1, e2, e3]; exact hsw_rest) P heP hP0

theorem checkCameronSweep_sound (n : Nat) (H : CycleHist) (h : checkCameronSweep n H = true) :
    ∀ P : QRat, qLe (mkQ 5 4) P → qLt (cameronTotalCost n H P) (qSub P (qOfNat 1)) := by
  have hraw_eq : (H.map fun (t, v) => bucketParams n t v).flatMap bucketEvsFromParams = rawEvsOf n H := by
    simp [rawEvsOf, bucketEvs, List.flatMap_map]
  have ha0_eq : sumInt ((H.map fun (t, v) => bucketParams n t v).map fun p => (p.1 : Int)) = initA n H := by
    simp [initA, List.map_map, Function.comp_def]
  simp only [checkCameronSweep, Bool.and_eq_true] at h
  rw [hraw_eq, ha0_eq] at h
  rcases h with ⟨hvalid, hsorted, hsw⟩
  let evs := sortEvs (rawEvsOf n H)
  have hperm : List.Perm (rawEvsOf n H) evs := sortEvsGo_perm 20 (rawEvsOf n H)
  have hsp_spec := splitPrefixLe_spec lo54 evs hsorted
  rcases hsp : splitPrefixLe lo54 evs with ⟨pre, post⟩
  rw [hsp] at hsp_spec hsw
  dsimp only at hsp_spec hsw
  rcases hsp_spec with ⟨hsplit, hpre, hpost_gt, hsort_post⟩
  have hpost_le : ∀ y ∈ post, qLe lo54 y.z := fun y hy => by
    have := hpost_gt y hy; unfold qLt at this; unfold qLe; omega
  intro P hP54
  have hP0 : 0 ≤ P.num := by
    simp only [qLe, mkQ, QRat.den] at hP54; omega
  by_cases hgt : qLt lo54 P
  · exact sweepPost_sound n H hvalid evs hperm post pre lo54 hsplit hsort_post hpre hpost_le hsw P hgt hP0
  · have hPle : qLe P lo54 := by unfold qLt at hgt; unfold qLe; omega
    have hfilt : evs.filter (fun e => qLeBool e.z lo54) = pre :=
      filter_prefix_eq evs pre post lo54 hsplit hpre hpost_gt
    have hpf : List.Perm ((rawEvsOf n H).filter (fun e => qLeBool e.z lo54)) pre := by
      rw [← hfilt]; exact List.Perm.filter _ hperm
    have hts := totalState_eq_filter n H lo54 hvalid
    rw [sumEvTriple_perm hpf] at hts
    rcases hst : sumEvTriple pre with ⟨da, db, dc⟩
    rw [hst] at hts hsw
    dsimp only at hsw
    have hA_ev : 0 ≤ initA n H + da ∧ evalQuadLt (initA n H + da) db dc lo54 = true := by
      cases post with
      | nil =>
        simp only [sweepPost, Bool.and_eq_true, beq_iff_eq] at hsw
        exact ⟨by omega, hsw.2⟩
      | cons e rest =>
        simp only [sweepPost, Bool.and_eq_true, decide_eq_true_eq] at hsw
        exact ⟨hsw.1.1.1, hsw.1.1.2⟩
    apply cameronCost_lt_of_state n H lo54 P hP0 hvalid
    rw [hts]; dsimp only
    exact evalQuadLt_convex (initA n H + da) db dc hA_ev.1 lo54 lo54 P hP54 hPle hA_ev.2 hA_ev.2

/-- Fast scaled check for `cameronLowCost n H < 1` (zero denominator blowup). -/
def checkCameronLow (n : Nat) (H : CycleHist) : Bool :=
  decide (scaledCeilSum camS (H.map fun (t, v) =>
    let s := n - t.countP (fun l => l == 1)
    if s == 0 then qOfNat 0 else mkQ (4 * (v : Int)) (2 ^ s)) < camS)

theorem checkCameronLow_sound (n : Nat) (H : CycleHist) (h : checkCameronLow n H = true) :
    qLt (cameronLowCost n H) (qOfNat 1) := by
  unfold cameronLowCost
  exact qSum_lt_one_of_scaled camS (by decide) _ (by simpa [checkCameronLow] using h)

/-- Combined single-pass check computing `H` once for both low-`P` and sweep `[5/4, ∞)`. -/
def checkCameronAction (n : Nat) (H : CycleHist) : Bool :=
  checkCameronLow n H && checkCameronSweep n H

theorem checkCameronAction_sound (n : Nat) (H : CycleHist) (h : checkCameronAction n H = true) :
    qLt (cameronLowCost n H) (qOfNat 1) ∧
    ∀ P : QRat, qLe (mkQ 5 4) P → qLt (cameronTotalCost n H P) (qSub P (qOfNat 1)) := by
  simp only [checkCameronAction, Bool.and_eq_true] at h
  exact ⟨checkCameronLow_sound n H h.1, checkCameronSweep_sound n H h.2⟩

/-! ### All 10 Subgroups of `S_5 ≀ S_2` Containing `A_5^2` (`D_8` Quotient) -/

def d8Subgroups : List (List Nat) :=
  [[0], [0, 1], [0, 2], [0, 3], [0, 1, 2, 3],
   [0, 4], [0, 3, 5, 6], [0, 7], [0, 3, 4, 7], [0, 1, 2, 3, 4, 5, 6, 7]]

def nodupNatBool : List Nat → Bool
  | [] => true
  | x :: xs => (!xs.contains x) && nodupNatBool xs

private theorem nodupNatBool_sound : ∀ l : List Nat, nodupNatBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupNatBool, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem] at h
    refine List.nodup_cons.mpr ⟨?_, nodupNatBool_sound xs h.2⟩
    intro hm
    have : decide (x ∈ xs) = true := decide_eq_true hm
    rw [this] at h; exact Bool.noConfusion h.1

def isD8SubgroupBool (S : List Nat) : Bool :=
  nodupNatBool S &&
  S.contains 0 &&
  S.all (fun i => decide (i < 8)) &&
  S.all (fun i => S.all (fun j => S.contains (mulD8 i j)))

theorem isD8SubgroupBool_sound (S : List Nat) (h : isD8SubgroupBool S = true) :
    IsD8Subgroup S := by
  simp only [isD8SubgroupBool, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    List.all_eq_true] at h
  exact ⟨nodupNatBool_sound S h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem nodupNatBool_complete : ∀ l : List Nat, l.Nodup → nodupNatBool l = true
  | [], _ => rfl
  | x :: xs, h => by
    have h' := List.nodup_cons.mp h
    simp only [nodupNatBool, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem]
    refine ⟨?_, nodupNatBool_complete xs h'.2⟩
    exact decide_eq_false h'.1

theorem isD8SubgroupBool_complete (S : List Nat) (h : IsD8Subgroup S) :
    isD8SubgroupBool S = true := by
  simp only [isD8SubgroupBool, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    List.all_eq_true]
  exact ⟨⟨⟨nodupNatBool_complete S h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩

/-- Fixed-`P` cost terms for `cameronFixedCostBound` (fast `uCycleFast` table version). -/
def fixedCostTermsFast (n : Nat) (H : CycleHist) : List QRat :=
  H.map fun (t, v) =>
    let s := n - t.countP (fun l => l == 1)
    if s == 0 then qOfNat 0
    else
      let D : Nat := 2 ^ s
      let U : Nat := prodNat (t.map uCycleFast)
      let lo := mkQ 5 4
      let x := mkQ (D : Int) U
      let y := qOfNat U
      let low := mkQ (4 * (v : Int)) D
      let costAt (z : QRat) : QRat :=
        let num := qMul (qOfNat v) (qMin (qOfNat 1) (qMin (qMul z (mkQ 1 U)) (qMul (qMul z z) (mkQ 1 D))))
        let zm1 := qSub z (qOfNat 1)
        mkQ (num.num * (zm1.den : Int)) (num.den * zm1.num.natAbs)
      let c0 := qMax low (costAt lo)
      let c1 := if qLeBool lo x then qMax c0 (costAt x) else c0
      if qLeBool lo y then qMax c1 (costAt y) else c1

theorem fixedCostTermsFast_eq (n : Nat) (H : CycleHist)
    (h81 : H.all (fun (t, _) => t.all (fun l => decide (l ≤ 81))) = true) :
    qSum (fixedCostTermsFast n H) = cameronFixedCostBound n H := by
  unfold fixedCostTermsFast cameronFixedCostBound
  congr 1
  apply List.map_congr_left
  intro tv htv
  rcases tv with ⟨t, v⟩
  have ht81 : ∀ l ∈ t, l ≤ 81 := by
    have h1 := List.all_eq_true.mp h81 (t, v) htv
    intro l hl; exact decide_eq_true_eq.mp (List.all_eq_true.mp h1 l hl)
  have hUeq := prodNat_uCycle_eq t ht81
  simp only [hUeq]

def checkOneD8Sub (S : List Nat) : Bool :=
  let H := s5GridSubgroupHist S
  let terms := fixedCostTermsFast 25 H
  let isObs := (S == [0, 1, 2, 3]) || (S.length == 8)
  isD8SubgroupBool S &&
  H.all (fun (t, _) => t.all (fun l => decide (l ≤ 81))) &&
  checkCameronLow 25 H &&
  checkCameronSweep 25 H &&
  if isObs then
    terms.all (fun q => decide (0 ≤ q.num)) && decide (camS ≤ scaledFloorSum camS terms)
  else
    decide (scaledCeilSum camS terms < camS)

end LiebP1.PrimitiveCore
