module

public import LiebP1.SpecGate
public import LiebP1.PSL27Certs
public import LiebP1.PSL27W4.Common
public import LiebP1.PSL27W4.C0
public import LiebP1.PSL27W4.C1
public import LiebP1.PSL27W4.C2
public import LiebP1.PSL27W4.C3
public import LiebP1.PSL27W4.C4
public import LiebP1.PSL27W4.C5
public import LiebP1.PSL27W4.C6
public import LiebP1.PSL27W4.C7
public import LiebP1.PSL27W4.C8
public import LiebP1.PSL27W4.C9
public import LiebP1.PSL27W4.C10

@[expose] public section

namespace LiebP1.PSL27Windows

open LiebP1.SpecGate
open LiebP1.PSL27Certs
open LiebP1.PSL27W4

/-!
# Section 4.3: Complete `PSL_2(7)` Closure Across All 8 Permanent Windows

Certifies in pure Lean 4 kernel every window of `PSL_2(7)` absolute-monomial dominance:
`[1,2]`, `(2,59/25]`, `[59/25,3]`, `[3,179/4]`, `[179/4,62)`, `[62,120]`, `[120,168]`, `[168,∞)`.
-/

/-! ## Section 1: Elementary `QRat` Order & Contiguous Cover Lemmas -/

private theorem qLe_of_bool {a b : QRat} (h : qLeBool a b = true) : qLe a b := by
  simpa [qLeBool, qLe] using h

private theorem qLt_of_bool {a b : QRat} (h : qLtBool a b = true) : qLt a b := by
  simpa [qLtBool, qLt] using h

private theorem qEq_of_bool {a b : QRat} (h : qEqBool a b = true) : qEq a b := by
  simpa [qEqBool, qEq] using h

private theorem qLe_trans {a b c : QRat} (hab : qLe a b) (hbc : qLe b c) : qLe a c := by
  unfold qLe at hab hbc ⊢
  have hb : (0 : Int) < (b.den : Int) := by unfold QRat.den; omega
  have ha : (0 : Int) < (a.den : Int) := by unfold QRat.den; omega
  have hc : (0 : Int) < (c.den : Int) := by unfold QRat.den; omega
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (by omega)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (by omega)
  have h3 : (b.den : Int) * (a.num * (c.den : Int)) ≤ (b.den : Int) * (c.num * (a.den : Int)) := by
    have eq1 : (b.den : Int) * (a.num * (c.den : Int)) = a.num * (b.den : Int) * (c.den : Int) := by grind
    have eq2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by grind
    have eq3 : (b.den : Int) * (c.num * (a.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by grind
    omega
  by_cases hgt : a.num * (c.den : Int) > c.num * (a.den : Int)
  · have := Int.mul_lt_mul_of_pos_left hgt hb; omega
  · omega

private theorem qLe_total (a b : QRat) : qLe a b ∨ qLe b a := by
  unfold qLe; omega

/-- Clean non-empty contiguous rational cover checker. -/
def checkQCoverNE {α : Type} (getLo getHi : α → QRat) (check : α → Bool)
    (startQ endQ : QRat) (cells : List α) : Bool :=
  let rec go : QRat → List α → Bool
    | _, [] => false
    | cur, [c] =>
      qLeBool (getLo c) cur && qLeBool endQ (getHi c) && check c
    | cur, c :: c2 :: rest =>
      qLeBool (getLo c) cur && qLeBool (getLo c2) (getHi c) && check c && go (getHi c) (c2 :: rest)
  go startQ cells

private theorem checkQCoverNE_sound {α : Type} (getLo getHi : α → QRat) (check : α → Bool)
    (startQ endQ : QRat) (cells : List α)
    (hck : checkQCoverNE getLo getHi check startQ endQ cells = true) :
    ∀ P : QRat, qLe startQ P → qLe P endQ →
      ∃ c ∈ cells, qLe (getLo c) P ∧ qLe P (getHi c) ∧ check c = true := by
  have hgo : ∀ (cs : List α) (cur P : QRat),
      checkQCoverNE.go getLo getHi check endQ cur cs = true →
      qLe cur P → qLe P endQ →
      ∃ c ∈ cs, qLe (getLo c) P ∧ qLe P (getHi c) ∧ check c = true := by
    intro cs
    induction cs with
    | nil => intro cur P h; simp [checkQCoverNE.go] at h
    | cons c tl ih =>
      intro cur P h hlo hhi
      cases tl with
      | nil =>
        simp only [checkQCoverNE.go, Bool.and_eq_true] at h
        rcases h with ⟨⟨h1, h2⟩, h3⟩
        exact ⟨c, List.mem_cons_self .., qLe_trans (qLe_of_bool h1) hlo, qLe_trans hhi (qLe_of_bool h2), h3⟩
      | cons c2 rest =>
        simp only [checkQCoverNE.go, Bool.and_eq_true] at h
        rcases h with ⟨⟨⟨h1, _⟩, h3⟩, hrest⟩
        rcases qLe_total P (getHi c) with hle | hge
        · exact ⟨c, List.mem_cons_self .., qLe_trans (qLe_of_bool h1) hlo, hle, h3⟩
        · rcases ih (getHi c) P hrest hge hhi with ⟨c', hc', hlo', hhi', hck'⟩
          exact ⟨c', List.mem_cons_of_mem c hc', hlo', hhi', hck'⟩
  intro P hlo hhi
  exact hgo cells startQ P hck hlo hhi

/-! ## Section 2: Window 1 (`[1, 2]`) -/

def checkW1Cell (lh : QRat × QRat) : Bool :=
  let C59 := mkQ 5 9; let x0 := mkQ 2633 1000; let t0 := mkQ 13 50
  let S := qMul lh.2 x0
  let U := qMul (qSub (qOfNat 1) lh.1) x0
  let m := qMin (qMul t0 x0)
    (qAdd (qMin (qMul t0 S) (mkQ (3 * 13) (50 + 13)))
          (qMin (qMul t0 U) (qMul (qMul U U) (mkQ 1 3))))
  let E1 := qAdd m (qMul C59 (qMul S (qMul (qSub (qMul x0 x0) (qMul (qOfNat 3) m)) (mkQ 1 18))))
  let E2 := qAdd m (qMul C59 (qMax
    (qAdd (qMul (qPow S 3) (mkQ 1 27)) (qMul (qMul S (qMul U U)) (mkQ 1 8)))
    (qAdd (qMul (qPow S 3) (mkQ 1 32)) (qMul (qMul U U) (mkQ 1 4)))))
  let diff := qSub (qOfNat 1) (qMin E1 E2)
  qLeBool (qOfNat 0) diff &&
  qLeBool (qMul (qOfNat 8) (qMul (qPow (qMul S (mkQ 1 3)) 3) (qPow (qMul U (mkQ 1 4)) 4)))
          (qMul diff diff)

private theorem w1_cover_ok :
    checkQCoverNE Prod.fst Prod.snd checkW1Cell (mkQ 3 7) (qOfNat 1) w1Cells = true := by
  decide

/-! ## Section 3: Window 2 (`(2, 59/25]`) -/

def checkW2Cell (c : W2Cell) : Bool :=
  let T := qMul (qSub c.sqT (qOfNat 2)) (mkQ 1 3)
  let R := qMul (qSub c.sqR (qOfNat 245)) (mkQ 1 26)
  let mTR := qMin T R
  qLeBool (qOfNat 0) c.sqT &&
  qLeBool (qAdd (qOfNat 4) (qMul (qOfNat 36) (qSub c.hi (qOfNat 1)))) (qMul c.sqT c.sqT) &&
  qLeBool (qOfNat 0) c.sqR &&
  qLeBool (qAdd (qOfNat (245 * 245)) (qMul (qOfNat 38220) (qSub c.hi (qOfNat 1)))) (qMul c.sqR c.sqR) &&
  qLeBool R (qMul (mkQ 7 3) T) &&
  qLeBool (qOfNat 0) c.r7a &&
  qLeBool (qMul (qOfNat 8) (qPow (qMul mTR (mkQ 1 7)) 7)) (qMul c.r7a c.r7a) &&
  qLeBool (qOfNat 0) c.r7b &&
  qLeBool (qMul (qOfNat 8) (qPow (qMul R (mkQ 1 7)) 7)) (qMul c.r7b c.r7b) &&
  qLeBool (qMax (qAdd (fPolyQ mTR T) c.r7a) (qAdd (fPolyQ R T) c.r7b)) (qSub c.lo (qOfNat 1))

private theorem w2_cover_ok :
    checkQCoverNE W2Cell.lo W2Cell.hi checkW2Cell (qOfNat 2) (mkQ 59 25) w2Cells = true := by
  decide

/-! ## Section 4: Window 3 (`[59/25, 3]`) -/

def checkW3Leaf (p q l u R T sq8u : QRat) : Bool :=
  let cap := qMin (qOfNat 3) (qMin (qMul q (mkQ 1 2)) (qAdd (qOfNat 1) (qMul q (mkQ 1 4))))
  let uEff := qMin u (qMin cap (qMin T R))
  qLeBool (qOfNat 0) R &&
  qLeBool q (gbQ R) &&
  qLeBool (qOfNat 0) T &&
  (qLeBool q (fQuadQ T) || qLeBool (qAdd (qOfNat 7) (qMul q (mkQ 1 72))) T) &&
  (qLtBool uEff l ||
    (let d := qMin uEff (qMul (qSub T l) (mkQ 1 2))
     let S := qMin (qMul (qOfNat 3) d) (qMul (qSub R l) (mkQ 1 2))
     let hl := qMax (qOfNat 0) (qSub (mkQ 2 3) (qMul (mkQ 5 9) l))
     let hu := qMax (qOfNat 0) (qSub (mkQ 2 3) (qMul (mkQ 5 9) uEff))
     let K := qSub (qAdd (mkQ 2 3) (qMul (mkQ 5 9) uEff)) hu
     let D := qAdd (mkQ 20 9) (qMax (mkQ 20 9) sq8u)
     let B := qAdd (qMul (qMul uEff uEff) (mkQ 1 3))
                (qAdd (qMul hl (qMul uEff S)) (clippedQ K D S d))
     qLeBool (qOfNat 0) sq8u &&
     qLeBool (qMul (qOfNat 8) uEff) (qMul sq8u sq8u) &&
     qLeBool B (qSub p (qOfNat 1))))

def checkW3Tree (p q l u : QRat) : W3Tree → Bool
  | .leaf R T sq8u => checkW3Leaf p q l u R T sq8u
  | .splitP v left right => checkW3Tree p v l u left && checkW3Tree v q l u right
  | .splitM v left right => checkW3Tree p q l v left && checkW3Tree p q v u right

private theorem checkW3Tree_sound :
    ∀ (t : W3Tree) (p q l u P m : QRat),
      checkW3Tree p q l u t = true →
      qLe p P → qLe P q → qLe l m → qLe m u →
      ∃ p' q' l' u' R T sq8u : QRat,
        qLe p' P ∧ qLe P q' ∧ qLe l' m ∧ qLe m u' ∧
        checkW3Leaf p' q' l' u' R T sq8u = true
  | .leaf R T sq8u, p, q, l, u, P, m, hck, hp, hq, hl, hu =>
    ⟨p, q, l, u, R, T, sq8u, hp, hq, hl, hu, hck⟩
  | .splitP v left right, p, q, l, u, P, m, hck, hp, hq, hl, hu => by
    simp only [checkW3Tree, Bool.and_eq_true] at hck
    rcases qLe_total P v with hle | hge
    · exact checkW3Tree_sound left p v l u P m hck.1 hp hle hl hu
    · exact checkW3Tree_sound right v q l u P m hck.2 hge hq hl hu
  | .splitM v left right, p, q, l, u, P, m, hck, hp, hq, hl, hu => by
    simp only [checkW3Tree, Bool.and_eq_true] at hck
    rcases qLe_total m v with hle | hge
    · exact checkW3Tree_sound left p q l v P m hck.1 hp hq hl hle
    · exact checkW3Tree_sound right p q v u P m hck.2 hp hq hge hu

private theorem w3_tree_ok :
    checkW3Tree (mkQ 59 25) (qOfNat 3) (qOfNat 0) (qOfNat 3) w3CertTree = true := by
  decide

/-! ## Section 5: Window 4 (`[3, 179/4]`) — Universal SOS + 62-Interval Integer Certificate -/

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hm := Int.mul_nonneg h' h'
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- Exact universal degree-6 SOS inequality `(10q³ + 3pq² + 30p²q + 10p³)² ≥ 2592 p³q³` for ALL `p, q ≥ 0`. -/
theorem w4_deg6_sos (p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (10 * q ^ 3 + 3 * p * q ^ 2 + 30 * p ^ 2 * q + 10 * p ^ 3) ^ 2 ≥ 2592 * p ^ 3 * q ^ 3 := by
  have hid :
      32 * ((10 * q ^ 3 + 3 * p * q ^ 2 + 30 * p ^ 2 * q + 10 * p ^ 3) ^ 2 - 2592 * p ^ 3 * q ^ 3) =
      32 * (10 * p ^ 3 + 30 * p ^ 2 * q - 42 * p * q ^ 2 + 10 * q ^ 3) ^ 2 +
      288 * p * (10 * p - 8 * q) ^ 2 * (p + q) * q ^ 2 +
      81 * p * q ^ 3 * ((16 * p - 11 * q) ^ 2 + 7 * q ^ 2) := by
    grind
  have hsq1 : 0 ≤ (10 * p ^ 3 + 30 * p ^ 2 * q - 42 * p * q ^ 2 + 10 * q ^ 3) ^ 2 := by
    rw [Int.pow_succ, Int.pow_one]; exact sq_nonneg _
  have hsq2 : 0 ≤ (10 * p - 8 * q) ^ 2 := by
    rw [Int.pow_succ, Int.pow_one]; exact sq_nonneg _
  have hsq3 : 0 ≤ (16 * p - 11 * q) ^ 2 := by
    rw [Int.pow_succ, Int.pow_one]; exact sq_nonneg _
  have hq2 : 0 ≤ q ^ 2 := by rw [Int.pow_succ, Int.pow_one]; exact sq_nonneg _
  have hq3 : 0 ≤ q ^ 3 := by
    have : q ^ 3 = q ^ 2 * q := by grind
    rw [this]; exact Int.mul_nonneg hq2 hq
  have ht2 : 0 ≤ 288 * p * (10 * p - 8 * q) ^ 2 * (p + q) * q ^ 2 :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hp) hsq2) (by omega)) hq2
  have ht3 : 0 ≤ 81 * p * q ^ 3 * ((16 * p - 11 * q) ^ 2 + 7 * q ^ 2) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hp) hq3) (by omega)
  omega

private theorem w4Tbl1_eq : makeTableCols 1 = w4Tbl1Lit := by decide
private theorem w4Tbl2_eq : makeTableCols 2 = w4Tbl2Lit := by decide

private theorem w4_topology_ok :
    checkNatCoverNE W4Interval.p W4Interval.q (fun _ => true) (3 * w4N) (179 * w4N / 4) w4Intervals = true := by
  decide

private theorem list_all_drop_step {α : Type} (f : α → Bool) (l : List α) (d k : Nat)
    (hhead : ((l.drop d).take k).all f = true)
    (htail : (l.drop (d + k)).all f = true) :
    (l.drop d).all f = true := by
  have hsp : l.drop d = (l.drop d).take k ++ (l.drop d).drop k := (List.take_append_drop k (l.drop d)).symm
  have hd : (l.drop d).drop k = l.drop (d + k) := by simp [List.drop_drop]
  rw [hsp, hd, List.all_append, hhead, htail]
  rfl

private theorem w4_all_intervals :
    ∀ iv ∈ w4Intervals, checkW4Interval w4Tbl1Lit w4Tbl2Lit iv = true := by
  let f := checkW4Interval w4Tbl1Lit w4Tbl2Lit
  have h9 : (w4Intervals.drop 36).all f = true := list_all_drop_step f w4Intervals 36 6 w4_chunk_9 w4_chunk_10
  have h8 : (w4Intervals.drop 32).all f = true := list_all_drop_step f w4Intervals 32 4 w4_chunk_8 h9
  have h7 : (w4Intervals.drop 28).all f = true := list_all_drop_step f w4Intervals 28 4 w4_chunk_7 h8
  have h6 : (w4Intervals.drop 24).all f = true := list_all_drop_step f w4Intervals 24 4 w4_chunk_6 h7
  have h5 : (w4Intervals.drop 20).all f = true := list_all_drop_step f w4Intervals 20 4 w4_chunk_5 h6
  have h4 : (w4Intervals.drop 16).all f = true := list_all_drop_step f w4Intervals 16 4 w4_chunk_4 h5
  have h3 : (w4Intervals.drop 12).all f = true := list_all_drop_step f w4Intervals 12 4 w4_chunk_3 h4
  have h2 : (w4Intervals.drop 8).all f = true := list_all_drop_step f w4Intervals 8 4 w4_chunk_2 h3
  have h1 : (w4Intervals.drop 4).all f = true := list_all_drop_step f w4Intervals 4 4 w4_chunk_1 h2
  have h0 : (w4Intervals.drop 0).all f = true := list_all_drop_step f w4Intervals 0 4 w4_chunk_0 h1
  intro iv hiv
  exact List.all_eq_true.mp h0 iv hiv

/-! ## Section 6: Window 5 (`[179/4, 62]`) -/

def checkW5Cell (c : W5Cell) : Bool :=
  let w := qMul c.hi (mkQ 1 120)
  let r := qAdd (qAdd (qOfNat 3) w) (qAdd (mkQ 1 6) (mkQ 1 7))
  let X1 := qMul (mkQ 7 2) (qAdd (qAdd (qOfNat 2) (qMul (qOfNat 2) c.h)) (qAdd (mkQ 1 6) (mkQ 1 7)))
  let hiOver48h := mkQ (c.hi.num * (c.h.den : Int)) (c.hi.den * 48 * c.h.num.natAbs)
  let X2 := qAdd (qSub (qSub (qMul (qOfNat 4) r) c.aLo)
                       (qMul (mkQ 3 4) (qPow (qSub c.aLo (qOfNat 1)) 2)))
                 hiOver48h
  let R := qMax X1 X2
  let T := qAdd (qOfNat 7) (qMul c.hi (mkQ 1 72))
  let B7 := qMul (qOfNat 4)
    (qAdd (qOfNat 3)
      (qAdd (qMul (qOfNat 2) (qAdd c.l1 (qAdd c.l2 c.l3)))
            (qAdd (qMul c.l1 c.l2) (qAdd (qMul c.l1 c.l3) (qMul c.l2 c.l3)))))
  qLeBool (qOfNat 0) c.h && qLeBool c.h (qOfNat 1) &&
  (qEqBool c.h (qOfNat 1) || qLeBool w (qMul c.h c.h)) &&
  qLtBool (qOfNat 1) c.aLo && qLeBool (qPow c.aLo 3) (qMul (qOfNat 27) c.h) &&
  qLeBool R (qMul (mkQ 7 3) T) &&
  qLeBool (qOfNat 0) c.l1 && qLeBool (qPow w 7) (qPow c.l1 4) &&
  qLeBool (qOfNat 0) c.l2 && qLeBool (qPow (mkQ 1 6) 7) (qPow c.l2 4) &&
  qLeBool (qOfNat 0) c.l3 && qLeBool (qPow (mkQ 1 7) 7) (qPow c.l3 4) &&
  qLeBool (qAdd (qMax (fPolyQ (qMin T R) T) (fPolyQ R T)) B7) (qSub c.lo (qOfNat 1))

private theorem w5_cover_ok :
    checkQCoverNE W5Cell.lo W5Cell.hi checkW5Cell (mkQ 179 4) (qOfNat 62) w5Cells = true := by
  decide

/-! ## Section 7: Assembly of `PSL27AllWindowsStatement` -/

/-- Complete pure-kernel closure of all 8 permanent windows for `PSL_2(7)` (Theorem B, Section 4.3). -/
theorem psl27_all_windows : PSL27AllWindowsStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Window 1: [1, 2]
    refine ⟨qLe_of_bool (by decide), qLe_of_bool (by decide), qLt_of_bool (by decide), ?_⟩
    intro alpha hlo hhi
    rcases checkQCoverNE_sound Prod.fst Prod.snd checkW1Cell (mkQ 3 7) (qOfNat 1) w1Cells w1_cover_ok
        alpha hlo hhi with ⟨⟨l, h⟩, _, hl, hh, hck⟩
    simp only [checkW1Cell, Bool.and_eq_true] at hck
    exact ⟨l, h, hl, hh, qLe_of_bool hck.1, qLe_of_bool hck.2⟩
  · -- Window 2: (2, 59/25]
    intro P hlo hhi
    rcases checkQCoverNE_sound W2Cell.lo W2Cell.hi checkW2Cell (qOfNat 2) (mkQ 59 25) w2Cells w2_cover_ok
        P hlo hhi with ⟨c, _, hl, hh, hck⟩
    simp only [checkW2Cell, Bool.and_eq_true] at hck
    rcases hck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
    exact ⟨c.lo, c.hi, c.sqT, c.sqR, c.r7a, c.r7b, hl, hh,
      qLe_of_bool h1, qLe_of_bool h2, qLe_of_bool h3, qLe_of_bool h4,
      qLe_of_bool h5, qLe_of_bool h6, qLe_of_bool h7, qLe_of_bool h8,
      qLe_of_bool h9, qLe_of_bool h10⟩
  · -- Window 3: [59/25, 3]
    intro P m hp hq hl hu
    rcases checkW3Tree_sound w3CertTree (mkQ 59 25) (qOfNat 3) (qOfNat 0) (qOfNat 3) P m
        w3_tree_ok hp hq hl hu with ⟨p', q', l', u', R, T, sq8u, hp', hq', hl', hu', hck⟩
    simp only [checkW3Leaf, Bool.and_eq_true, Bool.or_eq_true] at hck
    rcases hck with ⟨⟨⟨⟨hR0, hgb⟩, hT0⟩, hTcap⟩, hmain⟩
    refine ⟨p', q', l', u', R, T, sq8u, hp', hq', hl', hu',
      qLe_of_bool hR0, qLe_of_bool hgb, qLe_of_bool hT0, ?_, ?_⟩
    · rcases hTcap with h1 | h2
      · exact Or.inl (qLe_of_bool h1)
      · exact Or.inr (qLe_of_bool h2)
    · rcases hmain with hlt | ⟨⟨hs1, hs2⟩, hB⟩
      · exact Or.inl (qLt_of_bool hlt)
      · exact Or.inr ⟨qLe_of_bool hs1, qLe_of_bool hs2, qLe_of_bool hB⟩
  · exact qLt_of_bool (by decide)
  · exact qLe_of_bool (by decide)
  · exact qLe_of_bool (by decide)
  · exact qLe_of_bool (by decide)
  · exact qEq_of_bool (by decide)
  · exact qEq_of_bool (by decide)
  · exact w4_deg6_sos
  · -- Window 4: [3, 179/4] 63-interval pure-integer certificate
    intro P hlo hhi
    rcases checkNatCoverNE_sound W4Interval.p W4Interval.q (fun _ => true)
        (3 * w4N) (179 * w4N / 4) w4Intervals w4_topology_ok P hlo hhi with ⟨iv, hiv_mem, hp, hq, _⟩
    have hiv_ok : checkW4Interval w4Tbl1Lit w4Tbl2Lit iv = true :=
      w4_all_intervals iv hiv_mem
    rw [← w4Tbl1_eq, ← w4Tbl2_eq] at hiv_ok
    refine ⟨iv.p, iv.q, hp, hq, ?_⟩
    unfold checkW4Interval at hiv_ok
    generalize hcaps : capsTuple (makeTableCols 1) (makeTableCols 2) iv.q = tup at hiv_ok ⊢
    rcases tup with ⟨a, b, R, T, cap⟩
    dsimp only at hiv_ok ⊢
    intro X hX
    rcases checkNatCoverNE_sound W4Strip.x W4Strip.y
        (checkW4Strip iv.p iv.q a b T cap (max 2 ((iv.q - iv.p) / 16)) (max (w4N / 256) ((iv.q - iv.p) / 8)))
        0 R iv.strips hiv_ok X (Nat.zero_le X) hX with ⟨s, _, hx, hy, hsc⟩
    refine ⟨s.x, s.y, hx, hy, ?_⟩
    unfold checkW4Strip at hsc
    match hm : s.mode with
    | 0 =>
      rw [hm] at hsc; exact Or.inl hsc
    | 1 =>
      rw [hm] at hsc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsc
      rcases hsc with ⟨⟨hx0, hyx⟩, hrest⟩
      right
      refine ⟨hx0, hyx, ?_⟩
      cases hmom : momentsBounds s.x s.y a b with
      | none => trivial
      | some uw =>
        rw [hmom] at hrest
        simp only [decide_eq_true_eq] at hrest
        exact Or.inl hrest
    | _ + 2 =>
      rw [hm] at hsc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsc
      rcases hsc with ⟨⟨hx0, hyx⟩, hrest⟩
      right
      refine ⟨hx0, hyx, ?_⟩
      cases hmom : momentsBounds s.x s.y a b with
      | none => trivial
      | some uw =>
        rw [hmom] at hrest
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hrest
        exact hrest
  · -- Window 5: [179/4, 62]
    intro P hlo hhi
    rcases checkQCoverNE_sound W5Cell.lo W5Cell.hi checkW5Cell (mkQ 179 4) (qOfNat 62) w5Cells w5_cover_ok
        P hlo hhi with ⟨c, _, hl, hh, hck⟩
    simp only [checkW5Cell, Bool.and_eq_true, Bool.or_eq_true] at hck
    rcases hck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
    exact ⟨c.lo, c.hi, c.h, c.aLo, c.l1, c.l2, c.l3, hl, hh,
      qLe_of_bool h1, qLe_of_bool h2,
      h3.elim (fun e => Or.inl (qEq_of_bool e)) (fun l => Or.inr (qLe_of_bool l)),
      qLt_of_bool h4, qLe_of_bool h5, qLe_of_bool h6,
      qLe_of_bool h7, qLe_of_bool h8, qLe_of_bool h9, qLe_of_bool h10,
      qLe_of_bool h11, qLe_of_bool h12, qLe_of_bool h13⟩
  · -- Window 6a: endpoint E62 < 61
    refine ⟨w6Roots.1, w6Roots.2.1, w6Roots.2.2,
      qLe_of_bool (by decide), qLe_of_bool (by decide),
      qLe_of_bool (by decide), qLe_of_bool (by decide),
      qLe_of_bool (by decide), qLe_of_bool (by decide),
      qLt_of_bool (by decide)⟩
  · -- Window 6b: slope < 1
    exact qLt_of_bool (by decide)
  · -- Window 7: [120, 168]
    exact qLt_of_bool (by decide)
  · -- Window 8: [168, ∞)
    intro P hP
    simp only [qLe, qSub, qOfNat, QRat.den] at hP ⊢
    omega

end LiebP1.PSL27Windows
