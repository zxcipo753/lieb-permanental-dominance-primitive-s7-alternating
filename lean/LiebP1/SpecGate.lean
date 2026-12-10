module

@[expose] public section

namespace LiebP1.SpecGate

/-!
# Transparent Specification Gate for Lieb Permanental Dominance (Paper 1)

Every top-level theorem proved in this repository is stated here using elementary,
human-auditable definitions over exact integer and rational arithmetic (`Nat`, `Int`,
`List`, `Fin`, and exact rationals `QRat`, with no external library dependencies).
`LiebP1.Audit` locks these specifications definitionally via `rfl`.
-/

/-! ## Exact Rational Arithmetic (`QRat`) -/

/-- Exact rational number `num / (denPred + 1)` with strictly positive denominator. -/
structure QRat where
  num : Int
  denPred : Nat
deriving Repr, DecidableEq

/-- Positive natural denominator of a `QRat`. -/
def QRat.den (q : QRat) : Nat := q.denPred + 1

/-- Construct `n / d` for `d ≥ 1` (`d = 0` defaults to `1`). -/
def mkQ (n : Int) (d : Nat) : QRat := ⟨n, d - 1⟩

def qOfInt (n : Int) : QRat := ⟨n, 0⟩
def qOfNat (n : Nat) : QRat := ⟨(n : Int), 0⟩

def qAdd (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den - 1⟩

def qSub (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den - 1⟩

def qMul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den - 1⟩

def qNeg (a : QRat) : QRat := ⟨-a.num, a.denPred⟩

def qLe (a b : QRat) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def qLt (a b : QRat) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def qEq (a b : QRat) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

def qLeBool (a b : QRat) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))
def qLtBool (a b : QRat) : Bool := decide (a.num * (b.den : Int) < b.num * (a.den : Int))
def qEqBool (a b : QRat) : Bool := a.num * (b.den : Int) == b.num * (a.den : Int)

def qMin (a b : QRat) : QRat := if qLeBool a b then a else b
def qMax (a b : QRat) : QRat := if qLeBool a b then b else a

def qPow (a : QRat) : Nat → QRat
  | 0 => qOfNat 1
  | k + 1 => qMul a (qPow a k)

def qSum : List QRat → QRat
  | [] => qOfNat 0
  | x :: xs => qAdd x (qSum xs)

def qProd : List QRat → QRat
  | [] => qOfNat 1
  | x :: xs => qMul x (qProd xs)

/-- Exact integer `sumNat` and `sumInt`. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def prodNat : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodNat xs

/-- Exact factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Exact binomial coefficient `C(n, k)`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Falling factorial `x (x - 1) ... (x - k + 1)` over `Int`. -/
def fallInt (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => fallInt x k * (x - (k : Int))

/-- Exact integer ceiling division `(a + b - 1) / b` for `Nat`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Exact binary log floor `⌊log₂ n⌋` for `n ≥ 1`, fueled by `Nat` without `Nat.log2`. -/
def bitLenGo : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n == 0 then 0 else 1 + bitLenGo fuel (n / 2)

def bitLen (n : Nat) : Nat := bitLenGo n n

/-- Exact integer floor square root via fueled binary search (zero bitwise ops). -/
def isqrtSearch : Nat → Nat → Nat → Nat → Nat
  | 0, lo, _, _ => lo
  | fuel + 1, lo, hi, a =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid ≤ a then isqrtSearch fuel mid hi a
      else isqrtSearch fuel lo mid a

def isqrtHi : Nat → Nat → Nat → Nat
  | 0, hi, _ => hi
  | fuel + 1, hi, a =>
    if hi * hi > a then hi
    else isqrtHi fuel (2 * hi) a

def isqrtNat (a : Nat) : Nat :=
  if a == 0 then 0
  else isqrtSearch 128 0 (isqrtHi 128 1 a) a

def rootUpNat (a : Nat) : Nat :=
  let r := isqrtNat a
  if r * r < a then r + 1 else r

/-! ## Part 1: Theorem A — All Primitive Groups (`n ≥ 532`) & Finite Cameron Actions -/

/-- Maróti order bound `M(n) = n * ∏_{i=0}^{⌊log₂ n⌋ - 1} (n - 2^i)` (Section 3.2). -/
def marotiProd : Nat → Nat → Nat → Nat
  | _, 0, _ => 1
  | n, k + 1, p2 => (n - p2) * marotiProd n k (2 * p2)

def maroti (n : Nat) : Nat :=
  if n == 0 then 0
  else n * marotiProd n (bitLen n - 1) 1

/-- Exact derangement numbers `D_t` (`D_0 = 1, D_1 = 0, D_t = (t-1)(D_{t-1} + D_{t-2})`). -/
def derangAux : Nat → Nat × Nat
  | 0 => (1, 0)
  | n + 1 =>
    let (a, b) := derangAux n
    (b, (n + 1) * (a + b))

def derang (t : Nat) : Nat := (derangAux t).1

/-- Count of permutations in `S_m` moving exactly `t` letters: `N(m, t) = C(m, t) D_t`. -/
def movedCount (m t : Nat) : Nat := choose m t * derang t

/-- Moved-letter pair budget terms `(v, d)` for `S_m` on pairs (Section 3.2). -/
def pairTerms (m : Nat) : List (Nat × Nat) :=
  (List.range (m + 1)).filterMap fun t =>
    if t ≥ 2 then
      let s := choose m 2 - choose (m - t) 2 - t / 2
      some (movedCount m t, 2 ^ (s / 2) - 1)
    else none

/-- Moved-letter grid budget terms `(v, d)` for `S_m ≀ S_2` on `m × m` (Section 3.2). -/
def gridTerms (m : Nat) : List (Nat × Nat) :=
  let base :=
    (List.range (m + 1)).flatMap fun i =>
      (List.range (m + 1)).filterMap fun j =>
        let v := movedCount m i * movedCount m j
        if v > 0 ∧ i + j > 0 then
          let s := m * m - (m - i) * (m - j)
          some (v, 2 ^ (s / 2) - 1)
        else none
  base ++ [(fact m * fact m, 2 ^ ((m * m - m) / 2) - 1)]

/-- 52-bit ceiling accumulator certifying `∑ v / d < 1`. -/
def upper52 (terms : List (Nat × Nat)) : Nat :=
  sumNat (terms.map fun (v, d) => ceilDiv (v * 2 ^ 52) d)

/-- Exact rational sum of `(v, d)` terms. -/
def termsRatSum (terms : List (Nat × Nat)) : QRat :=
  qSum (terms.map fun (v, d) => mkQ (v : Int) d)

/-- Cycle upper factor `U_l` for a cycle of length `l` (Section 3.1, Eq. (eq:type)). -/
def uCycle (l : Nat) : Nat :=
  match l with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | 4 => 7
  | _ =>
    let b := l / 3
    let a := if l % 3 == 2 then 1 else 0
    let h := l - a - 2 * b
    isqrtNat (2 ^ (2 * a + 4 * b - h) * 3 ^ h)

/-- A cycle-type histogram bucket `(cycleLengths, multiplicity)`. -/
abbrev CycleHist := List (List Nat × Nat)

/-- Cycle-type cost function `F_g(P) = min(1, P / U_g, P^2 / 2^{a(g)})` (Section 3.3). -/
def cameronTermCost (n : Nat) (t : List Nat) (P : QRat) : QRat :=
  let fixed := t.countP (fun l => l == 1)
  let s := n - fixed
  if s == 0 then qOfNat 0
  else
    let D := 2 ^ s
    let U := prodNat (t.map uCycle)
    qMin (qOfNat 1) (qMin (qMul P (mkQ 1 U)) (qMul (qMul P P) (mkQ 1 D)))

/-- Total common-`P` cost over all non-identity elements of a histogram `H`. -/
def cameronTotalCost (n : Nat) (H : CycleHist) (P : QRat) : QRat :=
  qSum (H.map fun (t, v) => qMul (qOfNat v) (cameronTermCost n t P))

/-- Low-`P` cost coefficient `∑_{g ≠ 1} 4 / 2^{a(g)}` for `1 < P ≤ 5/4`. -/
def cameronLowCost (n : Nat) (H : CycleHist) : QRat :=
  qSum (H.map fun (t, v) =>
    let s := n - t.countP (fun l => l == 1)
    if s == 0 then qOfNat 0 else mkQ (4 * (v : Int)) (2 ^ s))

/-- Exact partition generator for integer partitions of `m` with parts `≥ low`. -/
def partsGo : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => []
  | _, 0, _ => [[]]
  | fuel + 1, n, low =>
    if low > n then []
    else
      ((List.range (n - low + 1)).flatMap fun d =>
        let i := low + d
        (partsGo fuel (n - i) i).map (fun p => i :: p))

def intPartitions (m : Nat) : List (List Nat) := partsGo (m + 1) m 1

/-- Conjugacy class size in `S_m` for a sorted partition `p`. -/
def classSizeAux : List Nat → Nat → Nat → Nat
  | [], _, curCount => fact curCount
  | [x], curVal, curCount =>
    if x == curVal then x * fact (curCount + 1)
    else x * fact curCount
  | x :: rest, curVal, curCount =>
    if x == curVal then x * classSizeAux rest curVal (curCount + 1)
    else x * fact curCount * classSizeAux rest x 1

def centralizerSize : List Nat → Nat
  | [] => 1
  | x :: rest => x * classSizeAux rest x 1

def classSize (m : Nat) (p : List Nat) : Nat := fact m / centralizerSize p

/-- Parity of a partition `p` of `m`: `0` if even, `1` if odd. -/
def partParity (m : Nat) (p : List Nat) : Nat := (m - p.length) % 2

/-- Standard representative permutation of a partition `p` (as a list of images). -/
def repPermGo : Nat → List Nat → List Nat
  | _, [] => []
  | j, i :: rest =>
    let cyc := (List.range (i - 1)).map (fun d => j + 1 + d) ++ [j]
    cyc ++ repPermGo (j + i) rest

def repPerm (p : List Nat) : List Nat := repPermGo 0 p

/-- Insert into sorted `List Nat`. -/
def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

/-- Cycle length starting at `i` in permutation `a` (list of images). -/
def followCycle : Nat → List Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, a, start, cur, acc =>
    let nxt := a.getD cur cur
    if nxt == start then acc
    else followCycle fuel a start nxt (nxt :: acc)

def cycleTypeGo : Nat → List Nat → Nat → List Nat → List Nat
  | 0, _, _, _ => []
  | fuel + 1, a, i, seen =>
    if i ≥ a.length then []
    else if seen.contains i then cycleTypeGo fuel a (i + 1) seen
    else
      let cyc := followCycle a.length a i i [i]
      cyc.length :: cycleTypeGo fuel a (i + 1) (cyc ++ seen)

def cycleTypePerm (a : List Nat) : List Nat :=
  sortNat (cycleTypeGo (a.length + 1) a 0 [])

/-- All `k`-subsets of `{start, ..., start + rem - 1}` in lexicographic order. -/
def combsGo : Nat → Nat → Nat → List (List Nat)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | rem + 1, k + 1, start =>
    (combsGo rem k (start + 1)).map (fun s => start :: s) ++
    combsGo rem (k + 1) (start + 1)

def listIndexOf {α : Type} [BEq α] (l : List α) (x : α) : Nat :=
  let rec go : List α → Nat → Nat
    | [], idx => idx
    | y :: ys, idx => if y == x then idx else go ys (idx + 1)
  go l 0

/-- Add multiplicity `v` to key `t` in a `CycleHist`. -/
def addHist (t : List Nat) (v : Nat) : CycleHist → CycleHist
  | [] => [(t, v)]
  | (k, c) :: rest => if k == t then (k, c + v) :: rest else (k, c) :: addHist t v rest

def mergeHist (h1 h2 : CycleHist) : CycleHist :=
  h1.foldl (fun acc (t, v) => addHist t v acc) h2

/-- Exact cycle-type histogram of `S_m` (or `A_m` if `alt = true`) acting on `k`-subsets. -/
def subsetsHist (m k : Nat) (alt : Bool) : CycleHist :=
  let pts := combsGo m k 0
  (intPartitions m).foldl (fun acc p =>
    if alt && (partParity m p == 1) then acc
    else
      let v := classSize m p
      let g := repPerm p
      let img := pts.map (fun s => listIndexOf pts (sortNat (s.map (fun j => g.getD j j))))
      addHist (cycleTypePerm img) v acc) []

/-- Fueled Euclidean `gcd` (zero irreducible `Nat.gcd` calls). -/
def gcdFuel : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel + 1, a, b => if b == 0 then a else gcdFuel fuel b (a % b)

/-- Exact 8 coset-part histograms of `S_m ≀ S_2` on `m × m` (Section 3.3). -/
def gridHistPart (m : Nat) (partIdx : Nat) : CycleHist :=
  let cls := (intPartitions m).map (fun p => (p, classSize m p, partParity m p))
  if partIdx < 4 then
    let e0 := partIdx % 2
    let f0 := partIdx / 2
    cls.foldl (fun acc (p, v, e) =>
      if e != e0 then acc
      else
        cls.foldl (fun acc2 (q, w, f) =>
          if f != f0 then acc2
          else
            let lens := p.flatMap (fun i => q.flatMap (fun j =>
              let d := gcdFuel 32 i j
              List.replicate d (i * j / d)))
            addHist (sortNat lens) (v * w) acc2) acc) []
  else
    let a0 := (partIdx - 4) % 2
    let b0 := (partIdx - 4) / 2
    let e0 := if a0 == b0 then 0 else 1
    let halfFac := fact m / 2
    cls.foldl (fun acc (p, v, e) =>
      if e != e0 then acc
      else
        let h := repPerm p
        let img := (List.range m).flatMap (fun x =>
          (List.range m).map (fun y => m * h.getD y y + x))
        addHist (cycleTypePerm img) (v * halfFac) acc) []

/-- Full `S_m ≀ S_2` histogram on `m × m` (sum of all 8 parts). -/
def gridHistFull (m : Nat) : CycleHist :=
  (List.range 8).foldl (fun acc idx => mergeHist (gridHistPart m idx) acc) []

/-- Dihedral group `D_8` multiplication on `{0, ..., 7}` (quotient `(S_5 ≀ S_2) / A_5^2`). -/
def mulD8 (i j : Nat) : Nat :=
  let x0 := j % 2
  let y0 := (j / 2) % 2
  let (x, y) := if i / 4 == 1 then (y0, x0) else (x0, y0)
  let b0 := (i % 2 + x) % 2
  let b1 := ((i / 2) % 2 + y) % 2
  let b2 := ((i / 4) % 2 + (j / 4) % 2) % 2
  b0 + 2 * b1 + 4 * b2

/-- A subset `S ⊆ {0..7}` is a subgroup of `D_8` containing `0`. -/
def IsD8Subgroup (S : List Nat) : Prop :=
  S.Nodup ∧ 0 ∈ S ∧ (∀ i ∈ S, i < 8) ∧ (∀ i ∈ S, ∀ j ∈ S, mulD8 i j ∈ S)

/-- Combined `S_5 ≀ S_2` histogram for a subgroup `S ≤ D_8`. -/
def s5GridSubgroupHist (S : List Nat) : CycleHist :=
  S.foldl (fun acc idx => mergeHist (gridHistPart 5 idx) acc) []

/-- Fixed-`P` (max-before-sum) cost of a histogram at `z ≥ 5/4`. -/
def cameronFixedCostBound (n : Nat) (H : CycleHist) : QRat :=
  qSum (H.map fun (t, v) =>
    let s := n - t.countP (fun l => l == 1)
    if s == 0 then qOfNat 0
    else
      let D : Nat := 2 ^ s
      let U : Nat := prodNat (t.map uCycle)
      let lo := mkQ 5 4
      let x := mkQ (D : Int) U
      let y := qOfNat U
      let low := mkQ (4 * (v : Int)) D
      let costAt (z : QRat) : QRat :=
        let num := qMul (qOfNat v) (qMin (qOfNat 1) (qMin (qMul z (mkQ 1 U)) (qMul (qMul z z) (mkQ 1 D))))
        let zm1 := qSub z (qOfNat 1)
        -- exact division by positive `zm1`
        mkQ (num.num * (zm1.den : Int)) (num.den * zm1.num.natAbs)
      let c0 := qMax low (costAt lo)
      let c1 := if qLeBool lo x then qMax c0 (costAt x) else c0
      if qLeBool lo y then qMax c1 (costAt y) else c1)

/-- Top-level Theorem A specification (Section 3 of the manuscript):
(1) Sharpness of the Maróti order comparison at `n = 531` and UNIVERSAL closure for ALL `n ≥ 532`;
(2) Wreath-product, subset-action, and large-degree tail inductions (bases + universal bounds);
(3) Exact derangement sums and moved-letter budgets for pairs (`12 ≤ m ≤ 39`) and grids (`10 ≤ m ≤ 39`)
    together with soundness of the 52-bit ceiling bound;
(4) Universal common-`P` dominance (`∀ P > 1`) for ALL finite Cameron actions in Section 3.3
    (triples `S_7, S_8`; pairs `A_6, A_7, S_8..S_11`; grids `S_5..S_9 ≀ S_2`) AND all 10 subgroups
    of `S_5 ≀ S_2` containing `A_5^2` (with exact fixed-`P` obstruction characterization). -/
def PrimitiveTheoremACoreStatement : Prop :=
  -- (1) Maróti cutoff sharpness at 531 & universal bound for ALL n ≥ 532
  (¬ (maroti 531) ^ 2 ≤ 2 ^ ((531 + 2) / 3)) ∧
  (∀ n : Nat, n ≥ 532 → (maroti n) ^ 2 ≤ 2 ^ ((n + 2) / 3)) ∧
  -- (2) Universal wreath/subset/tail inequalities & bases
  (∀ j : Nat, j ≥ 10 → 6 * (j + 1) * (j + 2) ≤ 2 ^ j ∧ j + 3 < 2 * (j + 1)) ∧
  (¬ (fact 7) ^ 2 ≤ 2 ^ (2 * choose 5 2)) ∧
  (¬ (fact 8) ^ 2 ≤ 2 ^ (2 * choose 6 2)) ∧
  (∀ m : Nat, m ≥ 9 → (fact m) ^ 2 ≤ 2 ^ (2 * choose (m - 2) 2)) ∧
  (10 ≤ 2 ^ 7 ∧ 1 + 2 * choose 5 2 ≤ 3 * choose 5 2) ∧
  (∀ m : Nat, m ≥ 5 → 6 * (fact m) ^ 3 ≤ 2 ^ (m * m)) ∧
  (6 ^ 3 ≤ 2 ^ 11 ∧ 7 ^ 3 < 4 * 6 ^ 3) ∧
  (3 ^ 5 < 532 ∧ 532 ≤ 3 ^ 6 ∧ ((fact 3) ^ 6 * fact 6) ^ 2 ≤ 2 ^ (2 * 3 ^ 5)) ∧
  (4 ^ 4 < 532 ∧ 532 ≤ 4 ^ 5 ∧ ((fact 4) ^ 5 * fact 5) ^ 2 ≤ 2 ^ (2 * 4 ^ 4)) ∧
  (∀ m : Nat, m ≥ 40 → (8 * m) ^ 4 ≤ 2 ^ (m - 2)) ∧
  (41 ^ 4 < 2 * 40 ^ 4) ∧
  -- Exact rational q = 1/8 tail inequalities & Section 3 constants
  (qLt (mkQ 4 56) (qOfNat 1)) ∧
  (qLt (qAdd (qMul (qOfNat 4) (qSub (qPow (mkQ 57 56) 2) (qOfNat 1))) (mkQ 4 32)) (qOfNat 1)) ∧
  (qLe (qOfNat 7) (qAdd (mkQ 20 3) (mkQ 18 49))) ∧
  (qLe (qOfNat 7) (qAdd (mkQ 32 5) (mkQ 18 25))) ∧
  -- (3) Moved-letter budgets (pairs 12..39, grids 10..39) + soundness lemma
  (∀ terms : List (Nat × Nat), (∀ vd ∈ terms, vd.2 > 0) →
    upper52 terms < 2 ^ 52 → qLt (termsRatSum terms) (qOfNat 1)) ∧
  (∀ m : Nat, m ≤ 39 → sumNat ((List.range (m + 1)).map (movedCount m)) = fact m) ∧
  (∀ m : Nat, 12 ≤ m → m ≤ 39 → upper52 (pairTerms m) < 2 ^ 52) ∧
  (∀ m : Nat, 10 ≤ m → m ≤ 39 → upper52 (gridTerms m) < 2 ^ 52) ∧
  (10 ^ 6 * upper52 (pairTerms 34) < 2 ^ 52) ∧
  (qLt (termsRatSum (pairTerms 12)) (qOfNat 1)) ∧
  (qLt (termsRatSum (gridTerms 10)) (qOfNat 1)) ∧
  -- (4) Universal common-P Cameron closure (∀ P > 1) for all 13 finite Cameron actions
  (∀ P : QRat, qLt (qOfNat 1) P →
    (qLe P (mkQ 5 4) → qLt (cameronLowCost (choose 7 3) (subsetsHist 7 3 false)) (qOfNat 1)) ∧
    (qLe (mkQ 5 4) P → qLt (cameronTotalCost (choose 7 3) (subsetsHist 7 3 false) P) (qSub P (qOfNat 1)))) ∧
  (∀ P : QRat, qLt (qOfNat 1) P →
    (qLe P (mkQ 5 4) → qLt (cameronLowCost (choose 8 3) (subsetsHist 8 3 false)) (qOfNat 1)) ∧
    (qLe (mkQ 5 4) P → qLt (cameronTotalCost (choose 8 3) (subsetsHist 8 3 false) P) (qSub P (qOfNat 1)))) ∧
  (∀ m : Nat, 6 ≤ m → m ≤ 11 →
    let alt := decide (m < 8)
    let n := choose m 2
    let H := subsetsHist m 2 alt
    qLt (cameronLowCost n H) (qOfNat 1) ∧
    ∀ P : QRat, qLe (mkQ 5 4) P → qLt (cameronTotalCost n H P) (qSub P (qOfNat 1))) ∧
  (∀ m : Nat, 5 ≤ m → m ≤ 9 →
    let n := m * m
    let H := gridHistFull m
    qLt (cameronLowCost n H) (qOfNat 1) ∧
    ∀ P : QRat, qLe (mkQ 5 4) P → qLt (cameronTotalCost n H P) (qSub P (qOfNat 1))) ∧
  -- All 10 subgroups of S_5 ≀ S_2 containing A_5^2 on 25 points
  (∃ subs : List (List Nat),
    subs.length = 10 ∧ subs.Nodup ∧
    (∀ S ∈ subs, IsD8Subgroup S ∧
      qLt (cameronLowCost 25 (s5GridSubgroupHist S)) (qOfNat 1) ∧
      (∀ P : QRat, qLe (mkQ 5 4) P →
        qLt (cameronTotalCost 25 (s5GridSubgroupHist S) P) (qSub P (qOfNat 1))) ∧
      (qLe (qOfNat 1) (cameronFixedCostBound 25 (s5GridSubgroupHist S)) ↔
        (S = [0, 1, 2, 3] ∨ S.length = 8))) ∧
    (∀ mask : Nat, mask < 256 →
      let S := (List.range 8).filter (fun i => (mask / 2 ^ i) % 2 == 1)
      IsD8Subgroup S → S ∈ subs))

/-! ## Part 2: Theorem B (Section 4.1–4.2) — `S_7` Subgroups (96 Classes) & `F_42` -/

/-- A permutation of `{0, ..., 6}` represented as a 7-tuple of `Nat` in `{0..6}`. -/
abbrev Perm7 := List Nat

def idPerm7 : Perm7 := [0, 1, 2, 3, 4, 5, 6]

def isPerm7 (p : Perm7) : Prop :=
  p.length = 7 ∧ p.Nodup ∧ ∀ x ∈ p, x < 7

def mulPerm7 (p q : Perm7) : Perm7 :=
  (List.range 7).map (fun i => p.getD (q.getD i 0) 0)

def isSubgroupS7 (G : List Perm7) : Prop :=
  G.Nodup ∧ idPerm7 ∈ G ∧
  (∀ g ∈ G, isPerm7 g) ∧
  (∀ g ∈ G, ∀ h ∈ G, mulPerm7 g h ∈ G)

/-- Two subgroups of `S_7` are conjugate in `S_7`. -/
def IsConjS7 (G H : List Perm7) : Prop :=
  ∃ c : Perm7, isPerm7 c ∧
    ∀ x : Perm7, x ∈ H ↔ ∃ g ∈ G, mulPerm7 c g = mulPerm7 x c

/-- Orbit sizes of a subgroup `G ≤ S_7` (sorted ascending). -/
def orbitSizesS7 (G : List Perm7) : List Nat :=
  let rec go : Nat → Nat → List Nat → List Nat
    | 0, _, _ => []
    | rem + 1, i, seen =>
      if seen.contains i then go rem (i + 1) seen
      else
        let orb := (List.range 7).filter (fun j => G.any (fun g => g.getD i 0 == j))
        orb.length :: go rem (i + 1) (orb ++ seen)
  sortNat (go 7 0 [])

/-- Transitivity of `G ≤ S_7` on `{0..6}`. -/
def isTransitiveS7 (G : List Perm7) : Prop :=
  ∀ i j : Nat, i < 7 → j < 7 → ∃ g ∈ G, g.getD i 0 = j

/-- Goursat quotient size on a block split `A ∪ B = {0..6}` (`A = {0..k-1}`, `B = {k..6}`). -/
def goursatQuotientSize (G : List Perm7) (k : Nat) : Nat :=
  let projA := (G.map (fun g => g.take k)).eraseDups
  let kerB := G.filter (fun g => g.drop k == (List.range (7 - k)).map (fun i => k + i))
  let projKerA := (kerB.map (fun g => g.take k)).eraseDups
  projA.length / projKerA.length

/-- Explicit `GL_3(2) ≅ PSL_2(7)` acting on `{0..6}` identified with `𝔽₂³ \ {0}` (`v = i + 1`). -/
def dotF2 (r v : Nat) : Nat :=
  ((r % 2) * (v % 2) + ((r / 2) % 2) * ((v / 2) % 2) + ((r / 4) % 2) * ((v / 4) % 2)) % 2

def matApplyF2 (r0 r1 r2 v : Nat) : Nat :=
  dotF2 r0 v + 2 * dotF2 r1 v + 4 * dotF2 r2 v

def matDetF2 (r0 r1 r2 : Nat) : Nat :=
  let a00 := r0 % 2; let a01 := (r0 / 2) % 2; let a02 := (r0 / 4) % 2
  let a10 := r1 % 2; let a11 := (r1 / 2) % 2; let a12 := (r1 / 4) % 2
  let a20 := r2 % 2; let a21 := (r2 / 2) % 2; let a22 := (r2 / 4) % 2
  (a00 * (a11 * a22 + a12 * a21) +
   a01 * (a10 * a22 + a12 * a20) +
   a02 * (a10 * a21 + a11 * a20)) % 2

def gl32Perms : List Perm7 :=
  (List.range 8).flatMap fun r0 =>
    (List.range 8).flatMap fun r1 =>
      (List.range 8).filterMap fun r2 =>
        if matDetF2 r0 r1 r2 == 1 then
          some ((List.range 7).map fun i => matApplyF2 r0 r1 r2 (i + 1) - 1)
        else none

/-- Explicit `F_42 = AGL_1(7)` acting on `𝔽_7 = {0..6}` (`x ↦ (a*x + b) mod 7`). -/
def agl17Perms : List Perm7 :=
  (List.range 6).flatMap fun a0 =>
    let a := a0 + 1
    (List.range 7).map fun b =>
      (List.range 7).map fun x => (a * x + b) % 7

/-- Exact `F_42` upper bound function `T(b, P)` parameterized by rational root bounds
`d_j ≥ [j^{j-1}(j+1)^{7-j}]^{-1/2}` and `u_k ≥ (P^7 / ((k!)^7 (k+1)^{7-k}))^{1/2}`. -/
def f42CapVal (b : QRat) (us : List QRat) (tails : List QRat) : QRat :=
  let base := qMul (qOfNat 7) b
  let rec go : Nat → List QRat → List QRat → QRat → QRat
    | _, [], _, best => best
    | _, _, [], best => best
    | k, uk :: urest, tk :: trest, best =>
      -- (k-1)*b + uk / b^(k-1) + tk (assuming b > 0)
      let bp := qPow b (k - 1)
      let term :=
        if bp.num > 0 then
          let divTerm := mkQ (uk.num * (bp.den : Int)) (uk.den * bp.num.natAbs)
          qAdd (qAdd (qMul (qOfNat (k - 1)) b) divTerm) tk
        else best
      go (k + 1) urest trest (qMin best term)
  go 1 us tails base

/-- Exact specification of Section 4.1–4.2 (`S_7` subgroup classification, `F_42`, `C_7`, `A_7`,
`PSL_2(7)` degree-3/6 character bounds, and universal `S_3`-subdirect polynomial positivity). -/
def S7SubgroupsAndF42Statement : Prop :=
  -- (1) Exact GL_3(2) ≅ PSL_2(7) (order 168) and F_42 = AGL_1(7) (order 42) in S_7
  (isSubgroupS7 gl32Perms ∧ gl32Perms.length = 168 ∧ isTransitiveS7 gl32Perms ∧
    gl32Perms.countP (fun g => cycleTypePerm g == [1, 1, 1, 1, 1, 1, 1]) = 1 ∧
    gl32Perms.countP (fun g => cycleTypePerm g == [1, 1, 1, 2, 2]) = 21 ∧
    gl32Perms.countP (fun g => cycleTypePerm g == [1, 3, 3]) = 56 ∧
    gl32Perms.countP (fun g => cycleTypePerm g == [1, 2, 4]) = 42 ∧
    gl32Perms.countP (fun g => cycleTypePerm g == [7]) = 48) ∧
  (isSubgroupS7 agl17Perms ∧ agl17Perms.length = 42 ∧ isTransitiveS7 agl17Perms ∧
    agl17Perms.countP (fun g => cycleTypePerm g == [1, 1, 1, 1, 1, 1, 1]) = 1 ∧
    agl17Perms.countP (fun g => cycleTypePerm g == [7]) = 6 ∧
    agl17Perms.countP (fun g => cycleTypePerm g == [1, 2, 2, 2]) = 7 ∧
    agl17Perms.countP (fun g => cycleTypePerm g == [1, 3, 3]) = 14 ∧
    agl17Perms.countP (fun g => cycleTypePerm g == [1, 6]) = 14) ∧
  -- (2) All 33 fixed-point-free intransitive conjugacy classes of S_7 (8 + 18 + 7 = 33,
  --     giving 56 + 33 = 89 intransitive and 89 + 7 = 96 total subgroup classes of S_7)
  (∃ fam : List (List Perm7 × Nat),
    fam.length = 33 ∧
    (∀ entry ∈ fam,
      isSubgroupS7 entry.1 ∧
      1 ∉ orbitSizesS7 entry.1 ∧
      orbitSizesS7 entry.1 ≠ [7] ∧
      let q := goursatQuotientSize entry.1 entry.2
      q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 6) ∧
    (fam.countP (fun e => orbitSizesS7 e.1 == [2, 5]) = 8) ∧
    (fam.countP (fun e => orbitSizesS7 e.1 == [3, 4]) = 18) ∧
    (fam.countP (fun e => orbitSizesS7 e.1 == [2, 2, 3]) = 7) ∧
    (∀ i j : Nat, i < fam.length → j < fam.length → i < j →
      ¬ IsConjS7 (fam.getD i ([], 0)).1 (fam.getD j ([], 0)).1)) ∧
  -- (3) Exact F_42 exterior endpoints (P ≤ 3/2 and P ≥ 41) & complete [3/2, 41] rational cover
  (qLe (qAdd (qAdd (qMul (qOfNat 7) (qPow (mkQ 1 6) 3))
                   (qMul (qOfNat 14) (qPow (mkQ 1 6) 3)))
             (qMul (qOfNat 14) (qPow (mkQ 1 8) 3)))
       (qMul (mkQ 8 9) (mkQ 1 2))) ∧
  (qLe (qOfNat 35) (qMul (mkQ 8 9) (qOfNat 40))) ∧
  (∀ P : QRat, qLe (mkQ 3 2) P → qLe P (qOfNat 41) →
    ∃ (lo hi sq cbrt qtrt : QRat) (ds us : List QRat),
      qLe lo P ∧ qLe P hi ∧
      qLe (qOfNat 0) sq ∧ qLe hi (qMul sq sq) ∧
      qLe (qOfNat 0) cbrt ∧ qLe hi (qPow cbrt 3) ∧
      qLe (qOfNat 0) qtrt ∧ qLe (qPow (qMul hi (mkQ 1 36)) 3) (qPow qtrt 4) ∧
      ds.length = 6 ∧
      (∀ idx : Nat, idx < 6 →
        let j := idx + 2
        let dj := ds.getD idx (qOfNat 0)
        qLe (qOfNat 0) dj ∧ qLe (mkQ 1 (j ^ (j - 1) * (j + 1) ^ (7 - j))) (qMul dj dj)) ∧
      us.length = 7 ∧
      (∀ idx : Nat, idx < 7 →
        let k := idx + 1
        let uk := us.getD idx (qOfNat 0)
        qLe (qOfNat 0) uk ∧
        qLe (qMul (qPow hi 7) (mkQ 1 (fact k ^ 7 * (k + 1) ^ (7 - k)))) (qMul uk uk)) ∧
      let tails := (List.range 7).map (fun idx => qSum (ds.drop idx))
      let m_b := qMin (qOfNat 1) (qPow (qSub cbrt (qOfNat 1)) 3)
      let H_b := qMin m_b (qMin (qMul (qMul hi sq) (mkQ 1 64)) qtrt)
      let T_b := qMin (qOfNat 1) (qMin (qPow (qMul (qSub sq (qOfNat 1)) (mkQ 1 2)) 3)
                                       (qMul (qMul hi sq) (mkQ 1 216)))
      qLe (qAdd (f42CapVal m_b us tails)
           (qAdd (qMul (qOfNat 2) (f42CapVal H_b us tails))
                 (qMul (qOfNat 2) (f42CapVal T_b us tails))))
          (qMul (mkQ 8 9) (qSub lo (qOfNat 1)))) ∧
  -- (4) A_7 split-pair constant, hook identity, PSL_2(7) deg-3/deg-6 bounds, & S_3-subdirect positivity
  (7 * 25 * 25 < 70 * 70) ∧
  (∀ P f3 f2 h3 h2 h1 : Int,
    35 * f3 = 20 * h3 + 15 * h2 →
    21 * f2 = 15 * h2 + 6 * h1 →
    20 * (P - h3) = 35 * (P - f3) - 21 * (P - f2) + 6 * (P - h1)) ∧
  (qLt (mkQ 128 729) (qPow (qSub (qOfNat 1) (mkQ 42 75)) 2)) ∧
  (qEq (qAdd (mkQ 7 9) (mkQ 8 54)) (mkQ 25 27) ∧ qLt (mkQ 25 27) (qOfNat 1)) ∧
  (∀ a : Int, (1 - a) * ((1 - a) ^ 3 + 4 * a ^ 3) = 1 - 4 * a + 6 * a ^ 2 - 3 * a ^ 4) ∧
  (∀ a q : QRat, qLe (qOfNat 0) a → qLe a (qOfNat 1) →
    qLe (qOfNat 0) q → qLe (qMul (qOfNat 2) q) (qSub (qOfNat 1) (qMul a a)) →
    qLe (qOfNat 0)
      (qAdd (qSub (qMul (qAdd (qOfNat 1) (qMul (qOfNat 3) (qMul a a))) (qMul q q))
                  (qMul (qMul (qOfNat 2) a) q))
            (qMul (qMul a a) (qSub (qOfNat 1) (qMul a a)))))

/-! ## Part 3: Theorem B (Section 4.3) — `PSL_2(7)` Closure Across All 8 Permanent Windows -/

/-- The Fourier cubic polynomial `F(X, T)` from Section 4.3, Eq. (eq:fourier). -/
def fPolyQ (X T : QRat) : QRat :=
  let a := mkQ 1 24
  let b := mkQ 5 432
  let W := qMin X (qSub (qMul (qOfNat 2) T) X)
  let c := qAdd a (qMul b W)
  -- (7*W + X) * c^2 / (4*b) = (7*W + X) * c^2 * (432 / 20) = (7*W + X) * c^2 * (108 / 5)
  let t1 := qMul a (qMul X X)
  let t2 := qMul b (qPow X 3)
  let t3 := qMul (qMul c W) X
  let t4 := qMul (qMul (qAdd (qMul (qOfNat 7) W) X) (qMul c c)) (mkQ 108 5)
  qAdd (qSub (qAdd t1 t2) t3) t4

/-- Quadratic bounds `g_b(x)` and `f(t)` from Section 4.3, Eqs. (eq:f) & (eq:gb). -/
def gbQ (x : QRat) : QRat :=
  qAdd (qAdd (qOfNat 1) (qMul (mkQ 223 672) x)) (qMul (mkQ 19 441) (qMul x x))

def fQuadQ (t : QRat) : QRat :=
  qAdd (qAdd (qOfNat 1) (qMul (mkQ 1 3) t)) (qMul (mkQ 1 4) (qMul t t))

/-- Exact clipped cubic-quadratic maximum over `a_1 + a_2 + a_3 = S, 0 ≤ a_i ≤ d`. -/
def clippedQ (K D S d : QRat) : QRat :=
  let a := qMul S (mkQ 1 3)
  let best0 := qAdd (qMul (qOfNat 3) (qMul K (qMul a a))) (qMul D (qPow a 3))
  let tryPair (x : QRat) (cur : QRat) : QRat :=
    let y := qMul (qSub S x) (mkQ 1 2)
    let cur1 :=
      if qLeBool (qOfNat 0) y && qLeBool y d then
        qMax cur (qAdd (qMul K (qAdd (qMul x x) (qMul (qOfNat 2) (qMul y y))))
                       (qMul D (qMul x (qMul y y))))
      else cur
    let tryCorner (y0 : QRat) (c : QRat) : QRat :=
      let w := qSub (qSub S x) y0
      if qLeBool (qOfNat 0) w && qLeBool w d then
        qMax c (qAdd (qMul K (qAdd (qMul x x) (qAdd (qMul y0 y0) (qMul w w))))
                     (qMul D (qMul x (qMul y0 w))))
      else c
    tryCorner d (tryCorner (qOfNat 0) cur1)
  tryPair d (tryPair (qOfNat 0) best0)

/-- Exact integer parameters for the `[3, 179/4]` window (`N = 2^18`, `L = 2^38`, `H = 32`). -/
def w4N : Nat := 262144
def w4L : Nat := 274877906944
def w4H : Nat := 32
def w4NN : Nat := w4N * w4N
def w4N3 : Nat := w4NN * w4N
def w4Six : Nat := 6 * w4N
def w4Den : Nat := w4Six * w4Six * w4Six
def w4C20 : Nat := ceilDiv (20 * w4N) 9

/-- One-division AM-GM upper bound on `√val` (`(c^2 + val) / (2c) ≥ √val` for all `c > 0`). -/
def amgmUp (val c : Nat) : Nat :=
  if val == 0 then 0
  else
    let c' := if c == 0 then 1 else c
    ceilDiv (c' * c' + val) (2 * c')

/-- Three-step AM-GM lower bound on `√val` (`val / u ≤ √val` whenever `u ≥ √val`). -/
def amgmLo (val c : Nat) : Nat :=
  if val == 0 then 0
  else
    let u1 := amgmUp val c
    let u2 := amgmUp val u1
    let u3 := amgmUp val u2
    val / u3

/-- Exact reduced numerator & denominator of `C_i^{(r)}` (`r ∈ {1, 2}`, `i ∈ {1..7}`). -/
def specCNum (r i : Nat) : Nat :=
  if r == 1 then
    match i with | 1 => 1 | 2 => 2 | 3 => 6 | 4 => 24 | 5 => 120 | 6 => 720 | 7 => 5040 | _ => 1
  else
    match i with
    | 1 => 1 | 2 => 1 | 3 => 3 | 4 => 125829120
    | 5 => 24159191040 | 6 => 5411658792960 | 7 => 1385384650997760 | _ => 1

def specCDen (r i : Nat) : Nat :=
  if r == 1 then 1
  else
    match i with
    | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 57289761
    | 5 => 4984209207 | 6 => 433626201009 | 7 => 37725479487783 | _ => 1

/-- Exact ceiling entry of the `r`-th spectral table at row `i ∈ {1..7}`, column `j ∈ {0..H}`. -/
def makeTableEntry (r i j : Nat) : Nat :=
  let ni := specCNum r i; let di := specCDen r i
  if i < 7 then
    let ni1 := specCNum r (i + 1); let di1 := specCDen r (i + 1)
    ceilDiv (w4L * (2 * w4H - j) * di * di1) (ni * di1 * (2 * w4H - 2 * j) + ni1 * di * j)
  else
    ceilDiv (w4L * di) ni

/-- One column (`j`) of rows `1..6` of a scaled spectral table. -/
structure SpecCol6 where
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
deriving Repr, DecidableEq

/-- Unscaled spectral table (`H + 1` columns for rows `1..6`, plus constant row `7`). -/
def makeTableCols (r : Nat) : List SpecCol6 × Nat :=
  let cols := (List.range (w4H + 1)).map fun j =>
    ⟨makeTableEntry r 1 j, makeTableEntry r 2 j, makeTableEntry r 3 j,
     makeTableEntry r 4 j, makeTableEntry r 5 j, makeTableEntry r 6 j⟩
  (cols, makeTableEntry r 7 0)

def scaleCol (q : Nat) (c : SpecCol6) : SpecCol6 :=
  ⟨min w4L (ceilDiv (q * c.v1) w4N),
   min w4L (ceilDiv (q * c.v2) w4N),
   min w4L (ceilDiv (q * c.v3) w4N),
   min w4L (ceilDiv (q * c.v4) w4N),
   min w4L (ceilDiv (q * c.v5) w4N),
   min w4L (ceilDiv (q * c.v6) w4N)⟩

/-- Single-pass transposed `cuts` over columns `0..H-1` (zero list indexing). -/
def cutsCapsFast (cols : List SpecCol6) (d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let a1 := ceilDiv (w4N * d1) w4L
  let a2 := a1 + ceilDiv (w4N * d2) d1
  let a3 := a2 + ceilDiv (w4N * d3) d2
  let a4 := a3 + ceilDiv (w4N * d4) d3
  let a5 := a4 + ceilDiv (w4N * d5) d4
  let a6 := a5 + ceilDiv (w4N * d6) d5
  let a7 := a6 + ceilDiv (w4N * d7) d6
  let stepH := w4N / w4H
  let rec go : Nat → Nat → List SpecCol6 → Nat → Nat → Nat → Nat → Nat → Nat → Nat
    | 0, _, _, m1, m2, m3, m4, m5, m6 =>
      min (7 * w4N) (min a7 (min m1 (min m2 (min m3 (min m4 (min m5 m6))))))
    | _, _, [], m1, m2, m3, m4, m5, m6 =>
      min (7 * w4N) (min a7 (min m1 (min m2 (min m3 (min m4 (min m5 m6))))))
    | rem + 1, j, c :: cs, m1, m2, m3, m4, m5, m6 =>
      let top := (j + 1) * stepH
      let e1 := min d1 c.v1; let s1 := ceilDiv (w4N * e1) w4L
      let m1' := max m1 (s1 + min (ceilDiv (w4N * d2) e1 + a7 - a2) (6 * top))
      let e2 := min d2 c.v2; let s2 := s1 + ceilDiv (w4N * e2) e1
      let m2' := max m2 (s2 + min (ceilDiv (w4N * d3) e2 + a7 - a3) (5 * top))
      let e3 := min d3 c.v3; let s3 := s2 + ceilDiv (w4N * e3) e2
      let m3' := max m3 (s3 + min (ceilDiv (w4N * d4) e3 + a7 - a4) (4 * top))
      let e4 := min d4 c.v4; let s4 := s3 + ceilDiv (w4N * e4) e3
      let m4' := max m4 (s4 + min (ceilDiv (w4N * d5) e4 + a7 - a5) (3 * top))
      let e5 := min d5 c.v5; let s5 := s4 + ceilDiv (w4N * e5) e4
      let m5' := max m5 (s5 + min (ceilDiv (w4N * d6) e5 + a7 - a6) (2 * top))
      let e6 := min d6 c.v6; let s6 := s5 + ceilDiv (w4N * e6) e5
      let m6' := max m6 (s6 + min (ceilDiv (w4N * d7) e6) top)
      go rem (j + 1) cs m1' m2' m3' m4' m5' m6'
  go w4H 0 cols 0 0 0 0 0 0

def refineCapsFast (cols : List SpecCol6) (target : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat × Nat × Nat × Nat
  | 0, d1, d2, d3, d4, d5, d6, d7 => (d1, d2, d3, d4, d5, d6, d7)
  | fuel + 1, d1, d2, d3, d4, d5, d6, d7 =>
    let a1 := ceilDiv (w4N * d1) w4L
    let a2 := a1 + ceilDiv (w4N * d2) d1
    let a3 := a2 + ceilDiv (w4N * d3) d2
    let a4 := a3 + ceilDiv (w4N * d4) d3
    let a5 := a4 + ceilDiv (w4N * d5) d4
    let a6 := a5 + ceilDiv (w4N * d6) d5
    let j1 := if target ≤ a1 then 0 else min w4H (((target - a1) * w4H) / (6 * w4N))
    let j2 := if target ≤ a2 then 0 else min w4H (((target - a2) * w4H) / (5 * w4N))
    let j3 := if target ≤ a3 then 0 else min w4H (((target - a3) * w4H) / (4 * w4N))
    let j4 := if target ≤ a4 then 0 else min w4H (((target - a4) * w4H) / (3 * w4N))
    let j5 := if target ≤ a5 then 0 else min w4H (((target - a5) * w4H) / (2 * w4N))
    let j6 := if target ≤ a6 then 0 else min w4H (((target - a6) * w4H) / w4N)
    let e1 := min d1 (cols.getD j1 ⟨0,0,0,0,0,0⟩).v1
    let e2 := min d2 (cols.getD j2 ⟨0,0,0,0,0,0⟩).v2
    let e3 := min d3 (cols.getD j3 ⟨0,0,0,0,0,0⟩).v3
    let e4 := min d4 (cols.getD j4 ⟨0,0,0,0,0,0⟩).v4
    let e5 := min d5 (cols.getD j5 ⟨0,0,0,0,0,0⟩).v5
    let e6 := min d6 (cols.getD j6 ⟨0,0,0,0,0,0⟩).v6
    if e1 == d1 && e2 == d2 && e3 == d3 && e4 == d4 && e5 == d5 && e6 == d6 then
      (d1, d2, d3, d4, d5, d6, d7)
    else
      refineCapsFast cols target fuel e1 e2 e3 e4 e5 e6 d7

def specCaps (q : Nat) (tbl : List SpecCol6 × Nat) : Nat :=
  let cols := tbl.1.map (scaleCol q)
  let c0 := cols.getD 0 ⟨0,0,0,0,0,0⟩
  let d7 := min w4L (ceilDiv (q * tbl.2) w4N)
  let best0 := cutsCapsFast cols c0.v1 c0.v2 c0.v3 c0.v4 c0.v5 c0.v6 d7
  let step (best gap : Nat) : Nat :=
    let target := best - gap
    let (e1, e2, e3, e4, e5, e6, e7) := refineCapsFast cols target 9 c0.v1 c0.v2 c0.v3 c0.v4 c0.v5 c0.v6 d7
    min best (max target (cutsCapsFast cols e1 e2 e3 e4 e5 e6 e7))
  step (step best0 (w4N / 10)) (w4N / 32)

/-- Exact integer 5-tuple `(a, b, R, T, cap)` for right endpoint `q` on `[3, 179/4]`. -/
def capsTuple (t1 t2 : List SpecCol6 × Nat) (q : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let a0 := specCaps q t1
  let b := specCaps q t2
  let a := min a0 b
  let rNum := a * a + (b - a) * (b - a) + (7 * w4N - b) * (7 * w4N - b) - 7 * w4NN
  let R := min (21 * w4N) (ceilDiv rNum (2 * w4N))
  let valT := 36 * q * w4N - 32 * w4NN
  let sqT := amgmUp valT (amgmUp valT (amgmUp valT (amgmUp valT (16 * w4N))))
  let T := min (9 * w4N) (min (7 * w4N + ceilDiv q 72) (ceilDiv (sqT - 2 * w4N) 3))
  let cap := min (3 * w4N) (min (ceilDiv q 2) (w4N + ceilDiv q 4))
  (a, b, R, T, cap)

/-- Exact integer moment lower bounds `moments(x, y, a, b)` (zero `isqrt`, sound AM-GM lower roots). -/
def momentsBounds (x y a b : Nat) : Option (Int × Nat) :=
  let low := w4N + 2 * x / 7
  let duNat :=
    ([1, 2, 3, 4, 5, 6].map fun j =>
      (7 * (2 * j + 1) * (7 * w4N + 2 * x) - 343 * w4N) / (j * (j + 1))).foldl max 0
  let du : Int := (duNat : Int) - (7 * w4N + 6 * y : Int)
  let step := w4N / 48
  let cstep := w4N / 8
  let rec loopC : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat) → Option (Nat × Nat)
    | 0, _, _, _, _, _, _, _, _, acc => acc
    | fuel + 1, c, r, s, h, V, p4, J, w1, acc =>
      if c > r then acc
      else
        let d := min r (c + cstep)
        let h2 := h - c
        let v2Sub := ceilDiv (d * d) w4N
        let V2 := if V > v2Sub then V - v2Sub else 0
        let v3 := if h2 > 0 then V2 * w4N / h2 else 0
        let raw := s * s * s / w4NN +
          max (V * V / h) (c * c * c / w4NN + (if h2 > 0 then V2 * V2 / h2 else 0))
        let q4Base := max (if c > w4N then c - w4N else 0) (if w4N > d then w4N - d else 0)
        let q4 := q4Base * q4Base * q4Base * q4Base / w4N3
        let absMax := max (if d ≥ w4N then d - w4N else w4N - d) (if c ≥ w4N then c - w4N else w4N - c)
        let j2Sub := ceilDiv (absMax * absMax) w4N
        let J2 := if J > j2Sub then J - j2Sub else 0
        let tA := J2 * J2 / (5 * w4N)
        let tB1 := if 4 * w4N + v3 > h2 then 4 * w4N + v3 - h2 else 0
        let tB2 := if v3 > w4N then v3 - w4N else 0
        let tail := max tA (tB1 * tB1 * tB1 * tB1 / (64 * w4N3) + tB2 * tB2 * tB2 * tB2 / w4N3)
        let w := max w1 (p4 + q4 + tail)
        let acc' := match acc with
          | none => some (raw, w)
          | some (rm, wm) => some (min rm raw, min wm w)
        loopC fuel (c + cstep) r s h V p4 J w1 acc'
  let rec loopS : Nat → Nat → Nat → Option (Nat × Nat) → Option (Nat × Nat)
    | 0, _, _, acc => acc
    | fuel + 1, s, rh, acc =>
      if s > a then acc
      else
        let t := min a (s + step)
        let h := 7 * w4N - s
        let vSub := ceilDiv (t * t) w4N
        let V := if 7 * w4N + 2 * x > vSub then 7 * w4N + 2 * x - vSub else 0
        let l0 := V * w4N / h
        let (l, rh') :=
          if 2 * V * w4N > h * h then
            let rlo := amgmLo (2 * V * w4N - h * h) rh
            (max l0 ((h + rlo) / 2), max 1 rlo)
          else (l0, rh)
        let r := min t (min (b - s) h)
        let acc' :=
          if l > r then acc
          else
            let sm := s - w4N
            let p4 := sm * sm * sm * sm / w4N3
            let tm := t - w4N
            let jSub := ceilDiv (tm * tm) w4N
            let J := if 2 * x > jSub then 2 * x - jSub else 0
            let w1 := p4 + J * J / (6 * w4N)
            loopC 64 l r s h V p4 J w1 acc
        loopS fuel (s + step) rh' acc'
  match loopS 300 low w4N none with
  | none => none
  | some (rawmin, wmin) => some (max du ((rawmin : Int) - (7 * w4N + 6 * y : Int)), wmin)

/-- Exact recursive `scan` upper bound on `M` in `[0, up(y^2, N)/2]` (zero `isqrt`, AM-GM upper roots). -/
def scanMUpper (q x y : Nat) (u0 : Int) (w0 tol : Nat) : Nat → Nat → Nat → Nat → Int
  | 0, _, r, _ => (r : Int)
  | fuel + 1, l, r, cHint =>
    let xx := x * x / w4N
    let yy := ceilDiv (y * y) w4N
    let z2 : Int := ((xx : Int) - 3 * (r : Int)) / 6
    let Z : Int := max ((xx / 21 : Nat) : Int) z2
    let D : Int := max ((4 * xx / 7 : Nat) : Int) ((xx : Int) + Z - 2 * (r : Int))
    let U : Int := max 0 (max u0 (D - 2 * (y : Int)))
    let W : Int := max (w0 : Int) (D + (U * U) / (2 * (y : Int)))
    let (lin, cNext) : Int × Nat :=
      if 441 * (W - D) ≥ 32 * (y : Int) then
        let val := (2 * (y : Int) * (W - D)).toNat
        let c2 := amgmUp val (amgmUp val cHint)
        (42 * W - 16 * (c2 : Int), c2)
      else
        (42 * D - (ceilDiv (64 * y) 21 : Int), cHint)
    let m2 := l * l / y
    let t1 : Int := (495 * x + 82 * l + 347 * m2 / 5 : Nat)
    let t2 : Int := (395 * x + 766 * l / 3 + 27 * m2 / 5 : Nat)
    let t3 : Int := ((1435 * x + 466 * l) / 3 + 27 * m2 / 5 : Nat)
    let term := max t1 (max t2 t3)
    if -420 * (w4N : Int) - 84 * (yy : Int) + lin + term > 315 * (q : Int) then -1
    else if r - l ≤ tol then (r : Int)
    else
      let m := (l + r) / 2
      let z := scanMUpper q x y u0 w0 tol fuel m r cNext
      if z ≥ 0 then z else scanMUpper q x y u0 w0 tol fuel l m cNext

/-- Exact integer Fano box check `fano(p, x, y, T, cap, bonus, tol)` (zero `isqrt`, AM-GM upper roots). -/
def fanoCheck (p x y T cap bonus tol : Nat) : Bool :=
  let target : Int := (p : Int) - (w4N : Int) + (bonus : Int)
  let umax := min y (min T cap)
  let vInit := 8 * umax * w4N
  let cInit := amgmUp vInit (amgmUp vInit (amgmUp vInit (4 * w4N)))
  let rec box : Nat → Nat → Nat → Nat → Bool
    | 0, _, _, _ => false
    | fuel + 1, l, u, ch =>
      if l > u then true
      else
        let d := min u (ceilDiv (T - l) 2)
        let S := min (3 * d) (ceilDiv (y - l) 2)
        let h := ceilDiv (if 6 * w4N > 5 * l then 6 * w4N - 5 * l else 0) 9
        let K := ceilDiv (min (10 * u) (6 * w4N + 5 * u)) 9
        let cU := amgmUp (8 * u * w4N) ch
        let C := w4C20 + max w4C20 cU
        let rhs : Int := (target - (ceilDiv (u * u) (3 * w4N) : Int) - (ceilDiv (h * u * S) w4NN : Int)) * (w4Den : Int)
        let K6 := K * w4Six
        let obj (i j k : Nat) : Int := (K6 * (i * i + j * j + k * k) + C * i * j * k : Nat)
        let v0 := 2 * S
        let good1 := decide (obj v0 v0 v0 ≤ rhs)
        let good2 :=
          if good1 then
            let i := min d S
            let j := min d (S - i)
            decide (obj (6 * i) (6 * j) (6 * (S - i - j)) ≤ rhs)
          else false
        let good3 :=
          if good2 && S ≥ d then
            let v1 := 3 * (S - d)
            decide (obj (6 * d) v1 v1 ≤ rhs)
          else good2
        if good3 then true
        else if u - l ≤ tol then false
        else
          let m := (l + u) / 2
          box fuel l m cU && box fuel m u cU
  box 40 (x / 7) umax cInit

/-- Complete specification of `PSL_2(7)` absolute-monomial dominance across ALL 8 windows
`[1,2]`, `(2,59/25]`, `[59/25,3]`, `[3,179/4]`, `[179/4,62)`, `[62,120]`, `[120,168]`, `[168,∞)`. -/
def PSL27AllWindowsStatement : Prop :=
  -- Window 1: [1, 2] constants & complete cover of α ∈ [3/7, 1]
  (let C59 := mkQ 5 9; let x0 := mkQ 2633 1000; let t0 := mkQ 13 50
   qLe (qOfNat 1) (qAdd (qMul x0 (mkQ 1 3)) (qMul (mkQ 13 735) (qMul x0 x0))) ∧
   qLe (qOfNat 2) (qPow (qAdd (qOfNat 1) t0) 3) ∧
   qLt (qMul C59 x0) (qOfNat 6) ∧
   ∀ alpha : QRat, qLe (mkQ 3 7) alpha → qLe alpha (qOfNat 1) →
     ∃ l h : QRat, qLe l alpha ∧ qLe alpha h ∧
       let S := qMul h x0
       let U := qMul (qSub (qOfNat 1) l) x0
       let m := qMin (qMul t0 x0)
         (qAdd (qMin (qMul t0 S) (mkQ (3 * 13) (50 + 13)))
               (qMin (qMul t0 U) (qMul (qMul U U) (mkQ 1 3))))
       let E1 := qAdd m (qMul C59 (qMul S (qMul (qSub (qMul x0 x0) (qMul (qOfNat 3) m)) (mkQ 1 18))))
       let E2 := qAdd m (qMul C59 (qMax
         (qAdd (qMul (qPow S 3) (mkQ 1 27)) (qMul (qMul S (qMul U U)) (mkQ 1 8)))
         (qAdd (qMul (qPow S 3) (mkQ 1 32)) (qMul (qMul U U) (mkQ 1 4)))))
       let diff := qSub (qOfNat 1) (qMin E1 E2)
       qLe (qOfNat 0) diff ∧
       qLe (qMul (qOfNat 8) (qMul (qPow (qMul S (mkQ 1 3)) 3) (qPow (qMul U (mkQ 1 4)) 4)))
           (qMul diff diff)) ∧
  -- Window 2: (2, 59/25] complete rational cover
  (∀ P : QRat, qLe (qOfNat 2) P → qLe P (mkQ 59 25) →
    ∃ lo hi sqT sqR r7a r7b : QRat,
      qLe lo P ∧ qLe P hi ∧
      qLe (qOfNat 0) sqT ∧ qLe (qAdd (qOfNat 4) (qMul (qOfNat 36) (qSub hi (qOfNat 1)))) (qMul sqT sqT) ∧
      qLe (qOfNat 0) sqR ∧ qLe (qAdd (qOfNat (245 * 245)) (qMul (qOfNat 38220) (qSub hi (qOfNat 1)))) (qMul sqR sqR) ∧
      let T := qMul (qSub sqT (qOfNat 2)) (mkQ 1 3)
      let R := qMul (qSub sqR (qOfNat 245)) (mkQ 1 26)
      let mTR := qMin T R
      qLe R (qMul (mkQ 7 3) T) ∧
      qLe (qOfNat 0) r7a ∧ qLe (qMul (qOfNat 8) (qPow (qMul mTR (mkQ 1 7)) 7)) (qMul r7a r7a) ∧
      qLe (qOfNat 0) r7b ∧ qLe (qMul (qOfNat 8) (qPow (qMul R (mkQ 1 7)) 7)) (qMul r7b r7b) ∧
      qLe (qMax (qAdd (fPolyQ mTR T) r7a) (qAdd (fPolyQ R T) r7b)) (qSub lo (qOfNat 1))) ∧
  -- Window 3: [59/25, 3] complete 2D rational box cover over (P, m) ∈ [59/25, 3] × [0, 3]
  (∀ P m : QRat, qLe (mkQ 59 25) P → qLe P (qOfNat 3) → qLe (qOfNat 0) m → qLe m (qOfNat 3) →
    ∃ p q l u R T sq8u : QRat,
      qLe p P ∧ qLe P q ∧ qLe l m ∧ qLe m u ∧
      qLe (qOfNat 0) R ∧ qLe q (gbQ R) ∧
      qLe (qOfNat 0) T ∧ (qLe q (fQuadQ T) ∨ qLe (qAdd (qOfNat 7) (qMul q (mkQ 1 72))) T) ∧
      let cap := qMin (qOfNat 3) (qMin (qMul q (mkQ 1 2)) (qAdd (qOfNat 1) (qMul q (mkQ 1 4))))
      let uEff := qMin u (qMin cap (qMin T R))
      (qLt uEff l ∨
        (let d := qMin uEff (qMul (qSub T l) (mkQ 1 2))
         let S := qMin (qMul (qOfNat 3) d) (qMul (qSub R l) (mkQ 1 2))
         let hl := qMax (qOfNat 0) (qSub (mkQ 2 3) (qMul (mkQ 5 9) l))
         let hu := qMax (qOfNat 0) (qSub (mkQ 2 3) (qMul (mkQ 5 9) uEff))
         let K := qSub (qAdd (mkQ 2 3) (qMul (mkQ 5 9) uEff)) hu
         qLe (qOfNat 0) sq8u ∧ qLe (qMul (qOfNat 8) uEff) (qMul sq8u sq8u) ∧
         let D := qAdd (mkQ 20 9) (qMax (mkQ 20 9) sq8u)
         let B := qAdd (qMul (qMul uEff uEff) (mkQ 1 3))
                    (qAdd (qMul hl (qMul uEff S)) (clippedQ K D S d))
         qLe B (qSub p (qOfNat 1))))) ∧
  -- Window 4: [3, 179/4] exact rational constants, universal SOS degree-6 inequality,
  --           and complete contiguous 63-interval pure-integer certificate
  (qLt (qAdd (qSum ((List.range 8).map (fun j => mkQ 1 (fact j)))) (mkQ 9 (8 * fact 8))) (mkQ 87 32)) ∧
  (qLe (qOfNat 0) (qSub (qSub (mkQ 1 3) (mkQ 25 216)) (mkQ 3 16))) ∧
  (qLe (qOfNat 0) (qSub (qSub (mkQ 5 3) (mkQ 1 3)) (mkQ 3 4))) ∧
  (qLe (mkQ 1 2) (mkQ 5 9)) ∧
  (qEq (qAdd (qMul (qOfNat 2) (mkQ 32 315)) (mkQ 3 175)) (mkQ 347 1575)) ∧
  (qEq (qAdd (qSub (qMul (qOfNat 2) (mkQ 10 63)) (qMul (mkQ 4 3) (mkQ 2 35))) (mkQ 2 105)) (mkQ 82 315)) ∧
  (∀ p q : Int, 0 ≤ p → 0 ≤ q →
    (10 * q ^ 3 + 3 * p * q ^ 2 + 30 * p ^ 2 * q + 10 * p ^ 3) ^ 2 ≥ 2592 * p ^ 3 * q ^ 3) ∧
  (∀ P : Nat, 3 * w4N ≤ P → P ≤ 179 * w4N / 4 →
    ∃ p q : Nat, p ≤ P ∧ P ≤ q ∧
      let (a, b, R, T, cap) := capsTuple (makeTableCols 1) (makeTableCols 2) q
      let mtol := max 2 ((q - p) / 16)
      let stol := max (w4N / 256) ((q - p) / 8)
      ∀ X : Nat, X ≤ R →
        ∃ x y : Nat, x ≤ X ∧ X ≤ y ∧
          (fanoCheck p x y T cap 0 mtol = true ∨
            (x > 0 ∧ y - x ≤ w4N / 2 ∧
              match momentsBounds x y a b with
              | none => True
              | some (u0, w0) =>
                let yy := ceilDiv (y * y) w4N
                let M := scanMUpper q x y u0 w0 stol 40 0 (ceilDiv yy 2) (max 1 y)
                M < 0 ∨
                  (let bonusInt := ((5 * x * x / (21 * w4N) : Nat) - M) / 6
                   bonusInt > 0 ∧ fanoCheck p x y T cap bonusInt.toNat mtol = true)))) ∧
  -- Window 5: [179/4, 62] complete rational cover
  (∀ P : QRat, qLe (mkQ 179 4) P → qLe P (qOfNat 62) →
    ∃ lo hi h aLo l1 l2 l3 : QRat,
      qLe lo P ∧ qLe P hi ∧
      let w := qMul hi (mkQ 1 120)
      let r := qAdd (qAdd (qOfNat 3) w) (qAdd (mkQ 1 6) (mkQ 1 7))
      qLe (qOfNat 0) h ∧ qLe h (qOfNat 1) ∧ (qEq h (qOfNat 1) ∨ qLe w (qMul h h)) ∧
      qLt (qOfNat 1) aLo ∧ qLe (qPow aLo 3) (qMul (qOfNat 27) h) ∧
      let X1 := qMul (mkQ 7 2) (qAdd (qAdd (qOfNat 2) (qMul (qOfNat 2) h)) (qAdd (mkQ 1 6) (mkQ 1 7)))
      let hiOver48h := mkQ (hi.num * (h.den : Int)) (hi.den * 48 * h.num.natAbs)
      let X2 := qAdd (qSub (qSub (qMul (qOfNat 4) r) aLo)
                           (qMul (mkQ 3 4) (qPow (qSub aLo (qOfNat 1)) 2)))
                     hiOver48h
      let R := qMax X1 X2
      let T := qAdd (qOfNat 7) (qMul hi (mkQ 1 72))
      qLe R (qMul (mkQ 7 3) T) ∧
      qLe (qOfNat 0) l1 ∧ qLe (qPow w 7) (qPow l1 4) ∧
      qLe (qOfNat 0) l2 ∧ qLe (qPow (mkQ 1 6) 7) (qPow l2 4) ∧
      qLe (qOfNat 0) l3 ∧ qLe (qPow (mkQ 1 7) 7) (qPow l3 4) ∧
      let B7 := qMul (qOfNat 4)
        (qAdd (qOfNat 3)
          (qAdd (qMul (qOfNat 2) (qAdd l1 (qAdd l2 l3)))
                (qAdd (qMul l1 l2) (qAdd (qMul l1 l3) (qMul l2 l3)))))
      qLe (qAdd (qMax (fPolyQ (qMin T R) T) (fPolyQ R T)) B7) (qSub lo (qOfNat 1))) ∧
  -- Window 6: [62, 120] exact endpoint and slope inequalities
  (∃ w1 w2 w3 : QRat,
    qLe (qOfNat 0) w1 ∧ qLe (qPow (mkQ 62 120) 7) (qPow w1 4) ∧
    qLe (qOfNat 0) w2 ∧ qLe (qPow (mkQ 1 6) 7) (qPow w2 4) ∧
    qLe (qOfNat 0) w3 ∧ qLe (qPow (mkQ 1 7) 7) (qPow w3 4) ∧
    let x62 := qAdd (mkQ 139 12) (qMul (mkQ 7 240) (qOfNat 62))
    let Y62 := qSub (qOfNat 21) x62
    let C59 := mkQ 5 9
    let E62 := qAdd x62
      (qAdd (qMul C59 (qAdd (qSub (qOfNat 189) (qMul (qOfNat 27) Y62))
                            (qMul (mkQ 9 7) (qMul Y62 Y62))))
            (qMul (qOfNat 4)
              (qAdd (qOfNat 3)
                (qAdd (qMul (qOfNat 2) (qAdd w1 (qAdd w2 w3)))
                      (qAdd (qMul w1 w2) (qAdd (qMul w1 w3) (qMul w2 w3)))))))
    qLt E62 (qOfNat 61)) ∧
  (qLt (qAdd (qMul (mkQ 7 240) (qAdd (qOfNat 1) (qMul (qOfNat 27) (mkQ 5 9)))) (mkQ 112 480))
       (qOfNat 1)) ∧
  -- Window 7: [120, 168] exact inequality
  (let Y120 := qOfNat 5; let C59 := mkQ 5 9
   qLt (qAdd (qOfNat 16)
         (qAdd (qMul C59 (qAdd (qSub (qOfNat 189) (qMul (qOfNat 27) Y120))
                               (qMul (mkQ 9 7) (qMul Y120 Y120))))
               (qOfNat 48)))
       (qOfNat 119)) ∧
  -- Window 8: [168, ∞) trivial bound (|PSL_2(7) \ {1}| = 167 ≤ P - 1)
  (∀ P : QRat, qLe (qOfNat 168) P → qLe (qOfNat 167) (qSub P (qOfNat 1)))

/-! ## Part 4: Theorems C, D & E — Alternating & Symmetric Group Exact Algebraic Cores -/

/-- Exact backward finite difference `∇^k arr (b) = ∑_{j=0}^k (-1)^j C(k, j) arr(b - j)`. -/
def nablaInt (arr : Nat → Int) (k b : Nat) : Int :=
  sumInt ((List.range (k + 1)).map fun j =>
    (if j % 2 == 0 then (1 : Int) else -1) * (choose k j : Int) * arr (b - j))

/-- Scaled Pieri operator `l * (L arr)(b) = (l - b) arr(b) + b arr(b - 1)` (exact integers!). -/
def lOpScaled (l : Nat) (arr : Nat → Int) (b : Nat) : Int :=
  (if b < l then ((l - b : Nat) : Int) * arr b else 0) +
  (if b > 0 then (b : Int) * arr (b - 1) else 0)

/-- Hook-length dimension `f^λ` of a partition `λ`. -/
def conjPart (lam : List Nat) : List Nat :=
  let pos := lam.filter (fun x => x > 0)
  match pos with
  | [] => []
  | a :: _ => (List.range a).map fun j0 => pos.countP (fun r => r ≥ j0 + 1)

def hookDim (lam : List Nat) : Nat :=
  let pos := lam.filter (fun x => x > 0)
  let n := sumNat pos
  let c := conjPart pos
  let hookProd :=
    prodNat (pos.mapIdx fun i r =>
      prodNat ((List.range r).map fun j => (r - j) + (c.getD j 0 - i) - 1))
  fact n / hookProd

/-- Remove all horizontal `v`-strips from a partition `λ`. -/
def removeHStrips (lam : List Nat) (v : Nat) : List (List Nat) :=
  let pos := lam.filter (fun x => x > 0)
  let k := pos.length
  let rec go : Nat → Nat → Nat → List Nat → List (List Nat)
    | 0, _, rem, cur =>
      if rem == 0 then [cur.filter (fun x => x > 0)] else []
    | remI + 1, i, rem, cur =>
      let hi := pos.getD i 0
      let lo := if i + 1 < k then pos.getD (i + 1) 0 else 0
      (List.range (hi - lo + 1)).flatMap fun off =>
        let val := lo + off
        let d := hi - val
        if d ≤ rem then go remI (i + 1) (rem - d) (cur ++ [val]) else []
  go k 0 v []

def removeVStrips (lam : List Nat) (u : Nat) : List (List Nat) :=
  (removeHStrips (conjPart lam) u).map conjPart

/-- Exact algebraic number ring `ℤ[√2, i]` represented as `(a + b√2) + i(c + d√2)` (zero floats!). -/
structure ZSqrt2I where
  a : Int
  b : Int
  c : Int
  d : Int
deriving Repr, DecidableEq

def z2iZero : ZSqrt2I := ⟨0, 0, 0, 0⟩
def z2iOne : ZSqrt2I := ⟨1, 0, 0, 0⟩
def z2iOfInt (n : Int) : ZSqrt2I := ⟨n, 0, 0, 0⟩

def z2iAdd (x y : ZSqrt2I) : ZSqrt2I :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def z2iMul (x y : ZSqrt2I) : ZSqrt2I :=
  let reA := x.a * y.a + 2 * x.b * y.b - (x.c * y.c + 2 * x.d * y.d)
  let reB := x.a * y.b + x.b * y.a - (x.c * y.d + x.d * y.c)
  let imC := x.a * y.c + 2 * x.b * y.d + x.c * y.a + 2 * x.d * y.b
  let imD := x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a
  ⟨reA, reB, imC, imD⟩

def z2iPow (x : ZSqrt2I) : Nat → ZSqrt2I
  | 0 => z2iOne
  | k + 1 => z2iMul x (z2iPow x k)

def z2iSum : List ZSqrt2I → ZSqrt2I
  | [] => z2iZero
  | x :: xs => z2iAdd x (z2iSum xs)

/-- Exact 8th root of unity `ζ_8^j = e^{2π i j / 8}` scaled by `2` in `ℤ[√2, i]`:
`2 ζ_8^0 = 2`, `2 ζ_8^1 = √2 + i√2`, `2 ζ_8^2 = 2i`, etc.
Thus `z_j = 2 ζ_8^j` is ALREADY exact in `ℤ[√2, i]`, and `16 w_j = 2 + 2 cos(2π j/8)` is exact in `ℤ[√2]`! -/
def cardioidZ (j : Nat) : ZSqrt2I :=
  match j % 8 with
  | 0 => ⟨2, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 1⟩
  | 2 => ⟨0, 0, 2, 0⟩
  | 3 => ⟨0, -1, 0, 1⟩
  | 4 => ⟨-2, 0, 0, 0⟩
  | 5 => ⟨0, -1, 0, -1⟩
  | 6 => ⟨0, 0, -2, 0⟩
  | _ => ⟨0, 1, 0, -1⟩

/-- Scaled cardioid weight `16 * w_j = 2 + 2 cos(2π j / 8) ∈ ℤ[√2, i]`. -/
def cardioidW16 (j : Nat) : ZSqrt2I :=
  match j % 8 with
  | 0 => ⟨4, 0, 0, 0⟩
  | 1 => ⟨2, 1, 0, 0⟩
  | 2 => ⟨2, 0, 0, 0⟩
  | 3 => ⟨2, -1, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0⟩
  | 5 => ⟨2, -1, 0, 0⟩
  | 6 => ⟨2, 0, 0, 0⟩
  | _ => ⟨2, 1, 0, 0⟩

/-- Exact `k`-th cardioid moment multiplied by `16`: `∑_{j=0}^7 (16 w_j) z_j^k`. -/
def cardioidMoment16 (k : Nat) : ZSqrt2I :=
  z2iSum ((List.range 8).map fun j => z2iMul (cardioidW16 j) (z2iPow (cardioidZ j) k))

/-- Top-level Theorems C, D & E algebraic specification:
(1) UNIVERSAL falling-factorial Pieri identity & telescoping for ALL `l ≥ 1`, `k < l`, `b ≤ l`,
    and ALL `y, g : Nat → Int` (Theorem C, Eqs. (eq:pieri-average)–(eq:inverse-telescope));
(2) Exact surrounding-hook Jacobi–Trudi identity & strip weight-ratio bounds (Theorem D,
    Eqs. (eq:surround-hook)–(eq:strip-weight)) for `(3,2,1)`, `(3,3,3)`, `(4,3,2,1)`, `(5,3,3,1,1)`;
(3) Exact zero-float cardioid 8-point moment identities in `ℤ[√2, i]` (`k = 0..6`) AND
    universal symbolic exactness of the 4×4 `(2,2)` cycle sieve over ANY zero-diagonal matrix;
(4) UNIVERSAL two-column dimension ratio identity for ALL `n, k` (`1 ≤ k ≤ n/2`) + exact
    `hookDim` & row-peeling prefactor identities (Theorem E). -/
def AlternatingSymmetricCoreStatement : Prop :=
  -- (1) Universal falling-factorial Pieri annihilation & telescoping (ALL l ≥ 1)
  (∀ (l : Nat) (y : Nat → Int), l ≥ 1 →
    nablaInt (lOpScaled l y) l l = 0) ∧
  (∀ (l k b : Nat) (g : Nat → Int), l ≥ 1 → k < l → b ≤ l →
    let u (m : Nat) : Int := if m ≥ k then fallInt (m : Int) k * nablaInt g k m else 0
    lOpScaled l u b =
      ((l - k : Nat) : Int) * (if b ≥ k then fallInt (b : Int) k * nablaInt g k b else 0) -
      (if b ≥ k + 1 then fallInt (b : Int) (k + 1) * nablaInt g (k + 1) b else 0)) ∧
  -- (2) Surrounding-hook Jacobi–Trudi identity & strip weight-ratio bounds
  (∀ lam ∈ [[3, 2, 1], [3, 3, 3], [4, 3, 2, 1], [5, 3, 3, 1, 1]],
    let n := sumNat lam
    let p := lam.getD 0 0 - 1
    let q1 := lam.length - 1
    let tau := (lam.drop 1).filterMap (fun r => if r > 1 then some (r - 1) else none)
    let t := sumNat tau
    let h1 := p + q1 + 1
    let lead := qMul (mkQ (hookDim ((p + 1) :: List.replicate q1 1) : Int) (fact h1))
                     (mkQ (hookDim tau : Int) (fact t))
    let rhs :=
      qSum ((List.range (t + 1)).flatMap fun v =>
        let mus := removeHStrips tau v
        (List.range (t - v + 1)).map fun u =>
          let sgn : Int := if (u + v) % 2 == 0 then 1 else -1
          let absUV := qSum (mus.flatMap fun mu =>
            (removeVStrips mu u).map fun nu =>
              let hk := (p + u + 1) :: List.replicate (q1 + v) 1
              qMul (mkQ (hookDim hk : Int) (fact (sumNat hk)))
                   (mkQ (hookDim nu : Int) (fact (sumNat nu))))
          qMul (qOfInt sgn) absUV)
    qEq (mkQ (hookDim lam : Int) (fact n)) rhs ∧
    ∀ v : Nat, v ≤ t → ∀ u : Nat, u ≤ t - v →
      let mus := removeHStrips tau v
      let absUV := qSum (mus.flatMap fun mu =>
        (removeVStrips mu u).map fun nu =>
          let hk := (p + u + 1) :: List.replicate (q1 + v) 1
          qMul (mkQ (hookDim hk : Int) (fact (sumNat hk)))
               (mkQ (hookDim nu : Int) (fact (sumNat nu))))
      let k := u + v
      let bnd := qMul (mkQ (h1 : Int) (h1 + k))
        (qMul (mkQ (fact p : Int) (fact (p + u)))
          (qMul (mkQ (fact p : Int) (fact (p + v)))
                (qOfInt (fallInt (t : Int) k))))
      qLe absUV (qMul lead bnd)) ∧
  -- (3) Exact zero-float cardioid 8-point moments in ℤ[√2, i] & universal 4×4 symbolic cycle sieve
  (cardioidMoment16 0 = z2iOfInt 16 ∧
   cardioidMoment16 1 = z2iOfInt 16 ∧
   cardioidMoment16 2 = z2iZero ∧
   cardioidMoment16 3 = z2iZero ∧
   cardioidMoment16 4 = z2iZero ∧
   cardioidMoment16 5 = z2iZero ∧
   cardioidMoment16 6 = z2iZero) ∧
  (∀ E : Fin 4 → Fin 4 → Int, (∀ i : Fin 4, E i i = 0) →
    -- Exact expectation over all 8^4 cardioid points (scaled by 16^4 * 8 = 524288):
    -- E[tr((ZE)^2)^2] / 8 = E01*E10*E23*E32 + E02*E20*E13*E31 + E03*E30*E12*E21
    ∀ (e01 e10 e02 e20 e03 e30 e12 e21 e13 e31 e23 e32 : Int),
      e01 = E 0 1 → e10 = E 1 0 → e02 = E 0 2 → e20 = E 2 0 →
      e03 = E 0 3 → e30 = E 3 0 → e12 = E 1 2 → e21 = E 2 1 →
      e13 = E 1 3 → e31 = E 3 1 → e23 = E 2 3 → e32 = E 3 2 →
      -- Coefficient of every monomial z_0^{d0} z_1^{d1} z_2^{d2} z_3^{d3} in tr((ZE)^2)^2
      -- multiplied by cardioid moments M(d0)*M(d1)*M(d2)*M(d3) equals 8 * (sum of 3 perfect matchings):
      (let p01 := e01 * e10; let p02 := e02 * e20; let p03 := e03 * e30
       let p12 := e12 * e21; let p13 := e13 * e31; let p23 := e23 * e32
       let tr2 (z0 z1 z2 z3 : ZSqrt2I) : ZSqrt2I :=
         z2iMul (z2iOfInt 2)
           (z2iSum [z2iMul (z2iOfInt p01) (z2iMul z0 z1),
                    z2iMul (z2iOfInt p02) (z2iMul z0 z2),
                    z2iMul (z2iOfInt p03) (z2iMul z0 z3),
                    z2iMul (z2iOfInt p12) (z2iMul z1 z2),
                    z2iMul (z2iOfInt p13) (z2iMul z1 z3),
                    z2iMul (z2iOfInt p23) (z2iMul z2 z3)])
       -- Exact bilinear expectation using exact cardioid moments (16^4 scale):
       -- Since tr((ZE)^2) = 2 * ∑_{i<j} (E_{ij} E_{ji}) z_i z_j, squaring gives
       -- 4 * ∑ (E_{ij}E_{ji})^2 z_i^2 z_j^2 (killed by M_2 = 0!)
       -- + 8 * ∑_{i,j,k distinct} (E_{ij}E_{ji})(E_{ik}E_{ki}) z_i^2 z_j z_k (killed by M_2 = 0!)
       -- + 8 * (p01*p23 + p02*p13 + p03*p12) z_0 z_1 z_2 z_3 (preserved by M_1^4 = 1!)
       ∀ z0 z1 z2 z3 : ZSqrt2I,
         z2iMul (tr2 z0 z1 z2 z3) (tr2 z0 z1 z2 z3) =
           z2iAdd
             (z2iMul (z2iOfInt 8)
               (z2iMul (z2iOfInt (p01 * p23 + p02 * p13 + p03 * p12))
                       (z2iMul z0 (z2iMul z1 (z2iMul z2 z3)))))
             (z2iSum
               [z2iMul (z2iOfInt (4 * p01 * p01)) (z2iMul (z2iPow z0 2) (z2iPow z1 2)),
                z2iMul (z2iOfInt (4 * p02 * p02)) (z2iMul (z2iPow z0 2) (z2iPow z2 2)),
                z2iMul (z2iOfInt (4 * p03 * p03)) (z2iMul (z2iPow z0 2) (z2iPow z3 2)),
                z2iMul (z2iOfInt (4 * p12 * p12)) (z2iMul (z2iPow z1 2) (z2iPow z2 2)),
                z2iMul (z2iOfInt (4 * p13 * p13)) (z2iMul (z2iPow z1 2) (z2iPow z3 2)),
                z2iMul (z2iOfInt (4 * p23 * p23)) (z2iMul (z2iPow z2 2) (z2iPow z3 2)),
                z2iMul (z2iOfInt (8 * p01 * p02)) (z2iMul (z2iPow z0 2) (z2iMul z1 z2)),
                z2iMul (z2iOfInt (8 * p01 * p03)) (z2iMul (z2iPow z0 2) (z2iMul z1 z3)),
                z2iMul (z2iOfInt (8 * p02 * p03)) (z2iMul (z2iPow z0 2) (z2iMul z2 z3)),
                z2iMul (z2iOfInt (8 * p01 * p12)) (z2iMul (z2iPow z1 2) (z2iMul z0 z2)),
                z2iMul (z2iOfInt (8 * p01 * p13)) (z2iMul (z2iPow z1 2) (z2iMul z0 z3)),
                z2iMul (z2iOfInt (8 * p12 * p13)) (z2iMul (z2iPow z1 2) (z2iMul z2 z3)),
                z2iMul (z2iOfInt (8 * p02 * p12)) (z2iMul (z2iPow z2 2) (z2iMul z0 z1)),
                z2iMul (z2iOfInt (8 * p02 * p23)) (z2iMul (z2iPow z2 2) (z2iMul z0 z3)),
                z2iMul (z2iOfInt (8 * p12 * p23)) (z2iMul (z2iPow z2 2) (z2iMul z1 z3)),
                z2iMul (z2iOfInt (8 * p03 * p13)) (z2iMul (z2iPow z3 2) (z2iMul z0 z1)),
                z2iMul (z2iOfInt (8 * p03 * p23)) (z2iMul (z2iPow z3 2) (z2iMul z0 z2)),
                z2iMul (z2iOfInt (8 * p13 * p23)) (z2iMul (z2iPow z3 2) (z2iMul z1 z2))]))) ∧
  -- (4) Universal two-column dimension ratio identity & row-peeling identities (Theorem E)
  (∀ n k : Nat, 1 ≤ k → 2 * k ≤ n →
    choose n (k - 1) * (n - 2 * k + 1) = k * (choose n k - choose n (k - 1))) ∧
  (∀ n ∈ [6, 7, 8, 9], ∀ k : Nat, 1 ≤ k → 2 * k ≤ n →
    hookDim (List.replicate k 2 ++ List.replicate (n - 2 * k) 1) =
      choose n k - choose n (k - 1)) ∧
  (∀ xi ∈ [[5, 3, 2, 1], [6, 4, 4, 2, 1], [4, 3, 3, 3]],
    let m := sumNat xi
    let h := xi.getD 0 0
    let tau := xi.drop 1
    let tc := (List.range h).map fun j0 => tau.countP (fun r => r ≥ j0 + 1)
    let lhs := mkQ ((choose m h * hookDim tau) : Int) (hookDim xi)
    let rhs := qProd ((List.range h).map fun j0 =>
      qAdd (qOfNat 1) (mkQ (tc.getD j0 0 : Int) (h - j0)))
    qEq lhs rhs)

/-- Combined Main Specification for Lieb Permanental Dominance (Paper 1). -/
def MainLiebP1Statement : Prop :=
  PrimitiveTheoremACoreStatement ∧
  S7SubgroupsAndF42Statement ∧
  PSL27AllWindowsStatement ∧
  AlternatingSymmetricCoreStatement

end LiebP1.SpecGate
