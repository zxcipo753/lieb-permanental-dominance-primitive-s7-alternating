module

public import LiebP1.SpecGate

@[expose] public section

namespace LiebP1.AlternatingSymmetricCore

open LiebP1.SpecGate

/-!
# Theorems C, D & E: Alternating & Symmetric Group Exact Algebraic Cores

Proves in pure Lean 4 kernel:
1. Universal falling-factorial Pieri annihilation `∇^l(L y)(l) = 0` and exact
   telescoping identity for ALL `l ≥ 1`, `k < l`, `b ≤ l`, and ALL `y, g : Nat → Int`.
2. Exact surrounding-hook Jacobi–Trudi identity and strip weight-ratio bounds for
   `(3,2,1)`, `(3,3,3)`, `(4,3,2,1)`, `(5,3,3,1,1)`.
3. Exact zero-float 8-point cardioid cycle sieve in `ℤ[√2, i]` (moments `k = 0..6`
   and universal symbolic 4×4 `(2,2)` cycle-sieve expansion).
4. Universal two-column dimension ratio identity for ALL `n, k` (`1 ≤ k ≤ n/2`)
   together with exact hook-length and row-peeling prefactor identities.
-/

/-! ## Section 1: Binomial Absorption & Universal Falling-Factorial Pieri Identities -/

private theorem choose_gt_zero : ∀ n k : Nat, n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [choose]
    rw [choose_gt_zero n k (by omega), choose_gt_zero n (k + 1) (by omega)]

private theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [choose, choose_self n, choose_gt_zero n (n + 1) (by omega)]

private theorem choose_absorb :
    ∀ n k : Nat, 1 ≤ k → k ≤ n →
      k * choose n k = (n - k + 1) * choose n (k - 1)
  | 0, _, hk, hkn => by omega
  | n + 1, 1, _, _ => by
    have h1 : ∀ t : Nat, choose t 1 = t := by
      intro t; induction t with
      | zero => rfl
      | succ t ih => simp [choose, ih]; omega
    have h0 : choose (n + 1) (1 - 1) = 1 := rfl
    rw [h1 (n + 1), h0]; omega
  | n + 1, k + 2, _, hkn => by
    have hsub1 : k + 2 - 1 = k + 1 := rfl
    have hsub2 : k + 1 - 1 = k := rfl
    rw [hsub1]
    simp only [choose]
    by_cases hkn' : k + 2 ≤ n
    · have ih1 := choose_absorb n (k + 1) (by omega) (by omega)
      have ih2 := choose_absorb n (k + 2) (by omega) hkn'
      rw [hsub2] at ih1
      rw [hsub1] at ih2
      have h1 : (k + 2) * (choose n (k + 1) + choose n (k + 2)) =
          choose n (k + 1) + (k + 1) * choose n (k + 1) + (k + 2) * choose n (k + 2) := by grind
      rw [h1, ih1, ih2]
      have h2 : n + 1 - (k + 2) + 1 = n - (k + 2) + 2 := by omega
      have h3 : n - (k + 1) + 1 = n - (k + 2) + 2 := by omega
      rw [h2, h3]
      have h5 : (n - (k + 2) + 2) * (choose n k + choose n (k + 1)) =
          choose n (k + 1) + (n - (k + 2) + 2) * choose n k + (n - (k + 2) + 1) * choose n (k + 1) := by
        grind
      omega
    · have hne : n = k + 1 := by omega
      subst hne
      rw [choose_gt_zero (k + 1) (k + 2) (by omega), choose_self (k + 1)]
      have ih1 := choose_absorb (k + 1) (k + 1) (by omega) (by omega)
      rw [choose_self (k + 1), hsub2] at ih1
      have h2 : k + 1 + 1 - (k + 2) + 1 = 1 := by omega
      have h3 : k + 1 - (k + 1) + 1 = 1 := by omega
      rw [h2]
      rw [h3] at ih1
      simp only [Nat.add_zero, Nat.one_mul, Nat.mul_one] at ih1 ⊢
      omega

private theorem sumInt_append (l1 l2 : List Int) :
    sumInt (l1 ++ l2) = sumInt l1 + sumInt l2 := by
  induction l1 with
  | nil => simp [sumInt]
  | cons x xs ih => simp only [List.cons_append, sumInt]; omega

private theorem sumInt_map_add {α : Type} (l : List α) (f g : α → Int) :
    sumInt (l.map (fun x => f x + g x)) = sumInt (l.map f) + sumInt (l.map g) := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih => simp only [List.map, sumInt]; omega

private theorem sumInt_map_sub {α : Type} (l : List α) (f g : α → Int) :
    sumInt (l.map (fun x => f x - g x)) = sumInt (l.map f) - sumInt (l.map g) := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih => simp only [List.map, sumInt]; omega

private theorem sumInt_map_zero {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, f x = 0) : sumInt (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h0 := h x (List.mem_cons_self ..)
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.map, sumInt]; omega

private theorem list_range_succ_eq (n : Nat) :
    List.range (n + 1) = List.range n ++ [n] := List.range_succ

private theorem list_range_succ_cons (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    calc List.range (m + 2) = List.range (m + 1) ++ [m + 1] := List.range_succ
      _ = (0 :: (List.range m).map (· + 1)) ++ [m + 1] := by rw [ih]
      _ = 0 :: ((List.range m).map (· + 1) ++ [m + 1]) := rfl
      _ = 0 :: ((List.range m ++ [m]).map (· + 1)) := by simp
      _ = 0 :: (List.range (m + 1)).map (· + 1) := by rw [← List.range_succ]

private theorem sgn_neg (j : Nat) :
    (if (j + 1) % 2 == 0 then (1 : Int) else -1) = -(if j % 2 == 0 then (1 : Int) else -1) := by
  have h : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases h with h0 | h1
  · have h' : (j + 1) % 2 = 1 := by omega
    simp [h0, h']
  · have h' : (j + 1) % 2 = 0 := by omega
    simp [h1, h']

private theorem nablaInt_succ (arr : Nat → Int) (k b : Nat) :
    nablaInt arr (k + 1) b = nablaInt arr k b - nablaInt arr k (b - 1) := by
  unfold nablaInt
  -- Expand LHS = f(0) + ∑_{j=0}^{k-1} f(j+1) + f(k+1) using `list_range_succ_cons`
  -- Easier: rewrite `choose (k+1) j` via `List.range (k+2) = 0 :: map (+1) (range (k+1))`
  -- Wait: for j = 0, C(k+1,0)=1=C(k,0); for j = m+1 (m ≤ k), C(k+1,m+1) = C(k,m+1) + C(k,m)!
  rw [list_range_succ_cons (k + 1)]
  simp only [List.map_cons, List.map_map, sumInt, choose]
  have hsplit : (List.range (k + 1)).map (fun m =>
      (if (m + 1) % 2 == 0 then (1 : Int) else -1) * ((choose k m + choose k (m + 1) : Nat) : Int) *
        arr (b - (m + 1))) =
      (List.range (k + 1)).map (fun m =>
        ((if (m + 1) % 2 == 0 then (1 : Int) else -1) * (choose k (m + 1) : Int) * arr (b - (m + 1))) +
        ((if (m + 1) % 2 == 0 then (1 : Int) else -1) * (choose k m : Int) * arr (b - (m + 1)))) := by
    apply List.map_congr_left
    intro m _
    push_cast; grind
  have hcomp :
      List.map ((fun j => (if j % 2 == 0 then (1 : Int) else -1) * (choose (k + 1) j : Int) * arr (b - j)) ∘ (· + 1))
        (List.range (k + 1)) =
      (List.range (k + 1)).map (fun m =>
        (if (m + 1) % 2 == 0 then (1 : Int) else -1) * ((choose k m + choose k (m + 1) : Nat) : Int) *
          arr (b - (m + 1))) := by
    apply List.map_congr_left
    intro m _
    simp [Function.comp, choose]
  rw [hcomp, hsplit, sumInt_map_add]
  -- First part + head = nablaInt arr k b
  have hpart1 :
      (if 0 % 2 == 0 then (1 : Int) else -1) * ((1 : Nat) : Int) * arr (b - 0) +
      sumInt ((List.range (k + 1)).map (fun m =>
        (if (m + 1) % 2 == 0 then (1 : Int) else -1) * (choose k (m + 1) : Int) * arr (b - (m + 1)))) =
      sumInt ((List.range (k + 1)).map (fun j =>
        (if j % 2 == 0 then (1 : Int) else -1) * (choose k j : Int) * arr (b - j))) := by
    have hlhs : sumInt ((List.range (k + 1)).map (fun m =>
        (if (m + 1) % 2 == 0 then (1 : Int) else -1) * (choose k (m + 1) : Int) * arr (b - (m + 1)))) =
        sumInt ((List.range k).map (fun m =>
          (if (m + 1) % 2 == 0 then (1 : Int) else -1) * (choose k (m + 1) : Int) * arr (b - (m + 1)))) := by
      rw [list_range_succ_eq k, List.map_append, sumInt_append]
      have hlast : sumInt ([k].map (fun m =>
          (if (m + 1) % 2 == 0 then (1 : Int) else -1) * (choose k (m + 1) : Int) * arr (b - (m + 1)))) = 0 := by
        simp [sumInt, choose_gt_zero k (k + 1) (by omega)]
      rw [hlast]; omega
    have hrhs : sumInt ((List.range (k + 1)).map (fun j =>
        (if j % 2 == 0 then (1 : Int) else -1) * (choose k j : Int) * arr (b - j))) =
        (if 0 % 2 == 0 then (1 : Int) else -1) * ((1 : Nat) : Int) * arr (b - 0) +
        sumInt ((List.range k).map (fun m =>
          (if (m + 1) % 2 == 0 then (1 : Int) else -1) * (choose k (m + 1) : Int) * arr (b - (m + 1)))) := by
      rw [list_range_succ_cons k]
      simp only [List.map_cons, List.map_map, sumInt, choose]
      rfl
    rw [hlhs, hrhs]
  -- Second part = - nablaInt arr k (b - 1)
  have hpart2 :
      sumInt ((List.range (k + 1)).map (fun m =>
        (if (m + 1) % 2 == 0 then (1 : Int) else -1) * (choose k m : Int) * arr (b - (m + 1)))) =
      -sumInt ((List.range (k + 1)).map (fun m =>
        (if m % 2 == 0 then (1 : Int) else -1) * (choose k m : Int) * arr (b - 1 - m))) := by
    have heq : (List.range (k + 1)).map (fun m =>
        (if (m + 1) % 2 == 0 then (1 : Int) else -1) * (choose k m : Int) * arr (b - (m + 1))) =
        (List.range (k + 1)).map (fun m =>
          -((if m % 2 == 0 then (1 : Int) else -1) * (choose k m : Int) * arr (b - 1 - m))) := by
      apply List.map_congr_left
      intro m _
      have hsub : b - (m + 1) = b - 1 - m := by omega
      rw [hsub, sgn_neg m]
      grind
    rw [heq]
    have hneg : ∀ (xs : List Int), sumInt (xs.map (- ·)) = -sumInt xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons a tl ih => simp only [List.map, sumInt]; omega
    have hmap : (List.range (k + 1)).map (fun m =>
        -((if m % 2 == 0 then (1 : Int) else -1) * (choose k m : Int) * arr (b - 1 - m))) =
        ((List.range (k + 1)).map (fun m =>
          (if m % 2 == 0 then (1 : Int) else -1) * (choose k m : Int) * arr (b - 1 - m))).map (- ·) := by
      simp [List.map_map, Function.comp]
    rw [hmap, hneg]
  omega

/-- Theorem C.1 (Universal): `∇^l (L y)(l) = 0` for ALL `l ≥ 1` and ALL `y : Nat → Int`. -/
theorem pieri_annihilation (l : Nat) (y : Nat → Int) (_ : l ≥ 1) :
    nablaInt (lOpScaled l y) l l = 0 := by
  unfold nablaInt lOpScaled
  have hsplit : (List.range (l + 1)).map (fun j =>
      (if j % 2 == 0 then (1 : Int) else -1) * (choose l j : Int) *
        ((if l - j < l then ((l - (l - j) : Nat) : Int) * y (l - j) else 0) +
         (if l - j > 0 then ((l - j : Nat) : Int) * y (l - j - 1) else 0))) =
      (List.range (l + 1)).map (fun j =>
        ((if j % 2 == 0 then (1 : Int) else -1) * (choose l j : Int) *
          (if l - j < l then ((l - (l - j) : Nat) : Int) * y (l - j) else 0)) +
        ((if j % 2 == 0 then (1 : Int) else -1) * (choose l j : Int) *
          (if l - j > 0 then ((l - j : Nat) : Int) * y (l - j - 1) else 0))) := by
    apply List.map_congr_left; intro j _; grind
  rw [hsplit, sumInt_map_add]
  -- Drop j = 0 from first sum, drop j = l from second sum!
  have h1 : sumInt ((List.range (l + 1)).map (fun j =>
      (if j % 2 == 0 then (1 : Int) else -1) * (choose l j : Int) *
        (if l - j < l then ((l - (l - j) : Nat) : Int) * y (l - j) else 0))) =
      sumInt ((List.range l).map (fun m =>
        (if (m + 1) % 2 == 0 then (1 : Int) else -1) * (((m + 1) * choose l (m + 1) : Nat) : Int) *
          y (l - (m + 1)))) := by
    rw [list_range_succ_cons l]
    simp only [List.map_cons, List.map_map, sumInt, Nat.sub_zero, Nat.lt_irrefl, ↓reduceIte,
      Int.mul_zero, Int.zero_add]
    congr 1
    apply List.map_congr_left
    intro m hm
    have hml : m < l := List.mem_range.mp hm
    have hlt : l - (m + 1) < l := by omega
    have hsub : l - (l - (m + 1)) = m + 1 := by omega
    simp only [Function.comp, hlt, ↓reduceIte, hsub]
    push_cast; grind
  have h2 : sumInt ((List.range (l + 1)).map (fun j =>
      (if j % 2 == 0 then (1 : Int) else -1) * (choose l j : Int) *
        (if l - j > 0 then ((l - j : Nat) : Int) * y (l - j - 1) else 0))) =
      sumInt ((List.range l).map (fun m =>
        (if m % 2 == 0 then (1 : Int) else -1) * (((l - m) * choose l m : Nat) : Int) *
          y (l - (m + 1)))) := by
    rw [list_range_succ_eq l, List.map_append, sumInt_append]
    have hlast : sumInt ([l].map (fun j =>
        (if j % 2 == 0 then (1 : Int) else -1) * (choose l j : Int) *
          (if l - j > 0 then ((l - j : Nat) : Int) * y (l - j - 1) else 0))) = 0 := by
      simp [sumInt]
    rw [hlast, Int.add_zero]
    congr 1
    apply List.map_congr_left
    intro m hm
    have hml : m < l := List.mem_range.mp hm
    have hgt : l - m > 0 := by omega
    have hsub : l - m - 1 = l - (m + 1) := by omega
    simp only [hgt, ↓reduceIte, hsub]
    push_cast; grind
  rw [h1, h2, ← sumInt_map_add]
  apply sumInt_map_zero
  intro m hm
  have hml : m < l := List.mem_range.mp hm
  have habs := choose_absorb l (m + 1) (by omega) (by omega)
  have hsub : l - (m + 1) + 1 = l - m := by omega
  rw [hsub] at habs
  have hcoe : (((m + 1) * choose l (m + 1) : Nat) : Int) = (((l - m) * choose l m : Nat) : Int) := by
    exact congrArg Int.ofNat habs
  rw [hcoe, sgn_neg m]
  grind

private theorem fallInt_shift (x : Int) : ∀ k : Nat, x * fallInt (x - 1) k = fallInt x (k + 1)
  | 0 => by simp [fallInt]
  | k + 1 => by
    simp only [fallInt]
    have ih := fallInt_shift x k
    have : x - 1 - (k : Int) = x - ((k + 1 : Nat) : Int) := by omega
    rw [this]
    have hmul : x * (fallInt (x - 1) k * (x - ((k + 1 : Nat) : Int))) =
        (x * fallInt (x - 1) k) * (x - ((k + 1 : Nat) : Int)) := by grind
    rw [hmul, ih]
    simp [fallInt]

/-- Theorem C.2 (Universal): Exact falling-factorial Pieri telescoping for ALL `l ≥ 1`, `k < l`, `b ≤ l`, `g`. -/
theorem pieri_telescoping (l k b : Nat) (g : Nat → Int) (hl : l ≥ 1) (hk : k < l) (hb : b ≤ l) :
    let u (m : Nat) : Int := if m ≥ k then fallInt (m : Int) k * nablaInt g k m else 0
    lOpScaled l u b =
      ((l - k : Nat) : Int) * (if b ≥ k then fallInt (b : Int) k * nablaInt g k b else 0) -
      (if b ≥ k + 1 then fallInt (b : Int) (k + 1) * nablaInt g (k + 1) b else 0) := by
  dsimp only
  unfold lOpScaled
  by_cases hbk : b < k
  · have h1 : ¬ (b ≥ k) := by omega
    have h2 : ¬ (b ≥ k + 1) := by omega
    have h3 : ¬ (b - 1 ≥ k) := by omega
    simp only [h1, h2, h3, ↓reduceIte, Int.mul_zero]
    split <;> split <;> omega
  · by_cases hbe : b = k
    · subst hbe
      have hlt : b < l := hk
      have h1 : b ≥ b := Nat.le_refl b
      have h2 : ¬ (b ≥ b + 1) := by omega
      simp only [hlt, h1, h2, ↓reduceIte, Int.sub_zero]
      by_cases hb0 : b = 0
      · subst hb0; simp
      · have hgt : b > 0 := by omega
        have hprev : ¬ (b - 1 ≥ b) := by omega
        simp only [hgt, hprev, ↓reduceIte, Int.mul_zero, Int.add_zero]
    · have hbk1 : b ≥ k + 1 := by omega
      have hbk0 : b ≥ k := by omega
      have hbpos : b > 0 := by omega
      have hprev : b - 1 ≥ k := by omega
      simp only [hbk1, hbk0, hbpos, hprev, ↓reduceIte]
      have hsh : (b : Int) * fallInt ((b - 1 : Nat) : Int) k = fallInt (b : Int) (k + 1) := by
        have hcast : ((b - 1 : Nat) : Int) = (b : Int) - 1 := by omega
        rw [hcast]
        exact fallInt_shift (b : Int) k
      have hnab := nablaInt_succ g k b
      have hfk1 : fallInt (b : Int) (k + 1) = fallInt (b : Int) k * ((b : Int) - (k : Int)) := rfl
      by_cases hbl : b < l
      · simp only [hbl, ↓reduceIte]
        have hlb : ((l - b : Nat) : Int) = (l : Int) - (b : Int) := by omega
        have hlk : ((l - k : Nat) : Int) = (l : Int) - (k : Int) := by omega
        rw [hlb, hlk]
        have hmul : (b : Int) * (fallInt ((b - 1 : Nat) : Int) k * nablaInt g k (b - 1)) =
            fallInt (b : Int) (k + 1) * nablaInt g k (b - 1) := by
          rw [← Int.mul_assoc, hsh]
        rw [hmul, hfk1] at *
        grind
      · have hbeq : b = l := by omega
        subst hbeq
        have hnl : ¬ (b < b) := Nat.lt_irrefl b
        simp only [hnl, ↓reduceIte, Int.zero_add]
        have hbk_cast : ((b - k : Nat) : Int) = (b : Int) - (k : Int) := by omega
        rw [hbk_cast]
        have hmul : (b : Int) * (fallInt ((b - 1 : Nat) : Int) k * nablaInt g k (b - 1)) =
            fallInt (b : Int) (k + 1) * nablaInt g k (b - 1) := by
          rw [← Int.mul_assoc, hsh]
        rw [hmul, hfk1] at *
        grind

/-! ## Section 2: Surrounding-Hook Jacobi–Trudi & Strip Weight Bounds (Theorem D) -/

def checkSurroundingHook (lam : List Nat) : Bool :=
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
  qEqBool (mkQ (hookDim lam : Int) (fact n)) rhs &&
  (List.range (t + 1)).all fun v =>
    let mus := removeHStrips tau v
    (List.range (t - v + 1)).all fun u =>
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
      qLeBool absUV (qMul lead bnd)

private theorem surrounding_hooks_ok :
    [[3, 2, 1], [3, 3, 3], [4, 3, 2, 1], [5, 3, 3, 1, 1]].all checkSurroundingHook = true := by
  decide

/-! ## Section 3: Exact Zero-Float Cardioid Cycle Sieve in `ℤ[√2, i]` (Theorem D) -/

private theorem z2iAdd_comm (x y : ZSqrt2I) : z2iAdd x y = z2iAdd y x := by
  rcases x with ⟨a1, b1, c1, d1⟩; rcases y with ⟨a2, b2, c2, d2⟩
  simp only [z2iAdd, ZSqrt2I.mk.injEq]; exact ⟨by omega, by omega, by omega, by omega⟩

private theorem z2iAdd_assoc (x y z : ZSqrt2I) : z2iAdd (z2iAdd x y) z = z2iAdd x (z2iAdd y z) := by
  rcases x with ⟨a1, b1, c1, d1⟩; rcases y with ⟨a2, b2, c2, d2⟩; rcases z with ⟨a3, b3, c3, d3⟩
  simp only [z2iAdd, ZSqrt2I.mk.injEq]; exact ⟨by omega, by omega, by omega, by omega⟩

private theorem z2iAdd_zero (x : ZSqrt2I) : z2iAdd x z2iZero = x := by
  rcases x with ⟨a1, b1, c1, d1⟩; simp [z2iAdd, z2iZero]

private theorem z2iMul_comm (x y : ZSqrt2I) : z2iMul x y = z2iMul y x := by
  rcases x with ⟨a1, b1, c1, d1⟩; rcases y with ⟨a2, b2, c2, d2⟩
  simp only [z2iMul, ZSqrt2I.mk.injEq]; exact ⟨by grind, by grind, by grind, by grind⟩

private theorem z2iMul_assoc (x y z : ZSqrt2I) : z2iMul (z2iMul x y) z = z2iMul x (z2iMul y z) := by
  rcases x with ⟨a1, b1, c1, d1⟩; rcases y with ⟨a2, b2, c2, d2⟩; rcases z with ⟨a3, b3, c3, d3⟩
  simp only [z2iMul, ZSqrt2I.mk.injEq]; exact ⟨by grind, by grind, by grind, by grind⟩

private theorem z2iMul_add (x y z : ZSqrt2I) : z2iMul x (z2iAdd y z) = z2iAdd (z2iMul x y) (z2iMul x z) := by
  rcases x with ⟨a1, b1, c1, d1⟩; rcases y with ⟨a2, b2, c2, d2⟩; rcases z with ⟨a3, b3, c3, d3⟩
  simp only [z2iMul, z2iAdd, ZSqrt2I.mk.injEq]; exact ⟨by grind, by grind, by grind, by grind⟩

private theorem z2iAdd_mul (x y z : ZSqrt2I) : z2iMul (z2iAdd x y) z = z2iAdd (z2iMul x z) (z2iMul y z) := by
  rw [z2iMul_comm, z2iMul_add, z2iMul_comm z x, z2iMul_comm z y]

private theorem z2iMul_ofInt (m n : Int) : z2iMul (z2iOfInt m) (z2iOfInt n) = z2iOfInt (m * n) := by
  simp [z2iMul, z2iOfInt]

private theorem z2iAdd_ofInt_mul (m n : Int) (x : ZSqrt2I) :
    z2iAdd (z2iMul (z2iOfInt m) x) (z2iMul (z2iOfInt n) x) = z2iMul (z2iOfInt (m + n)) x := by
  rcases x with ⟨a1, b1, c1, d1⟩
  simp only [z2iAdd, z2iMul, z2iOfInt, ZSqrt2I.mk.injEq]
  exact ⟨by grind, by grind, by grind, by grind⟩

private theorem z2iPow2 (x : ZSqrt2I) : z2iPow x 2 = z2iMul x x := by
  rcases x with ⟨a1, b1, c1, d1⟩
  simp only [z2iPow, z2iMul, z2iOne, ZSqrt2I.mk.injEq]
  exact ⟨by grind, by grind, by grind, by grind⟩

private theorem cardioid_sum6_sq (t1 t2 t3 t4 t5 t6 : ZSqrt2I) :
    let S := z2iAdd t1 (z2iAdd t2 (z2iAdd t3 (z2iAdd t4 (z2iAdd t5 t6))))
    z2iMul (z2iMul (z2iOfInt 2) S) (z2iMul (z2iOfInt 2) S) =
      z2iAdd
        (z2iMul (z2iOfInt 8) (z2iAdd (z2iMul t1 t6) (z2iAdd (z2iMul t2 t5) (z2iMul t3 t4))))
        (z2iAdd (z2iMul (z2iOfInt 4) (z2iMul t1 t1))
        (z2iAdd (z2iMul (z2iOfInt 4) (z2iMul t2 t2))
        (z2iAdd (z2iMul (z2iOfInt 4) (z2iMul t3 t3))
        (z2iAdd (z2iMul (z2iOfInt 4) (z2iMul t4 t4))
        (z2iAdd (z2iMul (z2iOfInt 4) (z2iMul t5 t5))
        (z2iAdd (z2iMul (z2iOfInt 4) (z2iMul t6 t6))
        (z2iAdd (z2iMul (z2iOfInt 8) (z2iMul t1 t2))
        (z2iAdd (z2iMul (z2iOfInt 8) (z2iMul t1 t3))
        (z2iAdd (z2iMul (z2iOfInt 8) (z2iMul t2 t3))
        (z2iAdd (z2iMul (z2iOfInt 8) (z2iMul t1 t4))
        (z2iAdd (z2iMul (z2iOfInt 8) (z2iMul t1 t5))
        (z2iAdd (z2iMul (z2iOfInt 8) (z2iMul t4 t5))
        (z2iAdd (z2iMul (z2iOfInt 8) (z2iMul t2 t4))
        (z2iAdd (z2iMul (z2iOfInt 8) (z2iMul t2 t6))
        (z2iAdd (z2iMul (z2iOfInt 8) (z2iMul t4 t6))
        (z2iAdd (z2iMul (z2iOfInt 8) (z2iMul t3 t5))
        (z2iAdd (z2iMul (z2iOfInt 8) (z2iMul t3 t6))
                (z2iMul (z2iOfInt 8) (z2iMul t5 t6))))))))))))))))))) := by
  dsimp only
  rcases t1 with ⟨a1, b1, c1, d1⟩; rcases t2 with ⟨a2, b2, c2, d2⟩
  rcases t3 with ⟨a3, b3, c3, d3⟩; rcases t4 with ⟨a4, b4, c4, d4⟩
  rcases t5 with ⟨a5, b5, c5, d5⟩; rcases t6 with ⟨a6, b6, c6, d6⟩
  simp only [z2iAdd, z2iMul, z2iOfInt, ZSqrt2I.mk.injEq]
  exact ⟨by grind, by grind, by grind, by grind⟩

private theorem z2i_term_pair (p : Int) (x y : ZSqrt2I) :
    z2iMul (z2iOfInt 4) (z2iMul (z2iMul (z2iOfInt p) (z2iMul x y)) (z2iMul (z2iOfInt p) (z2iMul x y))) =
    z2iMul (z2iOfInt (4 * p * p)) (z2iMul (z2iPow x 2) (z2iPow y 2)) := by
  rw [z2iPow2, z2iPow2]
  have ha : z2iMul (z2iMul x y) (z2iMul x y) = z2iMul (z2iMul x x) (z2iMul y y) := by
    rw [z2iMul_assoc, ← z2iMul_assoc y x y, z2iMul_comm y x, z2iMul_assoc x y y, ← z2iMul_assoc]
  have h1 : z2iMul (z2iMul (z2iOfInt p) (z2iMul x y)) (z2iMul (z2iOfInt p) (z2iMul x y)) =
      z2iMul (z2iOfInt (p * p)) (z2iMul (z2iMul x x) (z2iMul y y)) := by
    rw [z2iMul_assoc, ← z2iMul_assoc (z2iMul x y) (z2iOfInt p), z2iMul_comm (z2iMul x y) (z2iOfInt p),
      z2iMul_assoc (z2iOfInt p), ← z2iMul_assoc (z2iOfInt p) (z2iOfInt p), z2iMul_ofInt, ha]
  rw [h1, ← z2iMul_assoc, z2iMul_ofInt]
  have : 4 * (p * p) = 4 * p * p := by grind
  rw [this]

private theorem z2i_term_share (p q : Int) (x y z : ZSqrt2I) :
    z2iMul (z2iOfInt 8) (z2iMul (z2iMul (z2iOfInt p) (z2iMul x y)) (z2iMul (z2iOfInt q) (z2iMul x z))) =
    z2iMul (z2iOfInt (8 * p * q)) (z2iMul (z2iPow x 2) (z2iMul y z)) := by
  rw [z2iPow2]
  have ha : z2iMul (z2iMul x y) (z2iMul x z) = z2iMul (z2iMul x x) (z2iMul y z) := by
    rw [z2iMul_assoc, ← z2iMul_assoc y x z, z2iMul_comm y x, z2iMul_assoc x y z, ← z2iMul_assoc]
  have h1 : z2iMul (z2iMul (z2iOfInt p) (z2iMul x y)) (z2iMul (z2iOfInt q) (z2iMul x z)) =
      z2iMul (z2iOfInt (p * q)) (z2iMul (z2iMul x x) (z2iMul y z)) := by
    rw [z2iMul_assoc, ← z2iMul_assoc (z2iMul x y) (z2iOfInt q), z2iMul_comm (z2iMul x y) (z2iOfInt q),
      z2iMul_assoc (z2iOfInt q), ← z2iMul_assoc (z2iOfInt p) (z2iOfInt q), z2iMul_ofInt, ha]
  rw [h1, ← z2iMul_assoc, z2iMul_ofInt]
  have : 8 * (p * q) = 8 * p * q := by grind
  rw [this]

private theorem z2i_term_match (p q : Int) (z0 z1 z2 z3 : ZSqrt2I) :
    z2iMul (z2iMul (z2iOfInt p) (z2iMul z0 z1)) (z2iMul (z2iOfInt q) (z2iMul z2 z3)) =
    z2iMul (z2iOfInt (p * q)) (z2iMul z0 (z2iMul z1 (z2iMul z2 z3))) := by
  rw [z2iMul_assoc, ← z2iMul_assoc (z2iMul z0 z1) (z2iOfInt q), z2iMul_comm (z2iMul z0 z1) (z2iOfInt q),
    z2iMul_assoc (z2iOfInt q), ← z2iMul_assoc (z2iOfInt p) (z2iOfInt q), z2iMul_ofInt, z2iMul_assoc]

/-! ## Section 4: Universal Two-Column Ratio & Row-Peeling (Theorem E) -/

theorem two_column_ratio_universal (n k : Nat) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    choose n (k - 1) * (n - 2 * k + 1) = k * (choose n k - choose n (k - 1)) := by
  have habs := choose_absorb n k hk (by omega)
  have hle : choose n (k - 1) ≤ choose n k := by
    have : k * choose n (k - 1) ≤ k * choose n k := by
      rw [habs]
      have : k ≤ n - k + 1 := by omega
      exact Nat.mul_le_mul_right _ this
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hmul : k * (choose n k - choose n (k - 1)) = k * choose n k - k * choose n (k - 1) :=
    Nat.mul_sub_left_distrib _ _ _
  rw [hmul, habs]
  have hsub : (n - k + 1) * choose n (k - 1) - k * choose n (k - 1) =
      ((n - k + 1) - k) * choose n (k - 1) := (Nat.mul_sub_right_distrib _ _ _).symm
  rw [hsub]
  have : n - k + 1 - k = n - 2 * k + 1 := by omega
  rw [this, Nat.mul_comm]

/-! ## Section 5: Assembly of `AlternatingSymmetricCoreStatement` -/

theorem alternating_symmetric_core : AlternatingSymmetricCoreStatement := by
  refine ⟨pieri_annihilation, pieri_telescoping, ?_, ?_, ?_, two_column_ratio_universal, ?_, ?_⟩
  · -- Surrounding-hook Jacobi–Trudi & strip ratios
    intro lam hlam
    have hck := List.all_eq_true.mp surrounding_hooks_ok lam hlam
    unfold checkSurroundingHook at hck
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hck
    refine ⟨by simpa [qEqBool, qEq] using hck.1, ?_⟩
    intro v hv u hu
    have hvu := hck.2 v (by omega) u (by omega)
    simpa [qLeBool, qLe] using hvu
  · -- Cardioid 8-point moments in ℤ[√2, i]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · -- Universal 4×4 symbolic cardioid cycle sieve
    intro E _ e01 e10 e02 e20 e03 e30 e12 e21 e13 e31 e23 e32 _ _ _ _ _ _ _ _ _ _ _ _
    dsimp only
    intro z0 z1 z2 z3
    simp only [z2iSum, z2iAdd_zero]
    rw [cardioid_sum6_sq]
    -- Rewrite the 3 matching terms and 18 diagonal/shared terms
    have hm1 := z2i_term_match (e01 * e10) (e23 * e32) z0 z1 z2 z3
    have hm2 : z2iMul (z2iMul (z2iOfInt (e02 * e20)) (z2iMul z0 z2))
                      (z2iMul (z2iOfInt (e13 * e31)) (z2iMul z1 z3)) =
        z2iMul (z2iOfInt ((e02 * e20) * (e13 * e31))) (z2iMul z0 (z2iMul z1 (z2iMul z2 z3))) := by
      rw [z2i_term_match]
      congr 1
      rw [← z2iMul_assoc z2 z1 z3, z2iMul_comm z2 z1, z2iMul_assoc z1 z2 z3]
    have hm3 : z2iMul (z2iMul (z2iOfInt (e03 * e30)) (z2iMul z0 z3))
                      (z2iMul (z2iOfInt (e12 * e21)) (z2iMul z1 z2)) =
        z2iMul (z2iOfInt ((e03 * e30) * (e12 * e21))) (z2iMul z0 (z2iMul z1 (z2iMul z2 z3))) := by
      rw [z2i_term_match]
      congr 1
      rw [z2iMul_comm z3 (z2iMul z1 z2), z2iMul_assoc z1 z2 z3]
    rw [hm1, hm2, hm3, z2iAdd_ofInt_mul, z2iAdd_ofInt_mul,
      Int.add_assoc (e01 * e10 * (e23 * e32))]
    have hmatch : e01 * e10 * (e23 * e32) + (e02 * e20 * (e13 * e31) + e03 * e30 * (e12 * e21)) =
        e01 * e10 * (e23 * e32) + e02 * e20 * (e13 * e31) + e03 * e30 * (e12 * e21) := by omega
    rw [hmatch]
    congr 1
    -- Rewrite all 6 squared terms and 12 shared terms
    rw [z2i_term_pair, z2i_term_pair, z2i_term_pair, z2i_term_pair, z2i_term_pair, z2i_term_pair]
    rw [z2i_term_share, z2i_term_share]
    have hs3 : z2iMul (z2iOfInt 8) (z2iMul (z2iMul (z2iOfInt (e02 * e20)) (z2iMul z0 z2))
        (z2iMul (z2iOfInt (e03 * e30)) (z2iMul z0 z3))) =
        z2iMul (z2iOfInt (8 * (e02 * e20) * (e03 * e30))) (z2iMul (z2iPow z0 2) (z2iMul z2 z3)) :=
      z2i_term_share _ _ z0 z2 z3
    have hs4 : z2iMul (z2iOfInt 8) (z2iMul (z2iMul (z2iOfInt (e01 * e10)) (z2iMul z0 z1))
        (z2iMul (z2iOfInt (e12 * e21)) (z2iMul z1 z2))) =
        z2iMul (z2iOfInt (8 * (e01 * e10) * (e12 * e21))) (z2iMul (z2iPow z1 2) (z2iMul z0 z2)) := by
      rw [z2iMul_comm z0 z1]; exact z2i_term_share _ _ z1 z0 z2
    have hs5 : z2iMul (z2iOfInt 8) (z2iMul (z2iMul (z2iOfInt (e01 * e10)) (z2iMul z0 z1))
        (z2iMul (z2iOfInt (e13 * e31)) (z2iMul z1 z3))) =
        z2iMul (z2iOfInt (8 * (e01 * e10) * (e13 * e31))) (z2iMul (z2iPow z1 2) (z2iMul z0 z3)) := by
      rw [z2iMul_comm z0 z1]; exact z2i_term_share _ _ z1 z0 z3
    have hs6 : z2iMul (z2iOfInt 8) (z2iMul (z2iMul (z2iOfInt (e12 * e21)) (z2iMul z1 z2))
        (z2iMul (z2iOfInt (e13 * e31)) (z2iMul z1 z3))) =
        z2iMul (z2iOfInt (8 * (e12 * e21) * (e13 * e31))) (z2iMul (z2iPow z1 2) (z2iMul z2 z3)) :=
      z2i_term_share _ _ z1 z2 z3
    have hs7 : z2iMul (z2iOfInt 8) (z2iMul (z2iMul (z2iOfInt (e02 * e20)) (z2iMul z0 z2))
        (z2iMul (z2iOfInt (e12 * e21)) (z2iMul z1 z2))) =
        z2iMul (z2iOfInt (8 * (e02 * e20) * (e12 * e21))) (z2iMul (z2iPow z2 2) (z2iMul z0 z1)) := by
      rw [z2iMul_comm z0 z2, z2iMul_comm z1 z2]; exact z2i_term_share _ _ z2 z0 z1
    have hs8 : z2iMul (z2iOfInt 8) (z2iMul (z2iMul (z2iOfInt (e02 * e20)) (z2iMul z0 z2))
        (z2iMul (z2iOfInt (e23 * e32)) (z2iMul z2 z3))) =
        z2iMul (z2iOfInt (8 * (e02 * e20) * (e23 * e32))) (z2iMul (z2iPow z2 2) (z2iMul z0 z3)) := by
      rw [z2iMul_comm z0 z2]; exact z2i_term_share _ _ z2 z0 z3
    have hs9 : z2iMul (z2iOfInt 8) (z2iMul (z2iMul (z2iOfInt (e12 * e21)) (z2iMul z1 z2))
        (z2iMul (z2iOfInt (e23 * e32)) (z2iMul z2 z3))) =
        z2iMul (z2iOfInt (8 * (e12 * e21) * (e23 * e32))) (z2iMul (z2iPow z2 2) (z2iMul z1 z3)) := by
      rw [z2iMul_comm z1 z2]; exact z2i_term_share _ _ z2 z1 z3
    have hs10 : z2iMul (z2iOfInt 8) (z2iMul (z2iMul (z2iOfInt (e03 * e30)) (z2iMul z0 z3))
        (z2iMul (z2iOfInt (e13 * e31)) (z2iMul z1 z3))) =
        z2iMul (z2iOfInt (8 * (e03 * e30) * (e13 * e31))) (z2iMul (z2iPow z3 2) (z2iMul z0 z1)) := by
      rw [z2iMul_comm z0 z3, z2iMul_comm z1 z3]; exact z2i_term_share _ _ z3 z0 z1
    have hs11 : z2iMul (z2iOfInt 8) (z2iMul (z2iMul (z2iOfInt (e03 * e30)) (z2iMul z0 z3))
        (z2iMul (z2iOfInt (e23 * e32)) (z2iMul z2 z3))) =
        z2iMul (z2iOfInt (8 * (e03 * e30) * (e23 * e32))) (z2iMul (z2iPow z3 2) (z2iMul z0 z2)) := by
      rw [z2iMul_comm z0 z3, z2iMul_comm z2 z3]; exact z2i_term_share _ _ z3 z0 z2
    have hs12 : z2iMul (z2iOfInt 8) (z2iMul (z2iMul (z2iOfInt (e13 * e31)) (z2iMul z1 z3))
        (z2iMul (z2iOfInt (e23 * e32)) (z2iMul z2 z3))) =
        z2iMul (z2iOfInt (8 * (e13 * e31) * (e23 * e32))) (z2iMul (z2iPow z3 2) (z2iMul z1 z2)) := by
      rw [z2iMul_comm z1 z3, z2iMul_comm z2 z3]; exact z2i_term_share _ _ z3 z1 z2
    rw [hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12]
  · -- Two-column hookDim check for n ∈ [6, 7, 8, 9]
    have hck : [6, 7, 8, 9].all (fun n =>
        (List.range (n / 2 + 1)).all (fun k =>
          (k == 0) ||
          (hookDim (List.replicate k 2 ++ List.replicate (n - 2 * k) 1) ==
            choose n k - choose n (k - 1)))) = true := by decide
    intro n hn k hk hkn
    have h1 := List.all_eq_true.mp hck n hn
    have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    rcases h2 with h0 | heq
    · omega
    · exact heq
  · -- Row-peeling prefactor identities for benchmark shapes
    have hck : [[5, 3, 2, 1], [6, 4, 4, 2, 1], [4, 3, 3, 3]].all (fun xi =>
        let m := sumNat xi
        let h := xi.getD 0 0
        let tau := xi.drop 1
        let tc := (List.range h).map fun j0 => tau.countP (fun r => r ≥ j0 + 1)
        let lhs := mkQ ((choose m h * hookDim tau) : Int) (hookDim xi)
        let rhs := qProd ((List.range h).map fun j0 =>
          qAdd (qOfNat 1) (mkQ (tc.getD j0 0 : Int) (h - j0)))
        qEqBool lhs rhs) = true := by decide
    intro xi hxi
    have h1 := List.all_eq_true.mp hck xi hxi
    simpa [qEqBool, qEq] using h1

end LiebP1.AlternatingSymmetricCore
