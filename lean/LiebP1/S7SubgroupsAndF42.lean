module

public import LiebP1.SpecGate
public import LiebP1.S7Certs

@[expose] public section

namespace LiebP1.S7SubgroupsAndF42

open LiebP1.SpecGate
open LiebP1.S7Certs

/-!
# Section 4.1–4.2: Complete `S_7` Subgroup Taxonomy (96 Classes), `F_42`, `C_7`, `A_7`, & `S_3`-Subdirect Positivity

Proves in pure Lean 4 kernel:
1. Exact subgroup, order, transitivity, and cycle-type certificates for `GL_3(2) ≅ PSL_2(7)` (order 168)
   and `F_42 = AGL_1(7)` (order 42) in `S_7`.
2. Complete certification of all 33 fixed-point-free intransitive conjugacy classes of `S_7`
   (`8` on `(5,2)`, `18` on `(4,3)`, `7` on `(3,2,2)` — giving `56 + 33 = 89` intransitive and `89 + 7 = 96`
   total subgroup conjugacy classes of `S_7`), with every Goursat quotient in `{1, 2, 3, 6}` and
   pairwise non-conjugacy in `S_7` proved via conjugation invariance of fixed-point power signatures.
3. Exact `F_42` absolute-monomial dominance across ALL `P > 1` (exterior bounds `P ≤ 3/2`, `P ≥ 41`,
   and certified 18-cell cover of `[3/2, 41]`).
4. `A_7` split-pair constant & hook identity, `PSL_2(7)` degree-3/6 character bounds, universal
   `S_3`-subdirect polynomial identity, and universal Section 4.1 operator-bound positivity.
-/

/-! ## Section 0: Pure-Stdlib `List.Nodup` Helpers -/

private theorem nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: tl, hnd, i, j, hi, hj, heq => by
    have hnd' := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        have hlt : j' < tl.length := by simp at hj; omega
        have hmem : tl[j'] ∈ tl := List.getElem_mem hlt
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact hnd'.1 (heq ▸ hmem)
    | succ i' =>
      cases j with
      | zero =>
        exfalso
        have hlt : i' < tl.length := by simp at hi; omega
        have hmem : tl[i'] ∈ tl := List.getElem_mem hlt
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact hnd'.1 (heq.symm ▸ hmem)
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        have hi' : i' < tl.length := by simp at hi; omega
        have hj' : j' < tl.length := by simp at hj; omega
        exact congrArg Nat.succ (nodup_getElem_inj hnd'.2 hi' hj' heq)

private theorem nodup_map_on {α β : Type} (f : α → β) :
    ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hinj, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hm
      rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
      have hxy := hinj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) hfy
      exact hnd'.1 (hxy ▸ hy)
    · exact nodup_map_on f (fun a ha b hb h =>
        hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) h) hnd'.2

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.filter]
    cases hp : p x
    · exact nodup_filter p hnd'.2
    · refine List.nodup_cons.mpr ⟨?_, nodup_filter p hnd'.2⟩
      intro hm
      exact hnd'.1 (List.mem_filter.mp hm).1

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → l1 ⊆ l2 → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l2, hnd, hsub => by
    have hnd' := List.nodup_cons.mp hnd
    have hx2 : x ∈ l2 := hsub (List.mem_cons_self ..)
    have hsub' : xs ⊆ l2.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hnd'.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub (List.mem_cons_of_mem x hy))
    have hle := nodup_length_le_of_subset hnd'.2 hsub'
    have her : (l2.erase x).length = l2.length - 1 := List.length_erase_of_mem hx2
    have hpos : 0 < l2.length := List.length_pos_of_mem hx2
    simp only [List.length_cons]
    omega

/-! ## Section 1: Elementary `Perm7` Algebra & Fast Frontier-BFS Subgroup Certification -/

private theorem getD_eq_getElem_nat (l : List Nat) (i : Nat) (h : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD, h]

private theorem perm7_getD_lt {p : Perm7} (hp : isPerm7 p) (i : Nat) (hi : i < 7) :
    p.getD i 0 < 7 := by
  have hlt : i < p.length := by rw [hp.1]; exact hi
  rw [getD_eq_getElem_nat p i hlt]
  exact hp.2.2 _ (List.getElem_mem hlt)

private theorem mulPerm7_getD (p q : Perm7) (i : Nat) (hi : i < 7) :
    (mulPerm7 p q).getD i 0 = p.getD (q.getD i 0) 0 := by
  have hlen : (mulPerm7 p q).length = 7 := by simp [mulPerm7]
  have hlt : i < (mulPerm7 p q).length := by omega
  rw [getD_eq_getElem_nat _ i hlt]
  simp [mulPerm7]

private theorem idPerm7_getD (k : Nat) (hk : k < 7) : idPerm7.getD k 0 = k := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

private theorem idPerm7_getElem (k : Nat) (hk : k < idPerm7.length) : idPerm7[k] = k := by
  have hk7 : k < 7 := by simp [idPerm7] at hk; exact hk
  match k, hk7 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

private theorem mulPerm7_id_left (p : Perm7) (hp : isPerm7 p) : mulPerm7 idPerm7 p = p := by
  apply List.ext_getElem
  · simp [mulPerm7, hp.1]
  · intro i h1 h2
    have hi : i < 7 := by rw [hp.1] at h2; exact h2
    have hpi : p.getD i 0 < 7 := perm7_getD_lt hp i hi
    simp only [mulPerm7, List.getElem_map, List.getElem_range]
    rw [idPerm7_getD (p.getD i 0) hpi, getD_eq_getElem_nat p i h2]

private theorem mulPerm7_id_right (p : Perm7) (hp : isPerm7 p) : mulPerm7 p idPerm7 = p := by
  apply List.ext_getElem
  · simp [mulPerm7, hp.1]
  · intro i h1 h2
    have hi : i < 7 := by rw [hp.1] at h2; exact h2
    simp only [mulPerm7, List.getElem_map, List.getElem_range]
    rw [idPerm7_getD i hi, getD_eq_getElem_nat p i h2]

private theorem mulPerm7_assoc (p q r : Perm7) (hr : isPerm7 r) :
    mulPerm7 (mulPerm7 p q) r = mulPerm7 p (mulPerm7 q r) := by
  apply List.ext_getElem
  · simp [mulPerm7]
  · intro i h1 h2
    have hi : i < 7 := by simp [mulPerm7] at h1; exact h1
    have hri : r.getD i 0 < 7 := perm7_getD_lt hr i hi
    rw [← getD_eq_getElem_nat _ i h1, ← getD_eq_getElem_nat _ i h2]
    rw [mulPerm7_getD (mulPerm7 p q) r i hi, mulPerm7_getD p q (r.getD i 0) hri,
        mulPerm7_getD p (mulPerm7 q r) i hi, mulPerm7_getD q r i hi]

/-- Base-7 injective encoding of a 7-element permutation as a single `Nat` `< 823543`. -/
def permCode (p : Perm7) : Nat :=
  p.foldl (fun acc x => acc * 7 + x) 0

private theorem permCode_inj {p q : Perm7} (hp : isPerm7 p) (hq : isPerm7 q)
    (heq : permCode p = permCode q) : p = q := by
  rcases hp with ⟨hpl, _, hpb⟩
  rcases hq with ⟨hql, _, hqb⟩
  match p, hpl, hpb, q, hql, hqb, heq with
  | [a0, a1, a2, a3, a4, a5, a6], _, ha, [b0, b1, b2, b3, b4, b5, b6], _, hb, h =>
    have ha0 : a0 < 7 := ha a0 (by simp)
    have ha1 : a1 < 7 := ha a1 (by simp)
    have ha2 : a2 < 7 := ha a2 (by simp)
    have ha3 : a3 < 7 := ha a3 (by simp)
    have ha4 : a4 < 7 := ha a4 (by simp)
    have ha5 : a5 < 7 := ha a5 (by simp)
    have ha6 : a6 < 7 := ha a6 (by simp)
    have hb0 : b0 < 7 := hb b0 (by simp)
    have hb1 : b1 < 7 := hb b1 (by simp)
    have hb2 : b2 < 7 := hb b2 (by simp)
    have hb3 : b3 < 7 := hb b3 (by simp)
    have hb4 : b4 < 7 := hb b4 (by simp)
    have hb5 : b5 < 7 := hb b5 (by simp)
    have hb6 : b6 < 7 := hb b6 (by simp)
    simp only [permCode, List.foldl] at h
    have heqs : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 := by omega
    rcases heqs with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

inductive NatBST where
  | leaf : NatBST
  | node : Nat → NatBST → NatBST → NatBST

def bstInsert (x : Nat) : NatBST → NatBST
  | .leaf => .node x .leaf .leaf
  | .node k l r =>
    if x == k then .node k l r
    else if x < k then .node k (bstInsert x l) r
    else .node k l (bstInsert x r)

def bstMem (x : Nat) : NatBST → Bool
  | .leaf => false
  | .node k l r =>
    if x == k then true
    else if x < k then bstMem x l
    else bstMem x r

def buildBalancedBST : Nat → List Nat → NatBST
  | 0, _ => .leaf
  | _, [] => .leaf
  | fuel + 1, xs =>
    let mid := xs.length / 2
    match xs.drop mid with
    | [] => .leaf
    | k :: r => .node k (buildBalancedBST fuel (xs.take mid)) (buildBalancedBST fuel r)

private theorem bstMem_buildBalancedBST :
    ∀ (fuel : Nat) (xs : List Nat) (x : Nat),
      bstMem x (buildBalancedBST fuel xs) = true → x ∈ xs
  | 0, _, _, h => by simp [buildBalancedBST, bstMem] at h
  | fuel + 1, [], _, h => by simp [buildBalancedBST, bstMem] at h
  | fuel + 1, a :: tl, x, h => by
    unfold buildBalancedBST at h
    dsimp only at h
    have hsp : a :: tl = (a :: tl).take ((a :: tl).length / 2) ++ (a :: tl).drop ((a :: tl).length / 2) :=
      (List.take_append_drop _ _).symm
    cases hd : (a :: tl).drop ((a :: tl).length / 2) with
    | nil => rw [hd] at h; simp [bstMem] at h
    | cons k r =>
      rw [hd] at h hsp
      simp only [bstMem] at h
      split at h
      · rename_i heq
        have hxk : x = k := beq_iff_eq.mp heq
        rw [hsp, hxk]; exact List.mem_append_right _ (List.mem_cons_self ..)
      · split at h
        · have hl := bstMem_buildBalancedBST fuel _ x h
          rw [hsp]; exact List.mem_append_left _ hl
        · have hr := bstMem_buildBalancedBST fuel _ x h
          rw [hsp]; exact List.mem_append_right _ (List.mem_cons_of_mem k hr)

def mergeNatGo : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeNatGo fuel xs (y :: ys)
    else y :: mergeNatGo fuel (x :: xs) ys

def sortNatMergeGo : Nat → List Nat → List Nat
  | 0, xs => xs
  | _, [] => []
  | _, [x] => [x]
  | fuel + 1, xs =>
    let mid := xs.length / 2
    let l := sortNatMergeGo fuel (xs.take mid)
    let r := sortNatMergeGo fuel (xs.drop mid)
    mergeNatGo (xs.length + 1) l r

def sortNatMerge (xs : List Nat) : List Nat := sortNatMergeGo 12 xs

private theorem mergeNatGo_perm :
    ∀ (fuel : Nat) (xs ys : List Nat), List.Perm (xs ++ ys) (mergeNatGo fuel xs ys)
  | 0, xs, ys => List.Perm.refl _
  | _ + 1, [], ys => List.Perm.refl _
  | _ + 1, x :: xs, [] => by simp [mergeNatGo]
  | fuel + 1, x :: xs, y :: ys => by
    simp only [mergeNatGo]
    split
    · exact List.Perm.cons x (mergeNatGo_perm fuel xs (y :: ys))
    · have h1 : List.Perm ((x :: xs) ++ y :: ys) (y :: ((x :: xs) ++ ys)) := by
        simpa using (List.perm_middle (l₁ := x :: xs) (l₂ := ys) (a := y))
      exact h1.trans (List.Perm.cons y (mergeNatGo_perm fuel (x :: xs) ys))

private theorem sortNatMergeGo_perm :
    ∀ (fuel : Nat) (xs : List Nat), List.Perm xs (sortNatMergeGo fuel xs)
  | 0, xs => List.Perm.refl _
  | _ + 1, [] => List.Perm.refl _
  | _ + 1, [x] => List.Perm.refl _
  | fuel + 1, a :: b :: rest => by
    simp only [sortNatMergeGo]
    have hsp : a :: b :: rest =
        (a :: b :: rest).take ((a :: b :: rest).length / 2) ++
        (a :: b :: rest).drop ((a :: b :: rest).length / 2) := (List.take_append_drop _ _).symm
    have h1 := sortNatMergeGo_perm fuel ((a :: b :: rest).take ((a :: b :: rest).length / 2))
    have h2 := sortNatMergeGo_perm fuel ((a :: b :: rest).drop ((a :: b :: rest).length / 2))
    have h3 := mergeNatGo_perm ((a :: b :: rest).length + 1)
      (sortNatMergeGo fuel ((a :: b :: rest).take ((a :: b :: rest).length / 2)))
      (sortNatMergeGo fuel ((a :: b :: rest).drop ((a :: b :: rest).length / 2)))
    have h0 : List.Perm (a :: b :: rest)
        (sortNatMergeGo fuel ((a :: b :: rest).take ((a :: b :: rest).length / 2)) ++
         sortNatMergeGo fuel ((a :: b :: rest).drop ((a :: b :: rest).length / 2))) := by
      conv => lhs; rw [hsp]
      exact h1.append h2
    exact h0.trans h3

def strictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && strictlyInc (y :: rest)

private theorem strictlyInc_head_lt :
    ∀ {x : Nat} {rest : List Nat}, strictlyInc (x :: rest) = true → ∀ z ∈ rest, x < z
  | _, [], _, _, hz => nomatch hz
  | x, y :: tl, h, z, hz => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact h.1
    · exact Nat.lt_trans h.1 (strictlyInc_head_lt h.2 z hz')

private theorem strictlyInc_nodup : ∀ xs : List Nat, strictlyInc xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | x :: y :: tl, h => by
    have hlt := strictlyInc_head_lt h
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    refine List.nodup_cons.mpr ⟨?_, strictlyInc_nodup (y :: tl) h.2⟩
    intro hm
    have := hlt x hm
    omega

private theorem nodup_of_map {α β : Type} (f : α → β) :
    ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [List.map_cons] at h
    have h' := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_map f h'.2⟩
    intro hm
    exact h'.1 (List.mem_map.mpr ⟨x, hm, rfl⟩)

/-- Fast frontier BFS subgroup generator (`O(|G| · |gens| · log |G|)` using packed `NatBST`). -/
def expandFrontier (gens : List Perm7) (frontier visited : List Perm7) (visTree : NatBST) :
    List Perm7 × List Perm7 × NatBST :=
  gens.foldl (fun (nf, vis, vt) g =>
    frontier.foldl (fun (nf2, vis2, vt2) x =>
      let y := mulPerm7 g x
      let cy := permCode y
      if bstMem cy vt2 then (nf2, vis2, vt2)
      else (y :: nf2, y :: vis2, bstInsert cy vt2)) (nf, vis, vt)) ([], visited, visTree)

def genSubgroupGo (gens : List Perm7) : Nat → List Perm7 → List Perm7 → NatBST → List Perm7
  | 0, _, visited, _ => visited
  | fuel + 1, frontier, visited, visTree =>
    if frontier.isEmpty then visited
    else
      let (nf, vis, vt) := expandFrontier gens frontier visited visTree
      genSubgroupGo gens fuel nf vis vt

def genSubgroupS7 (gens : List Perm7) : List Perm7 :=
  genSubgroupGo gens 20 [idPerm7] [idPerm7] (bstInsert (permCode idPerm7) .leaf)

def nodupBool {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => (!xs.contains x) && nodupBool xs

private theorem nodupBool_sound {α : Type} [DecidableEq α] :
    ∀ l : List α, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem] at h
    refine List.nodup_cons.mpr ⟨?_, nodupBool_sound xs h.2⟩
    intro hm
    have : (decide (x ∈ xs)) = true := decide_eq_true hm
    rw [this] at h
    exact Bool.noConfusion h.1

def isPerm7Bool (p : Perm7) : Bool :=
  (p.length == 7) && nodupBool p && p.all (fun x => decide (x < 7))

private theorem isPerm7Bool_sound (p : Perm7) (h : isPerm7Bool p = true) : isPerm7 p := by
  simp only [isPerm7Bool, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, nodupBool_sound p h.1.2, h.2⟩

/-- Fast `O(|G| · |gens| · log |G|)` check for a subgroup `G` directly equal to `genSubgroupS7 gens`. -/
def checkGenSubgroup (G gens : List Perm7) : Bool :=
  let sorted := sortNatMerge (G.map permCode)
  let tG := buildBalancedBST 12 sorted
  G.all isPerm7Bool &&
  gens.all isPerm7Bool &&
  strictlyInc sorted &&
  bstMem (permCode idPerm7) tG &&
  gens.all (fun g => G.all (fun x => bstMem (permCode (mulPerm7 g x)) tG))

/-- Fast `O(|G| · |gens| · log |G|)` check for an externally defined subgroup `G`. -/
def checkSubgroupByGens (G gens : List Perm7) : Bool :=
  checkGenSubgroup G gens &&
  let reached := genSubgroupS7 gens
  let tR := buildBalancedBST 12 (sortNatMerge (reached.map permCode))
  G.all (fun x => bstMem (permCode x) tR)

private theorem expandFrontier_preserves (G gens : List Perm7)
    (hclosed : ∀ g ∈ gens, ∀ x ∈ G, mulPerm7 g x ∈ G)
    (hperm : ∀ x ∈ G, isPerm7 x) :
    ∀ (frontier visited : List Perm7) (visTree : NatBST),
      (∀ a ∈ frontier, a ∈ G ∧ ∀ y ∈ G, mulPerm7 a y ∈ G) →
      (∀ a ∈ visited, a ∈ G ∧ ∀ y ∈ G, mulPerm7 a y ∈ G) →
      let res := expandFrontier gens frontier visited visTree
      (∀ a ∈ res.1, a ∈ G ∧ ∀ y ∈ G, mulPerm7 a y ∈ G) ∧
      (∀ a ∈ res.2.1, a ∈ G ∧ ∀ y ∈ G, mulPerm7 a y ∈ G) := by
  intro frontier visited visTree hfr hvis
  let Inv (p : List Perm7 × List Perm7 × NatBST) : Prop :=
    (∀ a ∈ p.1, a ∈ G ∧ ∀ y ∈ G, mulPerm7 a y ∈ G) ∧
    (∀ a ∈ p.2.1, a ∈ G ∧ ∀ y ∈ G, mulPerm7 a y ∈ G)
  have hinner : ∀ (g : Perm7) (hg : g ∈ gens) (xs : List Perm7) (acc : List Perm7 × List Perm7 × NatBST),
      (∀ a ∈ xs, a ∈ G ∧ ∀ y ∈ G, mulPerm7 a y ∈ G) →
      Inv acc →
      Inv (xs.foldl (fun (nf2, vis2, vt2) x =>
        let y := mulPerm7 g x
        let cy := permCode y
        if bstMem cy vt2 then (nf2, vis2, vt2)
        else (y :: nf2, y :: vis2, bstInsert cy vt2)) acc) := by
    intro g hg xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons x tl ih =>
      intro acc hxs hacc
      simp only [List.foldl]
      apply ih _ (fun a ha => hxs a (List.mem_cons_of_mem x ha))
      rcases acc with ⟨nf2, vis2, vt2⟩
      dsimp only
      split
      · exact hacc
      · have hx := hxs x (List.mem_cons_self ..)
        have hgx : mulPerm7 g x ∈ G ∧ ∀ y ∈ G, mulPerm7 (mulPerm7 g x) y ∈ G := by
          refine ⟨hclosed g hg x hx.1, ?_⟩
          intro y hy
          rw [mulPerm7_assoc g x y (hperm y hy)]
          exact hclosed g hg (mulPerm7 x y) (hx.2 y hy)
        constructor
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hgx
          · exact hacc.1 a ha'
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hgx
          · exact hacc.2 a ha'
  have houter : ∀ (gs : List Perm7) (acc : List Perm7 × List Perm7 × NatBST),
      (∀ g ∈ gs, g ∈ gens) → Inv acc →
      Inv (gs.foldl (fun (nf, vis, vt) g =>
        frontier.foldl (fun (nf2, vis2, vt2) x =>
          let y := mulPerm7 g x
          let cy := permCode y
          if bstMem cy vt2 then (nf2, vis2, vt2)
          else (y :: nf2, y :: vis2, bstInsert cy vt2)) (nf, vis, vt)) acc) := by
    intro gs
    induction gs with
    | nil => intro acc _ hacc; exact hacc
    | cons g rest ih =>
      intro acc hgs hacc
      simp only [List.foldl]
      apply ih _ (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg'))
      exact hinner g (hgs g (List.mem_cons_self ..)) frontier acc hfr hacc
  exact houter gens ([], visited, visTree) (fun _ h => h) ⟨(fun _ h => nomatch h), hvis⟩

private theorem genSubgroupGo_preserves (G gens : List Perm7)
    (hclosed : ∀ g ∈ gens, ∀ x ∈ G, mulPerm7 g x ∈ G)
    (hperm : ∀ x ∈ G, isPerm7 x) :
    ∀ (fuel : Nat) (frontier visited : List Perm7) (visTree : NatBST),
      (∀ a ∈ frontier, a ∈ G ∧ ∀ y ∈ G, mulPerm7 a y ∈ G) →
      (∀ a ∈ visited, a ∈ G ∧ ∀ y ∈ G, mulPerm7 a y ∈ G) →
      ∀ a ∈ genSubgroupGo gens fuel frontier visited visTree, a ∈ G ∧ ∀ y ∈ G, mulPerm7 a y ∈ G
  | 0, _, _, _, _, hvis => hvis
  | fuel + 1, frontier, visited, visTree, hfr, hvis => by
    simp only [genSubgroupGo]
    split
    · exact hvis
    · have hexp := expandFrontier_preserves G gens hclosed hperm frontier visited visTree hfr hvis
      exact genSubgroupGo_preserves G gens hclosed hperm fuel _ _ _ hexp.1 hexp.2

private theorem mem_of_bstMem_permCode (G : List Perm7) (hpermG : ∀ x ∈ G, isPerm7 x)
    (y : Perm7) (hy : isPerm7 y)
    (hmem : bstMem (permCode y) (buildBalancedBST 12 (sortNatMerge (G.map permCode))) = true) :
    y ∈ G := by
  have h1 : permCode y ∈ sortNatMerge (G.map permCode) := bstMem_buildBalancedBST 12 _ _ hmem
  have h2 : permCode y ∈ G.map permCode := (sortNatMergeGo_perm 12 (G.map permCode)).mem_iff.mpr h1
  rcases List.mem_map.mp h2 with ⟨x, hxG, hcode⟩
  have hxy : x = y := permCode_inj (hpermG x hxG) hy hcode
  exact hxy ▸ hxG

private theorem mulPerm7_isPerm7_early {p q : Perm7} (hp : isPerm7 p) (hq : isPerm7 q) :
    isPerm7 (mulPerm7 p q) := by
  refine ⟨by simp [mulPerm7], ?_, ?_⟩
  · refine nodup_map_on _ (fun a ha b hb hmap => ?_) List.nodup_range
    have ha7 : a < 7 := List.mem_range.mp ha
    have hb7 : b < 7 := List.mem_range.mp hb
    have hinj : ∀ {r : Perm7}, isPerm7 r → ∀ {u v : Nat}, u < 7 → v < 7 → r.getD u 0 = r.getD v 0 → u = v := by
      intro r hr u v hu hv heq
      have hu' : u < r.length := by rw [hr.1]; exact hu
      have hv' : v < r.length := by rw [hr.1]; exact hv
      rw [getD_eq_getElem_nat r u hu', getD_eq_getElem_nat r v hv'] at heq
      exact nodup_getElem_inj hr.2.1 hu' hv' heq
    exact hinj hq ha7 hb7 (hinj hp (perm7_getD_lt hq a ha7) (perm7_getD_lt hq b hb7) hmap)
  · intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    exact perm7_getD_lt hp _ (perm7_getD_lt hq i (List.mem_range.mp hi))

private theorem checkGenSubgroup_parts (G gens : List Perm7) (hck : checkGenSubgroup G gens = true) :
    G.Nodup ∧ idPerm7 ∈ G ∧ (∀ x ∈ G, isPerm7 x) ∧ (∀ g ∈ gens, ∀ x ∈ G, mulPerm7 g x ∈ G) := by
  simp only [checkGenSubgroup, Bool.and_eq_true, List.all_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨hpermG_b, hpermGens_b⟩, hinc⟩, hid_b⟩, hclosed_b⟩
  have hpermG : ∀ x ∈ G, isPerm7 x := fun x hx => isPerm7Bool_sound x (hpermG_b x hx)
  have hpermGens : ∀ g ∈ gens, isPerm7 g := fun g hg => isPerm7Bool_sound g (hpermGens_b g hg)
  have hndSorted : (sortNatMerge (G.map permCode)).Nodup := strictlyInc_nodup _ hinc
  have hndMap : (G.map permCode).Nodup := (sortNatMergeGo_perm 12 (G.map permCode)).nodup_iff.mpr hndSorted
  have hnd : G.Nodup := nodup_of_map permCode hndMap
  have hidPerm : isPerm7 idPerm7 := isPerm7Bool_sound idPerm7 (by decide)
  have hid : idPerm7 ∈ G := mem_of_bstMem_permCode G hpermG idPerm7 hidPerm hid_b
  have hclosed : ∀ g ∈ gens, ∀ x ∈ G, mulPerm7 g x ∈ G := fun g hg x hx =>
    mem_of_bstMem_permCode G hpermG (mulPerm7 g x)
      (mulPerm7_isPerm7_early (hpermGens g hg) (hpermG x hx)) (hclosed_b g hg x hx)
  exact ⟨hnd, hid, hpermG, hclosed⟩

private theorem checkGenSubgroup_sound (gens : List Perm7)
    (hck : checkGenSubgroup (genSubgroupS7 gens) gens = true) :
    isSubgroupS7 (genSubgroupS7 gens) := by
  let G := genSubgroupS7 gens
  rcases checkGenSubgroup_parts G gens hck with ⟨hnd, hid, hperm, hclosed⟩
  have hbase : ∀ a ∈ [idPerm7], a ∈ G ∧ ∀ y ∈ G, mulPerm7 a y ∈ G := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hnil
    · exact ⟨hid, fun y hy => by rw [mulPerm7_id_left y (hperm y hy)]; exact hy⟩
    · exact nomatch hnil
  have hgen := genSubgroupGo_preserves G gens hclosed hperm 20 [idPerm7] [idPerm7]
    (bstInsert (permCode idPerm7) .leaf) hbase hbase
  exact ⟨hnd, hid, hperm, fun g hg h hh => (hgen g hg).2 h hh⟩

private theorem checkSubgroupByGens_sound (G gens : List Perm7)
    (hck : checkSubgroupByGens G gens = true) :
    isSubgroupS7 G := by
  simp only [checkSubgroupByGens, Bool.and_eq_true, List.all_eq_true] at hck
  rcases hck with ⟨hgen_ck, hreach_b⟩
  rcases checkGenSubgroup_parts G gens hgen_ck with ⟨hnd, hid, hperm, hclosed⟩
  have hbase : ∀ a ∈ [idPerm7], a ∈ G ∧ ∀ y ∈ G, mulPerm7 a y ∈ G := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hnil
    · exact ⟨hid, fun y hy => by rw [mulPerm7_id_left y (hperm y hy)]; exact hy⟩
    · exact nomatch hnil
  have hgen := genSubgroupGo_preserves G gens hclosed hperm 20 [idPerm7] [idPerm7]
    (bstInsert (permCode idPerm7) .leaf) hbase hbase
  have hpermReached : ∀ r ∈ genSubgroupS7 gens, isPerm7 r := fun r hr => hperm r (hgen r hr).1
  have hreach : ∀ g ∈ G, g ∈ genSubgroupS7 gens := fun g hg =>
    mem_of_bstMem_permCode (genSubgroupS7 gens) hpermReached g (hperm g hg) (hreach_b g hg)
  exact ⟨hnd, hid, hperm, fun g hg h hh => (hgen g (hreach g hg)).2 h hh⟩

/-! ## Section 2: Conjugation Invariance of Fixed-Point Power Signatures (`¬ IsConjS7`) -/

def powPerm7 (g : Perm7) : Nat → Perm7
  | 0 => idPerm7
  | k + 1 => mulPerm7 g (powPerm7 g k)

def fixCount (k : Nat) (g : Perm7) : Nat :=
  (List.range 7).countP (fun i => (powPerm7 g k).getD i 0 == i)

/-- Fixed-point power signature `(fix(g), fix(g²), fix(g³))` — distinguishes all 15 cycle types of `S_7`. -/
def fixSig (g : Perm7) : Nat × Nat × Nat :=
  (fixCount 1 g, fixCount 2 g, fixCount 3 g)

private theorem perm7_inj {p : Perm7} (hp : isPerm7 p) {u v : Nat} (hu : u < 7) (hv : v < 7)
    (h : p.getD u 0 = p.getD v 0) : u = v := by
  have hu' : u < p.length := by rw [hp.1]; exact hu
  have hv' : v < p.length := by rw [hp.1]; exact hv
  rw [getD_eq_getElem_nat p u hu', getD_eq_getElem_nat p v hv'] at h
  exact nodup_getElem_inj hp.2.1 hu' hv' h

private theorem mulPerm7_isPerm7 {p q : Perm7} (hp : isPerm7 p) (hq : isPerm7 q) :
    isPerm7 (mulPerm7 p q) := by
  refine ⟨by simp [mulPerm7], ?_, ?_⟩
  · refine nodup_map_on _ (fun a ha b hb hmap => ?_) List.nodup_range
    have ha7 : a < 7 := List.mem_range.mp ha
    have hb7 : b < 7 := List.mem_range.mp hb
    exact perm7_inj hq ha7 hb7 (perm7_inj hp (perm7_getD_lt hq a ha7) (perm7_getD_lt hq b hb7) hmap)
  · intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    exact perm7_getD_lt hp _ (perm7_getD_lt hq i (List.mem_range.mp hi))

private theorem idPerm7_isPerm7 : isPerm7 idPerm7 :=
  isPerm7Bool_sound idPerm7 (by decide)

private theorem powPerm7_isPerm7 (g : Perm7) (hg : isPerm7 g) : ∀ k : Nat, isPerm7 (powPerm7 g k)
  | 0 => idPerm7_isPerm7
  | k + 1 => mulPerm7_isPerm7 hg (powPerm7_isPerm7 g hg k)

private theorem conj_powPerm7 (c g h : Perm7) (hc : isPerm7 c) (hg : isPerm7 g) (hh : isPerm7 h)
    (heq : mulPerm7 c g = mulPerm7 h c) :
    ∀ k : Nat, mulPerm7 c (powPerm7 g k) = mulPerm7 (powPerm7 h k) c
  | 0 => by
    simp only [powPerm7]
    rw [mulPerm7_id_right c hc, mulPerm7_id_left c hc]
  | k + 1 => by
    simp only [powPerm7]
    rw [← mulPerm7_assoc c g (powPerm7 g k) (powPerm7_isPerm7 g hg k), heq,
      mulPerm7_assoc h c (powPerm7 g k) (powPerm7_isPerm7 g hg k),
      conj_powPerm7 c g h hc hg hh heq k,
      ← mulPerm7_assoc h (powPerm7 h k) c hc]

private theorem perm7_surj {p : Perm7} (hp : isPerm7 p) (y : Nat) (hy : y < 7) :
    ∃ x : Nat, x < 7 ∧ p.getD x 0 = y := by
  have hsub : p ⊆ List.range 7 := fun a ha => List.mem_range.mpr (hp.2.2 a ha)
  have hmem : y ∈ p := by
    by_cases hm : y ∈ p
    · exact hm
    · exfalso
      have hsub' : p ⊆ (List.range 7).erase y := by
        intro a ha
        have hne : a ≠ y := fun h => hm (h ▸ ha)
        exact (List.mem_erase_of_ne hne).mpr (hsub ha)
      have hle : p.length ≤ ((List.range 7).erase y).length :=
        nodup_length_le_of_subset hp.2.1 hsub'
      have hyr : y ∈ List.range 7 := List.mem_range.mpr hy
      have hel : ((List.range 7).erase y).length = 6 := by
        rw [List.length_erase_of_mem hyr]; simp
      have hplen := hp.1
      omega
  rcases List.getElem_of_mem hmem with ⟨x, hx, hpx⟩
  have hx7 : x < 7 := by rw [hp.1] at hx; exact hx
  refine ⟨x, hx7, ?_⟩
  rw [getD_eq_getElem_nat p x hx, hpx]

private theorem nodup_bijection_countP {α β : Type} [DecidableEq α] [DecidableEq β]
    (l1 : List α) (l2 : List β) (f : α → β) (p1 : α → Bool) (p2 : β → Bool)
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (hinj : ∀ x ∈ l1, ∀ y ∈ l1, f x = f y → x = y)
    (hmem : ∀ x ∈ l1, f x ∈ l2)
    (hsurj : ∀ y ∈ l2, ∃ x ∈ l1, f x = y)
    (hpred : ∀ x ∈ l1, p1 x = p2 (f x)) :
    l1.countP p1 = l2.countP p2 := by
  have hsub1 : (l1.filter p1).map f ⊆ l2.filter p2 := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hx' := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨hmem x hx'.1, by rw [← hpred x hx'.1]; exact hx'.2⟩
  have hsub2 : l2.filter p2 ⊆ (l1.filter p1).map f := by
    intro y hy
    have hy' := List.mem_filter.mp hy
    rcases hsurj y hy'.1 with ⟨x, hx1, rfl⟩
    refine List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx1, ?_⟩, rfl⟩
    rw [hpred x hx1]; exact hy'.2
  have hnd_f1 : (l1.filter p1).Nodup := nodup_filter p1 hnd1
  have hnd_map : ((l1.filter p1).map f).Nodup :=
    nodup_map_on f (fun a ha b hb h =>
      hinj a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 h) hnd_f1
  have hnd_f2 : (l2.filter p2).Nodup := nodup_filter p2 hnd2
  have hle1 := nodup_length_le_of_subset hnd_map hsub1
  have hle2 := nodup_length_le_of_subset hnd_f2 hsub2
  simp only [List.length_map, List.countP_eq_length_filter] at hle1 hle2 ⊢
  omega

private theorem conj_fixCount (c g h : Perm7) (hc : isPerm7 c) (hg : isPerm7 g) (hh : isPerm7 h)
    (heq : mulPerm7 c g = mulPerm7 h c) (k : Nat) :
    fixCount k g = fixCount k h := by
  have hpow := conj_powPerm7 c g h hc hg hh heq k
  unfold fixCount
  apply nodup_bijection_countP (List.range 7) (List.range 7) (fun i => c.getD i 0)
    (fun i => (powPerm7 g k).getD i 0 == i)
    (fun j => (powPerm7 h k).getD j 0 == j)
    List.nodup_range List.nodup_range
  · intro x hx y hy hxy
    exact perm7_inj hc (List.mem_range.mp hx) (List.mem_range.mp hy) hxy
  · intro x hx
    exact List.mem_range.mpr (perm7_getD_lt hc x (List.mem_range.mp hx))
  · intro y hy
    rcases perm7_surj hc y (List.mem_range.mp hy) with ⟨x, hx, hcx⟩
    exact ⟨x, List.mem_range.mpr hx, hcx⟩
  · intro x hx
    have hx7 : x < 7 := List.mem_range.mp hx
    have h1 := congrArg (fun p => p.getD x 0) hpow
    rw [mulPerm7_getD c (powPerm7 g k) x hx7,
        mulPerm7_getD (powPerm7 h k) c x hx7] at h1
    cases hb : ((powPerm7 g k).getD x 0 == x)
    · symm
      rw [beq_eq_false_iff_ne]
      intro hfix
      have : c.getD ((powPerm7 g k).getD x 0) 0 = c.getD x 0 := by rw [h1, hfix]
      have heqx := perm7_inj hc (perm7_getD_lt (powPerm7_isPerm7 g hg k) x hx7) hx7 this
      exact (beq_eq_false_iff_ne.mp hb) heqx
    · have heqx : (powPerm7 g k).getD x 0 = x := beq_iff_eq.mp hb
      symm
      rw [beq_iff_eq, ← h1, heqx]

private theorem conj_fixSig (c g h : Perm7) (hc : isPerm7 c) (hg : isPerm7 g) (hh : isPerm7 h)
    (heq : mulPerm7 c g = mulPerm7 h c) :
    fixSig g = fixSig h := by
  unfold fixSig
  rw [conj_fixCount c g h hc hg hh heq 1,
      conj_fixCount c g h hc hg hh heq 2,
      conj_fixCount c g h hc hg hh heq 3]

private theorem listIndexOf_go_getElem :
    ∀ (xs : List Nat) (off k : Nat), xs.Nodup → (hk : k < xs.length) →
      listIndexOf.go xs[k] xs off = off + k
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | a :: tl, off, k, hnd, hk => by
    have hnd' := List.nodup_cons.mp hnd
    cases k with
    | zero => simp [listIndexOf.go]
    | succ k' =>
      have hk' : k' < tl.length := by simp at hk; omega
      have hne : a ≠ tl[k'] := fun h => hnd'.1 (h ▸ List.getElem_mem hk')
      have hbf : (a == tl[k']) = false := beq_eq_false_iff_ne.mpr hne
      simp only [List.getElem_cons_succ]
      unfold listIndexOf.go
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have ih := listIndexOf_go_getElem tl (off + 1) k' hnd'.2 hk'
      omega

private theorem perm7_inv_exists (c : Perm7) (hc : isPerm7 c) :
    ∃ cinv : Perm7, isPerm7 cinv ∧ mulPerm7 c cinv = idPerm7 ∧ mulPerm7 cinv c = idPerm7 := by
  let cinv : Perm7 := (List.range 7).map (fun j => listIndexOf c j)
  have hcinv_getD : ∀ j : Nat, j < 7 → cinv.getD j 0 = listIndexOf c j := by
    intro j hj
    have hlt : j < cinv.length := by simp [cinv]; exact hj
    rw [getD_eq_getElem_nat cinv j hlt]
    simp [cinv]
  have hget : ∀ j : Nat, j < 7 → cinv.getD j 0 < 7 ∧ c.getD (cinv.getD j 0) 0 = j := by
    intro j hj
    rcases perm7_surj hc j hj with ⟨x, hx7, hcx⟩
    have hxlen : x < c.length := by rw [hc.1]; exact hx7
    have hcx' : c[x] = j := by rw [← getD_eq_getElem_nat c x hxlen]; exact hcx
    have hli : listIndexOf c j = x := by
      rw [← hcx']
      unfold listIndexOf
      simpa using listIndexOf_go_getElem c 0 x hc.2.1 hxlen
    rw [hcinv_getD j hj, hli]
    exact ⟨hx7, hcx⟩
  have hcinv_perm : isPerm7 cinv := by
    refine ⟨by simp [cinv], ?_, ?_⟩
    · refine nodup_map_on _ (fun a ha b hb hab => ?_) List.nodup_range
      have ha7 : a < 7 := List.mem_range.mp ha
      have hb7 : b < 7 := List.mem_range.mp hb
      have h1 := (hget a ha7).2
      have h2 := (hget b hb7).2
      rw [hcinv_getD a ha7] at h1
      rw [hcinv_getD b hb7] at h2
      rw [← h1, ← h2, hab]
    · intro x hx
      rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
      have hj7 : j < 7 := List.mem_range.mp hj
      have h1 := (hget j hj7).1
      rw [hcinv_getD j hj7] at h1
      exact h1
  refine ⟨cinv, hcinv_perm, ?_, ?_⟩
  · apply List.ext_getElem
    · simp [mulPerm7, idPerm7]
    · intro i h1 h2
      have hi : i < 7 := by simp [mulPerm7] at h1; exact h1
      simp only [mulPerm7, List.getElem_map, List.getElem_range]
      rw [idPerm7_getElem i h2]
      exact (hget i hi).2
  · apply List.ext_getElem
    · simp [mulPerm7, idPerm7]
    · intro i h1 h2
      have hi : i < 7 := by simp [mulPerm7] at h1; exact h1
      simp only [mulPerm7, List.getElem_map, List.getElem_range]
      rw [idPerm7_getElem i h2]
      have hci := perm7_getD_lt hc i hi
      have h2' := hget (c.getD i 0) hci
      exact perm7_inj hc h2'.1 hi h2'.2

private theorem not_isConjS7_of_sigCount_ne (G H : List Perm7)
    (hG : isSubgroupS7 G) (hH : isSubgroupS7 H)
    (s : Nat × Nat × Nat)
    (hne : G.countP (fun g => fixSig g == s) ≠ H.countP (fun h => fixSig h == s)) :
    ¬ IsConjS7 G H := by
  rintro ⟨c, hc, hbij⟩
  rcases perm7_inv_exists c hc with ⟨cinv, hcinv, hccinv, hcinvc⟩
  apply hne
  apply nodup_bijection_countP G H (fun g => mulPerm7 (mulPerm7 c g) cinv)
    (fun g => fixSig g == s) (fun h => fixSig h == s)
    hG.1 hH.1
  · intro g1 hg1 g2 hg2 heq
    have hg1p := hG.2.2.1 g1 hg1
    have hg2p := hG.2.2.1 g2 hg2
    have hmul : mulPerm7 cinv (mulPerm7 (mulPerm7 (mulPerm7 c g1) cinv) c) =
                mulPerm7 cinv (mulPerm7 (mulPerm7 (mulPerm7 c g2) cinv) c) := by rw [heq]
    have hsimp : ∀ g : Perm7, isPerm7 g →
        mulPerm7 cinv (mulPerm7 (mulPerm7 (mulPerm7 c g) cinv) c) = g := by
      intro g hg
      have hcg : isPerm7 (mulPerm7 c g) := mulPerm7_isPerm7 hc hg
      rw [mulPerm7_assoc (mulPerm7 c g) cinv c hc, hcinvc, mulPerm7_id_right _ hcg,
          ← mulPerm7_assoc cinv c g hg, hcinvc, mulPerm7_id_left g hg]
    rw [hsimp g1 hg1p, hsimp g2 hg2p] at hmul
    exact hmul
  · intro g hg
    have hgp := hG.2.2.1 g hg
    have hcg : isPerm7 (mulPerm7 c g) := mulPerm7_isPerm7 hc hgp
    rw [hbij]
    refine ⟨g, hg, ?_⟩
    rw [mulPerm7_assoc (mulPerm7 c g) cinv c hc, hcinvc, mulPerm7_id_right _ hcg]
  · intro y hy
    rcases (hbij y).mp hy with ⟨g, hg, hcg⟩
    refine ⟨g, hg, ?_⟩
    have hyp := hH.2.2.1 y hy
    rw [hcg, mulPerm7_assoc y c cinv hcinv, hccinv, mulPerm7_id_right y hyp]
  · intro g hg
    have hgp := hG.2.2.1 g hg
    have hcg : isPerm7 (mulPerm7 c g) := mulPerm7_isPerm7 hc hgp
    have hrel : mulPerm7 c g = mulPerm7 (mulPerm7 (mulPerm7 c g) cinv) c := by
      rw [mulPerm7_assoc (mulPerm7 c g) cinv c hc, hcinvc, mulPerm7_id_right _ hcg]
    have hmemH : mulPerm7 (mulPerm7 c g) cinv ∈ H := (hbij _).mpr ⟨g, hg, hrel⟩
    have hsig := conj_fixSig c g _ hc hgp (hH.2.2.1 _ hmemH) hrel
    rw [hsig]

/-! ## Section 3: Explicit Certification of `GL_3(2)`, `F_42`, & All 33 Fixed-Point-Free Intransitive Classes -/

def gl32Gens : List Perm7 := [[3, 4, 0, 1, 5, 6, 2], [0, 2, 1, 3, 4, 6, 5]]
def agl17Gens : List Perm7 := [[1, 2, 3, 4, 5, 6, 0], [0, 3, 6, 2, 5, 1, 4]]

set_option maxRecDepth 4096 in
private theorem gl32_subgroup_ok : checkSubgroupByGens gl32Perms gl32Gens = true := by decide

set_option maxRecDepth 4096 in
private theorem agl17_subgroup_ok : checkSubgroupByGens agl17Perms agl17Gens = true := by decide

def isTransitiveS7Bool (G : List Perm7) : Bool :=
  (List.range 7).all fun i => (List.range 7).all fun j => G.any fun g => g.getD i 0 == j

private theorem isTransitiveS7Bool_sound (G : List Perm7) (h : isTransitiveS7Bool G = true) :
    isTransitiveS7 G := by
  simp only [isTransitiveS7Bool, List.all_eq_true, List.mem_range, List.any_eq_true, beq_iff_eq] at h
  intro i j hi hj
  exact h i hi j hj

set_option maxRecDepth 4096 in
private theorem gl32_stats_ok :
    gl32Perms.length = 168 ∧
    isTransitiveS7Bool gl32Perms = true ∧
    gl32Perms.countP (fun g => cycleTypePerm g == [1, 1, 1, 1, 1, 1, 1]) = 1 ∧
    gl32Perms.countP (fun g => cycleTypePerm g == [1, 1, 1, 2, 2]) = 21 ∧
    gl32Perms.countP (fun g => cycleTypePerm g == [1, 3, 3]) = 56 ∧
    gl32Perms.countP (fun g => cycleTypePerm g == [1, 2, 4]) = 42 ∧
    gl32Perms.countP (fun g => cycleTypePerm g == [7]) = 48 := by decide

set_option maxRecDepth 4096 in
private theorem agl17_stats_ok :
    agl17Perms.length = 42 ∧
    isTransitiveS7Bool agl17Perms = true ∧
    agl17Perms.countP (fun g => cycleTypePerm g == [1, 1, 1, 1, 1, 1, 1]) = 1 ∧
    agl17Perms.countP (fun g => cycleTypePerm g == [7]) = 6 ∧
    agl17Perms.countP (fun g => cycleTypePerm g == [1, 2, 2, 2]) = 7 ∧
    agl17Perms.countP (fun g => cycleTypePerm g == [1, 3, 3]) = 14 ∧
    agl17Perms.countP (fun g => cycleTypePerm g == [1, 6]) = 14 := by decide

/-- All 15 fixed-point power signatures in `S_7`. -/
def allFixSigs7 : List (Nat × Nat × Nat) :=
  [(0, 0, 0), (0, 0, 3), (0, 2, 0), (0, 4, 3), (1, 1, 1),
   (1, 1, 7), (1, 3, 1), (1, 7, 1), (2, 2, 2), (2, 4, 5),
   (3, 3, 3), (3, 7, 3), (4, 4, 7), (5, 7, 5), (7, 7, 7)]

def sigVecOf (G : List Perm7) : List Nat :=
  let sigs := G.map fixSig
  allFixSigs7.map (fun s => sigs.countP (fun x => x == s))

private theorem sigVecOf_eq (G : List Perm7) :
    sigVecOf G = allFixSigs7.map (fun s => G.countP (fun g => fixSig g == s)) := by
  unfold sigVecOf
  apply List.map_congr_left
  intro s _
  exact List.countP_map

def s7FixedPointFree33 : List (List Perm7 × Nat) :=
  s7FixedPointFree33Specs.map (fun sp => (genSubgroupS7 sp.gens, sp.splitK))

def checkOne33 (sp : S7SubgroupSpec) : Bool :=
  let G := genSubgroupS7 sp.gens
  let orbs := orbitSizesS7 G
  let q := goursatQuotientSize G sp.splitK
  checkGenSubgroup G sp.gens &&
  (G.length == sp.order) &&
  (!orbs.contains 1) &&
  (orbs != [7]) &&
  (q == 1 || q == 2 || q == 3 || q == 6)

set_option maxRecDepth 4096 in
private theorem s7_33_c0 : (s7FixedPointFree33Specs.take 5).all checkOne33 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem s7_33_c1 : ((s7FixedPointFree33Specs.drop 5).take 5).all checkOne33 = true := by decide
set_option maxRecDepth 4096 in
private theorem s7_33_c2 : ((s7FixedPointFree33Specs.drop 10).take 6).all checkOne33 = true := by decide
set_option maxRecDepth 4096 in
private theorem s7_33_c3 : ((s7FixedPointFree33Specs.drop 16).take 6).all checkOne33 = true := by decide
set_option maxRecDepth 4096 in
private theorem s7_33_c4 : ((s7FixedPointFree33Specs.drop 22).take 6).all checkOne33 = true := by decide
set_option maxRecDepth 4096 in
private theorem s7_33_c5 : (s7FixedPointFree33Specs.drop 28).all checkOne33 = true := by decide

/-- Single-pass summary of `(orbitSizesS7 G, sigVecOf G)` across all 33 groups (computes each `G` ONCE). -/
def checkS7Summaries (specs : List S7SubgroupSpec) : Bool :=
  let sums := specs.map (fun sp =>
    let G := genSubgroupS7 sp.gens
    (orbitSizesS7 G, sigVecOf G))
  (sums.length == 33) &&
  (sums.countP (fun p => p.1 == [2, 5]) == 8) &&
  (sums.countP (fun p => p.1 == [3, 4]) == 18) &&
  (sums.countP (fun p => p.1 == [2, 2, 3]) == 7) &&
  nodupBool (sums.map Prod.snd)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem s7_33_summaries_ok : checkS7Summaries s7FixedPointFree33Specs = true := by decide

/-! ## Section 4: `F_42` Complete Cover & Universal `S_3`-Subdirect Positivity -/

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
  have h1 := Int.mul_le_mul_of_nonneg_right hab (show (0 : Int) ≤ (c.den : Int) by omega)
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (show (0 : Int) ≤ (a.den : Int) by omega)
  have h3 : (b.den : Int) * (a.num * (c.den : Int)) ≤ (b.den : Int) * (c.num * (a.den : Int)) := by
    have e1 : (b.den : Int) * (a.num * (c.den : Int)) = a.num * (b.den : Int) * (c.den : Int) := by grind
    have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by grind
    have e3 : (b.den : Int) * (c.num * (a.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by grind
    omega
  by_cases hgt : a.num * (c.den : Int) > c.num * (a.den : Int)
  · have := Int.mul_lt_mul_of_pos_left hgt hb; omega
  · omega

private theorem qLe_total (a b : QRat) : qLe a b ∨ qLe b a := by unfold qLe; omega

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

def checkF42Ds (ds : List QRat) : Bool :=
  (ds.length == 6) &&
  (List.range 6).all fun idx =>
    let j := idx + 2
    let dj := ds.getD idx (qOfNat 0)
    qLeBool (qOfNat 0) dj &&
    qLeBool (mkQ 1 (j ^ (j - 1) * (j + 1) ^ (7 - j))) (qMul dj dj)

def checkF42Cell (ds : List QRat) (c : F42CellCert) : Bool :=
  let tails := (List.range 7).map (fun idx => qSum (ds.drop idx))
  let m_b := qMin (qOfNat 1) (qPow (qSub c.cbrt (qOfNat 1)) 3)
  let H_b := qMin m_b (qMin (qMul (qMul c.hi c.sq) (mkQ 1 64)) c.qtrt)
  let T_b := qMin (qOfNat 1) (qMin (qPow (qMul (qSub c.sq (qOfNat 1)) (mkQ 1 2)) 3)
                                   (qMul (qMul c.hi c.sq) (mkQ 1 216)))
  qLeBool (qOfNat 0) c.sq && qLeBool c.hi (qMul c.sq c.sq) &&
  qLeBool (qOfNat 0) c.cbrt && qLeBool c.hi (qPow c.cbrt 3) &&
  qLeBool (qOfNat 0) c.qtrt && qLeBool (qPow (qMul c.hi (mkQ 1 36)) 3) (qPow c.qtrt 4) &&
  (c.us.length == 7) &&
  ((List.range 7).all fun idx =>
    let k := idx + 1
    let uk := c.us.getD idx (qOfNat 0)
    qLeBool (qOfNat 0) uk &&
    qLeBool (qMul (qPow c.hi 7) (mkQ 1 (fact k ^ 7 * (k + 1) ^ (7 - k)))) (qMul uk uk)) &&
  qLeBool (qAdd (f42CapVal m_b c.us tails)
           (qAdd (qMul (qOfNat 2) (f42CapVal H_b c.us tails))
                 (qMul (qOfNat 2) (f42CapVal T_b c.us tails))))
          (qMul (mkQ 8 9) (qSub c.lo (qOfNat 1)))

def checkF42Cover (startQ endQ : QRat) (ds : List QRat) (cells : List F42CellCert) : Bool :=
  let rec go : QRat → List F42CellCert → Bool
    | _, [] => false
    | cur, [c] => qLeBool c.lo cur && qLeBool endQ c.hi && checkF42Cell ds c
    | cur, c :: c2 :: rest =>
      qLeBool c.lo cur && qLeBool c2.lo c.hi && checkF42Cell ds c && go c.hi (c2 :: rest)
  go startQ cells

private theorem f42_ds_ok : checkF42Ds f42Ds = true := by decide
private theorem f42_cover_ok : checkF42Cover (mkQ 3 2) (qOfNat 41) f42Ds f42Cells = true := by decide

/-- Universal Section 4.1 `S_3`-subdirect operator positivity:
for all `0 ≤ a ≤ 1` and `0 ≤ 2q ≤ 1 - a²`, `(1 + 3a²) q² - 2aq + a²(1 - a²) ≥ 0`. -/
theorem s3_subdirect_operator_pos (a q : QRat)
    (ha0 : qLe (qOfNat 0) a) (ha1 : qLe a (qOfNat 1))
    (hq0 : qLe (qOfNat 0) q) (hq1 : qLe (qMul (qOfNat 2) q) (qSub (qOfNat 1) (qMul a a))) :
    qLe (qOfNat 0)
      (qAdd (qSub (qMul (qAdd (qOfNat 1) (qMul (qOfNat 3) (qMul a a))) (qMul q q))
                  (qMul (qMul (qOfNat 2) a) q))
            (qMul (qMul a a) (qSub (qOfNat 1) (qMul a a)))) := by
  let A : Int := a.num
  let da : Int := (a.den : Int)
  let Q : Int := q.num
  let dq : Int := (q.den : Int)
  have hda : da > 0 := by dsimp [da, QRat.den]; omega
  have hdq : dq > 0 := by dsimp [dq, QRat.den]; omega
  have hA0 : 0 ≤ A := by
    simp only [qLe, qOfNat_num, qOfNat_den] at ha0
    dsimp [A]; omega
  have hA1 : A ≤ da := by
    simp only [qLe, qOfNat_num, qOfNat_den] at ha1
    dsimp [A, da]; omega
  have hQ0 : 0 ≤ Q := by
    simp only [qLe, qOfNat_num, qOfNat_den] at hq0
    dsimp [Q]; omega
  have hQ1 : 2 * Q * da ^ 2 ≤ (da ^ 2 - A ^ 2) * dq := by
    simp only [qLe, qMul_num, qMul_den, qSub_num, qSub_den, qOfNat_num, qOfNat_den] at hq1
    dsimp [A, da, Q, dq]
    push_cast at hq1 ⊢
    grind
  have sq_nn : ∀ x : Int, 0 ≤ x * x := fun x => by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -x := by omega
      have hm := Int.mul_nonneg h' h'
      have heq : (-x) * (-x) = x * x := by grind
      omega
  have pow2_eq : ∀ x : Int, x ^ 2 = x * x := fun x => by grind
  have pow3_eq : ∀ x : Int, x ^ 3 = x * (x * x) := fun x => by grind
  have pow4_eq : ∀ x : Int, x ^ 4 = (x * x) * (x * x) := fun x => by grind
  have hda2_pos : 0 < da ^ 2 := by rw [pow2_eq]; exact Int.mul_pos hda hda
  have hda3_nn : 0 ≤ da ^ 3 := by rw [pow3_eq]; exact Int.mul_nonneg (by omega) (sq_nn da)
  have hA2_nn : 0 ≤ A ^ 2 := by rw [pow2_eq]; exact sq_nn A
  have hA4_nn : 0 ≤ A ^ 4 := by rw [pow4_eq]; exact sq_nn (A * A)
  have hdq2_nn : 0 ≤ dq ^ 2 := by rw [pow2_eq]; exact sq_nn dq
  have hmain : 0 ≤ (da ^ 2 + 3 * A ^ 2) * Q ^ 2 * da ^ 2 - 2 * A * Q * da ^ 3 * dq +
      A ^ 2 * (da ^ 2 - A ^ 2) * dq ^ 2 := by
    by_cases hcase : 3 * A ^ 2 ≤ 2 * da ^ 2
    · -- Case 1: 3a² ≤ 2 -> multiply by (da² + 3A²) > 0 and complete the square
      have hid : (da ^ 2 + 3 * A ^ 2) * ((da ^ 2 + 3 * A ^ 2) * Q ^ 2 * da ^ 2 -
          2 * A * Q * da ^ 3 * dq + A ^ 2 * (da ^ 2 - A ^ 2) * dq ^ 2) =
          ((da ^ 2 + 3 * A ^ 2) * Q * da - A * da ^ 2 * dq) *
            ((da ^ 2 + 3 * A ^ 2) * Q * da - A * da ^ 2 * dq) +
          A ^ 4 * (2 * da ^ 2 - 3 * A ^ 2) * dq ^ 2 := by grind
      have hpos : 0 < da ^ 2 + 3 * A ^ 2 := by omega
      have h1 := sq_nn ((da ^ 2 + 3 * A ^ 2) * Q * da - A * da ^ 2 * dq)
      have h2 := Int.mul_nonneg (Int.mul_nonneg hA4_nn (by omega : 0 ≤ 2 * da ^ 2 - 3 * A ^ 2)) hdq2_nn
      have hprod : 0 ≤ (da ^ 2 + 3 * A ^ 2) * ((da ^ 2 + 3 * A ^ 2) * Q ^ 2 * da ^ 2 -
          2 * A * Q * da ^ 3 * dq + A ^ 2 * (da ^ 2 - A ^ 2) * dq ^ 2) := by omega
      by_cases hneg : (da ^ 2 + 3 * A ^ 2) * Q ^ 2 * da ^ 2 - 2 * A * Q * da ^ 3 * dq +
          A ^ 2 * (da ^ 2 - A ^ 2) * dq ^ 2 < 0
      · have := Int.mul_neg_of_pos_of_neg hpos hneg; omega
      · omega
    · -- Case 2: 3a² > 2 -> quadratic decreasing on [0, (1-a²)/2] and ≥ 0 at right endpoint
      have hgt : 3 * A ^ 2 > 2 * da ^ 2 := by omega
      have h2A : 2 * A > da := by
        by_cases hle : 2 * A ≤ da
        · have h1 := Int.mul_le_mul_of_nonneg_left hle (by omega : 0 ≤ 2 * A)
          have h2 := Int.mul_le_mul_of_nonneg_right hle (by omega : 0 ≤ da)
          have h4A : 4 * A ^ 2 ≤ da ^ 2 := by
            have h3 : (2 * A) * (2 * A) ≤ da * da := Int.le_trans h1 h2
            have e1 : (2 * A) * (2 * A) = 4 * A ^ 2 := by grind
            have e2 : da * da = da ^ 2 := by grind
            omega
          omega
        · omega
      have hdaA : 0 ≤ da - A := by omega
      have hdaA2 : 0 ≤ da ^ 2 - A ^ 2 := by
        have he : da ^ 2 - A ^ 2 = (da - A) * (da + A) := by grind
        rw [he]; exact Int.mul_nonneg hdaA (by omega)
      have h3a : 0 ≤ (da - A) ^ 3 := by rw [pow3_eq]; exact Int.mul_nonneg hdaA (sq_nn _)
      have h3b : 0 ≤ A ^ 3 := by rw [pow3_eq]; exact Int.mul_nonneg hA0 (sq_nn _)
      have hend : 0 ≤ (da ^ 2 - A ^ 2) * (da - A) * ((da - A) ^ 3 + 4 * A ^ 3) * dq ^ 2 :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hdaA2 hdaA) (by omega)) hdq2_nn
      have hdiff_mul_gen : ∀ u v w t : Int,
          4 * u ^ 2 * ((u ^ 2 + 3 * v ^ 2) * w ^ 2 * u ^ 2 - 2 * v * w * u ^ 3 * t +
               v ^ 2 * (u ^ 2 - v ^ 2) * t ^ 2) =
          (u ^ 2 - v ^ 2) * (u - v) * ((u - v) ^ 3 + 4 * v ^ 3) * t ^ 2 +
          ((u ^ 2 - v ^ 2) * t - 2 * w * u ^ 2) *
            (4 * v * u ^ 3 * t - (u ^ 2 + 3 * v ^ 2) * (2 * w * u ^ 2 + (u ^ 2 - v ^ 2) * t)) := by
        intros; grind
      have hdiff_mul := hdiff_mul_gen da A Q dq
      have hfac2 : 0 ≤ 4 * A * da ^ 3 * dq - (da ^ 2 + 3 * A ^ 2) * (2 * Q * da ^ 2 + (da ^ 2 - A ^ 2) * dq) := by
        have h2eq : 2 * (da ^ 2 - A ^ 2) * dq = (da ^ 2 - A ^ 2) * dq + (da ^ 2 - A ^ 2) * dq := by grind
        have hsum_le : 2 * Q * da ^ 2 + (da ^ 2 - A ^ 2) * dq ≤ 2 * (da ^ 2 - A ^ 2) * dq := by omega
        have hmul := Int.mul_le_mul_of_nonneg_left hsum_le (by omega : 0 ≤ da ^ 2 + 3 * A ^ 2)
        have hcore_id : 4 * A * da ^ 3 * dq - (da ^ 2 + 3 * A ^ 2) * (2 * (da ^ 2 - A ^ 2) * dq) =
            2 * dq * (A ^ 2 * (3 * A ^ 2 - 2 * da ^ 2) + da ^ 3 * (2 * A - da)) := by grind
        have hcore_nn : 0 ≤ 2 * dq * (A ^ 2 * (3 * A ^ 2 - 2 * da ^ 2) + da ^ 3 * (2 * A - da)) :=
          Int.mul_nonneg (by omega)
            (Int.add_nonneg (Int.mul_nonneg hA2_nn (by omega)) (Int.mul_nonneg hda3_nn (by omega)))
        omega
      have htot_nn : 0 ≤ 4 * da ^ 2 * ((da ^ 2 + 3 * A ^ 2) * Q ^ 2 * da ^ 2 -
          2 * A * Q * da ^ 3 * dq + A ^ 2 * (da ^ 2 - A ^ 2) * dq ^ 2) := by
        rw [hdiff_mul]
        exact Int.add_nonneg hend
          (Int.mul_nonneg (by omega : 0 ≤ (da ^ 2 - A ^ 2) * dq - 2 * Q * da ^ 2) hfac2)
      by_cases hneg : (da ^ 2 + 3 * A ^ 2) * Q ^ 2 * da ^ 2 - 2 * A * Q * da ^ 3 * dq +
          A ^ 2 * (da ^ 2 - A ^ 2) * dq ^ 2 < 0
      · have := Int.mul_neg_of_pos_of_neg (by omega : 0 < 4 * da ^ 2) hneg; omega
      · omega
  -- Connect cleared integer numerator to `qLe (qOfNat 0) (...)` in one clean step!
  simp only [qLe, qAdd_num, qSub_num, qMul_num, qAdd_den, qSub_den, qMul_den, qOfNat_num, qOfNat_den]
  push_cast
  have hfac :
      (((1 * (1 * ((a.den : Int) * (a.den : Int))) + 3 * (a.num * a.num) * 1) * (q.num * q.num) * (1 * (a.den : Int) * (q.den : Int)) -
        2 * a.num * q.num * (1 * (1 * ((a.den : Int) * (a.den : Int))) * ((q.den : Int) * (q.den : Int)))) *
          ((a.den : Int) * (a.den : Int) * (1 * ((a.den : Int) * (a.den : Int)))) +
        a.num * a.num * (1 * ((a.den : Int) * (a.den : Int)) - a.num * a.num * 1) *
          (1 * (1 * ((a.den : Int) * (a.den : Int))) * ((q.den : Int) * (q.den : Int)) * (1 * (a.den : Int) * (q.den : Int)))) * 1 =
      da ^ 3 * dq * ((da ^ 2 + 3 * A ^ 2) * Q ^ 2 * da ^ 2 - 2 * A * Q * da ^ 3 * dq +
        A ^ 2 * (da ^ 2 - A ^ 2) * dq ^ 2) := by
    dsimp [A, da, Q, dq]
    grind
  rw [Int.zero_mul, hfac]
  exact Int.mul_nonneg (Int.mul_nonneg hda3_nn (by omega)) hmain

/-! ## Section 5: Assembly of `S7SubgroupsAndF42Statement` -/

theorem s7_subgroups_and_f42 : S7SubgroupsAndF42Statement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) GL_3(2) ≅ PSL_2(7) (order 168)
    rcases gl32_stats_ok with ⟨hlen, htr, hc1, hc2, hc3, hc4, hc5⟩
    exact ⟨checkSubgroupByGens_sound gl32Perms gl32Gens gl32_subgroup_ok,
      hlen, isTransitiveS7Bool_sound gl32Perms htr, hc1, hc2, hc3, hc4, hc5⟩
  · -- (1b) F_42 = AGL_1(7) (order 42)
    rcases agl17_stats_ok with ⟨hlen, htr, hc1, hc2, hc3, hc4, hc5⟩
    exact ⟨checkSubgroupByGens_sound agl17Perms agl17Gens agl17_subgroup_ok,
      hlen, isTransitiveS7Bool_sound agl17Perms htr, hc1, hc2, hc3, hc4, hc5⟩
  · -- (2) All 33 fixed-point-free intransitive conjugacy classes of S_7
    have hall33 : ∀ sp ∈ s7FixedPointFree33Specs, checkOne33 sp = true := by
      have hsplit : s7FixedPointFree33Specs =
          s7FixedPointFree33Specs.take 5 ++
          (s7FixedPointFree33Specs.drop 5).take 5 ++
          (s7FixedPointFree33Specs.drop 10).take 6 ++
          (s7FixedPointFree33Specs.drop 16).take 6 ++
          (s7FixedPointFree33Specs.drop 22).take 6 ++
          s7FixedPointFree33Specs.drop 28 := by
        have s0 := List.take_append_drop 5 s7FixedPointFree33Specs
        have s1 := List.take_append_drop 5 (s7FixedPointFree33Specs.drop 5)
        have s2 := List.take_append_drop 6 (s7FixedPointFree33Specs.drop 10)
        have s3 := List.take_append_drop 6 (s7FixedPointFree33Specs.drop 16)
        have s4 := List.take_append_drop 6 (s7FixedPointFree33Specs.drop 22)
        simp only [List.drop_drop] at s1 s2 s3 s4
        rw [← s4] at s3; rw [← s3] at s2; rw [← s2] at s1; rw [← s1] at s0
        simpa [List.append_assoc] using s0.symm
      intro sp hsp
      rw [hsplit] at hsp
      simp only [List.mem_append] at hsp
      rcases hsp with ((((h | h) | h) | h) | h) | h
      · exact List.all_eq_true.mp s7_33_c0 sp h
      · exact List.all_eq_true.mp s7_33_c1 sp h
      · exact List.all_eq_true.mp s7_33_c2 sp h
      · exact List.all_eq_true.mp s7_33_c3 sp h
      · exact List.all_eq_true.mp s7_33_c4 sp h
      · exact List.all_eq_true.mp s7_33_c5 sp h
    have hsum := s7_33_summaries_ok
    simp only [checkS7Summaries, Bool.and_eq_true, beq_iff_eq] at hsum
    rcases hsum with ⟨⟨⟨⟨hlen_sum, hc52_sum⟩, hc43_sum⟩, hc322_sum⟩, hnodup_sum⟩
    have hlen : s7FixedPointFree33.length = 33 := by
      simpa [s7FixedPointFree33] using hlen_sum
    have hc52 : s7FixedPointFree33.countP (fun e => orbitSizesS7 e.1 == [2, 5]) = 8 := by
      simpa [s7FixedPointFree33, List.countP_map, Function.comp_def] using hc52_sum
    have hc43 : s7FixedPointFree33.countP (fun e => orbitSizesS7 e.1 == [3, 4]) = 18 := by
      simpa [s7FixedPointFree33, List.countP_map, Function.comp_def] using hc43_sum
    have hc322 : s7FixedPointFree33.countP (fun e => orbitSizesS7 e.1 == [2, 2, 3]) = 7 := by
      simpa [s7FixedPointFree33, List.countP_map, Function.comp_def] using hc322_sum
    have hEntry : ∀ entry ∈ s7FixedPointFree33,
        isSubgroupS7 entry.1 ∧
        1 ∉ orbitSizesS7 entry.1 ∧
        orbitSizesS7 entry.1 ≠ [7] ∧
        (let q := goursatQuotientSize entry.1 entry.2
         q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 6) := by
      intro entry hentry
      rcases List.mem_map.mp hentry with ⟨sp, hsp, rfl⟩
      have hck := hall33 sp hsp
      simp only [checkOne33, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        List.contains_eq_mem, bne_iff_ne, beq_iff_eq] at hck
      rcases hck with ⟨⟨⟨⟨hsub, _⟩, hno1⟩, hne7⟩, hq⟩
      refine ⟨checkGenSubgroup_sound sp.gens hsub, ?_, hne7, ?_⟩
      · intro hm
        have : decide (1 ∈ orbitSizesS7 (genSubgroupS7 sp.gens)) = true := decide_eq_true hm
        rw [this] at hno1; exact Bool.noConfusion hno1
      · rcases hq with ((h1 | h2) | h3) | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr h4))
    refine ⟨s7FixedPointFree33, hlen, hEntry, hc52, hc43, hc322, ?_⟩
    -- Pairwise non-conjugacy from `nodupBool` of the 33 signature vectors
    have hnd_vecs : (s7FixedPointFree33.map (fun e => sigVecOf e.1)).Nodup := by
      have hnd0 := nodupBool_sound _ hnodup_sum
      simpa [s7FixedPointFree33, List.map_map, Function.comp_def] using hnd0
    intro i j hi hj hij
    have hGi : isSubgroupS7 (s7FixedPointFree33.getD i ([], 0)).1 := by
      have heq : s7FixedPointFree33.getD i ([], 0) = s7FixedPointFree33[i] := by simp [List.getD, hi]
      rw [heq]; exact (hEntry _ (List.getElem_mem hi)).1
    have hHj : isSubgroupS7 (s7FixedPointFree33.getD j ([], 0)).1 := by
      have heq : s7FixedPointFree33.getD j ([], 0) = s7FixedPointFree33[j] := by simp [List.getD, hj]
      rw [heq]; exact (hEntry _ (List.getElem_mem hj)).1
    have hne_vec : sigVecOf (s7FixedPointFree33.getD i ([], 0)).1 ≠
        sigVecOf (s7FixedPointFree33.getD j ([], 0)).1 := by
      intro heq
      have hgi : (s7FixedPointFree33.map (fun e => sigVecOf e.1))[i]'(by simp; exact hi) =
          (s7FixedPointFree33.map (fun e => sigVecOf e.1))[j]'(by simp; exact hj) := by
        simp only [List.getElem_map]
        have ei : s7FixedPointFree33.getD i ([], 0) = s7FixedPointFree33[i] := by simp [List.getD, hi]
        have ej : s7FixedPointFree33.getD j ([], 0) = s7FixedPointFree33[j] := by simp [List.getD, hj]
        rw [← ei, ← ej]; exact heq
      have hij_eq := nodup_getElem_inj hnd_vecs (by simp; exact hi) (by simp; exact hj) hgi
      omega
    rw [sigVecOf_eq, sigVecOf_eq] at hne_vec
    have hex : ∃ s ∈ allFixSigs7,
        (s7FixedPointFree33.getD i ([], 0)).1.countP (fun g => fixSig g == s) ≠
        (s7FixedPointFree33.getD j ([], 0)).1.countP (fun g => fixSig g == s) := by
      by_cases h : ∃ s ∈ allFixSigs7,
          (s7FixedPointFree33.getD i ([], 0)).1.countP (fun g => fixSig g == s) ≠
          (s7FixedPointFree33.getD j ([], 0)).1.countP (fun g => fixSig g == s)
      · exact h
      · exfalso; apply hne_vec
        apply List.map_congr_left
        intro s hs
        by_cases hEq : (s7FixedPointFree33.getD i ([], 0)).1.countP (fun g => fixSig g == s) =
            (s7FixedPointFree33.getD j ([], 0)).1.countP (fun g => fixSig g == s)
        · exact hEq
        · exact False.elim (h ⟨s, hs, hEq⟩)
    rcases hex with ⟨s, _, hne_s⟩
    exact not_isConjS7_of_sigCount_ne _ _ hGi hHj s hne_s
  · -- (3a) F_42 P ≤ 3/2
    exact qLe_of_bool (by decide)
  · -- (3b) F_42 P ≥ 41
    exact qLe_of_bool (by decide)
  · -- (3c) F_42 complete cover of [3/2, 41]
    have hcov : ∀ (cs : List F42CellCert) (cur P : QRat),
        checkF42Cover.go (qOfNat 41) f42Ds cur cs = true →
        qLe cur P → qLe P (qOfNat 41) →
        ∃ c ∈ cs, qLe c.lo P ∧ qLe P c.hi ∧ checkF42Cell f42Ds c = true := by
      intro cs
      induction cs with
      | nil => intro cur P h; simp [checkF42Cover.go] at h
      | cons c tl ih =>
        intro cur P h hlo hhi
        cases tl with
        | nil =>
          simp only [checkF42Cover.go, Bool.and_eq_true] at h
          exact ⟨c, List.mem_cons_self .., qLe_trans (qLe_of_bool h.1.1) hlo,
            qLe_trans hhi (qLe_of_bool h.1.2), h.2⟩
        | cons c2 rest =>
          simp only [checkF42Cover.go, Bool.and_eq_true] at h
          rcases qLe_total P c.hi with hle | hge
          · exact ⟨c, List.mem_cons_self .., qLe_trans (qLe_of_bool h.1.1.1) hlo, hle, h.1.2⟩
          · rcases ih c.hi P h.2 hge hhi with ⟨c', hc', hl', hh', hck'⟩
            exact ⟨c', List.mem_cons_of_mem c hc', hl', hh', hck'⟩
    have hds := f42_ds_ok
    simp only [checkF42Ds, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hds
    intro P hlo hhi
    rcases hcov f42Cells (mkQ 3 2) P f42_cover_ok hlo hhi with ⟨c, _, hl, hh, hck⟩
    simp only [checkF42Cell, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hck
    rcases hck with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    refine ⟨c.lo, c.hi, c.sq, c.cbrt, c.qtrt, f42Ds, c.us, hl, hh,
      qLe_of_bool h1, qLe_of_bool h2, qLe_of_bool h3, qLe_of_bool h4,
      qLe_of_bool h5, qLe_of_bool h6, hds.1, ?_, h7, ?_, qLe_of_bool h9⟩
    · intro idx hidx
      have h := hds.2 idx hidx
      exact ⟨qLe_of_bool h.1, qLe_of_bool h.2⟩
    · intro idx hidx
      have h := h8 idx hidx
      exact ⟨qLe_of_bool h.1, qLe_of_bool h.2⟩
  · -- (4a) A_7 split-pair constant
    exact by decide
  · -- (4b) Hook identity
    intro P f3 f2 h3 h2 h1 hf3 hf2; omega
  · -- (4c) PSL_2(7) deg-3 constant
    exact qLt_of_bool (by decide)
  · -- (4d) PSL_2(7) deg-6 constant
    exact ⟨qEq_of_bool (by decide), qLt_of_bool (by decide)⟩
  · -- (4e) Universal S_3-subdirect polynomial identity
    intro a; grind
  · -- (4f) Universal Section 4.1 operator-bound positivity
    exact s3_subdirect_operator_pos

end LiebP1.S7SubgroupsAndF42
