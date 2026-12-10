module

public import LiebP1.SpecGate
public import LiebP1.PSL27Certs

@[expose] public section

namespace LiebP1.PSL27W4

open LiebP1.SpecGate
open LiebP1.PSL27Certs

/-- Clean non-empty contiguous `Nat` cover checker. -/
def checkNatCoverNE {α : Type} (getLo getHi : α → Nat) (check : α → Bool)
    (startN endN : Nat) (cells : List α) : Bool :=
  let rec go : Nat → List α → Bool
    | _, [] => false
    | cur, [c] =>
      decide (getLo c ≤ cur) && decide (endN ≤ getHi c) && check c
    | cur, c :: c2 :: rest =>
      decide (getLo c ≤ cur) && decide (getLo c2 ≤ getHi c) && check c && go (getHi c) (c2 :: rest)
  go startN cells

theorem checkNatCoverNE_sound {α : Type} (getLo getHi : α → Nat) (check : α → Bool)
    (startN endN : Nat) (cells : List α)
    (hck : checkNatCoverNE getLo getHi check startN endN cells = true) :
    ∀ X : Nat, startN ≤ X → X ≤ endN →
      ∃ c ∈ cells, getLo c ≤ X ∧ X ≤ getHi c ∧ check c = true := by
  have hgo : ∀ (cs : List α) (cur X : Nat),
      checkNatCoverNE.go getLo getHi check endN cur cs = true →
      cur ≤ X → X ≤ endN →
      ∃ c ∈ cs, getLo c ≤ X ∧ X ≤ getHi c ∧ check c = true := by
    intro cs
    induction cs with
    | nil => intro cur X h; simp [checkNatCoverNE.go] at h
    | cons c tl ih =>
      intro cur X h hlo hhi
      cases tl with
      | nil =>
        simp only [checkNatCoverNE.go, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨h1, h2⟩, h3⟩
        exact ⟨c, List.mem_cons_self .., by omega, by omega, h3⟩
      | cons c2 rest =>
        simp only [checkNatCoverNE.go, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨h1, _⟩, h3⟩, hrest⟩
        by_cases hle : X ≤ getHi c
        · exact ⟨c, List.mem_cons_self .., by omega, hle, h3⟩
        · rcases ih (getHi c) X hrest (by omega) hhi with ⟨c', hc', hlo', hhi', hck'⟩
          exact ⟨c', List.mem_cons_of_mem c hc', hlo', hhi', hck'⟩
  intro X hlo hhi
  exact hgo cells startN X hck hlo hhi

def checkW4Strip (p q a b T cap mtol stol : Nat) (s : W4Strip) : Bool :=
  match s.mode with
  | 0 => fanoCheck p s.x s.y T cap 0 mtol
  | 1 =>
    decide (s.x > 0) && decide (s.y - s.x ≤ w4N / 2) &&
    match momentsBounds s.x s.y a b with
    | none => true
    | some (u0, w0) =>
      let yy := ceilDiv (s.y * s.y) w4N
      decide (scanMUpper q s.x s.y u0 w0 stol 40 0 (ceilDiv yy 2) (max 1 s.y) < 0)
  | _ =>
    decide (s.x > 0) && decide (s.y - s.x ≤ w4N / 2) &&
    match momentsBounds s.x s.y a b with
    | none => true
    | some (u0, w0) =>
      let yy := ceilDiv (s.y * s.y) w4N
      let M := scanMUpper q s.x s.y u0 w0 stol 40 0 (ceilDiv yy 2) (max 1 s.y)
      let bonusInt := ((5 * s.x * s.x / (21 * w4N) : Nat) - M) / 6
      decide (M < 0) || (decide (bonusInt > 0) && fanoCheck p s.x s.y T cap bonusInt.toNat mtol)

def checkW4Interval (t1 t2 : List SpecCol6 × Nat) (iv : W4Interval) : Bool :=
  let (a, b, R, T, cap) := capsTuple t1 t2 iv.q
  let mtol := max 2 ((iv.q - iv.p) / 16)
  let stol := max (w4N / 256) ((iv.q - iv.p) / 8)
  checkNatCoverNE W4Strip.x W4Strip.y (checkW4Strip iv.p iv.q a b T cap mtol stol) 0 R iv.strips

end LiebP1.PSL27W4
