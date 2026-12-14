module

public import Wowii384b.JointEarSound
public import Wowii384b.JointEarLemmas

@[expose] public section

/-!
# JointEar soundness: the one-ear joint-region data
-/

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar
open SimpleGraph Finset UniformCert OtherBridge

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- A one-ear core presented as a joint-region pattern `s`. -/
structure JointData (s : JSpec) where
  piv : List α
  groups : List (Finset α)
  e₁ : α
  x : α
  y : α
  piv_nodup : piv.Nodup
  piv_set : PivotSet G piv.toFinset
  piv_counts : piv.map G.numTrianglesAtVertex = s.pivots
  piv_deg : ∀ p ∈ piv, (G.neighborFinset p).card = s.degree
  piv_le2 : piv.length ≤ 2
  groups_len : groups.length = s.types.length
  groups_card : groups.map Finset.card = s.sizes
  groups_disj : ∀ i < groups.length, ∀ j < groups.length, i ≠ j →
    Disjoint (groups.getD i ∅) (groups.getD j ∅)
  groups_cover : ∀ v, (v ∈ core G ∧ v ∉ piv) ↔ ∃ a < groups.length, v ∈ groups.getD a ∅
  mask_piv : ∀ a < groups.length, ∀ v ∈ groups.getD a ∅, ∀ i (hi : i < piv.length),
    (G.Adj v piv[i] ↔ bit (s.tyOf a) i = true)
  mask_unused : ∀ a < groups.length, ∀ i, piv.length ≤ i → i < 2 → bit (s.tyOf a) i = false
  mask_end : ∀ a < groups.length, ∀ v ∈ groups.getD a ∅, ((v = x ∨ v = y) ↔ bit (s.tyOf a) 3 = true)
  mask_A : ∀ a < groups.length, bit (s.tyOf a) 2 = false
  mask_ge : ∀ a < groups.length, (4 ≤ s.tyOf a ↔ bit (s.tyOf a) 3 = true)
  kind_one : s.kind = 0
  ear_one : lowTri G = {e₁}
  hx : x ∈ core G
  hy : y ∈ core G
  hxy : G.Adj x y
  he₁x : G.Adj e₁ x
  he₁y : G.Adj e₁ y
  hNe₁ : G.neighborFinset e₁ = {x, y}
  hq : s.q = min 3 (coreNeighbors G x ∩ coreNeighbors G y).card
  hlow : s.low = decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
      (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1))
  regime : (s.degree = 3 ∧ piv.toFinset = pivots G) ∨
    (s.degree = 4 ∧ pivots G = ∅ ∧
      (s.pivots = [] → ∀ v ∈ core G, v ≠ x → v ≠ y → 5 ≤ (coreNeighbors G v).card))

namespace JointData
variable {G} {s : JSpec} (D : JointData G s)

noncomputable def U : Finset α := core G \ D.piv.toFinset

open Classical in
noncomputable def gidx (v : α) : ℕ :=
  if h : ∃ a < D.groups.length, v ∈ D.groups.getD a ∅ then Classical.choose h else 0

def Zof (v : α) : List ℕ :=
  (List.range D.groups.length).map fun i => (G.neighborFinset v ∩ D.groups.getD i ∅).card

def bOf (v : α) : ℕ := if v = D.x ∨ v = D.y then 1 else 0

def plan (R : List ℕ) : Plan α := D.groups.zip R

/-- Pivots selected by draw vector `R`, plus the ear when both endpoints are drawn. -/
def bonusSet (R : List ℕ) : Finset α :=
  ((List.range D.piv.length).filter (fun i => 2 ≤ tot R (s.inT i))).toFinset.image (fun i => D.piv.getD i D.x) ∪
    (if tot R s.inB = 2 then {D.e₁} else ∅)

end JointData

variable {G}

/-- Remaining ordinary common neighbors (the last goal entry). -/
def remainingOf (s : JSpec) : ℕ := (if s.kind = 0 then Int.ofNat s.q - Int.ofNat s.commonPivots else 0).toNat

/-- Check all options of group `a`. -/
def checkRestrictedGroup (allow : ℕ → List ℕ → Bool) (s : JSpec) (c : JCert) (remaining : ℕ) (a : ℕ) : Bool :=
  (vecs (s.Mof a)).all fun Z =>
    !allow a Z || optSkip s remaining a Z ||
    (bRange s a Z).all fun b =>
      skipB s a Z b || floorsOk s c.floors (optCap s a Z b) (decide (4 ≤ s.tyOf a)) (optVal s c a Z b)

/-- Structural sanity, modes, signs, every group, and the positive score. -/
def checkRestricted (allow : ℕ → List ℕ → Bool) (s : JSpec) (c : JCert) : Bool :=
  let K := s.h / 2
  let remaining : ℤ := if s.kind = 0 then Int.ofNat s.q - Int.ofNat s.commonPivots else 0
  (s.sizes.sum == s.n && s.types.length == s.sizes.length && true && c.floors.length == s.ranks.length &&
   (List.range s.pivots.length).all (fun i => tot s.sizes (s.inT i) == s.degree) &&
   tot s.sizes s.inB == 2 && decide (0 ≤ remaining) &&
   c.prices.length == (s.goal remaining.toNat).length &&
   (!(s.kind = 0 && s.q = 3) || decide ((c.prices.getLast?.getD 0) ≤ 0))) &&
  c.modes.all (fun (R, _) => R.length == s.sizes.length && (R.zip s.sizes).all (fun (r, m) => decide (r ≤ m)) &&
    (s.modeBonus R).isSome) &&
  (List.range s.types.length).all (fun a => checkRestrictedGroup allow s c remaining.toNat a) &&
  decide (0 < (c.modes.map fun (R, w) =>
      Int.ofNat w * Int.ofNat (prodChoose s.sizes R) * (Int.ofNat ((s.modeBonus R).getD 0) - Int.ofNat K)).sum -
    dotZ c.prices (s.goal remaining.toNat) + c.floors.sum)

theorem restrict_all {s : JSpec} {c : JCert} (hc : checkJointEar s c = true) :
    checkRestricted (fun _ _ => true) s c = true := by
  unfold checkRestricted checkJointEar at *
  simp only [checkRestrictedGroup, Bool.not_true, Bool.false_or, Bool.and_true, Bool.and_eq_true] at *
  unfold checkGroup at hc
  grind

end WrittenOnTheWallII.GraphConjecture384b.JointEar
