module

public import Wowii384b.EarBridge

@[expose] public section

/-!
# JointEar: on-the-fly kernel checker for Round 7 §6 / Round 8 joint-region certificates

Mirrors `joint_spec` / `check` in `export_joint_ear.py` (itself `verify_v8.joint` with raw
per-mode success counts and per-mode weights). Soundness is proved separately.
-/

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar
open OtherBridge

/-- A joint-region pattern. `kind`: 0 one ear, 1 shared endpoint, 2 matching.
`types` are group masks: bits `0..p-1` pivot triples, bit 2 (value 4) the A endpoints,
bit 3 (value 8) the B endpoints. -/
structure JSpec where
  h : ℕ
  kind : ℕ
  degree : ℕ
  pivots : List ℕ
  types : List ℕ
  sizes : List ℕ
  q : ℕ
  low : Bool

/-- Certificate: draw vectors with nonnegative weights, signed prices, one floor per rank. -/
structure JCert where
  modes : List (List ℕ × ℕ)
  prices : List ℤ
  floors : List ℤ

def bit (t j : ℕ) : Bool := t / 2 ^ j % 2 == 1

/-- Sum of the entries of `row` at positions where `sel` is true. -/
def tot : List ℕ → List Bool → ℕ
  | x :: xs, b :: bs => (if b then x else 0) + tot xs bs
  | _, _ => 0

/-- All vectors `Z` with `Z ≤ M` componentwise. -/
def vecs : List ℕ → List (List ℕ)
  | [] => [[]]
  | m :: ms => (List.range (m + 1)).flatMap fun z => (vecs ms).map (z :: ·)

def prodChoose : List ℕ → List ℕ → ℕ
  | m :: ms, r :: rs => chooseF m r * prodChoose ms rs
  | _, _ => 1

def prodAvoid : List ℕ → List ℕ → List ℕ → ℕ
  | m :: ms, z :: zs, r :: rs => chooseF (m - z) r * prodAvoid ms zs rs
  | _, _, _ => 1

/-- `∏ C(M_l - Z_l, R_l - [l = i])`, zero when `R_i = 0` would be decremented. -/
def prodMiss : List ℕ → List ℕ → List ℕ → ℕ → ℕ
  | m :: ms, z :: zs, r :: rs, 0 => (if r = 0 then 0 else chooseF (m - z) (r - 1)) * prodAvoid ms zs rs
  | m :: ms, z :: zs, r :: rs, i + 1 => chooseF (m - z) r * prodMiss ms zs rs i
  | _, _, _, _ => 1

/-- Draws of `R` avoiding the target with at least `need` hits on its `Z` neighbors. -/
def success (M Z R : List ℕ) (need : ℕ) : ℕ :=
  let good := prodChoose M R
  let miss0 := if 0 < need then prodAvoid M Z R else 0
  let one := if need = 2 then
      ((List.range Z.length).map fun i => Z.getD i 0 * prodMiss M Z R i).sum
    else 0
  good - miss0 - one

def dotZ : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotZ as bs
  | _, _ => 0

def JSpec.n (s : JSpec) : ℕ := s.h - 2 - s.pivots.length
def JSpec.ranks (s : JSpec) : List ℕ := expectedRanks 2 s.n s.pivots
def JSpec.inA (s : JSpec) : List Bool := s.types.map (bit · 2)
def JSpec.inB (s : JSpec) : List Bool := s.types.map (bit · 3)
def JSpec.inT (s : JSpec) (i : ℕ) : List Bool := s.types.map (bit · i)
def JSpec.pairs (s : JSpec) : List (ℕ × ℕ) :=
  (List.range s.types.length).flatMap fun i =>
    ((List.range s.types.length).filter (i < ·)).map (i, ·)

/-- Number of pivots whose triple contains both marked endpoints (one-ear only). -/
def JSpec.commonPivots (s : JSpec) : ℕ :=
  ((List.range s.pivots.length).filter fun i =>
    (List.range s.types.length).all fun g => !(bit (s.types.getD g 0) 3) || bit (s.types.getD g 0) i).length

/-- Mode bonus (selected pivots plus earned ears), or `none` if the draw is not allowed. -/
def JSpec.modeBonus (s : JSpec) (R : List ℕ) : Option ℕ :=
  let x := tot R s.inA
  let y := tot R s.inB
  let sel := ((List.range s.pivots.length).filter fun i => 2 ≤ tot R (s.inT i)).length
  if s.kind = 1 then
    if 0 < x ∧ y ≠ 2 then none else some (2 * x + sel)
  else if x = 1 ∨ y = 1 then none else some ((x + y) / 2 + sel)

def JSpec.goal (s : JSpec) (remaining : ℕ) : List ℤ :=
  s.sizes.map (Int.ofNat ·) ++ s.pairs.map (fun _ => 0) ++ s.pivots.map (fun z => Int.ofNat (2 * z)) ++
    (if s.kind = 0 then [Int.ofNat remaining] else [])

/-- Every eligible rank floor is at most `val`. -/
def floorsOk (s : JSpec) (floors : List ℤ) (cap : ℕ) (root : Bool) (val : ℤ) : Bool :=
  (s.ranks.zip floors).all fun (rk, f) => !(decide (rk ≤ cap) && (!s.low || rk != 2 || root)) || decide (f ≤ val)

def JSpec.tyOf (s : JSpec) (a : ℕ) : ℕ := s.types.getD a 0
def JSpec.jOf (s : JSpec) (a : ℕ) : ℕ := (List.range 2).countP fun i => bit (s.tyOf a) i
def JSpec.Mof (s : JSpec) (a : ℕ) : List ℕ :=
  (List.range s.sizes.length).map fun i => s.sizes.getD i 0 - (if i = a then 1 else 0)
def JSpec.linksOf (s : JSpec) (a : ℕ) (Z : List ℕ) : List ℕ :=
  (List.range s.pivots.length).map fun i => if bit (s.tyOf a) i then tot Z (s.inT i) else 0

/-- Options of group `a` with neighbor vector `Z` that the checker skips (impossible for real vertices). -/
def optSkip (s : JSpec) (remaining a : ℕ) (Z : List ℕ) : Bool :=
  let t := s.tyOf a
  let aA := bit t 2
  let aB := bit t 3
  let x := tot Z s.inA
  let y := tot Z s.inB
  let d := Z.sum + s.jOf a
  let links := s.linksOf a Z
  (if s.kind = 1 then (aA && y != 2) || (aB && x != 1) else (aA && x != 1) || (aB && y != 1)) ||
  (s.kind = 0 && ((aB && decide (d < s.q + 1)) || (y == 2 && remaining == 0 && decide (s.q < 3)))) ||
  (List.range s.pivots.length).any fun i =>
    bit t i && !(decide (s.pivots.getD i 0 - chooseF (s.degree - 1) 2 ≤ links.getD i 0) &&
      decide (links.getD i 0 ≤ min (s.degree - 1) (s.pivots.getD i 0)))

/-- Support values `b` enumerated for an option. -/
def bRange (s : JSpec) (a : ℕ) (Z : List ℕ) : List ℕ :=
  let t := s.tyOf a
  let start := if s.kind = 1 && bit t 2 then 2 else (if 4 ≤ t then 1 else 0)
  let stop := if s.kind = 0 then start else min (Z.sum + s.jOf a) (if s.kind = 1 then 2 else 1)
  (List.range (stop + 1 - start)).map (· + start)

def skipB (s : JSpec) (a : ℕ) (Z : List ℕ) (b : ℕ) : Bool :=
  let d := Z.sum + s.jOf a
  decide (d + b < 3) || (b == 0 && decide (d < (if s.kind = 0 && s.pivots.isEmpty then 5 else 4)))

def optCap (s : JSpec) (a : ℕ) (Z : List ℕ) (b : ℕ) : ℕ :=
  let x := tot Z s.inA
  let y := tot Z s.inB
  let k := Z.sum
  let d := k + s.jOf a
  let missing := ((List.range s.pivots.length).map fun i =>
    if tot Z (s.inT i) = s.degree then chooseF s.degree 2 - s.pivots.getD i 0 else 0).foldl max 0
  let cap0 := chooseF k 2 + (s.linksOf a Z).sum - missing + (if b = 2 then d else b)
  let cap1 := if s.kind = 0 && 0 < b && s.q < 3 then min cap0 (chooseF (d - 1) 2 + s.q + 1) else cap0
  if b = 0 && (s.degree = 4 || s.jOf a = 0) then
    (if s.kind = 0 then min cap1 (pinCap d y s.q s.low)
     else if (s.kind = 1 && x == 0 && decide (y < 2)) || (s.kind != 1 && min x y == 0) then min cap1 (3 * (d - 1) / 2)
     else min cap1 (max (chooseF (d - 1) 2 + 1) (2 * d - 3)))
  else cap1

def optFlow (s : JSpec) (a : ℕ) (Z : List ℕ) : List ℤ :=
  (List.range s.types.length).map (fun i => if i = a then 1 else 0) ++
  s.pairs.map (fun (i, l) => if a = i then Int.ofNat (Z.getD l 0) else if a = l then -Int.ofNat (Z.getD i 0) else 0) ++
  (s.linksOf a Z).map (Int.ofNat ·) ++ (if s.kind = 0 then [if tot Z s.inB = 2 then 1 else 0] else [])

/-- Number of pivot neighbors of group `a` left unselected by draw `R`. -/
def unsel (s : JSpec) (a : ℕ) (R : List ℕ) : ℕ :=
  ((List.range s.pivots.length).filter fun i => bit (s.tyOf a) i && decide (tot R (s.inT i) < 2)).length

def optVal (s : JSpec) (c : JCert) (a : ℕ) (Z : List ℕ) (b : ℕ) : ℤ :=
  (c.modes.map fun (R, w) => Int.ofNat (w * success (s.Mof a) Z R (2 - b - unsel s a R))).sum +
    dotZ c.prices (optFlow s a Z)

/-- Check all options of group `a`. -/
def checkGroup (s : JSpec) (c : JCert) (remaining : ℕ) (a : ℕ) : Bool :=
  (vecs (s.Mof a)).all fun Z =>
    optSkip s remaining a Z ||
    (bRange s a Z).all fun b =>
      skipB s a Z b || floorsOk s c.floors (optCap s a Z b) (decide (4 ≤ s.tyOf a)) (optVal s c a Z b)

/-- Structural sanity, modes, signs, every group, and the positive score. -/
def checkJointEar (s : JSpec) (c : JCert) : Bool :=
  let K := s.h / 2
  let remaining : ℤ := if s.kind = 0 then Int.ofNat s.q - Int.ofNat s.commonPivots else 0
  (s.sizes.sum == s.n && s.types.length == s.sizes.length && s.sizes.all (0 < ·) && c.floors.length == s.ranks.length &&
   (List.range s.pivots.length).all (fun i => tot s.sizes (s.inT i) == s.degree) &&
   tot s.sizes s.inB == 2 && decide (0 ≤ remaining) &&
   c.prices.length == (s.goal remaining.toNat).length &&
   (!(s.kind = 0 && s.q = 3) || decide ((c.prices.getLast?.getD 0) ≤ 0))) &&
  c.modes.all (fun (R, _) => R.length == s.sizes.length && (R.zip s.sizes).all (fun (r, m) => decide (r ≤ m)) &&
    (s.modeBonus R).isSome) &&
  (List.range s.types.length).all (fun a => checkGroup s c remaining.toNat a) &&
  decide (0 < (c.modes.map fun (R, w) =>
      Int.ofNat w * Int.ofNat (prodChoose s.sizes R) * (Int.ofNat ((s.modeBonus R).getD 0) - Int.ofNat K)).sum -
    dotZ c.prices (s.goal remaining.toNat) + c.floors.sum)

end WrittenOnTheWallII.GraphConjecture384b.JointEar
