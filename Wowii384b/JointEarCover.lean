module

public import Wowii384b.JointEar

@[expose] public section

/-!
# JointEar coverage: every one-ear pattern parameter is empty, vacuous, or certified

`mkSpec` mirrors `export_joint_ear.joint_spec` for one ear. Region counts are indexed by
pivot mask `0..3`. Endpoints move from mask `t` to type `t + 8`.
-/

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar
open OtherBridge

deriving instance DecidableEq for JSpec

/-- Type counts for masks `0..3` and endpoint types `8..11` (as integers, to detect negatives). -/
def typeCount (n : ℕ) (reg : List ℕ) (ex ey : ℕ) (t : ℕ) : ℤ :=
  if t < 4 then
    (if t = 0 then (n : ℤ) - (reg.sum : ℤ) else (reg.getD (t - 1) 0 : ℤ)) -
      (if ex = t then 1 else 0) - (if ey = t then 1 else 0)
  else (if ex + 8 = t then 1 else 0) + (if ey + 8 = t then 1 else 0)

def allTypes : List ℕ := [0, 1, 2, 3, 8, 9, 10, 11]

/-- `reg` lists the counts of pivot masks `1, 2, 3` (only those below `2 ^ pivots.length` matter). -/
def mkSpec (h degree : ℕ) (pivots reg : List ℕ) (ex ey q : ℕ) (low : Bool) : Option JSpec :=
  let n := h - 2 - pivots.length
  if allTypes.all (fun t => decide (0 ≤ typeCount n reg ex ey t)) then
    let types := allTypes.filter fun t => decide (0 < typeCount n reg ex ey t)
    some ⟨h, 0, degree, pivots, types, types.map fun t => (typeCount n reg ex ey t).toNat, q, low⟩
  else none

def remainingZ (s : JSpec) : ℤ := Int.ofNat s.q - Int.ofNat s.commonPivots

/-- Region count lists enumerated for a pivot pattern (mirrors `verify_v7.patterns` and the degree-4 case). -/
def regions (degree : ℕ) (pivots : List ℕ) : List (List ℕ) :=
  if degree = 4 then (if pivots.isEmpty then [[]] else [[4]])
  else match pivots.length with
    | 1 => [[3]]
    | 2 => (List.range 3).map fun c => [3 - c, 3 - c, c]
    | _ => [[]]

def endMasks (p : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 ^ p)).flatMap fun a => ((List.range (2 ^ p)).filter (a ≤ ·)).map (a, ·)

def qlows (degree : ℕ) (pivots : List ℕ) (ex ey : ℕ) : List (ℕ × Bool) :=
  ((List.range 4).flatMap fun q => [(q, false), (q, true)]).filter fun (q, low) =>
    !(low && (decide (2 ≤ q) || pivots.contains 2)) &&
    !(degree == 4 && ex + ey == 2 && q == 0) &&
    !(degree == 4 && !pivots.isEmpty && decide (pinCap 4 (ex + ey) q low < pivots.getD 0 0))

def oneCases : List (ℕ × List ℕ) :=
  [(3, [2]), (3, [3]), (3, [2, 3]), (4, []), (4, [2]), (4, [3]), (4, [4]), (4, [5])]

/-- Every enumerated one-ear parameter is empty, vacuous, or carries a listed spec. -/
def coveredOne (h : ℕ) (specs : List JSpec) : Bool :=
  oneCases.all fun (degree, pivots) =>
    (regions degree pivots).all fun reg =>
      (endMasks pivots.length).all fun (ex, ey) =>
        (qlows degree pivots ex ey).all fun (q, low) =>
          match mkSpec h degree pivots reg ex ey q low with
          | none => true
          | some s => decide (remainingZ s < 0) || specs.contains s

theorem coveredOne_sound {h : ℕ} {specs : List JSpec} (hc : coveredOne h specs = true)
    {degree : ℕ} {pivots reg : List ℕ} {ex ey q : ℕ} {low : Bool}
    (hcase : (degree, pivots) ∈ oneCases) (hreg : reg ∈ regions degree pivots)
    (hend : (ex, ey) ∈ endMasks pivots.length) (hql : (q, low) ∈ qlows degree pivots ex ey)
    {s : JSpec} (hs : mkSpec h degree pivots reg ex ey q low = some s) (hrem : 0 ≤ remainingZ s) :
    s ∈ specs := by
  unfold coveredOne at hc
  simp only [List.all_eq_true] at hc
  have := hc _ hcase _ hreg _ hend _ hql
  rw [hs] at this
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at this
  exact this.resolve_left (by omega)

end WrittenOnTheWallII.GraphConjecture384b.JointEar
