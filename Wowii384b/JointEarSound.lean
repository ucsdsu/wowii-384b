module

public import Wowii384b.JointEar

@[expose] public section

/-!
# JointEar soundness, part S1: stratified histogram equals the checker's `success`
-/

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar
open SimpleGraph Finset UniformCert OtherBridge

/-- Profile of independent draws over groups with sizes `M`, target-neighbor counts `Z`
and draw sizes `R`. -/
def histList : List ℕ → List ℕ → List ℕ → Profile
  | m :: ms, z :: zs, r :: rs => (group m z r).combine (histList ms zs rs)
  | _, _, _ => ⟨1, 1, 0⟩

theorem histList_total (M Z R : List ℕ) (hZ : Z.length = M.length) (hR : R.length = M.length) :
    (histList M Z R).total = prodChoose M R := by
  induction M generalizing Z R with
  | nil => cases Z <;> cases R <;> simp [histList, prodChoose]
  | cons m ms ih =>
    match Z, R with
    | z :: zs, r :: rs =>
      simp only [List.length_cons, add_left_inj] at hZ hR
      simp [histList, prodChoose, Profile.combine, group, ih zs rs hZ hR, chooseF_eq]

theorem histList_zero (M Z R : List ℕ) (hZ : Z.length = M.length) (hR : R.length = M.length) :
    (histList M Z R).zero = prodAvoid M Z R := by
  induction M generalizing Z R with
  | nil => cases Z <;> cases R <;> simp [histList, prodAvoid]
  | cons m ms ih =>
    match Z, R with
    | z :: zs, r :: rs =>
      simp only [List.length_cons, add_left_inj] at hZ hR
      simp [histList, prodAvoid, Profile.combine, group, ih zs rs hZ hR, chooseF_eq]

/-- The one-hit count as an indexed sum. -/
def oneSum (M Z R : List ℕ) : ℕ :=
  ((List.range Z.length).map fun i => Z.getD i 0 * prodMiss M Z R i).sum

theorem oneSum_cons (m z r : ℕ) (ms zs rs : List ℕ) :
    oneSum (m :: ms) (z :: zs) (r :: rs) =
      z * (if r = 0 then 0 else chooseF (m - z) (r - 1)) * prodAvoid ms zs rs +
        chooseF (m - z) r * oneSum ms zs rs := by
  unfold oneSum
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  simp only [List.getD_cons_zero, prodMiss, Function.comp_def, List.getD_cons_succ]
  rw [mul_assoc]
  congr 1
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro i _
  ring

theorem histList_one (M Z R : List ℕ) (hZ : Z.length = M.length) (hR : R.length = M.length) :
    (histList M Z R).one = oneSum M Z R := by
  induction M generalizing Z R with
  | nil =>
    cases Z with
    | nil => cases R <;> simp [histList, oneSum]
    | cons _ _ => simp at hZ
  | cons m ms ih =>
    match Z, R with
    | z :: zs, r :: rs =>
      simp only [List.length_cons, add_left_inj] at hZ hR
      rw [oneSum_cons, histList, Profile.combine, ih zs rs hZ hR, histList_zero ms zs rs hZ hR]
      simp only [group, chooseF_eq]
      split_ifs <;> ring

/-- The checker's `success` is the stratified success count for `need ≤ 2`. -/
theorem success_eq_histList (M Z R : List ℕ) (hZ : Z.length = M.length) (hR : R.length = M.length)
    (need : ℕ) (hn : need ≤ 2) :
    success M Z R need = (histList M Z R).success need := by
  unfold success Profile.success
  rw [histList_total M Z R hZ hR, histList_zero M Z R hZ hR, histList_one M Z R hZ hR]
  unfold oneSum
  interval_cases need <;> simp

end WrittenOnTheWallII.GraphConjecture384b.JointEar

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar
open SimpleGraph Finset UniformCert OtherBridge

/-! ## Checker extraction -/

theorem mem_vecs (M Z : List ℕ) :
    Z ∈ vecs M ↔ Z.length = M.length ∧ ∀ i < Z.length, Z.getD i 0 ≤ M.getD i 0 := by
  induction M generalizing Z with
  | nil => cases Z <;> simp [vecs]
  | cons m ms ih =>
    cases Z with
    | nil => simp [vecs]
    | cons z zs =>
      simp only [vecs, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, add_left_inj]
      constructor
      · rintro ⟨z', hz', zs', hzs', rfl, rfl⟩
        obtain ⟨hl, hle⟩ := (ih zs').mp hzs'
        refine ⟨hl, fun i hi => ?_⟩
        cases i with
        | zero => simpa using Nat.lt_succ_iff.mp hz'
        | succ i => simpa using hle i (by omega)
      · rintro ⟨hl, hle⟩
        refine ⟨z, Nat.lt_succ_iff.mpr (by simpa using hle 0 (by simp)), zs, (ih zs).mpr
          ⟨hl, fun i hi => by simpa using hle (i + 1) (by simp; omega)⟩, rfl, rfl⟩

theorem profile_success_antitone (P : Profile) {a b : ℕ} (hab : a ≤ b) :
    P.success b ≤ P.success a := by
  unfold Profile.success
  split_ifs <;> omega

end WrittenOnTheWallII.GraphConjecture384b.JointEar
