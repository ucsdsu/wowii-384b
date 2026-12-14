module

public import Wowii384b.JointEarOption
public import Wowii384b.JointEarMode

@[expose] public section

/-! S4: one-ear joint-region certificates close their pattern. -/

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar
open SimpleGraph Finset UniformCert OtherBridge

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

omit [Fintype α] [DecidableEq α] in
theorem finset_sum_list_map {β : Type*} (S : Finset α) (L : List β) (f : α → β → ℤ) :
    ∑ v ∈ S, (L.map (f v)).sum = (L.map fun m => ∑ v ∈ S, f v m).sum := by
  induction L with
  | nil => simp
  | cons m L ih => simp [Finset.sum_add_distrib, ih]

/-- S4.5: the checker's positive score. -/
theorem score_pos {s : JSpec} {c : JCert} (hc : checkJointEar s c = true) :
    0 < (c.modes.map fun (R, w) =>
        Int.ofNat w * Int.ofNat (prodChoose s.sizes R) * (Int.ofNat ((s.modeBonus R).getD 0) - Int.ofNat (s.h / 2))).sum -
      dotZ c.prices (s.goal (remainingOf s)) + c.floors.sum := by
  unfold checkJointEar at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.2

/-- Facts the checker certifies about every group. -/
theorem checkGroups {s : JSpec} {c : JCert} (hc : checkJointEar s c = true) :
    ∀ a < s.types.length, checkGroup s c (remainingOf s) a = true := by
  unfold checkJointEar at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  exact hc.1.2

theorem floors_len {s : JSpec} {c : JCert} (hc : checkJointEar s c = true) :
    c.floors.length = s.ranks.length := by
  unfold checkJointEar at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact hc.1.1.1.1.1.1.1.1.2

/-- S4.5: the checker's positive score. -/
theorem restricted_score_pos {allow : ℕ → List ℕ → Bool} {s : JSpec} {c : JCert} (hc : checkRestricted allow s c = true) :
    0 < (c.modes.map fun (R, w) =>
        Int.ofNat w * Int.ofNat (prodChoose s.sizes R) * (Int.ofNat ((s.modeBonus R).getD 0) - Int.ofNat (s.h / 2))).sum -
      dotZ c.prices (s.goal (remainingOf s)) + c.floors.sum := by
  unfold checkRestricted at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.2

/-- Facts the checker certifies about every group. -/
theorem restricted_groups {allow : ℕ → List ℕ → Bool} {s : JSpec} {c : JCert} (hc : checkRestricted allow s c = true) :
    ∀ a < s.types.length, checkRestrictedGroup allow s c (remainingOf s) a = true := by
  unfold checkRestricted at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  exact hc.1.2

theorem restricted_len {allow : ℕ → List ℕ → Bool} {s : JSpec} {c : JCert} (hc : checkRestricted allow s c = true) :
    c.floors.length = s.ranks.length := by
  unfold checkRestricted at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact hc.1.1.1.1.1.1.1.1.2

theorem joint_ear_sound_restricted {allow : ℕ → List ℕ → Bool} (hE : EarCore G) {s : JSpec} {c : JCert} (D : JointData G s)
    (hcard : (counts G).card = s.h) (hodd : s.h % 2 = 1) (hc : checkRestricted allow s c = true)
    (hcp : s.commonPivots = (D.piv.toFinset.filter fun p => G.Adj p D.x ∧ G.Adj p D.y).card)
    (hok : ∀ v ∈ D.U, allow (D.gidx v) (D.Zof v) = true)
    (hdeg : s.pivots = [] → s.degree = 4) :
    ∃ S, Feasible G S ∧ (s.h + 1) / 2 ≤ S.card := by
  by_contra hcon
  push Not at hcon
  have hno : ∀ S, Feasible G S → S.card ≤ s.h / 2 := fun S hS => by have := hcon S hS; omega
  have hpair : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2 := by
    rintro ⟨A, B, hA, hB, hAB⟩
    have := hno A hA; have := hno B hB; have := hE.card_eq; omega
  have hfl : ∀ v ∈ D.U, floorsOk s c.floors (optCap s (D.gidx v) (D.Zof v) (D.bOf v))
      (decide (4 ≤ s.tyOf (D.gidx v))) (optVal s c (D.gidx v) (D.Zof v) (D.bOf v)) = true := by
    intro v hv
    obtain ⟨hZ, hsk, hb, hsb, -, -, ha⟩ := D.vertex_option hE hpair hdeg hv
    have hg := restricted_groups hc _ ha
    unfold checkRestrictedGroup at hg
    rw [List.all_eq_true] at hg
    have hg' := hg _ hZ
    rw [hok v hv, Bool.not_true, Bool.false_or, hsk, Bool.false_or, List.all_eq_true] at hg'
    have := hg' _ hb
    rwa [hsb, Bool.false_or] at this
  have h1 := D.floors_le hE hcard (restricted_len hc)
    (fun v hv => (D.vertex_option hE hpair hdeg hv).2.2.2.2.1) (fun v hv => (D.vertex_option hE hpair hdeg hv).2.2.2.2.2.1) hfl
  have h2 := D.flow_le_restricted hE hc hcp
  have h4 := restricted_score_pos hc
  -- expand the values: sum over vertices of the per-mode weighted successes plus the flows
  have hval : ∑ v ∈ D.U, optVal s c (D.gidx v) (D.Zof v) (D.bOf v) =
      (c.modes.map fun (R, w) => (w : ℤ) *
        ∑ v ∈ D.U, (success (s.Mof (D.gidx v)) (D.Zof v) R (2 - D.bOf v - unsel s (D.gidx v) R) : ℤ)).sum +
      ∑ v ∈ D.U, dotZ c.prices (optFlow s (D.gidx v) (D.Zof v)) := by
    unfold optVal
    rw [Finset.sum_add_distrib, finset_sum_list_map]
    congr 1
    congr 1
    apply List.map_congr_left
    intro ⟨R, w⟩ _
    simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Finset.mul_sum]
  have h3 : (c.modes.map fun (R, w) => (w : ℤ) *
        ∑ v ∈ D.U, (success (s.Mof (D.gidx v)) (D.Zof v) R (2 - D.bOf v - unsel s (D.gidx v) R) : ℤ)).sum ≤
      (c.modes.map fun (R, w) => (w : ℤ) * ((prodChoose s.sizes R : ℤ) *
        ((s.h / 2 : ℕ) - ((s.modeBonus R).getD 0 : ℕ)))).sum := by
    apply List.sum_le_sum
    intro ⟨R, w⟩ hR
    exact mul_le_mul_of_nonneg_left (D.mode_le_restricted hE hc hno hR) (by positivity)
  have hcancel : (c.modes.map fun (R, w) =>
        Int.ofNat w * Int.ofNat (prodChoose s.sizes R) * (Int.ofNat ((s.modeBonus R).getD 0) - Int.ofNat (s.h / 2))).sum +
      (c.modes.map fun (R, w) => (w : ℤ) * ((prodChoose s.sizes R : ℤ) *
        ((s.h / 2 : ℕ) - ((s.modeBonus R).getD 0 : ℕ)))).sum = 0 := by
    rw [← List.sum_map_add]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨⟨R, w⟩, _, rfl⟩ := List.mem_map.mp hz
    simp only [Int.ofNat_eq_natCast]
    ring
  linarith

theorem joint_ear_sound (hE : EarCore G) {s : JSpec} {c : JCert} (D : JointData G s)
    (hcard : (counts G).card = s.h) (hodd : s.h % 2 = 1) (hc : checkJointEar s c = true)
    (hdeg : s.pivots = [] → s.degree = 4) :
    ∃ S, Feasible G S ∧ (s.h + 1) / 2 ≤ S.card := by
  refine joint_ear_sound_restricted hE D hcard hodd (restrict_all hc) ?_ (fun _ _ => rfl) hdeg
  apply D.commonPivots_eq
  intro g hg
  have hgs : g < s.sizes.length := by rw [← D.groups_card, List.length_map]; exact hg
  have hsize : s.sizes[g] = (D.groups.getD g ∅).card := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some]
    simp [← D.groups_card]
  unfold checkJointEar at hc
  simp only [Bool.and_eq_true] at hc
  rw [← card_pos, ← hsize]
  simpa using List.all_eq_true.mp hc.1.1.1.1.1.1.1.1.1.2 _ (List.getElem_mem hgs)

end WrittenOnTheWallII.GraphConjecture384b.JointEar
