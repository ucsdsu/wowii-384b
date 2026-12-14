module

public import Wowii384b.ManyConditions
public import Wowii384b.ManyDispatch

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

private theorem earEnds_of_pair {e a b : α} (he : e ∈ lowTri G) (ha : a ∈ core G)
    (hb : b ∈ core G) (hab : G.Adj a b) (hN : G.neighborFinset e = {a, b}) :
    EarEnds (G := G) e a b :=
  ⟨he, ha, hb, (G.mem_neighborFinset ..).mp (hN ▸ by simp),
    (G.mem_neighborFinset ..).mp (hN ▸ by simp), hab, hN⟩

private theorem one_le_bOf {s : JSpec} (D : PairData G s) {e v : α}
    (he : e ∈ lowTri G) (hve : G.Adj v e) : 1 ≤ D.bOf v := by
  have := card_pos.mpr (show ((lowTri G).filter (G.Adj v)).Nonempty from ⟨e, mem_filter.mpr ⟨he, hve⟩⟩)
  unfold PairData.bOf
  omega

private theorem no_ear_of_bOf_zero {s : JSpec} (D : PairData G s) {v : α} (h : D.bOf v = 0) :
    ∀ e ∈ lowTri G, ¬ G.Adj v e := by
  intro e he hv
  have := one_le_bOf D he hv
  omega

private theorem inter_pair_card_of_mem {v a b : α} (hab : G.Adj a b)
    (hv : v ∈ ({a, b} : Finset α)) : (G.neighborFinset v ∩ {a, b}).card = 1 := by
  rcases mem_insert.mp hv with hv | hv
  · subst v
    have heq : G.neighborFinset a ∩ {a, b} = {b} := by
      ext w
      simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
      refine ⟨fun ⟨ha, hw⟩ => hw.resolve_left (fun h => (h ▸ ha : G.Adj a a).ne rfl), ?_⟩
      rintro rfl
      exact ⟨hab, Or.inr rfl⟩
    simp [heq]
  · have h : v = b := mem_singleton.mp hv
    subst v
    have heq : G.neighborFinset b ∩ {a, b} = {a} := by
      ext w
      simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
      refine ⟨fun ⟨hb, hw⟩ => hw.resolve_right (fun h => (h ▸ hb : G.Adj b b).ne rfl), ?_⟩
      rintro rfl
      exact ⟨hab.symm, Or.inl rfl⟩
    simp [heq]

private theorem pair_subset_U {s : JSpec} (D : PairData G s) {e a b : α}
    (E : EarEnds (G := G) e a b) : ({a, b} : Finset α) ⊆ D.U := by
  have hp {v : α} (hv : v ∈ core G) (hev : G.Adj e v) : v ∈ D.U := by
    rw [PairData.U, D.regime.2]
    exact mem_sdiff.mpr ⟨hv, ear_endpoint_not_pivot E.low hev⟩
  exact insert_subset_iff.mpr ⟨hp E.left E.edgeLeft, singleton_subset_iff.mpr (hp E.right E.edgeRight)⟩

private theorem shared_conditions (hE : EarCore G) {s : JSpec} (D : PairData G s)
    {e₁ e₂ c p₁ p₂ : α} (E₁ : EarEnds (G := G) e₁ c p₁) (E₂ : EarEnds (G := G) e₂ c p₂)
    (he : e₁ ≠ e₂) (hp : p₁ ≠ p₂)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2)
    (hk : s.kind = 1) (hA : D.A = {c}) (hB : D.B = {p₁, p₂}) : D.Conditions := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]
    exact singleton_subset_iff.mpr (pair_subset_U D E₁ (by simp))
  · rw [hB]
    exact insert_subset_iff.mpr ⟨pair_subset_U D E₁ (by simp),
      singleton_subset_iff.mpr (pair_subset_U D E₂ (by simp))⟩
  · intro v hv
    simp only [hk, hA, hB, ite_true, ne_eq, not_true_eq_false, false_implies, true_and,
      true_implies, false_and, or_false, mem_singleton, mem_insert]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro hvc
      subst v
      have h : G.neighborFinset c ∩ {p₁, p₂} = {p₁, p₂} := by
        apply inter_eq_right.mpr
        exact insert_subset_iff.mpr ⟨(G.mem_neighborFinset ..).mpr E₁.edge,
          singleton_subset_iff.mpr ((G.mem_neighborFinset ..).mpr E₂.edge)⟩
      simp [h, hp]
    · rintro (rfl | rfl)
      · rw [inter_eq_right.mpr (singleton_subset_iff.mpr ((G.mem_neighborFinset ..).mpr E₁.edge.symm)), card_singleton]
      · rw [inter_eq_right.mpr (singleton_subset_iff.mpr ((G.mem_neighborFinset ..).mpr E₂.edge.symm)), card_singleton]
    · rintro (rfl | rfl | rfl)
      · exact one_le_bOf D E₁.low E₁.edgeLeft.symm
      · exact one_le_bOf D E₁.low E₁.edgeRight.symm
      · exact one_le_bOf D E₂.low E₂.edgeRight.symm
    · intro hvc
      subst v
      have hc : 1 < ((lowTri G).filter (G.Adj c)).card :=
        one_lt_card.mpr ⟨e₁, mem_filter.mpr ⟨E₁.low, E₁.edgeLeft.symm⟩,
          e₂, mem_filter.mpr ⟨E₂.low, E₂.edgeLeft.symm⟩, he⟩
      unfold PairData.bOf
      omega
    · intro hzero hnopiv
      exact shared_pin_cap hE E₁ E₂ hp (D.mem_U.mp hv).1 (no_ear_of_bOf_zero D hzero) hnopiv hno

private theorem matching_conditions (hE : EarCore G) {s : JSpec} (D : PairData G s)
    {e₁ e₂ p₁ q₁ p₂ q₂ : α} (E₁ : EarEnds (G := G) e₁ p₁ q₁) (E₂ : EarEnds (G := G) e₂ p₂ q₂)
    (hdeg : ∀ v ∈ core G, ((lowTri G).filter (G.Adj v)).card ≤ 1)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2)
    (hk : s.kind = 2) (hA : D.A = {p₁, q₁}) (hB : D.B = {p₂, q₂}) : D.Conditions := by
  refine ⟨hA ▸ pair_subset_U D E₁, hB ▸ pair_subset_U D E₂, ?_⟩
  intro v hv
  simp only [hk, hA, hB, show (2 : ℕ) = 1 ↔ False by decide, ite_false, ne_eq, not_false_eq_true, false_implies,
    true_implies, false_and, false_or, true_and]
  refine ⟨⟨inter_pair_card_of_mem E₁.edge, inter_pair_card_of_mem E₂.edge⟩, ?_, ?_, ?_⟩
  · simp only [mem_insert, mem_singleton]
    rintro ((rfl | rfl) | rfl | rfl)
    · exact one_le_bOf D E₁.low E₁.edgeLeft.symm
    · exact one_le_bOf D E₁.low E₁.edgeRight.symm
    · exact one_le_bOf D E₂.low E₂.edgeLeft.symm
    · exact one_le_bOf D E₂.low E₂.edgeRight.symm
  · exact (min_le_right _ _).trans (hdeg v (D.mem_U.mp hv).1)
  · intro hzero hnopiv
    exact matching_pin_cap hE E₁ E₂ (D.mem_U.mp hv).1 (no_ear_of_bOf_zero D hzero) hnopiv hno

/-- The many-ear cases reduce to a shared endpoint or two disjoint endpoint pairs. -/
theorem close_many {h : ℕ} (hE : EarCore G) (hmany : 2 ≤ (lowTri G).card)
    (hcard : (counts G).card = h) (hodd : h % 2 = 1)
    (certs : List (JSpec × JCert)) (hok : ∀ c ∈ certs, checkJointEar c.1 c.2 = true)
    (hcov : covered h (certs.map Prod.fst) = true) :
    ∃ S, Feasible G S ∧ (h + 1) / 2 ≤ S.card := by
  by_contra hbad
  push Not at hbad
  have hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2 := by
    rintro ⟨A, B, ha, hb, hab⟩
    have := hbad A ha
    have := hbad B hb
    have := hE.card_eq
    omega
  have hclose : (∃ S, Feasible G S ∧ (h + 1) / 2 ≤ S.card) → False := by
    rintro ⟨S, hS, hSc⟩
    exact (Nat.not_lt_of_ge hSc) (hbad S hS)
  cases earCore_split G hE with
  | one e p q hL => simp [hL] at hmany
  | shared e₁ e₂ c p₁ p₂ he₁ he₂ he hc hp₁ hp₂ hp hN₁ hN₂ hc₁ hc₂ =>
    have E₁ := earEnds_of_pair he₁ hc hp₁ hc₁ hN₁
    have E₂ := earEnds_of_pair he₂ hc hp₂ hc₂ hN₂
    refine hclose (close_pair hE hcard hodd certs hok hcov [c] [p₁, p₂] (by simp) (by simp [hp])
      (by simp [hc₁.ne, hc₂.ne]) (by simp [hc]) (by simp [insert_subset_iff, hp₁, hp₂])
      (Or.inl rfl : 1 = 1 ∨ 1 = 2) rfl rfl he₁ he₂ he ?_
      (fun h => by omega) (fun h => by omega) ?_ (fun _ h => by omega))
    · ext v
      simp [hN₁, hN₂, or_left_comm]
    · intro s D hk hA hB
      exact shared_conditions hE D E₁ E₂ he hp hno hk (by simpa using hA) (by simpa using hB)
  | matching hdeg e₁ e₂ p₁ q₁ p₂ q₂ he₁ he₂ hp₁ hq₁ hp₂ hq₂ hN₁ hN₂ h12 h34 hd =>
    have E₁ := earEnds_of_pair he₁ hp₁ hq₁ h12 hN₁
    have E₂ := earEnds_of_pair he₂ hp₂ hq₂ h34 hN₂
    have he : e₁ ≠ e₂ := by
      intro h
      have hm : p₁ ∈ ({p₂, q₂} : Finset α) := by rw [← hN₂, ← h, hN₁]; simp
      exact disjoint_left.mp hd (by simp) hm
    refine hclose (close_pair hE hcard hodd certs hok hcov [p₁, q₁] [p₂, q₂]
      (by simp [h12.ne]) (by simp [h34.ne]) (by simpa using hd)
      (by simp [insert_subset_iff, hp₁, hq₁]) (by simp [insert_subset_iff, hp₂, hq₂])
      (Or.inr rfl : 2 = 1 ∨ 2 = 2) rfl rfl he₁ he₂ he
      (by simp [hN₁, hN₂]) (fun _ => by simpa using hN₁) (fun _ => by simpa using hN₂) ?_ ?_)
    · intro s D hk hA hB
      exact matching_conditions hE D E₁ E₂ hdeg hno hk (by simpa using hA) (by simpa using hB)
    · intro s D _ hk hA hB
      exact matching_conditions hE D E₂ E₁ hdeg hno hk (by simpa using hA) (by simpa using hB)

end WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
