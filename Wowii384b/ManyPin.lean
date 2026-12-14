module

public import Wowii384b.EarPinCap

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
open SimpleGraph Finset

set_option maxHeartbeats 3000000

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

/-- The one-ear cap bounds every vertex by the common many-ear fallback. -/
theorem pinCap_le_many (d u q : ℕ) (low : Bool) (hd : 3 ≤ d) :
    pinCap d u q low ≤ max ((d - 1).choose 2 + 1) (2 * d - 3) := by
  by_cases hu : u = 2
  · by_cases hq1 : q = 1
    · simp [pinCap, hu, hq1]
    · by_cases hq2 : q = 2
      · simp [pinCap, hu, hq2]
      · simp only [pinCap, hu, hq1, hq2, ite_true, ite_false]
        apply le_trans _ (le_max_right _ _)
        omega
  · by_cases hu1 : u = 1
    · subst u
      cases low <;> (by_cases hq0 : q = 0 <;> simp [pinCap, hq0] <;> omega)
    · simp [pinCap, hu, hu1]; omega

/-- A core vertex with no ear neighbor has all its neighbors in the core. -/
theorem no_ear_core_degree (hE : EarCore G) {v : α} (hv : v ∈ core G)
    (hzero : ∀ e ∈ lowTri G, ¬ G.Adj v e) :
    3 ≤ (coreNeighbors G v).card := by
  have hN : coreNeighbors G v = G.neighborFinset v := by
    ext w
    simp only [coreNeighbors, mem_filter, mem_neighborFinset]
    refine ⟨fun h => h.2, fun ha => ⟨?_, ha⟩⟩
    by_contra hc
    have he : w ∈ (lowTri G).filter (G.Adj v) := (hE.ext_eq_ears v hv) ▸
      (mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr ha, hc⟩)
    exact hzero w (mem_filter.mp he).1 ha
  rw [hN, card_neighborFinset_eq_degree]
  exact (mem_core G).mp hv

/-- Any one of the ears supplies the fallback bound. -/
theorem fallback_cap (hE : EarCore G) {e x y v : α}
    (heL : e ∈ lowTri G) (hx : x ∈ core G) (hy : y ∈ core G) (hv : v ∈ core G)
    (hvx : v ≠ x) (hvy : v ≠ y)
    (hex : G.Adj e x) (hey : G.Adj e y) (hxy : G.Adj x y)
    (heN : G.neighborFinset e = {x, y})
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2)
    (hd : 3 ≤ (coreNeighbors G v).card) :
    (coreTri G v).card ≤ max (((coreNeighbors G v).card - 1).choose 2 + 1)
      (2 * (coreNeighbors G v).card - 3) := by
  exact (ear_pin_cap G hE heL hx hy hv hvx hvy hex hey hxy heN hnopiv hno).trans
    (pinCap_le_many _ _ _ _ hd)

/-- A vertex missing both endpoints gets the stronger many-ear cap. -/
theorem missing_endpoints_cap (hE : EarCore G) {e x y v : α}
    (heL : e ∈ lowTri G) (hx : x ∈ core G) (hy : y ∈ core G) (hv : v ∈ core G)
    (hvx : v ≠ x) (hvy : v ≠ y)
    (hex : G.Adj e x) (hey : G.Adj e y) (hxy : G.Adj x y)
    (heN : G.neighborFinset e = {x, y})
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2)
    (hmx : ¬ G.Adj v x) (hmy : ¬ G.Adj v y) :
    (coreTri G v).card ≤ 3 * ((coreNeighbors G v).card - 1) / 2 := by
  have h := ear_pin_cap G hE heL hx hy hv hvx hvy hex hey hxy heN hnopiv hno
  have hu : ((coreNeighbors G v).filter (fun w => w = x ∨ w = y)).card = 0 := by
    apply card_eq_zero.mpr
    ext w
    simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hw hwxy
    rcases hwxy with rfl | rfl
    · exact hmx ((mem_filter.mp hw).2)
    · exact hmy ((mem_filter.mp hw).2)
  simpa [hu, pinCap] using h

end WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
