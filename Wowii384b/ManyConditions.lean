module

public import Wowii384b.ManyPin

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

/-- An endpoint of an ear cannot be a pivot. -/
theorem ear_endpoint_not_pivot {e x : α} (he : e ∈ lowTri G) (hex : G.Adj e x) :
    x ∉ pivots G := by
  intro hp
  have hn := ((mem_pivots G).mp hp).2.2
  have heN : e ∈ G.neighborFinset x := (mem_neighborFinset ..).mpr hex.symm
  rw [← hn] at heN
  exact ((mem_lowTri G).mp he).1 ((mem_filter.mp heN).1)

/-- No ear neighbors means the vertex differs from every ear endpoint. -/
theorem no_ear_ne_endpoint {e x v : α} (he : e ∈ lowTri G) (hex : G.Adj e x)
    (hzero : ∀ e ∈ lowTri G, ¬ G.Adj v e) : v ≠ x := by
  intro h
  subst v
  exact hzero e he hex.symm

/-- A singleton intersection of size zero is a missing adjacency. -/
theorem misses_singleton {v a : α} (h : (G.neighborFinset v ∩ {a}).card = 0) : ¬ G.Adj v a := by
  intro ha
  have hm : a ∈ G.neighborFinset v ∩ {a} := by simp [ha]
  have := card_pos.mpr ⟨a, hm⟩
  omega

/-- A pair intersection of size zero misses each endpoint. -/
theorem misses_pair {v a b : α} (h : (G.neighborFinset v ∩ {a, b}).card = 0) :
    ¬ G.Adj v a ∧ ¬ G.Adj v b := by
  constructor <;> intro ha
  · have hm : a ∈ G.neighborFinset v ∩ {a, b} := by simp [ha]
    have := card_pos.mpr ⟨a, hm⟩
    omega
  · have hm : b ∈ G.neighborFinset v ∩ {a, b} := by simp [ha]
    have := card_pos.mpr ⟨b, hm⟩
    omega

/-- Fewer than two neighbors in a distinct pair leaves an endpoint unhit. -/
theorem misses_one_of_pair {v a b : α} (hab : a ≠ b)
    (h : (G.neighborFinset v ∩ {a, b}).card < 2) : ¬ G.Adj v a ∨ ¬ G.Adj v b := by
  by_contra hn
  push Not at hn
  have hsub : ({a, b} : Finset α) ⊆ G.neighborFinset v ∩ {a, b} := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [hn.1, hn.2]
  have hc := card_le_card hsub
  simp [hab] at hc
  omega

structure EarEnds (e a b : α) : Prop where
  low : e ∈ lowTri G
  left : a ∈ core G
  right : b ∈ core G
  edgeLeft : G.Adj e a
  edgeRight : G.Adj e b
  edge : G.Adj a b
  neighbors : G.neighborFinset e = {a, b}

private theorem ear_fallback (hE : EarCore G) {e a b v : α}
    (E : EarEnds (G := G) e a b) (hv : v ∈ core G)
    (hzero : ∀ e ∈ lowTri G, ¬ G.Adj v e)
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2) :
    (coreTri G v).card ≤ max (((coreNeighbors G v).card - 1).choose 2 + 1)
      (2 * (coreNeighbors G v).card - 3) :=
  fallback_cap hE E.low E.left E.right hv (no_ear_ne_endpoint E.low E.edgeLeft hzero)
    (no_ear_ne_endpoint E.low E.edgeRight hzero) E.edgeLeft E.edgeRight E.edge E.neighbors
    hnopiv hno (no_ear_core_degree hE hv hzero)

private theorem ear_missing (hE : EarCore G) {e a b v : α}
    (E : EarEnds (G := G) e a b) (hv : v ∈ core G)
    (hzero : ∀ e ∈ lowTri G, ¬ G.Adj v e)
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2)
    (ha : ¬ G.Adj v a) (hb : ¬ G.Adj v b) :
    (coreTri G v).card ≤ 3 * ((coreNeighbors G v).card - 1) / 2 :=
  missing_endpoints_cap hE E.low E.left E.right hv (no_ear_ne_endpoint E.low E.edgeLeft hzero)
    (no_ear_ne_endpoint E.low E.edgeRight hzero) E.edgeLeft E.edgeRight E.edge E.neighbors
    hnopiv hno ha hb

theorem shared_pin_cap (hE : EarCore G) {e₁ e₂ c p₁ p₂ v : α}
    (E₁ : EarEnds (G := G) e₁ c p₁) (E₂ : EarEnds (G := G) e₂ c p₂) (hp : p₁ ≠ p₂)
    (hv : v ∈ core G) (hzero : ∀ e ∈ lowTri G, ¬ G.Adj v e)
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2) :
    let x := (G.neighborFinset v ∩ {c}).card
    let y := (G.neighborFinset v ∩ {p₁, p₂}).card
    (coreTri G v).card ≤ if x = 0 ∧ y < 2 then 3 * ((coreNeighbors G v).card - 1) / 2
      else max (((coreNeighbors G v).card - 1).choose 2 + 1) (2 * (coreNeighbors G v).card - 3) := by
  dsimp only
  split
  · rename_i h
    have hc := misses_singleton h.1
    rcases misses_one_of_pair hp h.2 with h1 | h2
    · exact ear_missing hE E₁ hv hzero hnopiv hno hc h1
    · exact ear_missing hE E₂ hv hzero hnopiv hno hc h2
  · exact ear_fallback hE E₁ hv hzero hnopiv hno

theorem matching_pin_cap (hE : EarCore G) {e₁ e₂ p₁ q₁ p₂ q₂ v : α}
    (E₁ : EarEnds (G := G) e₁ p₁ q₁) (E₂ : EarEnds (G := G) e₂ p₂ q₂)
    (hv : v ∈ core G) (hzero : ∀ e ∈ lowTri G, ¬ G.Adj v e)
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2) :
    let x := (G.neighborFinset v ∩ {p₁, q₁}).card
    let y := (G.neighborFinset v ∩ {p₂, q₂}).card
    (coreTri G v).card ≤ if min x y = 0 then 3 * ((coreNeighbors G v).card - 1) / 2
      else max (((coreNeighbors G v).card - 1).choose 2 + 1) (2 * (coreNeighbors G v).card - 3) := by
  dsimp only
  split
  · rename_i h
    have hor : (G.neighborFinset v ∩ {p₁, q₁}).card = 0 ∨ (G.neighborFinset v ∩ {p₂, q₂}).card = 0 := by omega
    rcases hor with h | h
    · obtain ⟨ha, hb⟩ := misses_pair h
      exact ear_missing hE E₁ hv hzero hnopiv hno ha hb
    · obtain ⟨ha, hb⟩ := misses_pair h
      exact ear_missing hE E₂ hv hzero hnopiv hno ha hb
  · exact ear_fallback hE E₁ hv hzero hnopiv hno

end WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
