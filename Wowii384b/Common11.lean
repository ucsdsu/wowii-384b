module

public import Wowii384b.CommonClose
public import Wowii384b.CommonData11

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar

open SimpleGraph Finset

set_option maxHeartbeats 0

set_option maxRecDepth 100000

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

theorem common11_2_2_0_3 (hE : EarCore G) (hcard : (counts G).card = 11) (D : JointData G (commonBase 11 2 2 false 3 3)) :
    ∃ S, Feasible G S ∧ 6 ≤ S.card := by
  apply common_close hE hcard rfl D (by decide) (by decide)
  intro a b ha hb hq
  interval_cases a <;> interval_cases b <;> try omega

  · exact ⟨_, common11_2_2_0_3_0_2_ok⟩

  · exact ⟨_, common11_2_2_0_3_1_1_ok⟩

  · exact ⟨_, common11_2_2_0_3_2_0_ok⟩

theorem common11_2_3_0_3 (hE : EarCore G) (hcard : (counts G).card = 11) (D : JointData G (commonBase 11 2 3 false 3 3)) :
    ∃ S, Feasible G S ∧ 6 ≤ S.card := by
  apply common_close hE hcard rfl D (by decide) (by decide)
  intro a b ha hb hq
  interval_cases a <;> interval_cases b <;> try omega

  · exact ⟨_, common11_2_3_0_3_0_3_ok⟩

  · exact ⟨_, common11_2_3_0_3_1_2_ok⟩

  · exact ⟨_, common11_2_3_0_3_1_3_ok⟩

  · exact ⟨_, common11_2_3_0_3_2_1_ok⟩

  · exact ⟨_, common11_2_3_0_3_2_2_ok⟩

  · exact ⟨_, common11_2_3_0_3_2_3_ok⟩

  · exact ⟨_, common11_2_3_0_3_3_0_ok⟩

  · exact ⟨_, common11_2_3_0_3_3_1_ok⟩

  · exact ⟨_, common11_2_3_0_3_3_2_ok⟩

  · exact ⟨_, common11_2_3_0_3_3_3_ok⟩

theorem common11_3_1_1_3 (hE : EarCore G) (hcard : (counts G).card = 11) (D : JointData G (commonBase 11 3 1 true 3 3)) :
    ∃ S, Feasible G S ∧ 6 ≤ S.card := by
  apply common_close hE hcard rfl D (by decide) (by decide)
  intro a b ha hb hq
  interval_cases a <;> interval_cases b <;> try omega

  · exact ⟨_, common11_3_1_1_3_0_1_ok⟩

  · exact ⟨_, common11_3_1_1_3_1_0_ok⟩

theorem common11_3_3_0_3 (hE : EarCore G) (hcard : (counts G).card = 11) (D : JointData G (commonBase 11 3 3 false 3 3)) :
    ∃ S, Feasible G S ∧ 6 ≤ S.card := by
  apply common_close hE hcard rfl D (by decide) (by decide)
  intro a b ha hb hq
  interval_cases a <;> interval_cases b <;> try omega

  · exact ⟨_, common11_3_3_0_3_0_3_ok⟩

  · exact ⟨_, common11_3_3_0_3_1_2_ok⟩

  · exact ⟨_, common11_3_3_0_3_1_3_ok⟩

  · exact ⟨_, common11_3_3_0_3_2_1_ok⟩

  · exact ⟨_, common11_3_3_0_3_2_2_ok⟩

  · exact ⟨_, common11_3_3_0_3_2_3_ok⟩

  · exact ⟨_, common11_3_3_0_3_3_0_ok⟩

  · exact ⟨_, common11_3_3_0_3_3_1_ok⟩

  · exact ⟨_, common11_3_3_0_3_3_2_ok⟩

  · exact ⟨_, common11_3_3_0_3_3_3_ok⟩

theorem common11_3_3_0_4 (hE : EarCore G) (hcard : (counts G).card = 11) (D : JointData G (commonBase 11 3 3 false 4 2)) :
    ∃ S, Feasible G S ∧ 6 ≤ S.card := by
  apply common_close hE hcard rfl D (by decide) (by decide)
  intro a b ha hb hq
  interval_cases a <;> interval_cases b <;> try omega

  · exact ⟨_, common11_3_3_0_4_0_3_ok⟩

  · exact ⟨_, common11_3_3_0_4_0_4_ok⟩

  · exact ⟨_, common11_3_3_0_4_1_2_ok⟩

  · exact ⟨_, common11_3_3_0_4_1_3_ok⟩

  · exact ⟨_, common11_3_3_0_4_1_4_ok⟩

  · exact ⟨_, common11_3_3_0_4_2_1_ok⟩

  · exact ⟨_, common11_3_3_0_4_2_2_ok⟩

  · exact ⟨_, common11_3_3_0_4_2_3_ok⟩

  · exact ⟨_, common11_3_3_0_4_2_4_ok⟩

theorem common11_4_1_1_4 (hE : EarCore G) (hcard : (counts G).card = 11) (D : JointData G (commonBase 11 4 1 true 4 2)) :
    ∃ S, Feasible G S ∧ 6 ≤ S.card := by
  apply common_close hE hcard rfl D (by decide) (by decide)
  intro a b ha hb hq
  interval_cases a <;> interval_cases b <;> try omega

  · exact ⟨_, common11_4_1_1_4_0_1_ok⟩

  · exact ⟨_, common11_4_1_1_4_1_0_ok⟩

end WrittenOnTheWallII.GraphConjecture384b.JointEar
