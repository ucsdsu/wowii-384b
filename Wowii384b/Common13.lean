module

public import Wowii384b.CommonClose
public import Wowii384b.CommonData13

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar

open SimpleGraph Finset

set_option maxHeartbeats 0

set_option maxRecDepth 100000

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

theorem common13_2_3_0_3 (hE : EarCore G) (hcard : (counts G).card = 13) (D : JointData G (commonBase 13 2 3 false 3 5)) :
    ∃ S, Feasible G S ∧ 7 ≤ S.card := by
  apply common_close hE hcard rfl D (by decide) (by decide)
  intro a b ha hb hq
  interval_cases a <;> interval_cases b <;> try omega

  · exact ⟨_, common13_2_3_0_3_0_3_ok⟩

  · exact ⟨_, common13_2_3_0_3_1_2_ok⟩

  · exact ⟨_, common13_2_3_0_3_1_3_ok⟩

  · exact ⟨_, common13_2_3_0_3_2_1_ok⟩

  · exact ⟨_, common13_2_3_0_3_2_2_ok⟩

  · exact ⟨_, common13_2_3_0_3_2_3_ok⟩

  · exact ⟨_, common13_2_3_0_3_3_0_ok⟩

  · exact ⟨_, common13_2_3_0_3_3_1_ok⟩

  · exact ⟨_, common13_2_3_0_3_3_2_ok⟩

  · exact ⟨_, common13_2_3_0_3_3_3_ok⟩

  · exact ⟨_, common13_2_3_0_3_4_0_ok⟩

  · exact ⟨_, common13_2_3_0_3_4_1_ok⟩

  · exact ⟨_, common13_2_3_0_3_4_2_ok⟩

  · exact ⟨_, common13_2_3_0_3_4_3_ok⟩

  · exact ⟨_, common13_2_3_0_3_5_0_ok⟩

  · exact ⟨_, common13_2_3_0_3_5_1_ok⟩

  · exact ⟨_, common13_2_3_0_3_5_2_ok⟩

  · exact ⟨_, common13_2_3_0_3_5_3_ok⟩

theorem common13_3_1_1_3 (hE : EarCore G) (hcard : (counts G).card = 13) (D : JointData G (commonBase 13 3 1 true 3 5)) :
    ∃ S, Feasible G S ∧ 7 ≤ S.card := by
  apply common_close hE hcard rfl D (by decide) (by decide)
  intro a b ha hb hq
  interval_cases a <;> interval_cases b <;> try omega

  · exact ⟨_, common13_3_1_1_3_0_1_ok⟩

  · exact ⟨_, common13_3_1_1_3_1_0_ok⟩

theorem common13_3_3_0_3 (hE : EarCore G) (hcard : (counts G).card = 13) (D : JointData G (commonBase 13 3 3 false 3 5)) :
    ∃ S, Feasible G S ∧ 7 ≤ S.card := by
  apply common_close hE hcard rfl D (by decide) (by decide)
  intro a b ha hb hq
  interval_cases a <;> interval_cases b <;> try omega

  · exact ⟨_, common13_3_3_0_3_0_3_ok⟩

  · exact ⟨_, common13_3_3_0_3_1_2_ok⟩

  · exact ⟨_, common13_3_3_0_3_1_3_ok⟩

  · exact ⟨_, common13_3_3_0_3_2_1_ok⟩

  · exact ⟨_, common13_3_3_0_3_2_2_ok⟩

  · exact ⟨_, common13_3_3_0_3_2_3_ok⟩

  · exact ⟨_, common13_3_3_0_3_3_0_ok⟩

  · exact ⟨_, common13_3_3_0_3_3_1_ok⟩

  · exact ⟨_, common13_3_3_0_3_3_2_ok⟩

  · exact ⟨_, common13_3_3_0_3_3_3_ok⟩

  · exact ⟨_, common13_3_3_0_3_4_0_ok⟩

  · exact ⟨_, common13_3_3_0_3_4_1_ok⟩

  · exact ⟨_, common13_3_3_0_3_4_2_ok⟩

  · exact ⟨_, common13_3_3_0_3_4_3_ok⟩

  · exact ⟨_, common13_3_3_0_3_5_0_ok⟩

  · exact ⟨_, common13_3_3_0_3_5_1_ok⟩

  · exact ⟨_, common13_3_3_0_3_5_2_ok⟩

  · exact ⟨_, common13_3_3_0_3_5_3_ok⟩

end WrittenOnTheWallII.GraphConjecture384b.JointEar
