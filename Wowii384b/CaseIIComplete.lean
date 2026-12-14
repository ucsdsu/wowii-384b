module

public import Wowii384b.CaseIISmall
public import Wowii384b.Odd11One
public import Wowii384b.Odd13One
public import Wowii384b.Odd15One

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b
open SimpleGraph Finset JointEar

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

theorem caseII_ge_two (hII : CaseIICore G) (h1 : 1 ∉ counts G) :
    ∀ v ∈ core G, 2 ≤ G.numTrianglesAtVertex v := by
  intro v hv
  have hp := hII.pos_counts v hv
  have hn : G.numTrianglesAtVertex v ≠ 1 := by
    intro heq
    apply h1
    exact mem_image.mpr ⟨v, mem_univ v, heq⟩
  omega

theorem caseII_11 (hII : CaseIICore G) (hcard : (counts G).card = 11) :
    ∃ S, Feasible G S ∧ (11 + 1) / 2 ≤ S.card := by
  by_cases h1 : 1 ∈ counts G
  · obtain ⟨H, inst, hf, hc, he, e, hl⟩ := caseII_to_ear G hII h1
    let _ := inst
    obtain ⟨S, hS, hcardS⟩ := odd_11_one he hl (hc ▸ hcard)
    exact ⟨S, hf S hS, hcardS⟩
  · exact caseII_11_high G hII hcard (caseII_ge_two G hII h1)

theorem caseII_13 (hII : CaseIICore G) (hcard : (counts G).card = 13) :
    ∃ S, Feasible G S ∧ (13 + 1) / 2 ≤ S.card := by
  by_cases h1 : 1 ∈ counts G
  · obtain ⟨H, inst, hf, hc, he, e, hl⟩ := caseII_to_ear G hII h1
    let _ := inst
    obtain ⟨S, hS, hcardS⟩ := odd_13_one he hl (hc ▸ hcard)
    exact ⟨S, hf S hS, hcardS⟩
  · exact caseII_13_high G hII hcard (caseII_ge_two G hII h1)

theorem caseII_15 (hII : CaseIICore G) (hcard : (counts G).card = 15) :
    ∃ S, Feasible G S ∧ (15 + 1) / 2 ≤ S.card := by
  by_cases h1 : 1 ∈ counts G
  · obtain ⟨H, inst, hf, hc, he, e, hl⟩ := caseII_to_ear G hII h1
    let _ := inst
    obtain ⟨S, hS, hcardS⟩ := odd_15_one he hl (hc ▸ hcard)
    exact ⟨S, hf S hS, hcardS⟩
  · exact caseII_15_high G hII hcard (caseII_ge_two G hII h1)

end WrittenOnTheWallII.GraphConjecture384b
