module

public import Wowii384b.Certs13One
public import Wowii384b.Common13
public import Wowii384b.OneResidual

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

theorem odd_13_one (hE : EarCore G) {e : α} (hone : lowTri G = {e}) (hcard : (counts G).card = 13) :
    ∃ S, Feasible G S ∧ 7 ≤ S.card := by
  apply one_ear_of_residual hE hone hcard rfl certs13One residual13 certs13One_ok certs13One_cover
  intro s hs D
  simp only [residual13, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact common13_2_3_0_3 hE hcard D
  · exact common13_3_1_1_3 hE hcard D
  · exact common13_3_3_0_3 hE hcard D

end WrittenOnTheWallII.GraphConjecture384b.JointEar
