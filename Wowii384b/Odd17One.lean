module

public import Wowii384b.Certs17One
public import Wowii384b.OneResidual

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

theorem odd_17_one (hE : EarCore G) {e : α} (hone : lowTri G = {e}) (hcard : (counts G).card = 17) :
    ∃ S, Feasible G S ∧ 9 ≤ S.card := by
  apply one_ear_of_residual hE hone hcard rfl certs17One [] certs17One_ok
  · simpa using certs17One_cover
  · simp

end WrittenOnTheWallII.GraphConjecture384b.JointEar
