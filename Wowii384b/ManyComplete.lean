module

public import Wowii384b.ManyClose
public import Wowii384b.ManyCover9
public import Wowii384b.ManyCover11
public import Wowii384b.ManyCover13
public import Wowii384b.ManyCover15

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

theorem odd_9_many (hE : EarCore G) (hmany : 2 ≤ (lowTri G).card) (hcard : (counts G).card = 9) :
    ∃ S, Feasible G S ∧ (9 + 1) / 2 ≤ S.card :=
  Many.close_many hE hmany hcard (by decide) Many.table9 Many.table9_ok Many.cover9

theorem odd_11_many (hE : EarCore G) (hmany : 2 ≤ (lowTri G).card) (hcard : (counts G).card = 11) :
    ∃ S, Feasible G S ∧ (11 + 1) / 2 ≤ S.card :=
  Many.close_many hE hmany hcard (by decide) Many.table11 Many.table11_ok Many.cover11

theorem odd_13_many (hE : EarCore G) (hmany : 2 ≤ (lowTri G).card) (hcard : (counts G).card = 13) :
    ∃ S, Feasible G S ∧ (13 + 1) / 2 ≤ S.card :=
  Many.close_many hE hmany hcard (by decide) Many.table13 Many.table13_ok Many.cover13

theorem odd_15_many (hE : EarCore G) (hmany : 2 ≤ (lowTri G).card) (hcard : (counts G).card = 15) :
    ∃ S, Feasible G S ∧ (15 + 1) / 2 ≤ S.card :=
  Many.close_many hE hmany hcard (by decide) Many.table15 Many.table15_ok Many.cover15

end WrittenOnTheWallII.GraphConjecture384b.JointEar
