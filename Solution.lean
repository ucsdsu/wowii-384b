module

public import Wowii384b

public section

namespace Wowii384bSubmission

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- In a finite connected simple graph on more than two vertices, the minimum size
of a 2-dominating set is at most the floor of the vertex count minus half the
number of distinct triangle counts at vertices. The image counts each value once,
including zero when a vertex belongs to no triangles. -/
theorem conjecture384b (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) :
    let T := Finset.univ.image (numTrianglesAtVertex G)
    (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  exact WrittenOnTheWallII.GraphConjecture384b.conjecture384b G h hn

end Wowii384bSubmission
