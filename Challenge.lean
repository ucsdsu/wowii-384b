module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# Written on the Wall II, Conjecture 384b

The statement and graph definitions below are adapted from the Formal Conjectures
project, copyright 2025 and 2026 The Formal Conjectures Authors (Apache-2.0).
The statement comes from `FormalConjectures/WrittenOnTheWallII/GraphConjecture384b.lean`.
The definitions come from `Degrees.lean` and `Domination.lean` in
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph`. This independent statement
file changes imports, documentation and the theorem namespace.
-/

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of three-vertex cliques containing `v`. Each triangle counts once. -/
noncomputable def numTrianglesAtVertex (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) : ℕ :=
  ((G.cliqueFinset 3).filter (fun s => v ∈ s)).card

/-- Every vertex outside `D` has at least `k` distinct neighbors in `D`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

instance (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) :
    Decidable (G.IsKDominating k D) := by
  unfold IsKDominating; infer_instance

/-- The smallest cardinality of a `k`-dominating set. The full vertex set always qualifies. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}

end SimpleGraph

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
  sorry

end Wowii384bSubmission
