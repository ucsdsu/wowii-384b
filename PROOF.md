# How the proof works

## The one-vertex gap

Write \(h=|T|\), where \(T\) is the **set** of incident triangle counts. The same count at ten vertices contributes one value. The goal is to leave at least \(\lceil h/2\rceil\) vertices outside a 2-dominating set.

Call a set \(S\) feasible if every vertex in it has at least two neighbors outside it. Its complement is a 2-dominating set. The proof uses the integer condition \(2|S|\ge h\). Taking the complement and then the floor gives the claimed inequality. See [Basic.lean](Wowii384b/Basic.lean), `feasible_iff` and `bound_of_feasible`.

Let \(C\) be the vertices of degree at least 3 and put \(m=|C|\). Vertices outside \(C\) can have only 0 or 1 incident triangles, so \(h\le m+2\). Split \(C\) into two parts to minimize the number of edges internal to the parts. Moving a single vertex cannot reduce this number. Therefore each vertex has at most half of its core neighbors on its own side. Counting also the neighbors outside the core gives at least two neighbors outside its side. Both sides are feasible, so the larger gives at least \(\lceil m/2\rceil\) vertices.

This leaves a gap of at most one vertex. For even \(h\), a gap requires \(h=m+2\). For odd \(h\), either \(h=m+1\) or \(h=m+2\) can leave a gap. The [cut lemma](Wowii384b/Cut.lean) and [even case](Wowii384b/Ear.lean) isolate and close the even branch.

## Where each remaining value goes

The table partitions possible **numbers of distinct counts**, not graph orders. The final dispatch is in [Wowii384b.lean](Wowii384b.lean).

| Values of h | Lean entry point | Argument |
|---|---|---|
| All even | [conjecture384b_of_even](Wowii384b/Ear.lean) | Extend the cut in the saturated case. |
| Odd through 7 | [conjecture384b_of_card_le_seven](Wowii384b/Seven.lean) | Small configurations. |
| 9, 11, 13, 15 | [remaining_obstruction and conjecture384b](Wowii384b.lean) | Prune, classify, and close the three possible core forms below. |
| 17 | [odd_17](Wowii384b/Certs17.lean) | Direct reduction and certificates, including [one ear](Wowii384b/Odd17One.lean). |
| Odd from 19 through 29 | [odd_19_29](Wowii384b/Certs19_29.lean) | Integer certificates for the reduced cases. |
| Odd from 31 through 43 | [odd_31_43](Wowii384b/Certs19_43.lean) | Sampling and structural bounds. |
| 45, 47, 49, 51, 53 | [conjecture384b_fixed_sample](Wowii384b/FixedSample.lean) | Count fixed-size samples using binomial coefficients. |
| Odd from 55 onward | [conjecture384b_of_card_ge_54](Wowii384b/LargeTail.lean) | Bound a random sample using degrees truncated at 11. |

For the last row, [Sampling.lean](Wowii384b/Sampling.lean) labels each vertex independently with one of eight labels. Three labels mark a vertex. Keep unmarked core vertices that see at least two marked neighbors. Every outcome is feasible. An average strictly above \(\lfloor h/2\rfloor\) forces an outcome of the required integer size.

## How the finite checks apply to arbitrary graphs

[odd_case_reduction](Wowii384b/Reduction.lean) either produces a feasible set or passes to a graph on the same vertex type with the same set of triangle counts. Every feasible set for that graph works in the original graph. The reduced graph may be disconnected. The argument uses the following three forms.

* **Case II.** The core has \(h-1\) vertices. [CaseIIEar](Wowii384b/CaseIIEar.lean) handles a count of 1 by reducing to a single ear. [CaseIISmall](Wowii384b/CaseIISmall.lean) handles higher counts with help from [caseII_9_p23](Wowii384b/PetalCore.lean) for the exceptional pair at 9.
* **Petal.** Two low-degree vertices and one core vertex form a triangle. [PetalTree](Wowii384b/PetalTree.lean) proves soundness of a branching check on partial adjacency data. [PetalCore](Wowii384b/PetalCore.lean) transfers the labeled check back to the graph. [Strata11_17](Wowii384b/Strata11_17.lean) supplies additional cases.
* **Ear.** A degree-2 vertex attaches to both ends of a core edge. [OneResidual](Wowii384b/OneResidual.lean) separates directly certified patterns from those requiring further proofs. [CommonClose](Wowii384b/CommonClose.lean) refines groups by adjacency to both endpoints. [ManyClose](Wowii384b/ManyClose.lean) handles ears sharing an endpoint and ears on disjoint edges.

For example, [JointEar](Wowii384b/JointEar.lean) checks a proposed set of integer weights, prices and lower bounds. [JointEarMain](Wowii384b/JointEarMain.lean) proves that, if every feasible set were too small, the weighted upper bounds would contradict the strictly positive checked score. [JointEarCover](Wowii384b/JointEarCover.lean) and [JointEarDispatch](Wowii384b/JointEarDispatch.lean) connect this test to the possible graph data. A successful search for weights alone would leave both the soundness and coverage arguments outstanding.

## Boundary checks

* On a star with at least two leaves, every leaf must be in the dominating set. The leaves suffice. Here \(h=1\) and the bound is exactly \(n-1\).
* Add an edge between two leaves of a star with at least three leaves. Now \(T=\{0,1\}\). Every other leaf is forced. At least two of the three triangle vertices must belong to the dominating set, and two suffice. The bound remains sharp.
* A single edge would give \(2\le1\) if the order restriction were dropped. Two disjoint edges would give \(4\le3\) if connectedness were dropped.

## Questions for a skeptical reviewer

Check the definition of a triangle against a three-vertex clique. Check that the image counts distinct values. Trace the direction of feasible-set transfer during pruning. Check that the strict positivity test beats the integer threshold even when \(h\) is odd. Inspect the residual cases omitted by each ordinary certificate list and the proofs closing them. Report any discrepancy with the declaration, hypotheses, graph or reproduction command that exposes it.
