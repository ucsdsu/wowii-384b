# Distinct triangle counts and 2-domination

**Jon Stenstrom** · Lean 4 · graph theory (05C69)

For a finite simple connected graph on \(n>2\) vertices, let \(t(v)\) count the triangles containing vertex \(v\). Let \(h\) be the number of distinct values of \(t(v)\), including zero when it occurs. Then

\[
\gamma_2(G)\le \left\lfloor n-\frac h2\right\rfloor.
\]

A 2-dominating set contains at least two distinct neighbors of each vertex outside the set. Its minimum cardinality is \(\gamma_2(G)\). The theorem places no upper bound on the order of the graph.

This is [Written on the Wall II, Conjecture 384b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html). The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture384b.lean) supplies the Lean target.

The proof links a local graph statistic with a global domination bound. The proof development, including the finite certificates it checks, is in this repository.

## Where to start

1. Read [Challenge.lean](Challenge.lean). It defines the three graph quantities and states the inequality with one deliberate proof hole for Comparator.
2. Read [Solution.lean](Solution.lean). It imports the proved theorem and applies it to the same graph and hypotheses. Its import graph excludes Challenge.
3. Open [Wowii384b.lean](Wowii384b.lean) at `conjecture384b` for the complete case split. [Proof guide](PROOF.md) maps the main steps to declarations.
4. Check [formalization.yaml](formalization.yaml) for attribution, assistance and review status.

## Reproduce

Use the Lean version in `lean-toolchain` and the dependency revisions in `lake-manifest.json`. Run these commands from the project root with elan and Git installed. The first build can take hours. The proof checks the embedded witnesses in Lean. No numerical solver or Python installation is required.

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build Solution
lake env lean --stdin <<'LEAN'
import Solution
#print axioms WrittenOnTheWallII.GraphConjecture384b.conjecture384b
#print axioms Wowii384bSubmission.conjecture384b
LEAN
```

Both declarations should report exactly `propext`, `Classical.choice` and `Quot.sound`. A successful build alone would also allow incomplete proofs. Check the axiom lists.

For a local statement comparison, use Linux with working bubblewrap user namespaces. Expect 1 intentional proof-hole warning in Challenge.

```sh
lake build Challenge
lake comparator --config comparator.json
```

For local replay through the bundled independent kernels, use Palomar's [reference verification script](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/verify-comparator.sh). Palomar runs its own verifier on the public source commit and records the checker versions it used.

## Related work and credit

The December 4 Sniper dossier reports a computer-assisted proof. Both developments reduce to vertices of degree at least 3. The dossier resolves terminal cases with analytic lemmas and RUP-checked graph refutations. The Lean development here checks integer certificates and graph reductions inside Lean. [Sniper dossier](https://github.com/FlareZ123/sniper/blob/43d28d0eaeababfdbaa4155888977360a85e5245/problems/wowii-384b-distinct-triangles-2domination/README.md)

The December 12 review draft reports a second computer-assisted argument based on cuts, sampling, and finite graph enumeration. A separate partial Lean development addresses a maximum-cut argument. The claim here is the formal theorem in Solution, with prior work credited as background. [December 12 review draft](https://github.com/Berserk-hub150/Graffiti384b-Review/blob/62dcc6d40132737828f1cfbb159812a74e53a039/README.md), [partial Lean development](https://github.com/vexpaer/justsomepaper/commit/c7864883ca4d852ec1d78f7ed2bb86c373263786)

AI agents contributed to the mathematics, Lean implementation, certificate search and review. The proof stands on its checked declarations. No external peer review is claimed.

[Apache License 2.0](LICENSE) · [Source acknowledgements](NOTICE)
