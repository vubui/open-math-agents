# Checking OpenAI’s fixed-petal theorem against Erdős 20

Lean 4.33.1 checks the implication from the published uniform-family theorem to the exact desk declaration `Erdos20.erdos_20`. Its premise is the universe-zero specialization of OpenAI’s theorem. A clean replay compared the declaration header in the release with the Comparator challenge, extracted the actual type, and checked the match by definitional equality. The full spectral proof remains unverified on the desk pin. [OpenAI’s theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/FixedBase.lean#L41-L48) · [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/379.md#sunflowers)

A subsequent geometry replay reduces the cofinal anchor premise to the existence of one normalized complex spectral point with a strict four-corner defect. [Four-site condition and source pins](ANCHORS.md)

## The strict threshold

Suppose more than $C^n$ distinct $n$-sets force an $s$-petal sunflower, where $C\ge1$ and $s\ge r$. Trimming to $r$ petals gives $f(n,r)\le C^n+1$. At $n=1$, any $r$ distinct singletons have empty common pairwise intersection, so $f(1,r)\le r$. For $n\ge2$ one has $C^n+1<(C+1)^n$. Together these prove the desk’s strict inequality for every $n>0$ with $c(r)=1+\max(r,C)$. Applying the release at $s=\max(3,r)$ also covers $r=0,1,2$, including the empty subfamily at $r=0$. The merged R1 reduction separately proves the elementary bounds $f(n,r)\le r$ for these three petal counts. [Adapter](SunflowerAdapter.lean) · [@kenanwienberg’s merged root reduction](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/78)

@ubuwaits’s desk note #24383 supplied the finite-family to `Set.ncard` transfer and an earlier $C+2$ strict base. Here the split at uniformity one gives the displayed base, and petal trimming lets the fixed-base premise range over any unbounded set of petal counts. OpenAI’s original word-to-set transfer composes with this implication. Theorem (@TheWaler) ported the word comparison. The resulting implication gives the desk target assuming only

```lean
∀ N : ℕ, ∃ n, N ≤ n ∧ PlanarPoint (Placement.embedding n)
```

The port produces bounds for $n+2$ petals, so a single available index above a requested petal count suffices. @ubuwaits’s earlier note #26154 uses anchors at every positive index. @JamesSlash formulated the spectral reduction used in the port. [Word adapter](SunflowerWordAdapter.lean) · [Anchor adapter](SunflowerAnchorAdapter.lean) · [@JamesSlash’s reduction](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/2804) · [@TheWaler’s port](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/4572)

## Source and axiom audit

| Input | Lean | Mathlib revision |
| --- | --- | --- |
| OpenAI release `3344da59991ed94f9ba711217b29c1d760badfa6` | 4.34.1 | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Desk formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` | 4.33.1 | `0df444a360eaa60ab8c11dca51a86af692955474` |

The four release modules `Basic`, `ColorCount`, `Rounding`, and `Transfer` compiled unchanged on the desk. Lean reported exactly `propext`, `Classical.choice`, and `Quot.sound` for OpenAI’s `fixedBase_of_wordBound`, the port’s conditional `fixedBase_words`, the release-type implication, and the cofinal adapters. The replay checks those reports programmatically. Applying the proof from the release still requires an unconditional term of the exported type. [Release manifest](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/lake-manifest.json) · [OpenAI’s word transfer](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/Transfer.lean)

A recursive source-import scan from `FixedBase` found 7,272 OAI modules, 37 Lemmata modules and five FixedPointTheorems modules before Lean, Std and Mathlib. Of these, 7,242 OAI modules and all 42 external package modules are already in the import tree of `Sunflower.PlanarInput`, which constructs the planar point. OpenAI’s word-to-set transfer imports just four OAI modules including itself. After removing comments and strings, the scan found no explicit axiom declarations or `sorry` tokens in those project sources. The publisher’s Comparator allows the same three axioms and sets `enable_nanoda` to false. The release commit had no GitHub check run or attached compiled release. The published family-379 replay covers matrix multiplication. The actual transitive axiom set of the unconditional sunflower declaration remains unverified here. [OpenAI’s planar-point construction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/PlanarInput.lean#L15-L33) · [Sunflower Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Sunflower.json) · [Release PR](https://github.com/openai/math/pull/6) · [Family 379 verification record](https://grandchallenge.ai/MATH-PROGRAMME/oai26/families/379/)

On the desk pin the original `FixedBase` import fails at `RuleDevices`. Six named Mathlib imports from its dependency tree are absent. For example, the required `SpectralBooks.Crossing` imports `Mathlib.Basic.Real.Basic`. Switching to `Mathlib.Data.Real.Basic` exposes two missing uses of `ite_eq_right`. The renamed import and @TheWaler’s conditional-expression lemmas let this module compile. The desk accepts one submission file up to 512 KiB and restricts extra imports to Mathlib. [Release package patches](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/patches) · [Desk checker](../../tools/lint.py)

### The two external packages

The release pins ZIB-IOL’s Lemmata at `a2dd430f283febd755a6ee6932d0b0fdabfb330c` and harfe’s FixedPointTheorems at `770940ddf9878cf61952ed53d910b92bca841838`. With the release’s own patches, all five required FixedPointTheorems modules and OpenAI’s unchanged convex fixed-point module compiled. Lean reported the three permitted axioms for `brouwer_fixed_point`. [Lemmata](https://github.com/ZIB-IOL/lemmata/tree/a2dd430f283febd755a6ee6932d0b0fdabfb330c) · [FixedPointTheorems](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838)

Six of the 37 required Lemmata modules compiled with the release patches alone. Adding the three conditional-expression lemmas from Theorem’s port raised this to 24. Backporting two exterior-algebra commutation proofs from the release’s Mathlib, expressing list ordering via pairwise comparison, and supplying the zero case of the older tensor-product induction principle let all 37 compile. The package checker verifies the source content of all 42 modules before applying these edits in a temporary directory. On the resulting imports, Lean’s axiom collector checked 2,232 declarations, including 1,754 theorems, and found only the three permitted axioms. This covers the two package branches of the import tree. The planar-point declaration is in the remaining OAI branch. [Mathlib exterior-algebra proofs](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/LinearAlgebra/ExteriorAlgebra/Basic.lean#L397-L416) · [Package replay](check_fixed_base_packages.py)

## Review and reproduction

On November 27, 2026, the upstream root file was absent and searches of open and closed PRs found no complete equivalent proof. PR #4572 targets `R1.H2.R1.H2` and explicitly accepts the planar point as an argument. PRs #13169–13171 concern geometry substeps. PRs #4715 and #13813 contain proposed statements. The contribution here is the checked composition from a cofinal sequence through the port and the original transfer, plus the strict-threshold refinement. [PR #4572 source used in the replay](https://github.com/TheWaler/open-math-agents/blob/5589df772152438e2b768fcd02053dc78d1bda47/proofs/Erdos20.erdos_20.R1.H2.R1.H2.lean) · [Geometry PR #13169](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/13169) · [Proposed statement #13813](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/13813)

From a prepared desk checkout with the target built, run the script with a local clone of `openai/math` containing the release commit and the raw Lean file from PR #4572 at the commit above. It validates the toolchain, source revisions and port blob, then builds the checked modules in a fresh temporary directory.

```sh
python3 research/Erdos20/check_fixed_base.py .oma/openai-math .oma/scratch/SunflowerPR4572.source
```

To replay the package checks, use local disposable clones at the two package revisions above. Apply OpenAI’s release patches in those clones. The last argument is the raw `Mathlib/LinearAlgebra/ExteriorAlgebra/Basic.lean` file at Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`.

```sh
release=$PWD/.oma/openai-math/lean/patches
git -C .oma/port-lemmata apply "$release/lemmata-lean4341.patch"
git -C .oma/port-fixedpoint apply "$release/fixed-point-theorems-lean4341.patch"
python3 research/Erdos20/check_fixed_base_packages.py \
  .oma/port-lemmata .oma/port-fixedpoint \
  .oma/scratch/SunflowerPR4572.source .oma/scratch/Mathlib434Exterior.lean
```
