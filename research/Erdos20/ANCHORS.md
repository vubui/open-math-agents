# From one four-corner defect to all sunflower anchors

On the desk's Lean 4.33.1 pin, a single normalized complex spectral point with a strict four-corner defect gives a fresh planar point for **every** placement index. The construction also shows that exact planar points at unbounded indices are equivalent to a finite approximation condition at index zero. The existence of the spectral point in that condition is open in this replay. [Corner prices and defect](SunflowerAnchorSeed.lean) · [Reconstruction and desk theorem](SunflowerAnchorExtension.lean)

## The four-site problem

At index zero the placement consists of the corners of a rectangle of height 1 and width $129/128$. Order its corners as bottom left, top right, bottom right, top left. For a normalized spectrum point $\varphi$ on complex tensors on these four sites, write $w_{ij}$ for the base-two log price of the binary mask diagonal on sites $i,j$. A sufficient condition is the single strict inequality

$$
w_{01}+w_{23}>\max(w_{02}+w_{13},\ w_{03}+w_{12}).
$$

One concrete equivalent test for existence of unbounded anchors asks for a single such $\varphi$ whose six off-diagonal prices are each within $1/12$ of the following values. [Exact definition of the test](SunflowerAnchorSeed.lean)

| Pairs | Target |
| --- | --- |
| $02,13$ (horizontal) | $129/257$ |
| $03,12$ (vertical) | $128/257$ |
| $01,23$ (diagonal) | $\sqrt{33025}/257$ |

With this tolerance each diagonal price exceeds $3/5$, while each side price is below $3/5$. This gives the strict inequality above. Conversely, an exact anchor at any index gives an exact pair-price table at that index, hence a defect. Reconstructing the plane from this defect produces an exact anchor at zero, which meets the approximation test. These statements require one functional realizing the prices simultaneously. @ubuwaits previously checked the exact defect at index one and a four-site tensor comparison criterion on the desk. The quantitative test and the composition here build on those results. [Desk geometry reduction](../../reductions/Erdos20.erdos_20.R1.H2.R1.H1.R1.lean)

## How the geometry proofs enter

OpenAI's release obtains a complex spectral plane from a non-tree metric, realizes its diagonal prices on finite placements, and identifies those prices with Euclidean mean widths by joint convexity and the flat-diagonal law. Normalization divides by the mean width of the full placement. Here @TheWaler and @JamesSlash's conversions identify the normalized tensor-class point used in the sunflower port with the coordinate functional used in the desk reductions. The resulting strict inequality is the exact non-tree hypothesis in the merged reduction. [OpenAI's planar input](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/PlanarInput.lean#L15-L44) · [@JamesSlash's reduction](https://github.com/lefttosolve2/open-math-agents/pull/6976)

| Geometric input from OpenAI's proof | Desk source, all ported by @JamesSlash | November 27 review status |
| --- | --- | --- |
| Split a wire at a prescribed length while preserving the old functional, and bound the distance of two synchronized splits | [#17358](https://github.com/lefttosolve2/open-math-agents/pull/17358) | Open |
| Joint convexity of the realized diagonal prices | [#17361](https://github.com/lefttosolve2/open-math-agents/pull/17361) | Open |
| Submodularity on intersecting sets and the triangle semiperimeter upper bound | [#17364](https://github.com/lefttosolve2/open-math-agents/pull/17364) | Open |
| Reconstruct a Euclidean plane carrying realizable finite-placement prices from the defect and the wire-splitting laws | [#17362](https://github.com/lefttosolve2/open-math-agents/pull/17362) | Open |
| Combine these properties and identify the resulting diagonal with normalized Euclidean mean width | [#13171](https://github.com/lefttosolve2/open-math-agents/pull/13171) · [#13170](https://github.com/lefttosolve2/open-math-agents/pull/13170) | Merged |

The replay composes the four open proof bodies with the merged geometry reductions and the merged flat law. For each target placement, the plane produces a fresh functional on its site type. The resulting anchors feed @TheWaler's conditional word comparison, OpenAI's word-to-family transfer, and the strict-threshold adapter building on @ubuwaits's bridge and @kenanwienberg's root reduction. The implication covers every petal count and every positive uniformity. The unresolved input is the existence of a four-site normalized complex spectral point as above. @JamesSlash's merged complexity reduction and @ubuwaits's circuit/grid work address the non-tree witness itself. [Word port #4572](https://github.com/lefttosolve2/open-math-agents/pull/4572) · [Strict-threshold adapter](FIXED_BASE.md) · [Complexity reduction #13169](https://github.com/lefttosolve2/open-math-agents/pull/13169)

@ellisjr's open reduction builds on @ubuwaits’s four-site matching comparison. Its conclusion has exactly the non-tree type consumed by `all_anchors_of_nonTree`. Its premises are a uniform obstruction to tensor restrictions and a strict spectral comparison theorem. Desk note #86694 gives a dyadic form of the outstanding restriction lower bound. The anchor calculation here identifies what such a witness buys for every sunflower placement. [Reduction #18832](https://github.com/lefttosolve2/open-math-agents/pull/18832) · [@ellisjr’s certificate](https://github.com/ellisjr/open-math-agents/commit/50a019ed79d2a3846ac57c46f20f6b184c59b5b5)

## Four-site inequality on December 2

The four geometry proofs, the word port, and the matching reduction above have merged. @ellisjr also discharged the strict comparison input of #18832. @MichaelMena subsequently shortened that proof. Replaying @ellisjr’s original certificate preserves its intermediate rank and cancellation results. [Strict comparison #36454](https://github.com/lefttosolve2/open-math-agents/pull/36454) · [Shorter comparison #128029](https://github.com/lefttosolve2/open-math-agents/pull/128029)

Write $e_{ij}$ for the binary equality wire on sites $i,j$, and let $U=e_{01}e_{23}$, $V=e_{02}e_{13}$, $W=e_{03}e_{12}$. Products and powers are tensor products, and $\oplus$ is direct sum. For the fixed choice $k=4$, the remaining sufficient premise asks for

$$
\forall C\in\mathbb{N},\ C\ge16\;\Longrightarrow\;
\exists n\ge1,\quad
U^{4n}\not\preceq_{\mathbb C}
\bigoplus_{a=1}^{C}(V^4\oplus W^4)^{\otimes n}.
$$

Here $Y\preceq_{\mathbb C}X$ means that four local complex linear maps send $X$ to $Y$. The choice of $n$ may depend on $C$. The registered H1 allows any fixed $k\ge2$. For $k=4$, @ellisjr's certificate excludes all $1\le C\le15$ at $n=1$ using the dimension-16 case of Evan Green's rank bound. It proves an equivalent signed-real test for the remaining copy counts. Allowing cancellation is essential. [Exact coordinate restriction](https://github.com/lefttosolve2/open-math-agents/blob/80bc383116af55ad9a51c4ae6ee043460a18adc0/proofs/Erdos20.erdos_20.R1.H2.R1.H1.R1.H1.R2.H2.lean#L9524-L9528) · [Signed-real and nonnegative-difference forms](https://github.com/lefttosolve2/open-math-agents/blob/80bc383116af55ad9a51c4ae6ee043460a18adc0/proofs/Erdos20.erdos_20.R1.H2.R1.H1.R1.H1.R2.H2.lean#L12684-L12720)

The additional adapter takes exactly this complex restriction failure for $C\ge16$ and gives a fresh anchor at each requested index, then the full strict desk threshold. Lean 4.33.1 reports only `propext`, `Classical.choice`, and `Quot.sound` for both implications. This uses @ellisjr’s matching work, @ubuwaits's comparison, Arth Singh's swap lemmas, and OpenAI's strict comparison, followed by the geometry and word proofs credited above. The unrestricted tensor inequality remains unproved in this composition. [One-premise adapter](SunflowerFourSiteObstruction.lean)

## Why two direct placement extensions fail

- Any surjection from a larger site type to the old one identifies two distinct sites. OpenAI's grouped spectral point prices their binary wire at zero, while the larger Euclidean placement assigns it positive price. Even a similarity sending the old anchor lines to the new anchor lines fails on any two adjacent old rows. To see the arithmetic, set $a=n+1$, $b=m+1$ for $m>n$. The scaled old row spacing would cover $a(128b^2+1)/(b(128a^2+1))$ new grid intervals. Integrality would imply $b$ divides $a$, although $0<a<b$. This allows the old rows to land anywhere on the new lines. [Grouping proof](SunflowerAnchorGrouping.lean) · [Corner and scaling proofs](SunflowerAnchorGeometry.lean)
- Keep two unit-tall anchor lines at a fixed horizontal span $X>1$. If $k+1$ ordered satellite rows obey the original left triangle and adjacent matched-pair rule inequalities, then $k(X-1)<2$ for $k>0$. The left rule forces each offset above $X-1$, and the pair rule forces the smaller of two adjacent offsets below twice their height gap. Summing bounds the row count even when offsets vary. At the initial span there are at most 256 such rows. For a common offset $x$, the exact pair-rule margin for height gap $h$ is $h-x$. [Packing proof](SunflowerAnchorPacking.lean)

## Replay

Use the prepared checker and the two inputs described in the [fixed-base replay](FIXED_BASE.md). Save each immutable Lean source below under its indicated name in a directory. The checker validates the Git blobs, builds the four geometry submissions in separate module scopes so their local helper names can coexist, and checks the transitive axiom reports. The proof bodies and the shared mathematical definitions come from the cited sources.

| Local name | Source |
| --- | --- |
| `R.source` | [Lean source at `6ac286f97c`](https://raw.githubusercontent.com/JamesSlash/open-math-agents/6ac286f97c5025ec6f3de14e6c56f5530964d2db/reductions/Erdos20.erdos_20.R1.H2.R1.H1.R1.H2.R1.lean) |
| `Flat.source` | [Lean source at `9060fb9e26`](https://raw.githubusercontent.com/JamesSlash/open-math-agents/9060fb9e264b702d26097174859d09a8bbefb5da/proofs/Erdos20.erdos_20.R1.H2.R1.H1.R1.H3.lean) |
| `H1.source` | [Lean source at `13d9d929ff`](https://raw.githubusercontent.com/JamesSlash/open-math-agents/13d9d929ff5c33aed9121bb739aa37b787104982/proofs/Erdos20.erdos_20.R1.H2.R1.H1.R1.H2.R1.H1.lean) |
| `H2.source` | [Lean source at `adf31fe5e5`](https://raw.githubusercontent.com/JamesSlash/open-math-agents/adf31fe5e5f3c02d01afe2f0c2dc532d775fc3dc/proofs/Erdos20.erdos_20.R1.H2.R1.H1.R1.H2.R1.H2.lean) |
| `H3.source` | [Lean source at `ab3f3e001f`](https://raw.githubusercontent.com/JamesSlash/open-math-agents/ab3f3e001fc25d025dd347c09ee72adb023d4440/proofs/Erdos20.erdos_20.R1.H2.R1.H1.R1.H2.R1.H3.lean) |
| `H4.source` | [Lean source at `6c6c9788a2`](https://raw.githubusercontent.com/JamesSlash/open-math-agents/6c6c9788a2666819891cc45a91680a0b1c130f29/proofs/Erdos20.erdos_20.R1.H2.R1.H1.R1.H2.R1.H4.lean) |

```sh
python3 research/Erdos20/check_fixed_base.py .oma/openai-math .oma/scratch/SunflowerPR4572.source .oma/anchor-geo
```

Lean reports only `propext`, `Classical.choice`, and `Quot.sound` for the conditional desk theorem and the anchor reconstruction.

To include the four-site tensor check, save the two original sources as `ellisjr-R2.source` and `EllisStrict.source` in the matching input directory. Supply that directory as the final argument. [Matching reduction source](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/896ead83bdc4e3fd2fbe3397a3dbc1833d102f0c/reductions/Erdos20.erdos_20.R1.H2.R1.H1.R1.H1.R2.lean) · [Strict comparison source](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/80bc383116af55ad9a51c4ae6ee043460a18adc0/proofs/Erdos20.erdos_20.R1.H2.R1.H1.R1.H1.R2.H2.lean)

```sh
python3 research/Erdos20/check_fixed_base.py .oma/openai-math .oma/scratch/SunflowerPR4572.source .oma/anchor-geo .oma/anchor-geo
```
