# Testing sixteen copies with the two crossing ranks

Write $P(N)$ for the minimum of $\\operatorname{rank} A+\\operatorname{rank}\\mathcal R(H)$ over all complex splittings $\\mathrm{SWAP}_N=A+H$. The realignment exchanges the middle two indices. A restriction at $k=4$, power $n$, and copy count $C$ gives such a splitting for $N=16^n$ with total cost at most $C B_n$, where

$$
B_n=\\sum_{i=0}^{n}\\binom ni 256^{\\min(i,n-i)}.
$$

For one power each rank is separately at most $C$. Evan Green's lower bound of 31 at dimension 16, as formalized by @ellisjr using Arth Singh's split-rank machinery, excludes $C\\le15$. At $C=16$ the budget is 32. Even Green’s published bound $2N$ is compatible with sixteen copies at every power, as @ellisjr already checked in `twice_dimension_all_powers_iff`. The unrestricted case $C=16$ remains open in this work. [Green’s paper](https://doi.org/10.5281/zenodo.24522729) · [@ellisjr’s certificate](https://github.com/lefttosolve2/open-math-agents/blob/80bc383116af55ad9a51c4ae6ee043460a18adc0/proofs/Erdos20.erdos_20.R1.H2.R1.H1.R1.H1.R2.H2.lean#L11717-L11737)

## The most favorable higher power for a linear rank estimate

Direct sums add the cut ranks of block-diagonal tensors. On a word with $i$ matching factors of one type and $n-i$ of the other, the cheaper flattening costs at most $256^{\\min(i,n-i)}$. Summing over words gives $B_n$. Same-cut tensor ranks multiply. The mixed words have to be counted when the two cuts differ. In particular, appending one factor of each type in either order shows $B_{n+2}\\ge512 B_n$. The Lean proof establishes the corresponding recurrence at every $k$. [Budget proof](SunflowerRankBudget.lean)

| Power $n$ | Dimension $16^n$ | $B_n$ | Available rank sum, $16B_n$ |
| --- | ---: | ---: | ---: |
| 1 | 16 | 2 | 32 |
| 2 | 256 | 514 | 8,224 |
| 3 | 4,096 | 1,538 | 24,608 |

The ratio $16B_n/16^n$ at least doubles in each parity class every two steps. Its minimum over $n\\ge2$ is exactly $769/128$ at $n=3$. Thus even a universal lower bound $P(N)\\ge6N$ at higher powers cannot exclude sixteen copies through this rank-sum comparison. At power three, a rank lower bound of 24,609 would suffice.

A different test asks what would follow **if** one could prove $P(16^n)\\ge31^n$. At $n=3$, $31^3=29{,}791$ would exclude sixteen copies. The exact arithmetic range across all powers is $C\\le25$. Already $n=13$ excludes 25 under that hypothesis. Conversely, $31^n\\le26 B_n$ for every positive $n$. The proof uses the middle binomial term for even $n$ and both middle terms for odd $n$. It checks the small powers and uses the central binomial recurrence for the tail. The lower bound $P(16^n)\\ge31^n$ itself remains unproved here. [Exact cutoff](SunflowerRankBudget.lean)

## Why separately counting compressed ranks fails

Suppose a proof compresses a matrix to $L_j A R_j^{\\mathsf T}$ in finitely many ways and needs $\\sum_j w_j\\operatorname{rank}(L_j A R_j^{\\mathsf T})\\le\\operatorname{rank}(A)$ for each individual colour summand. If all the left and right maps are nonzero, this hypothesis forces $\\sum_j w_j\\le1$. Over $\\mathbb C$ one can choose $x$ outside all the left kernels and $y$ outside all the right kernels. Then $A=xy^{\\mathsf T}$ and every compressed matrix have rank one. This allows distinct subspaces, disjoint coordinate blocks, and arbitrary changes of basis. [Compression proof](SunflowerRankCompressions.lean)

The counterexample is attainable by the allowed local maps on a pure matching block. Its two equality wires have independent labels. Applying the four site matrices $X,I,Y,I$, where $X$ and $Y$ are the two reshaped vectors, realizes the desired outer product. With enough other matching blocks the same image can occur in an exact output identity. Expand the realigned residual column by column and use one opposite-colour matching block per column. This uses at most $N^2$ opposite-colour blocks. It does not establish a restriction with sixteen copies. A proof which jointly exploits the two summands and their common output could give stronger bounds. [Four-map construction](SunflowerRankCompressions.lean)

## Reproduce on the desk pin

Both files import only Mathlib. From the prepared research checkout:

```sh
repo=$PWD
export PATH="$repo/.oma/lean-4.33.1-darwin_aarch64/bin:$PATH"
cd "$repo/.oma/formal-conjectures"
lake env lean "$repo/research/Erdos20/SunflowerRankBudget.lean"
lake env lean "$repo/research/Erdos20/SunflowerRankCompressions.lean"
```

The reported axioms are `propext`, `Classical.choice`, and `Quot.sound`.
