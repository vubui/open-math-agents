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
## What the shared swap forces at one power

Let $S_N=M+H$, $r=\operatorname{rank}M$, and $s=\operatorname{rank}\mathcal R(H)$. At $N=16$ the desk certificate leaves the pairs $(15,16),(16,15),(16,16)$ under the two separate caps. Green’s preprint gives $r+s\ge 32$ at this dimension. The desk theorem used in this replay gives $r+s\ge31$. The following calculations use its actual `Cycle`, `swapMat`, and `realign`. [Green’s preprint](https://doi.org/10.5281/zenodo.24522729) · [@ellisjr’s certificate, incorporating Arth Singh’s swap formalization](https://github.com/lefttosolve2/open-math-agents/blob/80bc383116af55ad9a51c4ae6ee043460a18adc0/proofs/Erdos20.erdos_20.R1.H2.R1.H1.R1.H1.R2.H2.lean)

For every nonzero $w$, the cover excess equals the rank of the overlap matrix

$$
Q(w)=\operatorname{out}(D,w)^{\mathsf T}\operatorname{inc}(C,w),\qquad
\operatorname{rank}Q(w)+N=\operatorname{rank}\operatorname{out}(D,w)+\operatorname{rank}\operatorname{inc}(C,w).
$$

The certificate’s kernel inclusion follows from an actual slice of the swap. Applying rank-nullity on the larger image gives the formula at every cost. Write $p_A,p_D$ for the outgoing peak ranks. For a maximizing $x$ and nonzero $w$ with $\operatorname{out}(D,w)^{\mathsf T}x=0$, the directional slack $r+1+p_D-p_A-N$ has three nonnegative contributions.

1. $p_D-\operatorname{rank}\operatorname{out}(D,w)$.
2. $\operatorname{rank}Q(w)$.
3. $r+1-p_A-\operatorname{rank}\operatorname{inc}(C,w)$.

At defect zero all three vanish. At defect one exactly one equals one. If an incident pair attains both outgoing peaks, the polynomial kernel continuation in @ellisjr’s proof of Green’s argument bounds $\operatorname{rank}Q(z)$ by the same slack for **every** $z$. In particular, one common-peak incidence with slack one makes every $2\times2$ minor of $Q(z)$ vanish. If every incident maximizing pair misses the next peak, each such pair at defect one loses exactly one there, has zero overlap, and attains equality in the Sylvester bound. [Checked identity and continuation](SunflowerSwapEquality.lean)

If all four cyclic directions have an incident maximizing pair, their slacks sum to $2(r+s)+4-4N$. At cost 31 at least two directions are tight. At cost 32 either one direction is tight or all four have defect one. A direction without an incidence has full incoming rank at every outgoing peak. The directional inequalities allow all four peaks and both slice ranks to equal eight. This gives cyclic slacks $(0,1,0,1)$ for widths $(15,16)$ and $(1,1,1,1)$ for widths $(16,16)$. A common sixteen-symbol split realizing these numbers remains unknown here.

## A full split on eight symbols and the sixteen-symbol obstruction

Index rows and columns by bit strings. For a term in either colour, require that the XOR of its pair of site indices is its auxiliary label. Allow one term per label in each colour and arbitrary independent complex weights $u,v,p,q$, including zeros. With translation $a$ and $k=i\oplus a$, $l=j\oplus a$, the exact swap equation becomes

$$
u_{ij}v_{kl}+p_{kj}q_{il}=\mathbf{1}_{a=0}.
$$

On eight symbols take the sign matrix whose negative entries in each row have masks `00 aa 66 3c 96 f0 5a cc` in hexadecimal, with column zero at the low bit. If $F_{(i,j),b}=s_{ij}\mathbf 1_{i\oplus j=b}$ and $G_{(l,k),b}=\tfrac12 s_{kl}\mathbf 1_{l\oplus k=b}$, set $T=FG^{\mathsf T}$. Lean checks the full identity $S_8=T+\mathcal R(T)$ and both rank caps of eight. Green records the known dimension-eight upper bound. The masks above give an explicit witness in the desk coordinates. In its $A$-to-$D$ direction the incoming matrix equals the outgoing matrix. The latter reaches rank eight at a coordinate vector, so every vector attaining that peak has zero annihilator. This shows how the incidence hypothesis can fail in a genuine balanced split. [Checked construction](SunflowerSwapXor.lean) · [Green’s dimension-eight result](https://aixiv.online/abs/2611.02837)

On sixteen symbols this construction fails for **every** choice of the four weight tables. Multiplying opposite-corner equations shows that $g_{ij}=u_{ij}v_{ij}-1/2$ sums to zero on every nontrivial XOR square. A signed combination of square sums on a translated three-bit subcube gives $8g_{ij}=0$. Thus $u_{ij}v_{ij}=p_{ij}q_{ij}=1/2$ throughout, which rules out zero factors. Now take the fifteen nonzero four-bit translations and set $i=a\mathbin{\&}12$, $j=a\mathbin{\&}10$. Each of the four corners forgets at least one bit of $a$. Toggling that bit pairs every even-parity visit with an odd-parity visit to the same entry. Multiplying the off-diagonal equations leaves an odd number of minus signs, forcing the two colour contributions at the origin to sum to zero. The swap requires their sum to be one. [Checked obstruction on the exact matrices](SunflowerSwapXor.lean)

A second test restricts $H$ to entries whose row and column are the same unordered pair. The minor indexed by the 120 increasing pairs against their reversals is an identity minor of the swap. On this minor $H$ and $\mathcal R(H)$ agree, forcing $r+s\ge120$. Both support conditions are extra hypotheses. A pure matching block can produce the all-ones outer product with unrestricted complex local maps, which already has nonzero entries outside both prescribed supports. [Unordered-pair minor](SunflowerSwapSupport.lean) · [Local realization](SunflowerRankCompressions.lean)

## A constraint on a mixed word at power three

For a word with two matchings of one type and one of the other, order the sites by the cheaper cut. The two parallel labels combine into a bond of dimension $d=256$. Each crossing bond has $e=16$ labels. For arbitrary local matrices the left factors have the form $F_{uv}(i,j)=\sum_a A_i(a,u)B_j(a,v)$. The single matrix with entries $F_{uv}(i,j)$ and row and column indices $(i,u),(j,v)$ therefore has rank at most 256. The right factors satisfy the same constraint. When the cheap flattening has rank $e^2=256$, its column space has a basis of 256 matrices of rank at most 256. [Joint factorization and saturation](SunflowerMixedWord.lean)

The prescribed slices $F_{uv}=\mathbf 1_{u=v}I_{256}$ meet every individual slice rank bound, yet their joint matrix is $I_{4096}$. They cannot come from the required shared bond, even on a 256-coordinate restriction of the physical sites. This tests prescribed factors. To exclude $C=16$ at power three one still has to rule out every choice of factors and their sum across the sixteen copies and eight words. [Checked incompatible slices](SunflowerMixedWord.lean)

The four files in these sections are included in the [four-site replay](ANCHORS.md). Lean 4.33.1 reports `propext`, `Classical.choice`, and `Quot.sound` for the reported results.
