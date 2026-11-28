# A logarithmic-base bound for Erdős 20

For every positive uniformity $n$ and every petal count $r$, put
$L=1+\lfloor\log_2 n\rfloor$ and $m=\max(2,r+\lfloor r/2\rfloor-1)$.
The theorem `SunflowerSpread.threshold_logarithmic` proves

$$
  f(n,r) \le (64mL)^n+1.
$$

For three petals the base is $192L$. This formalizes the known logarithmic order on the Left to Solve pin. The desk's root target asks for a base independent of $n$. [Bell, Chueluecha and Warnke, *Note on sunflowers*](https://arxiv.org/abs/2009.09327)

## Proof

A core maximizing its link size times $R^{|K|}$ gives a nonempty residual family satisfying the normalized spread condition. For an exposed sample $W$ and a member $A_i$, choose a smallest $T\subseteq A_i\setminus W$ such that $W\cup T$ contains some member. Every such fragment is contained in a single canonical member chosen from $W\cup T$. This bounds the number of indices with a specified fragment size.

At residual rank $k$, sample each point independently with probability $1/(1+b)$. When $R\ge64b$, the expected number of indices with fragments larger than $k/2$ is at most $M/4^k$, where $M$ is the initial family size. Retaining the shorter fragments preserves the absolute codegree bounds, including when several indices have the same fragment. The successive positive ranks strictly decrease, so the total expected loss is less than $M/3$.

With $L$ rounds and $b=mL-1$, the union has density at most $1/m$. Each color in an $m$-coloring therefore hits a full residual member with probability greater than $2/3$. Some coloring hits at least $r$ classes. Restoring the core gives the sunflower. The final transfer to `Erdos20.f` adapts @ubuwaits's bridge from desk note #24383.

## Relation to the fixed-base target

The [fixed-petal audit](FIXED_BASE.md) records a separate Lean 4.33.1 check of the implication from OpenAI’s published finite-family theorem to the exact desk threshold, with the spectral hypothesis that remains to be ported.

The merged R1 reduction extracts a rainbow family and encodes it as words. Its word-family hypothesis requires a base independent of both the alphabet and the word length. The proof here works directly on set families. The external tensor-based preprint reports the fixed-base theorem on a separate Lean development. [Merged R1 reduction](../../reductions/Erdos20.erdos_20.R1.lean) · [OpenAI preprint and formalization scope](https://github.com/openai/math/blob/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026/README.md)

For a concrete limit of the sampling test, take all transversals of $n$ disjoint blocks of $R$ points. The family is $R$-spread. A one-third sample contains a transversal exactly when it meets every block, with probability $(1-(2/3)^R)^n$. For fixed $R$ this tends to zero, even though the family contains $R$ pairwise disjoint transversals. [Bell, Chueluecha and Warnke, Lemma 4](https://arxiv.org/abs/2009.09327)

## Reproduce

From the root of a prepared checkout, run the following commands. The last axiom report for `SunflowerSpread.threshold_logarithmic` should list only `propext`, `Classical.choice` and `Quot.sound`.

```sh
repo=$PWD
out=$(mktemp -d)
export PATH="$repo/.oma/lean-4.33.1-darwin_aarch64/bin:$PATH"
cd "$repo/.oma/formal-conjectures"
lake build 'FormalConjectures.ErdosProblems.«20»'
lake env sh -eu -c '
  src=$1
  out=$2
  export LEAN_PATH="$out:$LEAN_PATH"
  for mod in SunflowerSpread SunflowerSampling SunflowerBernoulli SunflowerMatching SunflowerUniform SunflowerThreshold
  do
    lean -j1 -R "$src" -o "$out/$mod.olean" "$src/$mod.lean"
  done
' sh "$repo/research/Erdos20" "$out"
```
