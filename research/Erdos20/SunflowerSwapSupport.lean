module
import all MergedTensorComparison

/-! A test for swap splittings supported on equal unordered pairs of indices.
We use Arth Singh's `swapMat` and `realign` from @ellisjr's Green certificate.
Restrict to the increasing row pairs and the reversed increasing column pairs. -/
open Matrix
open scoped Classical
noncomputable section
namespace SunflowerSwap

abbrev Pair (N : ℕ) := Fin N × Fin N
abbrev Square (N : ℕ) := Matrix (Pair N) (Pair N) ℂ
abbrev Increasing (N : ℕ) := {p : Pair N // p.1 < p.2}

def PairSupport {N : ℕ} (H : Square N) : Prop :=
  ∀ p q, p ≠ q → p ≠ q.swap → H p q = 0

private def row {N : ℕ} (p : Increasing N) : Pair N := p.val
private def col {N : ℕ} (p : Increasing N) : Pair N := p.val.swap

/-- For each increasing pair, the restricted realigned complement has the same
entry as the ordinary complement. Both restrictions vanish off their diagonals. -/
private theorem same_minor {N : ℕ} {H : Square N} (support : PairSupport H) :
    H.submatrix row col = (SwapSplit.realign H).submatrix row col := by
  ext p q
  obtain ⟨⟨i,j⟩, hij⟩ := p
  obtain ⟨⟨k,l⟩, hkl⟩ := q
  change i < j at hij
  change k < l at hkl
  change H (i,j) (l,k) = H (i,l) (j,k)
  by_cases eq : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := eq
    rfl
  · have h₁ : (i,j) ≠ (l,k) := by
      intro e
      have a := congrArg Prod.fst e
      have b := congrArg Prod.snd e
      dsimp at a b
      omega
    have h₂ : (i,l) ≠ (j,k) := by
      intro e
      have a := congrArg Prod.fst e
      have b := congrArg Prod.snd e
      dsimp at a b
      omega
    rw [support _ _ h₁ (by simpa using eq), support _ _ h₂ (by simpa [eq_comm] using eq)]

/-- A supported splitting pays at least one unit of rank for each unordered pair. -/
theorem triangular_bound {N : ℕ} {M H : Square N} (split : SwapSplit.swapMat ℂ N = M + H)
    (support : PairSupport H) : Fintype.card (Increasing N) ≤ M.rank + (SwapSplit.realign H).rank := by
  let I := Increasing N
  have identity : (SwapSplit.swapMat ℂ N).submatrix row col = (1 : Matrix I I ℂ) := by
    ext p q
    change (if q.val.2 = p.val.2 ∧ q.val.1 = p.val.1 then 1 else 0) = _
    rw [Matrix.one_apply]
    congr 1
    exact propext ⟨fun ⟨a,b⟩ => Subtype.ext (Prod.ext b.symm a.symm), fun e => e ▸ ⟨rfl,rfl⟩⟩
  rw [split] at identity
  change M.submatrix row col + H.submatrix row col = 1 at identity
  rw [same_minor support] at identity
  have add := SwapSplit.rank_add_le' (M.submatrix row col) ((SwapSplit.realign H).submatrix row col)
  rw [identity, Matrix.rank_one] at add
  exact add.trans (Nat.add_le_add (Matrix.rank_submatrix_le _ _ _) (Matrix.rank_submatrix_le _ _ _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem supported_sixteen {M H : Square 16} (split : SwapSplit.swapMat ℂ 16 = M + H)
    (support : PairSupport H) : 120 ≤ M.rank + (SwapSplit.realign H).rank := by
  have card : Fintype.card (Increasing 16) = 120 := by decide
  simpa only [card] using triangular_bound split support

end SunflowerSwap
#print axioms SunflowerSwap.supported_sixteen
