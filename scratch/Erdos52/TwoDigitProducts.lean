import OMAReductions.R_Erdos52_erdos_52_R2

/-!
# Product growth in two-digit integer sets

Changing the base above the largest product coefficient preserves all product
collisions. At base `2 * L ^ 2 + 1` the same digits form an integer set in an interval
of length polynomial in the digit bound. The product estimate for that interval
is the special case of the progression theorem from reduction R2, note #31463.
-/

namespace Erdos52TwoDigit

open Finset
open scoped Pointwise

/-- Read two integer digits at a new base. -/
def rebase (B T z : ℤ) := z % B + T * (z / B)

/-- Read the three coefficients of a product at a new base. -/
def rebaseProduct (B T z : ℤ) := z % B + T * (z / B % B + T * (z / B / B))

private lemma read_digit {B a : ℤ} (ha : 0 ≤ a) (haB : a < B) (b : ℤ) :
    (a + B * b) % B = a ∧ (a + B * b) / B = b := by
  have hB : B ≠ 0 := by omega
  constructor
  · simpa using Int.emod_eq_of_lt ha haB
  · rw [Int.add_mul_ediv_left _ _ hB, Int.ediv_eq_zero_of_lt ha haB, zero_add]

lemma rebase_eval {B a : ℤ} (ha : 0 ≤ a) (haB : a < B) (b T : ℤ) :
    rebase B T (a + B * b) = a + T * b := by
  obtain ⟨hr, hq⟩ := read_digit ha haB b
  simp [rebase, hr, hq]

lemma rebaseProduct_eval {B L : ℤ} (hB : 2 * L ^ 2 < B) (T i j k l : ℤ)
    (hi : i ∈ Icc 0 L) (hj : j ∈ Icc 0 L) (hk : k ∈ Icc 0 L) (hl : l ∈ Icc 0 L) :
    rebaseProduct B T ((i + B * j) * (k + B * l)) = (i + T * j) * (k + T * l) := by
  obtain ⟨hi0, hiL⟩ := mem_Icc.mp hi
  obtain ⟨hj0, hjL⟩ := mem_Icc.mp hj
  obtain ⟨hk0, hkL⟩ := mem_Icc.mp hk
  obtain ⟨hl0, hlL⟩ := mem_Icc.mp hl
  have bound {x y : ℤ} (hx : x ≤ L) (hy : y ≤ L) (hy0 : 0 ≤ y) : x * y ≤ L ^ 2 := by
    rw [sq]
    exact mul_le_mul hx hy hy0 (hi0.trans hiL)
  obtain ⟨hr0, hq0⟩ := read_digit (mul_nonneg hi0 hk0)
    (show i * k < B by nlinarith [bound hiL hkL hk0, sq_nonneg L])
    (i * l + j * k + B * (j * l))
  obtain ⟨hr1, hq1⟩ := read_digit (add_nonneg (mul_nonneg hi0 hl0) (mul_nonneg hj0 hk0))
    (show i * l + j * k < B by linarith [bound hiL hlL hl0, bound hjL hkL hk0]) (j * l)
  have expansion : (i + B * j) * (k + B * l) =
      i * k + B * (i * l + j * k + B * (j * l)) := by ring
  rw [rebaseProduct, expansion, hr0, hq0, hr1, hq1]
  ring

/-- Every product collision in one sufficiently large base occurs in the other. -/
theorem product_collision_iff {B T L : ℤ} (hB : 2 * L ^ 2 < B) (hT : 2 * L ^ 2 < T)
    {i j k l u v w x : ℤ}
    (hi : i ∈ Icc 0 L) (hj : j ∈ Icc 0 L) (hk : k ∈ Icc 0 L) (hl : l ∈ Icc 0 L)
    (hu : u ∈ Icc 0 L) (hv : v ∈ Icc 0 L) (hw : w ∈ Icc 0 L) (hx : x ∈ Icc 0 L) :
    (i + B * j) * (k + B * l) = (u + B * v) * (w + B * x) ↔
      (i + T * j) * (k + T * l) = (u + T * v) * (w + T * x) := by
  constructor
  · intro h
    simpa only [rebaseProduct_eval hB T _ _ _ _ hi hj hk hl,
      rebaseProduct_eval hB T _ _ _ _ hu hv hw hx] using congrArg (rebaseProduct B T) h
  · intro h
    simpa only [rebaseProduct_eval hT B _ _ _ _ hi hj hk hl,
      rebaseProduct_eval hT B _ _ _ _ hu hv hw hx] using congrArg (rebaseProduct T B) h

/-- The full digit box at the threshold for `L = 3` and at base one million. -/
example :
    let box (b : ℤ) := image₂ (fun i j : ℤ => i + b * j) (Icc 0 3) (Icc 0 3)
    (box 19).card = 16 ∧ (box 1000000).card = 16 ∧
      (box 19 * box 19).card = 112 ∧ (box 1000000 * box 1000000).card = 112 := by
  decide +kernel

end Erdos52TwoDigit
