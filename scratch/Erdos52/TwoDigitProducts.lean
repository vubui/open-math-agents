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

/-- The compressed set and its product set have exactly the original cardinalities. -/
theorem compress {A : Finset ℤ} {L B : ℤ} (hB : 2 * L ^ 2 < B)
    (hA : ∀ x ∈ A, ∃ i ∈ Icc 0 L, ∃ j ∈ Icc 0 L, x = i + B * j) :
    ∃ S : Finset ℤ, S.card = A.card ∧ (S * S).card = (A * A).card ∧
      ∀ x ∈ S, x ∈ Icc 0 (L + (2 * L ^ 2 + 1) * L) := by
  classical
  let T := 2 * L ^ 2 + 1
  have hT : 2 * L ^ 2 < T := by dsimp [T]; omega
  have hLT : L ≤ 2 * L ^ 2 := by nlinarith [Int.le_self_sq L, sq_nonneg L]
  have digit {b i : ℤ} (hb : 2 * L ^ 2 < b) (hi : i ∈ Icc 0 L) (j t : ℤ) :
      rebase b t (i + b * j) = i + t * j :=
    rebase_eval (mem_Icc.mp hi).1 (lt_of_le_of_lt ((mem_Icc.mp hi).2.trans hLT) hb) j t
  let S := A.image (rebase B T)
  have roundTrip {x : ℤ} (hx : x ∈ A) : rebase T B (rebase B T x) = x := by
    obtain ⟨i, hi, j, _, rfl⟩ := hA x hx
    rw [digit hB hi, digit hT hi]
  have prodMap {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) :
      rebaseProduct B T (x * y) = rebase B T x * rebase B T y := by
    obtain ⟨i, hi, j, hj, rfl⟩ := hA x hx
    obtain ⟨k, hk, l, hl, rfl⟩ := hA y hy
    rw [rebaseProduct_eval hB T _ _ _ _ hi hj hk hl, digit hB hi, digit hB hk]
  have productImage : S * S = (A * A).image (rebaseProduct B T) := by
    ext z
    constructor
    · intro hz
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨x * y, mul_mem_mul hx hy, prodMap hx hy⟩
    · intro hz
      obtain ⟨_, hp, rfl⟩ := mem_image.mp hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hp
      rw [prodMap hx hy]
      exact mul_mem_mul (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  have productRoundTrip {z : ℤ} (hz : z ∈ A * A) :
      rebaseProduct T B (rebaseProduct B T z) = z := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hz
    obtain ⟨i, hi, j, hj, rfl⟩ := hA x hx
    obtain ⟨k, hk, l, hl, rfl⟩ := hA y hy
    rw [rebaseProduct_eval hB T _ _ _ _ hi hj hk hl, rebaseProduct_eval hT B _ _ _ _ hi hj hk hl]
  refine ⟨S, card_image_of_injOn (fun x hx y hy h =>
    (roundTrip hx).symm.trans ((congrArg (rebase T B) h).trans (roundTrip hy))), ?_, ?_⟩
  · rw [productImage]
    exact card_image_of_injOn (fun x hx y hy h =>
      (productRoundTrip hx).symm.trans ((congrArg (rebaseProduct T B) h).trans (productRoundTrip hy)))
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨i, hi, j, hj, rfl⟩ := hA x hx
    rw [digit hB hi]
    have ht : 0 ≤ T := by nlinarith [sq_nonneg L]
    exact mem_Icc.mpr ⟨add_nonneg (mem_Icc.mp hi).1 (mul_nonneg ht (mem_Icc.mp hj).1),
      add_le_add (mem_Icc.mp hi).2 (mul_le_mul_of_nonneg_left (mem_Icc.mp hj).2 ht)⟩

/-- A small base already gives an interval of the same size as the compressed model. -/
private lemma interval_model {A : Finset ℤ} {B L : ℤ} (hB : 0 ≤ B)
    (hA : ∀ x ∈ A, ∃ i ∈ Icc 0 L, ∃ j ∈ Icc 0 L, x = i + B * j) :
    ∃ S : Finset ℤ, S.card = A.card ∧ (S * S).card = (A * A).card ∧
      ∀ x ∈ S, x ∈ Icc 0 (L + (2 * L ^ 2 + 1) * L) := by
  by_cases hlarge : 2 * L ^ 2 < B
  · exact compress hlarge hA
  refine ⟨A, rfl, rfl, ?_⟩
  intro x hx
  obtain ⟨i, hi, j, hj, rfl⟩ := hA x hx
  refine mem_Icc.mpr ⟨add_nonneg (mem_Icc.mp hi).1 (mul_nonneg hB (mem_Icc.mp hj).1), ?_⟩
  exact add_le_add (mem_Icc.mp hi).2
    (mul_le_mul (by omega) (mem_Icc.mp hj).2 (mem_Icc.mp hj).1 (by positivity))

/-- Uniform product growth in a two-digit box, including zero and small bases. -/
theorem two_digit_products (K : ℕ) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : Finset ℤ) (B : ℤ) (L : ℕ), 0 ≤ B → L ≤ A.card ^ K →
      (∀ x ∈ A, ∃ i ∈ Icc (0 : ℤ) L, ∃ j ∈ Icc (0 : ℤ) L, x = i + B * j) →
      c * (A.card : ℝ) ^ (2 - ε) ≤ ((A * A).card : ℝ) := by
  obtain ⟨c, hc, estimate⟩ := OMA.R_Erdos52_erdos_52_R2.polynomial_progression_products
    (K * 3 + 2) ε hε hε₁
  refine ⟨c, hc, ?_⟩
  intro A B L hB hL hA
  by_cases hn : 2 ≤ A.card
  · obtain ⟨S, hcard, hprod, hs⟩ := interval_model hB hA
    have radius : L + (2 * L ^ 2 + 1) * L ≤ A.card ^ (K * 3 + 2) := by
      calc
        _ ≤ A.card ^ K + (2 * (A.card ^ K) ^ 2 + 1) * A.card ^ K := by gcongr
        _ ≤ 4 * (A.card ^ K) ^ 3 := by nlinarith only [Nat.le_self_pow (by decide : 3 ≠ 0) (A.card ^ K)]
        _ ≤ A.card ^ 2 * (A.card ^ K) ^ 3 := by
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 2)
        _ = _ := by rw [pow_add, pow_mul]; ring
    have hz := estimate S 0 1 one_ne_zero (fun x hx => by
      obtain ⟨hx0, hxL⟩ := mem_Icc.mp (hs x hx)
      refine ⟨x, hx0, ?_, by ring⟩
      rw [hcard]
      exact hxL.trans (by exact_mod_cast radius))
    simpa only [hcard, hprod] using hz
  · obtain ⟨a, ha⟩ := card_le_one_iff_subset_singleton.mp (show A.card ≤ 1 by omega)
    exact estimate A a 1 one_ne_zero (fun x hx =>
      ⟨0, le_rfl, by positivity, by simpa using mem_singleton.mp (ha hx)⟩)

/-- A two-digit subset of size at least `|A|^(1-ε/4)` forces growth of the
ambient product set. The digit bound is polynomial in the ambient size. -/
theorem concentrated_two_digit_products (K : ℕ) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (A S : Finset ℤ) (B : ℤ) (L : ℕ), S ⊆ A →
      (A.card : ℝ) ^ (1 - ε / 4) ≤ (S.card : ℝ) → 0 ≤ B → L ≤ A.card ^ K →
      (∀ x ∈ S, ∃ i ∈ Icc (0 : ℤ) L, ∃ j ∈ Icc (0 : ℤ) L, x = i + B * j) →
      c * (A.card : ℝ) ^ (2 - ε) ≤ ((A * A).card : ℝ) := by
  obtain ⟨c, hc, estimate⟩ := two_digit_products (2 * K) (ε / 2) (by positivity) (by linarith)
  refine ⟨c, hc, ?_⟩
  intro A S B L hSA hsize hB hL hS
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [Real.zero_rpow (show 2 - ε ≠ 0 by linarith)]
  have hn : (1 : ℝ) ≤ A.card := by exact_mod_cast hne.card_pos
  have hn0 : (0 : ℝ) ≤ A.card := by positivity
  have hsqrt : (A.card : ℝ) ^ (1 / 2 : ℝ) ≤ S.card :=
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith : (1 / 2 : ℝ) ≤ 1 - ε / 4)).trans hsize
  have hsq : A.card ≤ S.card ^ 2 := by
    have hs : (A.card : ℝ) ≤ (S.card : ℝ) ^ 2 := calc
      _ = ((A.card : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by rw [← Real.rpow_mul_natCast hn0]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hsqrt 2
    exact_mod_cast hs
  have span : L ≤ S.card ^ (2 * K) := by
    rw [pow_mul]
    exact hL.trans (Nat.pow_le_pow_left hsq K)
  have sizePower : (A.card : ℝ) ^ (2 - ε) ≤ (S.card : ℝ) ^ (2 - ε / 2) := calc
    _ ≤ (A.card : ℝ) ^ ((1 - ε / 4) * (2 - ε / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hn (by nlinarith [sq_nonneg ε])
    _ = ((A.card : ℝ) ^ (1 - ε / 4)) ^ (2 - ε / 2) := Real.rpow_mul hn0 _ _
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hsize (by linarith)
  calc
    _ ≤ c * (S.card : ℝ) ^ (2 - ε / 2) := mul_le_mul_of_nonneg_left sizePower hc.le
    _ ≤ _ := (estimate S B L hB span hS).trans (by exact_mod_cast card_le_card (mul_subset_mul hSA hSA))

/-- The full digit box at the threshold for `L = 3` and at base one million. -/
example :
    let box (b : ℤ) := image₂ (fun i j : ℤ => i + b * j) (Icc 0 3) (Icc 0 3)
    (box 19).card = 16 ∧ (box 1000000).card = 16 ∧
      (box 19 * box 19).card = 112 ∧ (box 1000000 * box 1000000).card = 112 := by
  decide +kernel

end Erdos52TwoDigit
