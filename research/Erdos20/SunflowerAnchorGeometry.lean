import SunflowerConditionalPort

/-! Tests for extending the planar placement in OpenAI's November 24 sunflower proof.
The definitions are from Theorem (@TheWaler)'s port, PR #4572. @ubuwaits previously
used the four corners at index one to detect a non-tree wire metric (desk note #26154).
-/
namespace SunflowerAdapter
open OAI.Combinatorics.Sunflower OAI.LinearAlgebra.SpectralBooks
open Placement Planar
open scoped Classical
noncomputable section

/-- The normalized mean width of two sites in the actual placement. -/
def pairPrice {n : ℕ} (s t : Site n) : ℝ :=
  dist (embedding n s) (embedding n t) / (1 + spanX n)

theorem pairPrice_of_anchor {n : ℕ} (hp : PlanarPoint (embedding n)) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} (Site n) ℂ → _ → Prop),
      ∀ s t, SiteTensor.maskDiagonalPrice φ 1 {s,t} = pairPrice s t := by
  classical
  obtain ⟨φ, _, prices⟩ := hp
  refine ⟨φ, fun s t => ?_⟩
  have h := prices {s,t} (Finset.insert_nonempty _ _)
  rw [← width_eq Finset.univ Finset.univ_nonempty, width_univ] at h
  simpa [SiteTensor.maskDiagonalPrice, SiteTensor.rawLogPrice, pairPrice,
    Finset.map_insert, Finset.map_singleton, meanWidth_pair] using h

/-- Even an arbitrary relabeling and a common price rescaling cannot manufacture a
larger placement from a smaller one: a repeated old site would give a zero wire. -/
theorem no_pairPrice_pullback {n m : ℕ} (hm : n < m) (f : Site m → Site n) (c : ℝ) :
    ¬ ∀ s t, pairPrice s t = c * pairPrice (f s) (f t) := by
  intro h
  have hinj : Function.Injective f := by
    intro s t e
    have p := h s t
    rw [e] at p
    simp [pairPrice] at p
    exact (embedding m).injective (p.resolve_right (by linarith [one_lt_spanX m]))
  have hc := Fintype.card_le_of_injective f hinj
  simp [Site, Fintype.card_sum] at hc
  omega

theorem span_strictAnti : StrictAnti spanX := by
  intro n m hn
  have hn' : (n : ℝ) < (m : ℝ) := by exact_mod_cast hn
  have ho : offset m < offset n := by
    apply one_div_lt_one_div_of_lt
    · positivity
    · linarith
  unfold spanX
  nlinarith [offset_pos n, offset_pos m, mul_pos (sub_pos.mpr ho) (add_pos (offset_pos n) (offset_pos m))]

/-- Vertical and horizontal side prices determine the rectangle aspect ratio even
with a free common scaling. Thus keeping the old corners also forbids extension. -/
theorem no_corner_rescaling {n m : ℕ} (hm : n < m) (c : ℝ) :
    ¬ (1 / (1 + spanX m) = c * (1 / (1 + spanX n)) ∧
       spanX m / (1 + spanX m) = c * (spanX n / (1 + spanX n))) := by
  rintro ⟨hv, hh⟩
  have hn : 1 + spanX n ≠ 0 := by linarith [one_lt_spanX n]
  have hm' : 1 + spanX m ≠ 0 := by linarith [one_lt_spanX m]
  field_simp [hn, hm'] at hv hh
  have he : spanX m * (1 + spanX n) = spanX n * (1 + spanX n) := by
    linear_combination hh - spanX n * hv
  exact (span_strictAnti hm).ne ((mul_right_cancel₀ hn he))

/-- Even an extension that keeps the four canonical corners and allows a new
normalization fails on the vertical and horizontal side wires alone. -/
theorem canonical_corner_prices_change {n m : ℕ} (hm : n < m) (c : ℝ) :
    ¬ (pairPrice (a (0 : Fin (m+2))) (a (Fin.last (m+1))) =
         c * pairPrice (a (0 : Fin (n+2))) (a (Fin.last (n+1))) ∧
       pairPrice (a (0 : Fin (m+2))) (b 0) =
         c * pairPrice (a (0 : Fin (n+2))) (b 0)) := by
  have xn : 0 ≤ spanX n := by linarith [one_lt_spanX n]
  have xm : 0 ≤ spanX m := by linarith [one_lt_spanX m]
  simpa [pairPrice, abs_of_nonneg xn, abs_of_nonneg xm] using no_corner_rescaling hm c

end
end SunflowerAdapter
#print axioms SunflowerAdapter.no_pairPrice_pullback
#print axioms SunflowerAdapter.canonical_corner_prices_change
