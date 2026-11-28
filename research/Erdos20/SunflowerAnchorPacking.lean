import SunflowerConditionalPort

/-! A necessary spacing condition for reusing a fixed rectangle with OpenAI's
anchor and satellite rules. The Gaussian width formulas are OpenAI's, as ported
by Theorem (@TheWaler) in PR #4572. -/
namespace SunflowerAdapter
open OAI.Combinatorics.Sunflower.Planar OAI.LinearAlgebra.SpectralBooks
open scoped Classical
noncomputable section

private theorem width_mono {A B : Finset Plane} (hA : A.Nonempty) (h : A ⊆ B) :
    meanWidth A hA ≤ meanWidth B (hA.mono h) := by
  unfold meanWidth
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply MeasureTheory.integral_mono (integrable_support ..) (integrable_support ..)
  intro u
  exact Finset.sup'_le _ _ (fun a ha => B.le_sup' _ (h ha))

private theorem dist_xy_l1 (x y u v : ℝ) :
    dist (xy x y) (xy u v) ≤ |x-u| + |y-v| := by
  simpa using dist_triangle (xy x y) (xy u y) (xy u v)

/-- A satellite's left triangle must beat the full horizontal span. -/
theorem left_gap_forces_offset {X x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (gap : X < meanWidth {xy 0 0, xy 0 1, xy x y} (Finset.insert_nonempty _ _)) :
    X - 1 < x := by
  rw [meanWidth_triangle] at gap
  have top := dist_xy_l1 0 1 x y
  have bottom := dist_xy_l1 x y 0 0
  simp [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (sub_nonneg.mpr hy')] at top bottom
  norm_num at gap
  linarith

def rowPair (x y u v : ℝ) : Finset Plane :=
  {xy x y, xy u v} ∪ {xy 0 y, xy 0 v}

theorem rowPair_nonempty (x y u v : ℝ) : (rowPair x y u v).Nonempty :=
  (Finset.insert_nonempty _ _).mono Finset.subset_union_left

/-- In the satellite rule the union contains each row's entire horizontal segment. -/
private theorem horizontal_le_rowPair {x y u v : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    max x u ≤ meanWidth (rowPair x y u v) (rowPair_nonempty ..) := by
  classical
  have hx' : ({xy x y, xy 0 y} : Finset _) ⊆ rowPair x y u v := by
    simp [rowPair, Finset.insert_subset_iff]
  have hu' : ({xy u v, xy 0 v} : Finset _) ⊆ rowPair x y u v := by
    simp [rowPair, Finset.insert_subset_iff]
  apply max_le
  · simpa [meanWidth_pair, abs_of_nonneg hx] using width_mono (Finset.insert_nonempty _ _) hx'
  · simpa [meanWidth_pair, abs_of_nonneg hu] using width_mono (Finset.insert_nonempty _ _) hu'

/-- At a common horizontal offset, the pair of satellites and its matched pair
on the left anchor form a rectangle. Its rule margin is exactly the height gap
minus the offset. -/
theorem parallel_pair_margin (x y v : ℝ) (hx : 0 ≤ x) :
    meanWidth {xy x y, xy x v} (Finset.insert_nonempty _ _) +
    meanWidth {xy 0 y, xy 0 v} (Finset.insert_nonempty _ _) -
    meanWidth (rowPair x y x v) (rowPair_nonempty ..) = |y-v| - x := by
  have h : rowPair x y x v = rectangle x 0 y v := by
    ext p
    simp only [rowPair, rectangle, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [meanWidth_pair, meanWidth_pair, dist_xy_vert, dist_xy_vert,
    (meanWidth_congr h _ _).trans (meanWidth_rectangle ..)]
  simp [abs_of_nonneg hx]

/-- Subdividing every original height interval into q equal intervals preserves
the satellite-pair rule exactly for q<4; at q=4 adjacent rows have zero margin. -/
theorem subdivision_margin_pos_iff (n q : ℕ) (hq : 0 < q) :
    0 < 1 / ((q : ℝ) * ((n : ℝ)+1)) - OAI.Combinatorics.Sunflower.Placement.offset n ↔ q < 4 := by
  unfold OAI.Combinatorics.Sunflower.Placement.offset
  rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
  simp only [one_mul, mul_lt_mul_iff_left₀ (by positivity : (0 : ℝ) < (n : ℝ)+1)]
  norm_cast

/-- Two positive satellite gaps cannot be obtained by putting distinct groups at
arbitrarily close heights, even if each group has its own horizontal offset. -/
theorem satellite_gap_forces_spacing {x y u v : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (gap : meanWidth (rowPair x y u v) (rowPair_nonempty ..) <
      meanWidth {xy x y, xy u v} (Finset.insert_nonempty _ _) +
      meanWidth {xy 0 y, xy 0 v} (Finset.insert_nonempty _ _)) :
    min x u < 2 * |y-v| := by
  rw [meanWidth_pair, meanWidth_pair, dist_xy_vert] at gap
  have h := (horizontal_le_rowPair hx hu).trans_lt gap
  have hd := dist_xy_l1 x y u v
  rcases le_total x u with hxu | hux
  · rw [max_eq_right hxu] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hxu)] at hd
    rw [min_eq_left hxu]
    linarith
  · rw [max_eq_left hux] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hux)] at hd
    rw [min_eq_right hux]
    linarith

/-- The full left-rule union contains all four corners. Monotonicity suffices
to compare its width with the width of the enclosing rectangle. -/
theorem span_lt_of_left_rule {X x y : ℝ} (hX : 0 ≤ X)
    (gap : meanWidth ({xy 0 0, xy 0 1, xy x y} ∪ {xy X 0, xy X 1})
        ((Finset.insert_nonempty ..).mono Finset.subset_union_left) <
      meanWidth {xy 0 0, xy 0 1, xy x y} (Finset.insert_nonempty _ _) +
      meanWidth {xy X 0, xy X 1} (Finset.insert_nonempty _ _)) :
    X < meanWidth {xy 0 0, xy 0 1, xy x y} (Finset.insert_nonempty _ _) := by
  classical
  have hs : rectangle 0 X 0 1 ⊆ ({xy 0 0, xy 0 1, xy x y} ∪ {xy X 0, xy X 1}) := by
    intro p hp
    simp only [rectangle, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at *
    tauto
  have h := (width_mono (rectangle_nonempty ..) hs).trans_lt gap
  rw [meanWidth_rectangle, meanWidth_pair, dist_xy_vert] at h
  simp [abs_of_nonneg hX] at h
  linarith

/-- OpenAI's left-triangle and satellite-pair inequalities in a unit-height
rectangle. Consecutive pair tests already suffice for the obstruction below. -/
def RectangleRows (X : ℝ) (x y : ℕ → ℝ) (k : ℕ) : Prop :=
  (∀ i ≤ k, 0 ≤ x i ∧ 0 ≤ y i ∧ y i ≤ 1 ∧
    X < meanWidth {xy 0 0, xy 0 1, xy (x i) (y i)} (Finset.insert_nonempty _ _)) ∧
  ∀ i < k, y i ≤ y (i+1) ∧
    meanWidth (rowPair (x i) (y i) (x (i+1)) (y (i+1))) (rowPair_nonempty ..) <
      meanWidth {xy (x i) (y i), xy (x (i+1)) (y (i+1))} (Finset.insert_nonempty _ _) +
      meanWidth {xy 0 (y i), xy 0 (y (i+1))} (Finset.insert_nonempty _ _)

/-- For k+1 ordered satellite rows, a fixed span X>1 permits only k<2/(X-1)
intervals. No constant offset, equal spacing, or limiting argument is used. -/
theorem rectangle_rows_bound {X : ℝ} {x y : ℕ → ℝ} {k : ℕ} (hk : 0 < k)
    (rows : RectangleRows X x y k) : (k : ℝ) * (X-1) < 2 := by
  obtain ⟨left, pairs⟩ := rows
  have step (i : ℕ) (hi : i < k) : X-1 < 2 * (y (i+1) - y i) := by
    obtain ⟨xi, yi, yi', ti⟩ := left i (by omega)
    obtain ⟨xj, yj, yj', tj⟩ := left (i+1) (by omega)
    obtain ⟨hij, gap⟩ := pairs i hi
    have h := satellite_gap_forces_spacing xi xj gap
    rw [abs_of_nonpos (sub_nonpos.mpr hij)] at h
    linarith [(lt_min (left_gap_forces_offset xi yi yi' ti) (left_gap_forces_offset xj yj yj' tj)).trans h]
  have partial_sum (j : ℕ) (hj : j ≤ k) : (j : ℝ) * (X-1) ≤ 2 * (y j - y 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prev := ih (by omega)
      have curr := step j (by omega)
      push_cast
      linarith
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have before := partial_sum j (by omega)
  have lastStep := step j (by omega)
  have low := (left 0 (by omega)).2.1
  have high := (left (j+1) (by omega)).2.2.1
  push_cast
  linarith

/-- In particular, the rectangle at index zero admits at most 256 satellite
rows under these rules, even if the offsets change from row to row. -/
theorem initial_rectangle_capacity {x y : ℕ → ℝ} {k : ℕ}
    (rows : RectangleRows (OAI.Combinatorics.Sunflower.Placement.spanX 0) x y k) :
    k + 1 ≤ 256 := by
  by_cases hk : 0 < k
  · have h := rectangle_rows_bound hk rows
    norm_num [OAI.Combinatorics.Sunflower.Placement.spanX,
      OAI.Combinatorics.Sunflower.Placement.offset] at h
    have bound : (k : ℝ) < 256 := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast bound)
  · omega

end
end SunflowerAdapter
#print axioms SunflowerAdapter.rectangle_rows_bound
