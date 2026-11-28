import SunflowerAnchorGeometry
import SunflowerCoordinate
import OMAReductions.R_Erdos20_erdos_20_R1_H2_R1_H1_R1

/-! A finite sufficient condition for the non-tree input in JamesSlash's reduction.
The Gaussian placement and word comparison are OpenAI's. The coordinate conversion
uses the ports by Theorem (#4572) and JamesSlash (#17362). @ubuwaits's desk note
#26154 used the exact corners of placement 1. Here one spectral point need only
approximate six wire prices in any single placement, including the four sites at 0.
-/
namespace SunflowerAdapter
open OAI.Combinatorics.Sunflower OAI.LinearAlgebra.SpectralBooks
open Placement Planar SiteTensor
open scoped Classical
noncomputable section

def corners (n : ℕ) : Fin 4 → Site n :=
  ![a 0, b (Fin.last (n+1)), b 0, a (Fin.last (n+1))]

/-- At zero the placement consists precisely of the four corners. The two
horizontal, two vertical, and two diagonal prices follow by symmetry. -/
theorem four_site_prices :
    pairPrice (corners 0 0) (corners 0 2) = 129/257 ∧
    pairPrice (corners 0 0) (corners 0 3) = 128/257 ∧
    pairPrice (corners 0 0) (corners 0 1) = Real.sqrt 33025 / 257 := by
  have hs : Real.sqrt ((129/128 : ℝ)^2 + 1) = Real.sqrt 33025 / 128 := by
    have hp := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33025)
    have hq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (129/128)^2+1)
    nlinarith [Real.sqrt_nonneg 33025, Real.sqrt_nonneg ((129/128 : ℝ)^2+1)]
  have hx : spanX 0 = (129/128 : ℝ) := by norm_num [spanX, offset]
  have hy : height (1 : Fin (0+2)) = 1 := by norm_num [height]
  refine ⟨?_, ?_, ?_⟩
  · simp [corners, pairPrice, hx]
    norm_num
  · simp [corners, pairPrice, hx, hy]
    norm_num
  · have hd : pairPrice (corners 0 0) (corners 0 1) =
        Real.sqrt ((spanX 0)^2 + 1) / (1 + spanX 0) := by
      simp [corners, pairPrice, dist_xy, hy]
    rw [hd, hx, hs]
    ring

/-- Only the off-diagonal entries of one four-by-four price table are requested. -/
def CornerApproximation (n : ℕ) : Prop :=
  ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Site n) ℂ → _ → Prop),
    ∀ i j : Fin 4, i < j →
      |maskDiagonalPrice φ 1 {corners n i, corners n j} -
        pairPrice (corners n i) (corners n j)| ≤ 1/12

theorem cornerApproximation_of_anchor {n : ℕ} (h : PlanarPoint (embedding n)) :
    CornerApproximation n := by
  obtain ⟨φ, hp⟩ := pairPrice_of_anchor h
  exact ⟨φ, fun i j _ => by rw [hp]; norm_num⟩

private theorem side_and_diagonal_bounds {X : ℝ} (h : 1 < X) (hb : X ≤ 129/128) :
    X / (1+X) < 3/5 - 1/12 ∧ 1 / (1+X) < 3/5 - 1/12 ∧
      3/5 + 1/12 < Real.sqrt (X^2 + 1) / (1+X) := by
  have hd : 0 < 1+X := by linarith
  have hroot : (7/5 : ℝ) < Real.sqrt (X^2 + 1) := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    nlinarith [sq_nonneg (X-1)]
  exact ⟨(div_lt_iff₀ hd).mpr (by linarith), (div_lt_iff₀ hd).mpr (by linarith),
    (lt_div_iff₀ hd).mpr (by linarith)⟩

/-- The strict four-point inequality in the normalized spectrum used by the word port. -/
def FourWireDefect {n : ℕ}
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Site n) ℂ → _ → Prop)) : Prop :=
  let w := fun i j : Fin 4 => maskDiagonalPrice φ 1 {corners n i, corners n j}
  max (w 0 2 + w 1 3) (w 0 3 + w 1 2) < w 0 1 + w 2 3

theorem nonTree_of_four_wire_defect {n : ℕ}
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Site n) ℂ → _ → Prop))
    (defect : FourWireDefect φ) : OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1.H1 := by
  classical
  let wire := fun i j : Fin 4 => maskDiagonalPrice φ 1 {corners n i, corners n j}
  have transport (i j : Fin 4) : Real.logb 2
      (OMAPort.psi φ (OMAPort.wireT (corners n i) (corners n j))) = wire i j := by
    rw [OMAPort.wire_eq_mask (OMAPort.SP_psi φ), OMAPort.psi_mask _ _ (Finset.insert_nonempty ..)]
    simp [wire, maskDiagonalPrice, rawLogPrice]
  have sp := OMAPort.SP_psi φ
  refine ⟨Site n, inferInstance, inferInstance, OMAPort.psi φ,
    ⟨sp.h0, sp.h1, sp.hz, sp.hmono, sp.hmul, sp.hadd⟩,
    corners n 0, corners n 1, corners n 2, corners n 3, ?_⟩
  let w := fun i j : Fin 4 => Real.logb 2 (OMAPort.psi φ (OMAPort.wireT (corners n i) (corners n j)))
  change max (w 0 2 + w 1 3) (w 0 3 + w 1 2) < w 0 1 + w 2 3
  dsimp only [w]
  rw [transport 0 2, transport 1 3, transport 0 3, transport 1 2, transport 0 1, transport 2 3]
  exact defect

theorem nonTree_of_cornerApproximation {n : ℕ} (h : CornerApproximation n) :
    OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1.H1 := by
  classical
  obtain ⟨φ, close⟩ := h
  let wire := fun i j : Fin 4 => maskDiagonalPrice φ 1 {corners n i, corners n j}
  have Xpos : 0 ≤ spanX n := by linarith [one_lt_spanX n]
  have Xle : spanX n ≤ 129/128 := by
    unfold spanX
    nlinarith [offset_pos n, offset_le_quarter n,
      mul_nonneg (sub_nonneg.mpr (offset_le_quarter n)) (show 0 ≤ 1/4 + offset n by linarith [offset_pos n])]
  obtain ⟨horiz, vert, diag⟩ := side_and_diagonal_bounds (one_lt_spanX n) Xle
  have upper (i j : Fin 4) (hij : i < j)
      (hij' : pairPrice (corners n i) (corners n j) < 3/5 - 1/12) : wire i j < 3/5 := by
    dsimp [wire]
    linarith [(abs_le.mp (close i j hij)).2]
  have lower (i j : Fin 4) (hij : i < j)
      (hij' : 3/5 + 1/12 < pairPrice (corners n i) (corners n j)) : 3/5 < wire i j := by
    dsimp [wire]
    linarith [(abs_le.mp (close i j hij)).1]
  have w02 : wire 0 2 < 3/5 := upper _ _ (by decide) (by
    simpa [corners, pairPrice, abs_of_nonneg Xpos] using horiz)
  have w13 : wire 1 3 < 3/5 := upper _ _ (by decide) (by
    simpa [corners, pairPrice, abs_of_nonneg Xpos] using horiz)
  have w03 : wire 0 3 < 3/5 := upper _ _ (by decide) (by
    simpa [corners, pairPrice] using vert)
  have w12 : wire 1 2 < 3/5 := upper _ _ (by decide) (by
    simpa [corners, pairPrice] using vert)
  have w01 : 3/5 < wire 0 1 := lower _ _ (by decide) (by
    simpa [corners, pairPrice, dist_xy] using diag)
  have w23 : 3/5 < wire 2 3 := lower _ _ (by decide) (by
    simpa [corners, pairPrice, dist_xy] using diag)
  apply nonTree_of_four_wire_defect φ
  exact max_lt (by linarith) (by linarith)

-- This conversion is Theorem's placement specialization in PR #4572.
theorem anchor_of_coordinate_plane (plane : OMA.R_Erdos20_erdos_20_R1_H2_R1.H1)
    (n : ℕ) : PlanarPoint (embedding n) := by
  let _ : Nontrivial (Site n) := ⟨⟨Sum.inl 0, Sum.inr (Sum.inl 0), Sum.inl_ne_inr⟩⟩
  obtain ⟨Φ, h0, h1, hz, hmono, hmul, hadd, hp⟩ := plane (Site n) (embedding n)
  have hpos : 0 < meanWidth (Finset.univ.map (embedding n)) Finset.univ_nonempty.map := by
    rw [← width_eq _ Finset.univ_nonempty, width_univ]
    linarith [one_lt_spanX n]
  have hw (S : Finset (Site n)) (hs : S.Nonempty) :
      meanWidth (S.map (embedding n)) hs.map = Real.sqrt (2*Real.pi) *
        ∫ u, S.sup' hs (fun i => inner ℝ u (embedding n i))
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
    simp only [meanWidth, support, Finset.sup'_map]
    rfl
  refine ⟨⟨OMAPort.phiClass Φ h0 hmono, OMAPort.phiClass_mem Φ h0 h1 hz hmono hmul hadd⟩,
    hpos, fun S hs => ?_⟩
  change Real.logb 2 (Φ (OMAPort.toSig (Raw.maskDiagonal ℂ S (Fin 2)))) = _
  rw [OMAPort.mask_le Φ hmono S hs]
  refine (hp S hs).trans ?_
  rw [hw S hs, hw _ Finset.univ_nonempty, mul_div_mul_left _ _ (Real.sqrt_pos.mpr (by positivity)).ne']

end
end SunflowerAdapter
#print axioms SunflowerAdapter.nonTree_of_cornerApproximation
#print axioms SunflowerAdapter.anchor_of_coordinate_plane
