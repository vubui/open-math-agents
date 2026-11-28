import SunflowerAnchorSeed
import SunflowerAnchorAdapter
import ReviewedH1
import ReviewedH2
import ReviewedH3
import ReviewedH4
import ReviewedFlat

/-! From one finite rectangle test to every sunflower placement. The spectral
reconstruction is OpenAI's proof, implemented on the desk pin by @JamesSlash
(PRs #6976, #13170, #13171, #17358, #17361, #17362, #17364). The final word
comparison is @TheWaler's port (#4572) and the set threshold uses @ubuwaits's bridge.
-/
namespace SunflowerAdapter
open OAI.Combinatorics.Sunflower

/-- The geometry ports reconstruct a plane from one non-tree spectral point. -/
theorem all_anchors_of_nonTree (h : OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1.H1)
    (m : ℕ) : PlanarPoint (Placement.embedding m) := by
  refine anchor_of_coordinate_plane ?_ m
  exact OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1.main h
    (OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H2_R1.main
      GeometryPorts.proofH1 GeometryPorts.proofH2 GeometryPorts.proofH3 GeometryPorts.proofH4)
    GeometryPorts.proofFlat

/-- A strict four-corner defect at any one index yields an anchor at any prescribed index. -/
theorem anchor_of_four_wire_defect {n : ℕ}
    (φ : OAI.LinearAlgebra.SpectralBooks.normalizedSpectrum ((· ≤ ·) :
      OAI.LinearAlgebra.SpectralBooks.SiteTensor.TensorClass.{0} (Placement.Site n) ℂ → _ → Prop))
    (defect : FourWireDefect φ) (m : ℕ) : PlanarPoint (Placement.embedding m) :=
  all_anchors_of_nonTree (nonTree_of_four_wire_defect φ defect) m

/-- Any one anchor suffices, including the four-site rectangle at index zero. -/
theorem anchor_of_anchor (n m : ℕ) (h : PlanarPoint (Placement.embedding n)) :
    PlanarPoint (Placement.embedding m) :=
  all_anchors_of_nonTree (nonTree_of_cornerApproximation (cornerApproximation_of_anchor h)) m

/-- Unbounded exact anchors are equivalent to approximating six prices of a single
four-site rectangle to within 1/12 by one normalized complex spectral point. -/
theorem cofinal_anchors_iff_four_site_approximation :
    (∀ N : ℕ, ∃ n, N ≤ n ∧ PlanarPoint (Placement.embedding n)) ↔ CornerApproximation 0 := by
  constructor
  · intro h
    obtain ⟨n, _, hp⟩ := h 0
    exact cornerApproximation_of_anchor (anchor_of_anchor n 0 hp)
  · intro h N
    exact ⟨N, le_rfl, all_anchors_of_nonTree (nonTree_of_cornerApproximation h) N⟩

theorem desk_of_four_site_approximation (h : CornerApproximation 0) :
    type_of% @Erdos20.erdos_20 :=
  desk_of_cofinal_anchors (cofinal_anchors_iff_four_site_approximation.mpr h)

end SunflowerAdapter
#print axioms SunflowerAdapter.anchor_of_four_wire_defect
#print axioms SunflowerAdapter.anchor_of_anchor
#print axioms SunflowerAdapter.cofinal_anchors_iff_four_site_approximation
#print axioms SunflowerAdapter.desk_of_four_site_approximation
