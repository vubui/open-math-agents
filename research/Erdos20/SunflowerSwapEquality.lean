module
import all MergedTensorComparison

/-!
Near equality in Evan Green's crossing inequalities, in the certificate by @ellisjr
built on Arth Singh's `SwapSplit`. We use its `Cycle` and its exact realignment.
The kernel inclusion in `Cycle.orth` also holds before imposing its cost-30
hypothesis. Rank-nullity on the incoming subspace then measures the cover excess.
-/

open Matrix OMA.ProductVectors
open scoped Classical
noncomputable section
namespace SunflowerSwap

private theorem rank_comp_of_ker_le_range {m n p : ℕ}
    (K : Matrix (Fin p) (Fin n) ℂ) (L : Matrix (Fin n) (Fin m) ℂ)
    (sub : LinearMap.ker K.mulVecLin ≤ LinearMap.range L.mulVecLin) :
    (K * L).rank + n = K.rank + L.rank := by
  let W := LinearMap.range L.mulVecLin
  have restricted := (K.mulVecLin.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe sub).finrank_eq] at restricted
  have whole := K.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at whole
  change Module.finrank ℂ (LinearMap.range (K * L).mulVecLin) + n =
    Module.finrank ℂ (LinearMap.range K.mulVecLin) + Module.finrank ℂ W
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  change Module.finrank ℂ (W.map K.mulVecLin) + n = _
  change Module.finrank ℂ (W.map K.mulVecLin) + Module.finrank ℂ (LinearMap.ker K.mulVecLin) = Module.finrank ℂ W at restricted
  omega

variable {N r s : ℕ} {A C : Family N r} {B D : Family N s}

/-- The cover excess at a nonzero vector is a rank, for every swap cycle. -/
theorem cover_overlap (h : Cycle A C B D) (x : Vec N) (hx : x ≠ 0) :
    ((inc D x)ᵀ * out A x).rank + N = (inc D x).rank + (out A x).rank := by
  have sub : LinearMap.ker (inc D x)ᵀ.mulVecLin ≤ LinearMap.range (out A x).mulVecLin := by
    intro w hw
    have product := h.product x w (by rw [interchange]; exact hw)
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra! z; exact hx (funext z)
    let v : Fin N → ℂ := Pi.single i (x i)⁻¹
    have col := congrArg (fun m : Matrix (Fin N) (Fin N) ℂ => m *ᵥ v) product
    refine ⟨(inc C w)ᵀ *ᵥ v, ?_⟩
    change out A x *ᵥ ((inc C w)ᵀ *ᵥ v) = w
    rw [Matrix.mulVec_mulVec, col]
    ext j
    simp [v, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply, mul_assoc, hi]
  simpa using rank_comp_of_ker_le_range _ _ sub

/-- The rotation used in `Cycle.step`. Its overlap matrix is the transpose of
`cover_overlap` for the next cyclic ordering. -/
theorem slice_overlap (h : Cycle A C B D) (w : Vec N) (hw : w ≠ 0) :
    ((out D w)ᵀ * inc C w).rank + N = (inc C w).rank + (out D w).rank := by
  have eq := cover_overlap h.rotate w hw
  rwa [← Matrix.rank_transpose ((inc C w)ᵀ * out D w), Matrix.transpose_mul,
    Matrix.transpose_transpose] at eq

/-- At any incident peak, the three nonnegative losses account for the entire
slack in Green's directional inequality. No global singularity is required. -/
theorem step_losses (h : Cycle A C B D) (x w : Vec N) (hw : w ≠ 0)
    (top : (out A x).rank = peak A) (kill : (out D w)ᵀ *ᵥ x = 0) :
    (peak D - (out D w).rank) + ((out D w)ᵀ * inc C w).rank +
      (r + 1 - (peak A + (inc C w).rank)) + (peak A + N) = r + 1 + peak D := by
  have upper := le_peak D w
  have cover := slice_overlap h w hw
  have syl := SwapSplit.sylvester_rank (out A x) (inc C w)ᵀ
  rw [Matrix.rank_transpose, h.product x w kill, Fintype.card_fin, top] at syl
  have one := rank_product_one x w
  omega

/-- An incident step with one unit of slack loses it in exactly one of the
peak, overlap, and Sylvester inequalities, in that order. -/
theorem step_defect_one (h : Cycle A C B D) (x w : Vec N) (hw : w ≠ 0)
    (top : (out A x).rank = peak A) (kill : (out D w)ᵀ *ᵥ x = 0)
    (one : r + 1 + peak D = peak A + N + 1) :
    let p := peak D - (out D w).rank
    let q := ((out D w)ᵀ * inc C w).rank
    let t := r + 1 - (peak A + (inc C w).rank)
    (p = 1 ∧ q = 0 ∧ t = 0) ∨ (p = 0 ∧ q = 1 ∧ t = 0) ∨ (p = 0 ∧ q = 0 ∧ t = 1) := by
  dsimp only
  have losses := step_losses h x w hw top kill
  omega

/-- An incident peak for a given direction. The obstruction is confined to
families of width at least N whose incoming slice is surjective at every peak. -/
def Incident (A : Family N r) (D : Family N s) : Prop :=
  ∃ x w : Vec N, w ≠ 0 ∧ (out A x).rank = peak A ∧ (out D w)ᵀ *ᵥ x = 0

theorem incident_or_full (A : Family N r) (D : Family N s) :
    Incident A D ∨ ∀ x, (out A x).rank = peak A → (inc D x).rank = N := by
  by_cases hit : Incident A D
  · exact Or.inl hit
  right
  intro x top
  by_contra unequal
  have upper : (inc D x).rank ≤ N := Matrix.rank_le_height _
  obtain ⟨w, hw, kill⟩ := kernel_vector (inc D x) (by omega)
  exact hit ⟨x, w, hw, top, by rwa [interchange]⟩

def slack (A : Family N r) (D : Family N s) : ℕ := r + 1 + peak D - (peak A + N)

private theorem slack_eq (h : Cycle A C B D) (hit : Incident A D) :
    slack A D + (peak A + N) = r + 1 + peak D := by
  obtain ⟨x, w, hw, top, kill⟩ := hit
  have losses := step_losses h x w hw top kill
  unfold slack
  omega

/-- Sum the four directional slacks only when all four incidences exist. -/
theorem cyclic_slack (h : Cycle A C B D) (a : Incident A D) (d : Incident D C)
    (c : Incident C B) (b : Incident B A) :
    slack A D + slack D C + slack C B + slack B A + 4 * N = 2 * (r + s) + 4 := by
  have ha := slack_eq h a
  have hd := slack_eq h.rotate d
  have hc := slack_eq h.rotate.rotate c
  have hb := slack_eq h.rotate.rotate.rotate b
  omega

/-- All four positive slacks force defect one in every direction at cost 32. -/
theorem balanced_defects {A C B D : Family 16 16} (h : Cycle A C B D)
    (a : Incident A D) (d : Incident D C) (c : Incident C B) (b : Incident B A) :
    0 ∈ [slack A D, slack D C, slack C B, slack B A] ∨
    (slack A D = 1 ∧ slack D C = 1 ∧ slack C B = 1 ∧ slack B A = 1) := by
  have sum := cyclic_slack h a d c b
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

open Polynomial Filter OMA.GreenChart

/-- The polynomial continuation argument of Green and @ellisjr (`Cycle.opposite_sum`)
needs a common incident maximum. The certificate derives one at cost 30; here
it is an explicit hypothesis, independently of the dimension or total cost. -/
theorem opposite_of_common_peak (h : Cycle A C B D) (x w : Vec N)
    (ax : (out A x).rank = peak A) (dw : (out D w).rank = peak D)
    (kill : (out D w)ᵀ *ᵥ x = 0) : peak A + peak (flipFamily C) ≤ r + 1 := by
  obtain ⟨z, cz⟩ := peak_attained (flipFamily C)
  let path := linePoly w z
  let M := (outPoly D path)ᵀ
  have at0 : ev 0 M *ᵥ x = 0 := by simpa [M,path] using kill
  have top (t : ℂ) : (ev t M).rank ≤ (ev 0 M).rank := by
    simp only [M,ev_tr,ev_outPoly,Matrix.rank_transpose,path,line_zero,dw]
    exact le_peak _ _
  obtain ⟨v, v0, good⟩ := lift_kernel M 0 x at0 top
  have genA := generic_rank (outPoly A v) 0
  have genC := generic_rank (outPoly (flipFamily C) path) 1
  obtain ⟨t, ht, ha, hc⟩ := (good.and (genA.and genC)).exists
  simp only [M,ev_tr,ev_outPoly] at ht
  simp only [ev_outPoly,v0,ax] at ha
  simp only [ev_outPoly,path,line_one,out_flip] at hc
  have sy := SwapSplit.sylvester_rank (out A (val t v)) (inc C (val t path))ᵀ
  rw [Matrix.rank_transpose,h.product _ _ ht,Fintype.card_fin] at sy
  have one := rank_product_one (val t v) (val t path)
  change (inc C z).rank ≤ (inc C (val t path)).rank at hc
  rw [←out_flip C z,cz] at hc
  omega

/-- One common-peak incidence bounds the whole quadratic overlap matrix family. -/
theorem uniform_overlap (h : Cycle A C B D) (x w : Vec N)
    (ax : (out A x).rank = peak A) (dw : (out D w).rank = peak D)
    (kill : (out D w)ᵀ *ᵥ x = 0) (z : Vec N) :
    ((out D z)ᵀ * inc C z).rank ≤ slack A D := by
  by_cases hz : z = 0
  · subst z
    have zero : inc C 0 = 0 := by ext; simp [inc]
    simp [zero]
  have opp := opposite_of_common_peak h x w ax dw kill
  have eq := slice_overlap h z hz
  have dc := le_peak D z
  have cc := le_peak (flipFamily C) z
  rw [out_flip] at cc
  unfold slack
  omega

/-- At defect one, either every overlap has rank at most one, or every incident
peak misses the next peak by one and has overlap rank zero, with Sylvester tight. -/
theorem defect_one_alternatives (h : Cycle A C B D)
    (one : r + 1 + peak D = peak A + N + 1) :
    (∀ z : Vec N, ((out D z)ᵀ * inc C z).rank ≤ 1) ∨
    ∀ x w : Vec N, w ≠ 0 → (out A x).rank = peak A → (out D w)ᵀ *ᵥ x = 0 →
      (out D w).rank + 1 = peak D ∧ ((out D w)ᵀ * inc C w).rank = 0 ∧
      peak A + (inc C w).rank = r + 1 := by
  by_cases common : ∃ x w : Vec N, (out A x).rank = peak A ∧ (out D w).rank = peak D ∧
      (out D w)ᵀ *ᵥ x = 0
  · obtain ⟨x, w, ax, dw, kill⟩ := common
    left
    intro z
    have bound := uniform_overlap h x w ax dw kill z
    unfold slack at bound
    omega
  right
  intro x w hw ax kill
  have miss : (out D w).rank ≠ peak D := fun dw => common ⟨x,w,ax,dw,kill⟩
  have maxD := le_peak D w
  have losses := step_losses h x w hw ax kill
  have syl := SwapSplit.sylvester_rank (out A x) (inc C w)ᵀ
  rw [Matrix.rank_transpose, h.product x w kill, Fintype.card_fin, ax] at syl
  have rankOne := rank_product_one x w
  omega

end SunflowerSwap
#print axioms SunflowerSwap.cover_overlap
#print axioms SunflowerSwap.step_defect_one

#print axioms SunflowerSwap.balanced_defects

#print axioms SunflowerSwap.defect_one_alternatives
