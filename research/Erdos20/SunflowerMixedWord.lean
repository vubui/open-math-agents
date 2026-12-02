import Mathlib

/-! For the mixed V,V,W word in @ellisjr's four-site rank budget, the two
parallel matching labels form one bond of dimension d=256. Each crossing bond
has e=16 labels. Below the physical sites are ordered by the cheaper cut. -/
namespace SunflowerMixed
open Matrix
noncomputable section

abbrev Site (N d e : ℕ) := Fin N → Fin d → Fin e → ℂ
abbrev Physical (N : ℕ) := Fin N × Fin N

/-- Two local maps sharing their internal label. The other two labels cross the cut. -/
def pair {N d e} (A B : Site N d e) : Matrix (Physical N) (Physical e) ℂ :=
  fun ij uv => ∑ a, A ij.1 a uv.1 * B ij.2 a uv.2

/-- The four-map image sums over the two crossing labels. -/
def word {N d e} (A B C D : Site N d e) := pair A B * (pair C D)ᵀ

/-- Contract the original four independent complex maps over their four shared
labels. The two long labels run inside the halves, the two short labels cross. -/
theorem word_entry {N d e} (A B C D : Site N d e) (ij kl : Physical N) :
    word A B C D ij kl = ∑ uv : Physical e, ∑ a, ∑ b,
      A ij.1 a uv.1 * B ij.2 a uv.2 * (C kl.1 b uv.1 * D kl.2 b uv.2) := by
  simp only [word, Matrix.mul_apply, Matrix.transpose_apply, pair, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- All columns on one side have a single common bond factorization after
reshaping, even for arbitrary complex local matrices. -/
theorem joint_rank {N d e} (A B : Site N d e) :
    Matrix.rank (m := Fin N × Fin e) (n := Fin N × Fin e)
      (fun iu jv => pair A B (iu.1,jv.1) (iu.2,jv.2)) ≤ d := by
  let L : Matrix (Fin N × Fin e) (Fin d) ℂ := fun iu a => A iu.1 a iu.2
  let R : Matrix (Fin N × Fin e) (Fin d) ℂ := fun jv a => B jv.1 a jv.2
  change (L * Rᵀ).rank ≤ d
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using L.rank_le_card_width)

private theorem slice_rank {N d e} (A B : Site N d e) (uv : Physical e) :
    Matrix.rank (m := Fin N) (n := Fin N) (fun i j => pair A B (i,j) uv) ≤ d := by
  let L : Matrix (Fin N) (Fin d) ℂ := fun i a => A i a uv.1
  let R : Matrix (Fin N) (Fin d) ℂ := fun j a => B j a uv.2
  exact (Matrix.rank_mul_le_left L Rᵀ).trans L.rank_le_width

/-- Saturating the cheap flattening identifies its column space. It is spanned
by a basis of matrices of rank at most d. This condition makes no sparsity,
symmetry, injectivity, or sign assumption about the local maps. -/
theorem saturated_columns {N d e} (A B C D : Site N d e)
    (full : (word A B C D).rank = e*e) :
    LinearIndependent ℂ (pair A B).col ∧
    LinearMap.range (word A B C D).mulVecLin = Submodule.span ℂ (Set.range (pair A B).col) ∧
    ∀ uv : Physical e, Matrix.rank (m := Fin N) (n := Fin N) (fun i j => pair A B (i,j) uv) ≤ d := by
  let X := pair A B
  let Y := word A B C D
  have sub : LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin := by
    unfold Y word
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have cap : X.rank ≤ e*e := by simpa [Physical] using X.rank_le_card_width
  have eq := Submodule.eq_of_le_of_finrank_le sub (show X.rank ≤ Y.rank from cap.trans_eq full.symm)
  have rk : X.rank = e*e := by
    change Module.finrank ℂ (LinearMap.range X.mulVecLin) = _
    rw [← eq]
    exact full
  have ker := X.mulVecLin.finrank_range_add_finrank_ker
  rw [show Module.finrank ℂ (LinearMap.range X.mulVecLin) = e*e from rk] at ker
  simp [Physical] at ker
  exact ⟨X.mulVec_injective_iff.mp (LinearMap.ker_eq_bot.mp ker),
    eq.trans (Matrix.range_mulVecLin X), slice_rank A B⟩

/-- The prescribed slices are I_d for u=v and zero otherwise. Every slice
meets the individual rank bound. Their joint matrix is I_(d*e). -/
def identitySlices (d e : ℕ) : Matrix (Physical d) (Physical e) ℂ :=
  fun ij uv => if ij.1 = ij.2 ∧ uv.1 = uv.2 then 1 else 0

theorem incompatible_slices {d e : ℕ} (hd : 0 < d) (he : 1 < e) :
    ¬ ∃ A B : Site d d e, pair A B = identitySlices d e := by
  rintro ⟨A,B,eq⟩
  have bound := joint_rank A B
  rw [eq] at bound
  let I := Fin d × Fin e
  have identity : (fun (iu jv : I) => identitySlices d e (iu.1,jv.1) (iu.2,jv.2)) =
      (1 : Matrix I I ℂ) := by
    ext ⟨i,u⟩ ⟨j,v⟩
    simp [identitySlices, Matrix.one_apply]
  rw [identity, Matrix.rank_one] at bound
  simp at bound
  nlinarith

end
end SunflowerMixed
#print axioms SunflowerMixed.word_entry
#print axioms SunflowerMixed.joint_rank
#print axioms SunflowerMixed.saturated_columns

#print axioms SunflowerMixed.incompatible_slices
