import SunflowerAnchorGeometry
import SunflowerGroupComposition

/-! Obstruction to using OpenAI's site-grouping homomorphism for anchor extension.
The two facts about grouped raw tensors are from OpenAI's TensorGroupCompose and
RawPriceTransport, with the latter as checked in JamesSlash's port (#17358). -/
namespace SunflowerAdapter
open OAI.Combinatorics.Sunflower OAI.LinearAlgebra.SpectralBooks
open Placement SiteTensor
open scoped Classical
noncomputable section

/-- If grouping identifies both ends of a wire, the grouped tensor has price zero,
independently of the old point. -/
theorem grouped_wire_price_zero {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [Nonempty I] [Nonempty J]
    (f : I → J) (hf : Function.Surjective f)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J ℂ → _ → Prop))
    (s t : I) (hne : s ≠ t) (heq : f s = f t) :
    maskDiagonalPrice (groupSpectralPoint f hf φ) 1 {s,t} = 0 := by
  classical
  let e : Fin 2 ↪ I := ⟨![s,t], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have range_e : ∀ i, i ∈ ({s,t} : Finset I) ↔ ∃ j, e j = i := by
    intro i
    constructor
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨j, rfl⟩
      fin_cases j
      · change s ∈ ({s,t} : Finset I)
        simp
      · change t ∈ ({s,t} : Finset I)
        simp
  let D := Raw.diagonal (Fin 2) ℂ (Fin 2)
  have hm := Raw.ofRaw_group_diagonal_eq_mask (K := ℂ) e {s,t} range_e (Fin 2)
  have comp : f ∘ e = fun _ => f s := by
    funext j
    fin_cases j
    · rfl
    · exact heq.symm
  have hgroup : ofRaw ((Raw.maskDiagonal ℂ {s,t} (Fin 2)).group f) =
      ofRaw (D.group (fun _ => f s)) := by
    calc
      _ = groupClass f (ofRaw (D.group e)) := congrArg (groupClass f) hm.symm
      _ = ofRaw (D.group (f ∘ e)) := ofRaw_eq_iff.mpr (Raw.group_group_equivalent D e f)
      _ = _ := by rw [comp]
  change 1 * Real.logb 2 (φ.val (ofRaw ((Raw.maskDiagonal ℂ {s,t} (Fin 2)).group f)) : ℝ) = 0
  rw [hgroup]
  exact rawLogPrice_const φ 1 zero_le_one D (f s)

/-- A surjective grouping from the larger placement back to the smaller
one never gives the required point, even with an arbitrary old spectrum point. -/
theorem grouped_point_fails_larger_anchor {n m : ℕ} (hm : n < m) (f : Site m → Site n)
    (hf : Function.Surjective f)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Site n) ℂ → _ → Prop)) :
    ∃ s t : Site m, maskDiagonalPrice (groupSpectralPoint f hf φ) 1 {s,t} = 0 ∧
      0 < pairPrice s t := by
  have hnot : ¬ Function.Injective f := by
    intro hinj
    have h := Fintype.card_le_of_injective f hinj
    simp [Site, Fintype.card_sum] at h
    omega
  obtain ⟨s,t,he,hne⟩ := Function.not_injective_iff.mp hnot
  refine ⟨s,t,grouped_wire_price_zero f hf φ s t hne he, ?_⟩
  exact div_pos (dist_pos.mpr (fun h => hne ((embedding m).injective h))) (by linarith [one_lt_spanX m])

end
end SunflowerAdapter
#print axioms SunflowerAdapter.grouped_point_fails_larger_anchor
