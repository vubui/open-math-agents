import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Choose.Bounds

namespace SunflowerSpread

open Finset
open scoped BigOperators Classical

/-- A nonterminal link of a large uniform family has normalized spread.
The maximized score is the link size times the price of the fixed core. -/
theorem extract_spread_core {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    {n R : ℕ} (hR : 0 < R) (hu : ∀ A ∈ F, A.card = n) (hs : R ^ n < F.card) :
    ∃ K : Finset α, K.card < n ∧
      R ^ n < (F.filter (K ⊆ ·)).card * R ^ K.card ∧
      ∀ T : Finset α, Disjoint K T →
        (F.filter (K ∪ T ⊆ ·)).card * R ^ T.card ≤ (F.filter (K ⊆ ·)).card := by
  classical
  let U := F.biUnion id
  let deg (T : Finset α) := (F.filter (T ⊆ ·)).card
  let score (T : Finset α) := deg T * R ^ T.card
  obtain ⟨K, _, hK⟩ := U.powerset.exists_max_image score ⟨∅, by simp⟩
  have hbig : R ^ n < score K :=
    hs.trans_le (by simpa [score, deg] using hK ∅ (by simp))
  have hdeg : 0 < deg K := by
    by_contra! h
    simp [score, Nat.eq_zero_of_le_zero h] at hbig
  obtain ⟨A, hA⟩ := Finset.card_pos.mp hdeg
  obtain ⟨hAF, hKA⟩ := Finset.mem_filter.mp hA
  have hkn : K.card ≤ n := (card_le_card hKA).trans_eq (hu A hAF)
  have hlt : K.card < n := by
    by_contra! h
    have lone : deg K ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro B hB C hC
      obtain ⟨hb, hkb⟩ := Finset.mem_filter.mp hB
      obtain ⟨hc, hkc⟩ := Finset.mem_filter.mp hC
      exact (eq_of_subset_of_card_le hkb ((hu B hb).le.trans h)).symm.trans
        (eq_of_subset_of_card_le hkc ((hu C hc).le.trans h))
    have hh := Nat.mul_le_mul_right (R ^ K.card) lone
    simp [score, le_antisymm hkn h] at hbig hh
    omega
  refine ⟨K, hlt, hbig, fun T hd => ?_⟩
  by_cases hem : (F.filter (K ∪ T ⊆ ·)).Nonempty
  · obtain ⟨B, hB⟩ := hem
    obtain ⟨hb, hsub⟩ := Finset.mem_filter.mp hB
    have hmax := hK (K ∪ T) (Finset.mem_powerset.mpr
      (hsub.trans (fun x hx => Finset.mem_biUnion.mpr ⟨B, hb, hx⟩)))
    dsimp [score] at hmax
    rw [card_union_of_disjoint hd, pow_add] at hmax
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hR (n := K.card))
    simpa only [deg, Nat.mul_assoc, Nat.mul_comm (R ^ T.card) (R ^ K.card)] using hmax
  · simp [Finset.not_nonempty_iff_eq_empty.mp hem]

/-- Counting the unsuccessful colors gives one coloring hitting all three.
Each color class in a uniform random coloring is an independent one-third sample. -/
theorem hit_from_three_colors {α : Type*} [Fintype α] (F : Finset (Finset α))
    (good : ∀ j : Fin 3, 3 * (univ.filter fun w : α → Fin 3 =>
      ¬ ∃ A ∈ F, ∀ x ∈ A, w x = j).card < Fintype.card (α → Fin 3)) :
    ∃ A ∈ F, ∃ B ∈ F, ∃ D ∈ F, Disjoint A B ∧ Disjoint A D ∧ Disjoint B D := by
  classical
  let bad (j : Fin 3) := univ.filter fun w : α → Fin 3 => ¬ ∃ A ∈ F, ∀ x ∈ A, w x = j
  have htotal : (univ.biUnion bad).card ≤ ∑ j, (bad j).card := Finset.card_biUnion_le
  have hsmall : (univ.biUnion bad).card < Fintype.card (α → Fin 3) := by
    rw [Fin.sum_univ_three] at htotal
    have h0 := good 0
    have h1 := good 1
    have h2 := good 2
    change 3 * (bad 0).card < _ at h0
    change 3 * (bad 1).card < _ at h1
    change 3 * (bad 2).card < _ at h2
    omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := univ.biUnion bad) (t := (univ : Finset (α → Fin 3)))
    (by rwa [Finset.card_univ])
  have hit (j : Fin 3) : ∃ A ∈ F, ∀ x ∈ A, w x = j := by
    by_contra h
    exact hw (mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  obtain ⟨A, ha, hA⟩ := hit 0
  obtain ⟨B, hb, hB⟩ := hit 1
  obtain ⟨D, hd, hD⟩ := hit 2
  refine ⟨A, ha, B, hb, D, hd, ?_, ?_, ?_⟩ <;>
    apply Finset.disjoint_left.mpr <;> intro x hx hy
  · exact (by decide : (0 : Fin 3) ≠ 1) ((hA x hx).symm.trans (hB x hy))
  · exact (by decide : (0 : Fin 3) ≠ 2) ((hA x hx).symm.trans (hD x hy))
  · exact (by decide : (1 : Fin 3) ≠ 2) ((hB x hx).symm.trans (hD x hy))

end SunflowerSpread
