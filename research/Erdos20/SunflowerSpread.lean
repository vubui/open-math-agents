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

namespace SunflowerSpread
open Finset
open scoped Classical BigOperators

/-- One canonical witness per enlarged sample decodes all its shortest fragments,
even when the indexed family contains repeated sets of different sizes. -/
theorem fragment_decoder {α ι : Type*} [DecidableEq α] [Fintype ι]
    (A : ι → Finset α) {k : ℕ} (rank : ∀ i, (A i).card ≤ k) :
    ∃ (D : Finset α → ι → Finset α) (read : Finset α → Finset α),
      (∀ Y, (read Y).card ≤ k) ∧ ∀ W i,
        D W i ⊆ A i ∧ Disjoint W (D W i) ∧
        (∃ j, A j ⊆ W ∪ D W i) ∧ D W i ⊆ read (W ∪ D W i) := by
  classical
  let read (Y : Finset α) : Finset α :=
    if h : ∃ j, A j ⊆ Y then A h.choose else ∅
  have pick (Y : Finset α) (h : ∃ j, A j ⊆ Y) :
      (∃ j, A j = read Y) ∧ read Y ⊆ Y := by
    simp only [read, dif_pos h]
    exact ⟨⟨h.choose, rfl⟩, h.choose_spec⟩
  have make (W : Finset α) (i : ι) : ∃ T : Finset α,
      T ⊆ A i ∧ Disjoint W T ∧ (∃ j, A j ⊆ W ∪ T) ∧ T ⊆ read (W ∪ T) := by
    let candidates := (A i \ W).powerset.filter fun S => ∃ j, A j ⊆ W ∪ S
    have self : A i \ W ∈ candidates := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl), i, ?_⟩
      intro x hx
      by_cases h : x ∈ W
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, h⟩)
    obtain ⟨T, ht, hmin⟩ := candidates.exists_min_image Finset.card ⟨_, self⟩
    obtain ⟨htsub, hj⟩ := mem_filter.mp ht
    have hT := mem_powerset.mp htsub
    obtain ⟨⟨j, hjread⟩, hread⟩ := pick _ hj
    let S := read (W ∪ T) \ W
    have hST : S ⊆ T := by
      intro x hx
      obtain ⟨hr, hw⟩ := mem_sdiff.mp hx
      exact (mem_union.mp (hread hr)).resolve_left hw
    have hSc : S ∈ candidates := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (hST.trans hT), j, ?_⟩
      rw [hjread]
      intro x hx
      by_cases hw : x ∈ W
      · exact mem_union_left _ hw
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, hw⟩)
    have heq := eq_of_subset_of_card_le hST (hmin S hSc)
    refine ⟨T, hT.trans sdiff_subset, disjoint_left.mpr ?_, hj, ?_⟩
    · intro x hx hxt
      exact (mem_sdiff.mp (hT hxt)).2 hx
    · exact heq.symm.subset.trans (show S ⊆ read (W ∪ T) from sdiff_subset)
  choose D hD using make
  refine ⟨D, read, fun Y => ?_, hD⟩
  by_cases h : ∃ j, A j ⊆ Y
  · simpa [read, h] using rank h.choose
  · simp [read, h]

/-- Count a fixed fragment size in a uniform fixed-size sample.
The codegree bound uses an absolute mass M, so previous rounds can discard indices. -/
theorem fragment_layer_count {α ι : Type*} [DecidableEq α] [Fintype ι]
    (X : Finset α) (A : ι → Finset α) (inside : ∀ i, A i ⊆ X)
    (D : Finset α → ι → Finset α) (read : Finset α → Finset α) (w t k R M : ℕ)
    (rank : ∀ Y, (read Y).card ≤ k)
    (code : ∀ W i, D W i ⊆ A i ∧ Disjoint W (D W i) ∧ D W i ⊆ read (W ∪ D W i))
    (spread : ∀ T : Finset α, T.card = t → (univ.filter (fun i => T ⊆ A i)).card * R^t ≤ M) :
    (((X.powersetCard w) ×ˢ (univ : Finset ι)).filter
      (fun p => (D p.1 p.2).card = t)).card * R^t ≤ X.card.choose (w+t) * k.choose t * M := by
  classical
  let domain := (((X.powersetCard w) ×ˢ (univ : Finset ι)).filter
      (fun p => (D p.1 p.2).card = t))
  let target := (X.powersetCard (w+t)).sigma fun Y =>
    ((read Y).powersetCard t).sigma fun T => univ.filter fun i => T ⊆ A i
  let encode (p : Finset α × ι) : Σ _ : Finset α, Σ _ : Finset α, ι :=
    ⟨p.1 ∪ D p.1 p.2, D p.1 p.2, p.2⟩
  have lecard : domain.card ≤ target.card := by
    apply card_le_card_of_injOn encode
    · rintro ⟨W,i⟩ hp
      obtain ⟨hpair, ht⟩ := mem_filter.mp hp
      obtain ⟨hw, hc⟩ := mem_powersetCard.mp (mem_product.mp hpair).1
      obtain ⟨ha, hd, hread⟩ := code W i
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr
        ⟨union_subset hw (ha.trans (inside i)), by rw [card_union_of_disjoint hd, hc, ht]⟩,
        mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hread, ht⟩, mem_filter.mpr ⟨mem_univ _, ha⟩⟩⟩
    · rintro ⟨W,i⟩ _ ⟨V,j⟩ _ he
      have dec (p : Finset α × ι) : ((encode p).1 \ (encode p).2.1, (encode p).2.2) = p := by
        exact Prod.ext (union_sdiff_cancel_right (code _ _).2.1) rfl
      exact (dec _).symm.trans ((congrArg (fun e : Σ _ : Finset α, Σ _ : Finset α, ι =>
        (e.1 \ e.2.1, e.2.2)) he).trans (dec _))
  apply (Nat.mul_le_mul_right (R^t) lecard).trans
  simp only [target, card_sigma, Finset.sum_mul]
  calc
    _ ≤ ∑ Y ∈ X.powersetCard (w+t), ∑ _T ∈ (read Y).powersetCard t, M := by
      apply sum_le_sum
      intro Y _
      exact sum_le_sum fun T hT => spread T (mem_powersetCard.mp hT).2
    _ ≤ ∑ _Y ∈ X.powersetCard (w+t), k.choose t * M := by
      apply sum_le_sum
      intro Y _
      simpa using Nat.mul_le_mul_right M (Nat.choose_le_choose t (rank Y))
    _ = _ := by simp [Nat.mul_assoc]

#print axioms extract_spread_core
#print axioms hit_from_three_colors
#print axioms fragment_decoder
#print axioms fragment_layer_count

end SunflowerSpread
