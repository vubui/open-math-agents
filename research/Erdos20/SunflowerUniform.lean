import SunflowerMatching

namespace SunflowerSpread
open Finset
open scoped Classical BigOperators

theorem uniform_sunflower {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (n r R : ℕ)
    (hu : ∀ A ∈ F, A.card = n) (hs : R^n < F.card)
    (price : 64*((max 2 (r+r/2-1))*(n.log2+1)) ≤ R) :
    ∃ S ⊆ F, S.card = r ∧ ∃ K : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K := by
  classical
  have hm : 0 < max 2 (r+r/2-1) := lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _)
  have hR : 0 < R := lt_of_lt_of_le (by positivity) price
  obtain ⟨K, hk, big, norm⟩ := extract_spread_core F hR hu hs
  let G := F.filter (K ⊆ ·)
  let a (i : G) := i.val \ K
  let X := F.biUnion id
  have gi (i : G) : i.val ∈ F ∧ K ⊆ i.val := mem_filter.mp i.property
  have gpos : 0 < G.card := by
    by_contra! h
    change R^n < G.card * _ at big
    simp [Nat.eq_zero_of_le_zero h] at big
  have : Nonempty G := (Finset.card_pos.mp gpos).to_subtype
  have sp (T : Finset α) :
      (univ.filter fun i : G => T ⊆ a i).card * R^T.card ≤ Fintype.card G := by
    let link := univ.filter fun i : G => T ⊆ a i
    by_cases h : link.Nonempty
    · obtain ⟨i, hi⟩ := h
      have ht := (mem_filter.mp hi).2
      have hd : Disjoint K T := disjoint_left.mpr fun x hx hxt => (mem_sdiff.mp (ht hxt)).2 hx
      have hc : link.card ≤ (F.filter (K ∪ T ⊆ ·)).card := by
        apply card_le_card_of_injOn (fun i : G => i.val)
        · intro j hj
          exact mem_filter.mpr ⟨(gi j).1, union_subset (gi j).2 ((mem_filter.mp hj).2.trans sdiff_subset)⟩
        · exact Subtype.val_injective.injOn
      change link.card * R^T.card ≤ Fintype.card G
      rw [Fintype.card_coe]
      exact (Nat.mul_le_mul_right (R^T.card) hc).trans (norm T hd)
    · change link.card * _ ≤ _
      simp [not_nonempty_iff_eq_empty.mp h]
  have inside (i : G) : a i ⊆ X := fun x hx => mem_biUnion.mpr ⟨i.val, (gi i).1, (mem_sdiff.mp hx).1⟩
  have rank (i : G) : (a i).card ≤ n := (card_le_card sdiff_subset).trans_eq (hu i.val (gi i).1)
  have ne (i : G) : (a i).Nonempty := by
    rw [← card_pos, show (a i).card = i.val.card - K.card from card_sdiff_of_subset (gi i).2, hu _ (gi i).1]
    omega
  obtain ⟨J, card, apart⟩ := spread_matching X a n R r (max 2 (r+r/2-1)) (le_max_left _ _) (by omega) inside rank ne price sp
  refine ⟨J.image Subtype.val, ?_, ?_, K, ?_⟩
  · intro A h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact (gi i).1
  · simpa only [card_image_of_injective _ Subtype.val_injective] using card
  · intro A hA B hB hab
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hB
    have dis := disjoint_left.mp (apart hi hj (fun e => hab (congrArg Subtype.val e)))
    ext x
    constructor
    · intro hx
      by_contra hn
      exact dis (mem_sdiff.mpr ⟨(mem_inter.mp hx).1, hn⟩) (mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hn⟩)
    · intro hx
      exact mem_inter.mpr ⟨(gi i).2 hx, (gi j).2 hx⟩

#print axioms uniform_sunflower
end SunflowerSpread
