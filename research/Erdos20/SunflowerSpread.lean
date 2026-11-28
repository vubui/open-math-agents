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

namespace SunflowerSpread
open Finset
open scoped BigOperators Classical

/-- Reweight the fixed-size layer count for Bernoulli inclusion probability 1/(1+b). -/
theorem biased_layer {N k R M t b : ℕ} (B : ℕ → ℕ)
    (h : ∀ w, B w * R^t ≤ N.choose (w+t) * k.choose t * M) :
    (∑ w ∈ range (N+1), B w * b^(N-w)) * R^t ≤
      (1+b)^N * k.choose t * M * b^t := by
  let S := (range (N+1)).filter (fun w => w+t ≤ N)
  let g (j : ℕ) := b^(N-j) * N.choose j
  have total : (∑ j ∈ range (N+1), g j) = (1+b)^N := by
    simpa [g] using (add_pow (1:ℕ) b N).symm
  have shift : (∑ w ∈ S, g (w+t)) ≤ (1+b)^N := by
    rw [← total, ← sum_image]
    · apply sum_le_sum_of_subset
      intro j hj
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hw).2)
    · exact fun x _ y _ hxy => Nat.add_right_cancel hxy
  let c := k.choose t * M * b^t
  calc
    _ = ∑ w ∈ range (N+1), (B w * R^t) * b^(N-w) := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ac_rfl
    _ ≤ ∑ w ∈ range (N+1), if w+t ≤ N then g (w+t)*c else 0 := by
      apply sum_le_sum
      intro w _
      by_cases hw : w+t ≤ N
      · rw [if_pos hw, show N-w = (N-(w+t))+t by omega, pow_add]
        exact (Nat.mul_le_mul_right _ (h w)).trans (le_of_eq (by dsimp [g,c]; ac_rfl))
      · rw [if_neg hw]
        have hz := h w
        rw [Nat.choose_eq_zero_of_lt (by omega : N < w+t)] at hz
        simp_all
    _ = (∑ w ∈ S, g (w+t)) * c := by rw [sum_mul, sum_filter]
    _ ≤ _ := (Nat.mul_le_mul_right c shift).trans (le_of_eq (by dsimp [c]; ac_rfl))

/-- In a sample of density 1/(1+b), the expected number of indices whose
fragment exceeds half the rank is bounded by M/4^k whenever R ≥ 64 b. -/
theorem halving_loss {N k R M b : ℕ} (hb : 0 < b) (hR : 64*b ≤ R)
    (B : ℕ → ℕ → ℕ)
    (layer : ∀ w t, B w t * R^t ≤ N.choose (w+t) * k.choose t * M) :
    (∑ t ∈ (range (k+1)).filter (fun t => k < 2*t),
      ∑ w ∈ range (N+1), B w t * b^(N-w)) * 4^k ≤ (1+b)^N * M := by
  let mass (t : ℕ) := ∑ w ∈ range (N+1), B w t * b^(N-w)
  let S := (range (k+1)).filter (fun t => k < 2*t)
  have single (t : ℕ) (ht : t ∈ S) : mass t * (4^k * 2^k) ≤ (1+b)^N * M * k.choose t := by
    have hk : k ≤ 2*t := (mem_filter.mp ht).2.le
    have scale : (4^k * 2^k) * b^t ≤ R^t := calc
      _ = 8^k * b^t := by rw [← mul_pow]; rfl
      _ ≤ 8^(2*t) * b^t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)
      _ = (64*b)^t := by rw [pow_mul, mul_pow]; rfl
      _ ≤ _ := Nat.pow_le_pow_left hR _
    have hh := biased_layer (b := b) (fun w => B w t) (fun w => layer w t)
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hb (n := t))
    calc
      mass t * (4^k * 2^k) * b^t ≤ mass t * R^t := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ scale
      _ ≤ _ := hh.trans (le_of_eq (by rw [Nat.mul_right_comm ((1+b)^N) (k.choose t) M]))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := k))
  change ((∑ t ∈ S, mass t) * 4^k) * 2^k ≤ _
  calc
    _ = ∑ t ∈ S, mass t * (4^k * 2^k) := by rw [Nat.mul_assoc, sum_mul]
    _ ≤ ∑ t ∈ S, (1+b)^N * M * k.choose t := sum_le_sum single
    _ ≤ ∑ t ∈ range (k+1), (1+b)^N * M * k.choose t :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by rw [← mul_sum, Nat.sum_range_choose]

#print axioms biased_layer
#print axioms halving_loss
end SunflowerSpread

namespace SunflowerSpread
open Finset
open scoped BigOperators Classical

def sampleWeight {α : Type*} (X : Finset α) (b : ℕ) (f : Finset α → ℕ) : ℕ :=
  ∑ w ∈ range (X.card+1), (∑ W ∈ X.powersetCard w, f W) * b^(X.card-w)

theorem one_round {α ι : Type*} [DecidableEq α] [Fintype ι]
    (X : Finset α) (A : ι → Finset α) {k R M b : ℕ} (inside : ∀ i, A i ⊆ X)
    (rank : ∀ i, (A i).card ≤ k) (hb : 0 < b) (hR : 64*b ≤ R)
    (spread : ∀ T : Finset α, (univ.filter (fun i => T ⊆ A i)).card * R^T.card ≤ M) :
    ∃ D : Finset α → ι → Finset α,
      (∀ W i, D W i ⊆ A i ∧ ∃ j, A j ⊆ W ∪ D W i) ∧
      sampleWeight X b (fun W => (univ.filter fun i => k < 2*(D W i).card).card) * 4^k
        ≤ (1+b)^X.card * M := by
  classical
  obtain ⟨D, read, hr, hc⟩ := fragment_decoder A rank
  let pairs (w : ℕ) := X.powersetCard w ×ˢ (univ : Finset ι)
  let size (p : Finset α × ι) := (D p.1 p.2).card
  let B (w t : ℕ) := ((pairs w).filter fun p => size p = t).card
  have layer (w t) : B w t * R^t ≤ X.card.choose (w+t) * k.choose t * M :=
    fragment_layer_count X A inside D read w t k R M hr
      (fun W i => ⟨(hc W i).1, (hc W i).2.1, (hc W i).2.2.2⟩)
      (fun T ht => ht ▸ spread T)
  have loss := halving_loss hb hR B layer
  let S := (range (k+1)).filter fun t => k < 2*t
  have groups w : (∑ t ∈ S, B w t) =
      ∑ W ∈ X.powersetCard w, (univ.filter fun i => k < 2*(D W i).card).card := by
    change (∑ t ∈ S, ((pairs w).filter fun p => size p = t).card) = _
    rw [sum_card_fiberwise_eq_card_filter]
    have mem (p : Finset α × ι) : size p ∈ S ↔ k < 2*size p := by
      have hk := (card_le_card (hc p.1 p.2).1).trans (rank p.2)
      simp [S, size, Nat.lt_succ_of_le hk]
    rw [show ((pairs w).filter fun p => size p ∈ S) =
        ((pairs w).filter fun p => k < 2*size p) from filter_congr (fun p _ => mem p)]
    simp only [pairs, card_eq_sum_ones, sum_filter, sum_product, size]
  refine ⟨D, fun W i => ⟨(hc W i).1, (hc W i).2.2.1⟩, ?_⟩
  rw [sum_comm] at loss
  simp_rw [← sum_mul] at loss
  simpa only [sampleWeight, ← groups, S] using loss

#print axioms one_round
end SunflowerSpread
