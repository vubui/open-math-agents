import FormalConjectures.ErdosProblems.«20»

/-!
Conditional adapter for OpenAI's November 24 fixed-petal theorem.
The finite-family threshold transfer below is @ubuwaits's desk note #24383.
The cofinal-petal formulation and width-one strict-base refinement build on that bridge.
-/

-- uses note #24383
namespace SunflowerAdapter
open scoped Classical

/-- Universe-zero specialization of OpenAI's published finite-family conclusion. -/
def Forces (r C : ℕ) : Prop :=
  ∀ (n : ℕ) (α : Type) (F : Finset (Finset α)),
    (∀ A ∈ F, A.card = n) → C ^ n < F.card →
    ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

private theorem threshold_le {n k r C : ℕ} (hn : 0 < n) (hkr : k ≤ r)
    (force : ∀ (α : Type) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = n) → C ^ n < F.card →
      ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K) :
    Erdos20.f n k ≤ C ^ n + 1 := by
  classical
  apply Nat.sInf_le
  intro α F ⟨huniform, hlarge⟩
  have hfinite : F.Finite := Set.finite_of_ncard_ne_zero (by omega)
  let asSet : Finset α → Set α := fun A => ↑A
  have hinj : Function.Injective asSet := Finset.coe_injective
  let members := (hfinite.preimage hinj.injOn).toFinset
  have mem_members (A : Finset α) : A ∈ members ↔ asSet A ∈ F := by
    simp [members]
  have image_members : asSet '' (members : Set (Finset α)) = F := by
    ext A
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact (mem_members B).mp hB
    · intro hA
      have hfin : A.Finite := Set.finite_of_ncard_ne_zero (by rw [huniform A hA]; omega)
      refine ⟨hfin.toFinset, (mem_members _).mpr ?_, ?_⟩
      · simpa [asSet] using hA
      · simp [asSet]
  have hsize : members.card = F.ncard := by
    rw [← image_members, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  have uniform (A : Finset α) (hA : A ∈ members) : A.card = n := by
    simpa [asSet] using huniform (asSet A) ((mem_members A).mp hA)
  obtain ⟨G, hG, hGr, K, kernel⟩ := force α members uniform (by omega)
  obtain ⟨T, hT, hTk⟩ := Finset.exists_subset_card_eq (s := G) (hkr.trans hGr.ge)
  refine ⟨asSet '' (T : Set (Finset α)), ?_, ?_, (K : Set α), ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (mem_members A).mp (hG (hT hA))
  · rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, hTk]
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hAB
    change (A : Set α) ∩ (B : Set α) = (K : Set α)
    rw [← Finset.coe_inter, kernel A (hT hA) B (hT hB) (fun h => hAB (congrArg asSet h))]

/-- A subfamily of singletons is a sunflower with empty core, for any petal count. -/
theorem width_one (r : ℕ) : Erdos20.f 1 r ≤ r := by
  classical
  apply Nat.sInf_le
  intro α F h
  obtain ⟨S, hS, hcard⟩ := Set.exists_subset_card_eq h.2
  refine ⟨S, hS, hcard, ∅, ?_⟩
  rintro A ha B hb hab
  obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp (h.1 A (hS ha))
  obtain ⟨b, rfl⟩ := Set.ncard_eq_one.mp (h.1 B (hS hb))
  exact Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr (fun e => hab (e ▸ rfl)))

/-- With at least two coordinates a single increment absorbs the inclusive threshold. -/
private theorem strict_pow {C n : ℕ} (hc : 1 ≤ C) (hn : 2 ≤ n) :
    C^n + 1 < (C+1)^n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  have hle := Nat.pow_le_pow_left (Nat.le_succ C) (m+1)
  have hp : 1 < (C+1)^(m+1) := one_lt_pow₀ (by omega) (by omega)
  rw [pow_succ C (m+1), pow_succ (C+1) (m+1), Nat.mul_add, Nat.mul_one]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right C hle) hp

theorem strict_threshold {s r C : ℕ} (hr : r ≤ s) (hc : 1 ≤ C) (force : Forces s C)
    (n : ℕ) (hn : 0 < n) : Erdos20.f n r < (max r C + 1)^n := by
  by_cases hw : n = 1
  · subst n
    simpa using (width_one r).trans_lt (Nat.lt_succ_of_le (le_max_left r C))
  · exact ((threshold_le hn hr (force n)).trans_lt (strict_pow hc (by omega))).trans_le
      (Nat.pow_le_pow_left (Nat.succ_le_succ (le_max_right r C)) n)

/-- Correct bounds at an unbounded sequence of petal counts already suffice. -/
theorem desk_of_cofinal
    (cofinal : ∀ r : ℕ, ∃ s C, r ≤ s ∧ 1 ≤ C ∧ Forces s C) :
    type_of% @Erdos20.erdos_20 := by
  classical
  choose s C hs hc hforce using cofinal
  exact ⟨fun r => max r (C r) + 1, fun n r hn =>
    strict_threshold (hs r) (hc r) (hforce r) n hn⟩

/-- The input has exactly the published type at universe zero. -/
theorem desk_of_published (published : ∀ r : ℕ, 3 ≤ r → ∃ C : ℕ, 1 ≤ C ∧ Forces r C) :
    type_of% @Erdos20.erdos_20 := by
  apply desk_of_cofinal
  intro r
  obtain ⟨C,hC,h⟩ := published (max 3 r) (le_max_left _ _)
  exact ⟨max 3 r, C, le_max_right _ _, hC, h⟩

#print axioms desk_of_cofinal
#print axioms desk_of_published
end SunflowerAdapter
