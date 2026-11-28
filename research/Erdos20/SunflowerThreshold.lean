import SunflowerUniform
import FormalConjectures.ErdosProblems.«20»

/-!
An explicit logarithmic-base bound for the pinned sunflower threshold.
The transfer between finite sets and the desk's Set.ncard threshold adapts
the bridge posted by @ubuwaits in Erdős 20 desk note #24383.
-/

-- uses note #24383

namespace SunflowerSpread
open Finset
open scoped Classical BigOperators

/-- Explicit logarithmic-base bound for the desk's threshold. -/
theorem threshold_logarithmic (n r : ℕ) (hn : 0 < n) :
    Erdos20.f n r ≤ (64*((max 2 (r+r/2-1))*(n.log2+1)))^n + 1 := by
  classical
  let R := 64*((max 2 (r+r/2-1))*(n.log2+1))
  apply Nat.sInf_le
  intro α F hF
  obtain ⟨hu, hcard⟩ := hF
  have hfin : F.Finite := Set.finite_of_ncard_ne_zero (by omega)
  let emb : Finset α → Set α := (↑)
  have inj : Function.Injective emb := Finset.coe_injective
  let H := (hfin.preimage inj.injOn).toFinset
  have mem (A : Finset α) : A ∈ H ↔ emb A ∈ F := by simp [H]
  have image : emb '' (H : Set (Finset α)) = F := by
    ext A
    constructor
    · rintro ⟨B,hb,rfl⟩; exact (mem _).mp hb
    · intro ha
      have hA : A.Finite := Set.finite_of_ncard_ne_zero ((hu A ha).trans_ne hn.ne')
      refine ⟨hA.toFinset, (mem _).mpr ?_, ?_⟩
      · simpa [emb] using ha
      · simp [emb]
  have hc : H.card = F.ncard := by rw [← image, Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset]
  have uniform (A : Finset α) (ha : A ∈ H) : A.card = n := by
    simpa [emb] using hu (emb A) ((mem A).mp ha)
  obtain ⟨S, hS, cs, K, core⟩ := uniform_sunflower H n r R uniform (by dsimp [R]; omega)
    (by rfl)
  refine ⟨emb '' (S : Set (Finset α)), ?_, ?_, (K : Set α), ?_⟩
  · rintro A ⟨B,hb,rfl⟩
    exact (mem _).mp (hS hb)
  · rw [Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset, cs]
  · rintro _ ⟨A,ha,rfl⟩ _ ⟨B,hb,rfl⟩ hab
    change (A : Set α) ∩ (B : Set α) = (K : Set α)
    rw [← coe_inter, core A ha B hb (fun e => hab (congrArg emb e))]

#print axioms threshold_logarithmic
end SunflowerSpread
