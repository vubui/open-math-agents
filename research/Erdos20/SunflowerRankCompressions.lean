import Mathlib

/-! A limitation of combining Green's finite crossing estimates by charging the
two ranks separately. @ellisjr's #36454 extracts these ranks from a restriction.
The compression matrices below can vary between probes and may mix coordinates. -/
namespace SunflowerRank
open Matrix
open scoped BigOperators

private theorem rank_outer {a b : Type} [Fintype a] [Fintype b]
    {x : a → ℂ} {y : b → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (vecMulVec x y).rank = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  let A := vecMulVec x y
  let S := Submodule.span ℂ (Set.range A.col)
  have mem : A.col j ∈ S := Submodule.subset_span ⟨j, rfl⟩
  have nz : (⟨A.col j, mem⟩ : S) ≠ 0 := by
    intro eq
    have he := congrArg (fun z : S => z.val i) eq
    exact (mul_ne_zero hi hj) he
  let _ : Nontrivial S := ⟨⟨_, _, nz⟩⟩
  refine le_antisymm (rank_vecMulVec_le x y) ?_
  rw [Matrix.rank_eq_finrank_span_cols]
  exact Module.finrank_pos (R := ℂ) (M := S)

private theorem survives {J a b : Type} [Finite J] [Fintype a]
    (P : J → Matrix b a ℂ) (hP : ∀ j, ∃ x, (P j).mulVecLin x ≠ 0) :
    ∃ x, ∀ j, (P j).mulVecLin x ≠ 0 := by
  apply Submodule.exists_forall_notMem_of_forall_ne_top (fun j => (P j).mulVecLin.ker)
  intro j eq
  obtain ⟨x, hx⟩ := hP j
  exact hx (by rw [LinearMap.ker_eq_top.mp eq]; rfl)

/-- Any finite list of nonzero left and right matrix compressions simultaneously
preserves the rank of some rank-one input. -/
theorem surviving_outer {J a b r s : Type} [Fintype J] [Nonempty J]
    [Fintype a] [Fintype b] [Fintype r] [Fintype s]
    (L : J → Matrix r a ℂ) (R : J → Matrix s b ℂ)
    (hL : ∀ j, ∃ x, (L j).mulVecLin x ≠ 0)
    (hR : ∀ j, ∃ y, (R j).mulVecLin y ≠ 0) :
    ∃ (x : a → ℂ) (y : b → ℂ), (vecMulVec x y).rank = 1 ∧
      ∀ j, (L j * vecMulVec x y * (R j)ᵀ).rank = 1 := by
  obtain ⟨x, hx⟩ := survives L hL
  obtain ⟨y, hy⟩ := survives R hR
  let j : J := Classical.choice inferInstance
  refine ⟨x, y, rank_outer (fun eq => hx j (eq ▸ map_zero _))
    (fun eq => hy j (eq ▸ map_zero _)), fun i => ?_⟩
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  exact rank_outer (hx i) (hy i)

/-- A universally valid weighted sum of compressed ranks cannot give several
full-strength lower bounds on the same individual summand of a swap splitting. -/
theorem weight_sum_le_one {J a b r s : Type} [Fintype J] [Nonempty J]
    [Fintype a] [Fintype b] [Fintype r] [Fintype s]
    (L : J → Matrix r a ℂ) (R : J → Matrix s b ℂ)
    (hL : ∀ j, ∃ x, (L j).mulVecLin x ≠ 0)
    (hR : ∀ j, ∃ x, (R j).mulVecLin x ≠ 0) (w : J → ℝ)
    (charge : ∀ A : Matrix a b ℂ, (∑ j, w j * (L j * A * (R j)ᵀ).rank) ≤ A.rank) :
    ∑ j, w j ≤ 1 := by
  obtain ⟨x, y, h, small⟩ := surviving_outer L R hL hR
  simpa [h, small] using charge (vecMulVec x y)

/-- Coefficient formula after four independent local maps act on two equality
wires. Rows and columns of the output flattening are the two matching pairs. -/
def matchingImage {N : ℕ} (A B C D : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  fun p q => ∑ u, ∑ v, A p.1 u * B p.2 u * C q.1 v * D q.2 v

theorem realise_outer {N : ℕ} (x y : Fin N × Fin N → ℂ) :
    matchingImage (fun i j => x (i,j)) 1 (fun i j => y (i,j)) 1 = vecMulVec x y := by
  ext p q
  simp [matchingImage, Matrix.one_apply, vecMulVec_apply]

/-- Even a single pure matching block admits an unrestricted local image whose
unit of rank is counted by every nonzero compression in the list. -/
theorem matching_block_survives {J r s : Type} [Fintype J] [Nonempty J]
    [Fintype r] [Fintype s] {N : ℕ}
    (L : J → Matrix r (Fin N × Fin N) ℂ) (R : J → Matrix s (Fin N × Fin N) ℂ)
    (hL : ∀ j, ∃ x, (L j).mulVecLin x ≠ 0)
    (hR : ∀ j, ∃ y, (R j).mulVecLin y ≠ 0) :
    ∃ A B C D : Matrix (Fin N) (Fin N) ℂ, (matchingImage A B C D).rank = 1 ∧
      ∀ j, (L j * matchingImage A B C D * (R j)ᵀ).rank = 1 := by
  obtain ⟨x, y, h, hj⟩ := surviving_outer L R hL hR
  refine ⟨fun i j => x (i,j), 1, fun i j => y (i,j), 1, ?_⟩
  simpa only [realise_outer] using And.intro h hj

/-- The other matching pairs row coordinate 1 with column coordinate 1. -/
def realign {N : ℕ} (X : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  fun p q => X (p.1,q.1) (p.2,q.2)

/-- Any prescribed first-colour image can occur in an exact output identity,
including when the output is the swap. Use one second-colour pure matching per
column of the realigned residual. This costs N² second-colour blocks. -/
theorem complete_matching_image {N : ℕ} (T X : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    ∃ A B C D : (Fin N × Fin N) → Matrix (Fin N) (Fin N) ℂ,
      T = X + realign (∑ j, matchingImage (A j) (B j) (C j) (D j)) := by
  let Y := realign (T-X)
  let col := fun (j i : Fin N × Fin N) => Y i j
  let unit := fun (j i : Fin N × Fin N) => if j=i then (1 : ℂ) else 0
  refine ⟨fun j a b => col j (a,b), fun _ => 1, fun j a b => unit j (a,b), fun _ => 1, ?_⟩
  have exp : (∑ j, matchingImage (fun a b => col j (a,b)) 1
      (fun a b => unit j (a,b)) 1) = Y := by
    simp_rw [realise_outer]
    ext i l
    simp [Matrix.sum_apply, vecMulVec_apply, col, unit]
  rw [exp]
  change T = X + (T-X)
  abel

end SunflowerRank
#print axioms SunflowerRank.weight_sum_le_one
#print axioms SunflowerRank.matching_block_survives
#print axioms SunflowerRank.complete_matching_image
