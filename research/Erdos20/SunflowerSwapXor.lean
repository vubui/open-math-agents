module
import all MergedTensorComparison

/-!
A restricted construction for the swap in Green's crossing problem. Index the
alphabet by bit strings. Each of the coefficient arrays A,C,B,D in @ellisjr's
certificate uses the XOR of its two indices as its sole term label. The four
complex weight tables are independent and may have zero entries.
-/
namespace SunflowerXor
open Matrix
open scoped Classical
noncomputable section

abbrev Table (m : ℕ) := BitVec m → BitVec m → ℂ

/-- On a supported parallelogram k=i+a and l=j+a (addition is XOR), both
colours contribute. The target is 1 exactly for the zero translation. -/
def Fits {m : ℕ} (u v p q : Table m) : Prop :=
  ∀ i j a, u i j * v (i ^^^ a) (j ^^^ a) + p (i ^^^ a) j * q i (j ^^^ a) =
    if a = 0 then 1 else 0

private theorem diagonal_eq {m : ℕ} {u v p q : Table m} (h : Fits u v p q) (i j) :
    u i j * v i j + p i j * q i j = 1 := by simpa using h i j 0

/-- Multiply the equations for opposite corners of a nontrivial square. -/
private theorem opposite {m : ℕ} {u v p q : Table m} (h : Fits u v p q) (i j a) (nz : a ≠ 0) :
    (u i j * v i j) * (u (i ^^^ a) (j ^^^ a) * v (i ^^^ a) (j ^^^ a)) =
    (p (i ^^^ a) j * q (i ^^^ a) j) * (p i (j ^^^ a) * q i (j ^^^ a)) := by
  have f := h i j a
  have g := h (i ^^^ a) (j ^^^ a) a
  simp only [if_neg nz, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at f g
  have e := congrArg₂ (fun z w : ℂ => z*w) (eq_neg_of_add_eq_zero_left f) (eq_neg_of_add_eq_zero_left g)
  linear_combination e

private theorem centered_square {m : ℕ} {u v p q : Table m} (h : Fits u v p q) (i j a) (nz : a ≠ 0) :
    let x (b c : BitVec m) := u b c * v b c - 1/2
    x i j + x (i ^^^ a) j + x i (j ^^^ a) + x (i ^^^ a) (j ^^^ a) = 0 := by
  dsimp only
  have e := opposite h i j a nz
  have f := opposite h (i ^^^ a) j a nz
  simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at f
  have rhs (b c) : p b c * q b c = 1 - u b c * v b c := by linear_combination diagonal_eq h b c
  simp only [rhs] at e f
  linear_combination e + f

/-- A linear certificate on the eight-element subcube. The 24 signed square
sums, with multiplicity, isolate eight times the origin entry. -/
private theorem cube_origin (g : Table 4) (h : ∀ (a i j : BitVec 4), a ≠ 0 →
    g i j + g (i ^^^ a) j + g i (j ^^^ a) + g (i ^^^ a) (j ^^^ a) = 0) : g 0 0 = 0 := by
  linear_combination (norm := (simp; ring))
    (h 1 2 4 (by decide) + h 1 2 6 (by decide) + h 1 4 2 (by decide) - 2 * h 1 4 4 (by decide)
    - h 1 4 6 (by decide) + h 1 6 2 (by decide) - h 1 6 4 (by decide) - 2 * h 1 6 6 (by decide)
    - h 2 0 4 (by decide) - h 2 0 5 (by decide) - h 2 4 0 (by decide) + h 2 4 5 (by decide)
    - h 2 5 0 (by decide) + h 2 5 4 (by decide) - h 3 0 4 (by decide) - h 3 0 5 (by decide)
    - h 3 4 0 (by decide) + h 3 4 5 (by decide) - h 3 5 0 (by decide) + h 3 5 4 (by decide)
    + 2 * h 4 0 0 (by decide) + 2 * h 5 0 0 (by decide) + 2 * h 6 0 0 (by decide)
    + 2 * h 7 0 0 (by decide)) / 8

/-- Zero coefficients cannot evade the obstruction. Both diagonal weights
are forced to be one half at every position. -/
theorem balanced {u v p q : Table 4} (h : Fits u v p q) (i j : BitVec 4) :
    u i j * v i j = 1/2 ∧ p i j * q i j = 1/2 := by
  let g : Table 4 := fun b c => u (i ^^^ b) (j ^^^ c) * v (i ^^^ b) (j ^^^ c) - 1/2
  have square (a b c : BitVec 4) (nz : a ≠ 0) := centered_square h (i ^^^ b) (j ^^^ c) a nz
  simp only [BitVec.xor_assoc] at square
  have eq := cube_origin g square
  change u (i ^^^ 0#4) (j ^^^ 0#4) * v (i ^^^ 0#4) (j ^^^ 0#4) - 1/2 = 0 at eq
  simp only [BitVec.xor_zero] at eq
  exact ⟨sub_eq_zero.mp eq, by linear_combination diagonal_eq h i j - eq⟩

private def evenShifts : List (BitVec 4) := [3, 5, 6, 9, 10, 12, 15]
private def oddShifts : List (BitVec 4) := [1, 2, 4, 7, 8, 11, 13, 14]

private theorem signed_prod {α : Type} (l r : α → ℂ) (xs : List α)
    (h : ∀ a ∈ xs, l a = -r a) : (xs.map l).prod = (-1 : ℂ)^xs.length * (xs.map r).prod := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons, h a (by simp), ih (by grind)]
    simp [pow_succ]
    ring

/-- The 15 nonzero translations give an odd number of minus signs. In each
of the four tables the even- and odd-parity lists visit the same positions:
each corner forgets one bit, and toggling it reverses parity. -/
theorem no_sixteen (u v p q : Table 4) : ¬ Fits u v p q := by
  intro h
  let i (a : BitVec 4) := a &&& 12
  let j (a : BitVec 4) := a &&& 10
  let l (a : BitVec 4) := u (i a) (j a) * v (i a ^^^ a) (j a ^^^ a)
  let r (a : BitVec 4) := p (i a ^^^ a) (j a) * q (i a) (j a ^^^ a)
  have pairL : l 0 * (evenShifts.map l).prod = (oddShifts.map l).prod := by
    simp [evenShifts, oddShifts, l, i, j]
    ac_rfl
  have pairR : r 0 * (evenShifts.map r).prod = (oddShifts.map r).prod := by
    simp [evenShifts, oddShifts, r, i, j]
    ac_rfl
  have off (a : BitVec 4) (ha : a ≠ 0) : l a = -r a :=
    eq_neg_of_add_eq_zero_left (by simpa only [if_neg ha] using h (i a) (j a) a)
  have even := signed_prod l r evenShifts (fun a ha => off a (by intro z; subst a; revert ha; decide))
  have odd := signed_prod l r oddShifts (fun a ha => off a (by intro z; subst a; revert ha; decide))
  rw [even, odd] at pairL
  norm_num [show evenShifts.length = 7 by rfl, show oddShifts.length = 8 by rfl] at pairL
  have nzP (b c : BitVec 4) : p b c ≠ 0 ∧ q b c ≠ 0 := by
    apply mul_ne_zero_iff.mp
    rw [(balanced h b c).2]
    norm_num
  have nz : (evenShifts.map r).prod ≠ 0 := by
    simp [evenShifts, r, (fun b c => (nzP b c).1), (fun b c => (nzP b c).2)]
  have bad : (l 0 + r 0) * (evenShifts.map r).prod = 0 := by linear_combination pairR - pairL
  have diag : l 0 + r 0 = 1 := by simpa [l, r, i, j] using diagonal_eq h 0 0
  rw [diag, one_mul] at bad
  exact nz bad

abbrev Grid (m : ℕ) := Fin (2^m) × Fin (2^m)

/-- Each row uses a single auxiliary label, the XOR of the two site indices. -/
def factor {m : ℕ} (t : Table m) : Matrix (Grid m) (Fin (2^m)) ℂ := fun ij a =>
  let i := BitVec.ofFin ij.1
  let j := BitVec.ofFin ij.2
  if (i ^^^ j).toFin = a then t i j else 0

def paired {m : ℕ} (s t : Table m) := factor s * (factor t)ᵀ

private theorem paired_entry {m : ℕ} (s t : Table m) (i j l k : BitVec m) :
    paired s t (i.toFin,j.toFin) (l.toFin,k.toFin) =
    if i ^^^ j = l ^^^ k then s i j * t l k else 0 := by
  simp only [paired, Matrix.mul_apply, Matrix.transpose_apply, factor, BitVec.ofFin_toFin,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases eq : i ^^^ j = l ^^^ k
  · simp [eq]
  · have ne : (l ^^^ k).toFin ≠ (i ^^^ j).toFin := fun e => eq (congrArg BitVec.ofFin e.symm)
    simp only [if_neg eq, if_neg ne, mul_zero]

private theorem paired_rank {m : ℕ} (s t : Table m) : (paired s t).rank ≤ 2^m := by
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using (factor s).rank_le_card_width)

/-- Failure of the weighted XOR construction for the exact certificate matrices. -/
theorem no_xor_split_sixteen (u v p q : Table 4) :
    SwapSplit.swapMat ℂ 16 ≠ paired u (fun l k => v k l) +
      SwapSplit.realign (paired q (fun j k => p k j)) := by
  intro eq
  apply no_sixteen u v p q
  intro i j a
  let k := i ^^^ a
  let l := j ^^^ a
  have entry := congrArg (fun M : Matrix (Grid 4) (Grid 4) ℂ => M (i.toFin,j.toFin) (l.toFin,k.toFin)) eq
  change (if l.toFin = j.toFin ∧ k.toFin = i.toFin then (1 : ℂ) else 0) =
    paired _ _ _ _ + paired _ _ (i.toFin,l.toFin) (j.toFin,k.toFin) at entry
  have first : i ^^^ j = l ^^^ k := by
    change i ^^^ j = (j ^^^ a) ^^^ (i ^^^ a)
    rw [show (j ^^^ a) ^^^ (i ^^^ a) = (i ^^^ j) ^^^ (a ^^^ a) by ac_rfl]
    simp
  have second : i ^^^ l = j ^^^ k := by dsimp [l,k]; ac_rfl
  have fixed : (l.toFin = j.toFin ∧ k.toFin = i.toFin) ↔ a = 0 := by
    constructor
    · intro hyp
      have hh := congrArg BitVec.ofFin hyp.1
      change j ^^^ a = j at hh
      exact (BitVec.xor_right_inj j).mp (hh.trans (show j ^^^ 0 = j from BitVec.xor_zero).symm)
    · rintro rfl
      simp [l,k]
  rw [paired_entry, paired_entry, if_pos first, if_pos second, if_congr fixed rfl rfl] at entry
  simpa only [l,k,mul_comm] using entry.symm

/-- The eight row masks give a concrete sign table on three-bit indices.
The balanced dimension-eight upper bound is known, as recorded by Green. -/
private def sign8 (i j : BitVec 3) : ℤ :=
  let mask := ([0,170,102,60,150,240,90,204] : List ℕ)[i.toNat]!
  if mask.testBit j.toNat then -1 else 1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem signs_fit : ∀ i j l k : Fin 8,
    let x := BitVec.ofFin (w := 3) i
    let y := BitVec.ofFin (w := 3) j
    let z := BitVec.ofFin (w := 3) l
    let w := BitVec.ofFin (w := 3) k
    (if l=j ∧ k=i then (2 : ℤ) else 0) =
      (if x ^^^ y = z ^^^ w then sign8 x y * sign8 w z else 0) +
      (if x ^^^ z = y ^^^ w then sign8 x z * sign8 w y else 0) := by decide

/-- An explicit full ordinary/realigned split at N=8, with at most eight
terms of each colour, in the same coordinates as `one_factor_split`. -/
theorem eight_split : ∃ M H : Matrix (Grid 3) (Grid 3) ℂ,
    SwapSplit.swapMat ℂ 8 = M + H ∧ M.rank ≤ 8 ∧ (SwapSplit.realign H).rank ≤ 8 := by
  let s : Table 3 := fun i j => sign8 i j
  let t : Table 3 := fun j i => (sign8 i j : ℂ)/2
  let T := paired s t
  refine ⟨T, SwapSplit.realign T, ?_, paired_rank s t, paired_rank s t⟩
  ext ⟨i,j⟩ ⟨l,k⟩
  let x := BitVec.ofFin (w := 3) i
  let y := BitVec.ofFin (w := 3) j
  let z := BitVec.ofFin (w := 3) l
  let w := BitVec.ofFin (w := 3) k
  change (if l=j ∧ k=i then (1 : ℂ) else 0) =
    paired s t (x.toFin,y.toFin) (z.toFin,w.toFin) + paired s t (x.toFin,z.toFin) (y.toFin,w.toFin)
  rw [paired_entry, paired_entry]
  have checked := signs_fit i j l k
  change (if l=j ∧ k=i then (2 : ℤ) else 0) =
    (if x ^^^ y = z ^^^ w then sign8 x y * sign8 w z else 0) +
    (if x ^^^ z = y ^^^ w then sign8 x z * sign8 w y else 0) at checked
  dsimp only [s, t]
  split_ifs at checked ⊢ <;>
    have cast := congrArg (fun z : ℤ => (z : ℂ)) checked <;>
    push_cast at cast <;> linear_combination cast / 2

end
end SunflowerXor
#print axioms SunflowerXor.balanced
#print axioms SunflowerXor.no_sixteen

#print axioms SunflowerXor.no_xor_split_sixteen
#print axioms SunflowerXor.eight_split
