import SunflowerSampling
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.FieldSimp

namespace SunflowerSpread
open Finset
open scoped BigOperators Classical

def bern {α : Type*} (X : Finset α) (p : ℚ) (f : Finset α → ℚ) :=
  ∑ S ∈ X.powerset, f S * p^S.card * (1-p)^(X.card-S.card)

lemma bern_avg {α : Type*} (X : Finset α) (b : ℕ) (f : Finset α → ℚ) :
    bern X (1/(1+b)) f = avg X b f := by
  have hd : (1+(b:ℚ)) ≠ 0 := by positivity
  have hp : (1:ℚ)-1/(1+b) = b/(1+b) := by field_simp; ring
  unfold bern
  simp only [hp, div_pow, one_pow]
  simp only [avg, sum_powerset, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro w hw
  apply sum_congr rfl
  intro S hS
  have he := (mem_powersetCard.mp hS).2
  have hle := card_le_card (mem_powersetCard.mp hS).1
  rw [← he, show (1+(b:ℚ))^X.card = (1+b)^S.card * (1+b)^(X.card-S.card) by rw [← pow_add]; congr 1; omega]
  ring

lemma bern_insert {α : Type*} [DecidableEq α] {X : Finset α} {x : α} (hx : x ∉ X)
    (p : ℚ) (f : Finset α → ℚ) : bern (insert x X) p f =
      p*bern X p (fun S => f (insert x S)) + (1-p)*bern X p f := by
  simp only [bern, sum_powerset_insert hx, card_insert_of_notMem hx, mul_sum]
  rw [add_comm]
  apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intro S hS
  · have hxs : x ∉ S := fun h => hx (mem_powerset.mp hS h)
    rw [card_insert_of_notMem hxs, Nat.succ_sub_succ_eq_sub, pow_succ]; ring
  · rw [Nat.succ_sub (card_le_card (mem_powerset.mp hS)), pow_succ]; ring
lemma bern_add {α : Type*} (X : Finset α) (p : ℚ) (f g : Finset α → ℚ) :
    bern X p (fun S => f S+g S) = bern X p f + bern X p g := by
  simp [bern, add_mul, sum_add_distrib]
lemma bern_scale {α : Type*} (X : Finset α) (p c : ℚ) (f : Finset α → ℚ) :
    bern X p (fun S => c*f S) = c*bern X p f := by
  simp only [bern, mul_sum, mul_assoc]
lemma bern_mono {α : Type*} (X : Finset α) {p : ℚ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {f g : Finset α → ℚ} (h : ∀ S, f S ≤ g S) : bern X p f ≤ bern X p g := by
  exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h S)
    (pow_nonneg hp _)) (pow_nonneg (sub_nonneg.mpr hq) _)

theorem bern_union {α : Type*} [DecidableEq α] (X : Finset α) (p q : ℚ)
    (f : Finset α → ℚ) :
    bern X p (fun W => bern X q (fun V => f (W ∪ V))) = bern X (p+q-p*q) f := by
  induction X using Finset.induction generalizing f with
  | empty => simp [bern]
  | insert x X hx ih =>
    simp only [bern_insert hx, insert_union, union_insert, insert_idem]
    simp_rw [bern_add, bern_scale]
    simp_rw [ih f, ih (fun S => f (insert x S))]
    ring

lemma bern_increase {α : Type*} [DecidableEq α] (X : Finset α) {p q : ℚ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (f : Finset α → ℚ) (hf : Monotone f) : bern X p f ≤ bern X q f := by
  induction X using Finset.induction generalizing f with
  | empty => simp [bern]
  | insert x X hx ih =>
    rw [bern_insert hx, bern_insert hx]
    let g := fun S : Finset α => f (insert x S)
    have hgi := ih g (fun _ _ h => hf (insert_subset_insert _ h))
    have hfi := ih f hf
    have hfg : bern X q f ≤ bern X q g :=
      bern_mono X (hp.trans hpq) hq (fun S => hf (subset_insert _ _))
    change p*bern X p g + _ ≤ q*bern X q g + _
    nlinarith [mul_le_mul_of_nonneg_left hgi hp, mul_le_mul_of_nonneg_left hfi
      (sub_nonneg.mpr (hpq.trans hq)), mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hfg)]

theorem rounds_bern {α : Type*} [DecidableEq α] (X : Finset α) (b l : ℕ)
    (f : Finset α → ℚ) : rounds X b l f = bern X (1-(1-1/(1+(b:ℚ)))^l) f := by
  induction l generalizing f with
  | zero =>
    simp only [rounds, pow_zero, sub_self, bern, sub_zero, one_pow, mul_one]
    rw [sum_eq_single ∅]
    · simp
    · intro S _ hs
      rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs)), mul_zero]
    · simp
  | succ l ih =>
    simp only [rounds]
    simp_rw [ih, ← bern_avg]
    rw [bern_union, pow_succ]
    congr 1
    ring

theorem density_hit {α ι : Type*} [DecidableEq α] [Fintype ι] [Nonempty ι]
    (X : Finset α) (A : ι → Finset α) (k R m : ℕ) (hm : 2 ≤ m) (inside : ∀ i, A i ⊆ X)
    (rank : ∀ i, (A i).card ≤ k) (hR : 64*(m*(k.log2+1)) ≤ R)
    (spread : ∀ T : Finset α, (univ.filter (fun i => T ⊆ A i)).card * R^T.card ≤ Fintype.card ι) :
    (2/3:ℚ) < bern X (1/(m:ℚ)) (fun V => if ∃ i, A i ⊆ V then 1 else 0) := by
  classical
  let l := k.log2+1
  let b := m*l-1
  let p : ℚ := 1/(1+b)
  have hmprod : m ≤ m*l := Nat.le_mul_of_pos_right m (Nat.succ_pos _)
  have h := hit_rounds X A k R b l inside rank (by dsimp [b]; omega)
    Nat.lt_log2_self (by change 64*(m*l) ≤ R at hR; dsimp [b]; omega) spread
  rw [rounds_bern] at h
  have pos : 0 ≤ p := by dsimp [p]; positivity
  have one : p ≤ 1 := by dsimp [p]; apply (div_le_iff₀ (by positivity)).mpr; simp
  have rate (j : ℕ) : 1-(1-p)^j ≤ j*p := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := pow_le_one₀ (sub_nonneg.mpr one) (by linarith : 1-p ≤ 1) (n := j)
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_right hh pos]
  have mass : (l:ℚ)*p = 1/(m:ℚ) := by
    have natden : 1+b = m*l := by dsimp [b]; omega
    have den : 1+(b:ℚ) = m*l := by exact_mod_cast natden
    dsimp only [p]
    rw [den]
    have : (l:ℚ) ≠ 0 := by dsimp [l]; positivity
    have hm0 : (m:ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    field_simp
  apply h.trans_le
  apply bern_increase X (p := 1-(1-p)^l)
  · exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr one) (by linarith) (n := l))
  · exact (rate l).trans_eq mass
  · have hm1 : (1:ℚ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact (div_le_one (by linarith)).mpr hm1
  · intro S T hST
    by_cases hS : ∃ i, A i ⊆ S
    · obtain ⟨i, hi⟩ := hS
      simp [show ∃ i, A i ⊆ S from ⟨i,hi⟩, show ∃ i, A i ⊆ T from ⟨i,hi.trans hST⟩]
    · simp only [if_neg hS]; split <;> norm_num
theorem third_hit {α ι : Type*} [DecidableEq α] [Fintype ι] [Nonempty ι]
    (X : Finset α) (A : ι → Finset α) (k R : ℕ) (inside : ∀ i, A i ⊆ X)
    (rank : ∀ i, (A i).card ≤ k) (hR : 192*(k.log2+1) ≤ R)
    (spread : ∀ T : Finset α, (univ.filter (fun i => T ⊆ A i)).card * R^T.card ≤ Fintype.card ι) :
    (2/3:ℚ) < bern X (1/3) (fun V => if ∃ i, A i ⊆ V then 1 else 0) := by
  exact density_hit X A k R 3 (by decide) inside rank (by omega) spread
#print axioms third_hit
end SunflowerSpread
