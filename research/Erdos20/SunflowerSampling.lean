import SunflowerSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order

namespace SunflowerSpread
open Finset
open scoped Classical BigOperators

/-- Average over independent inclusion with probability 1/(1+b). -/
def avg {α : Type*} (X : Finset α) (b : ℕ) (f : Finset α → ℚ) : ℚ :=
  (∑ w ∈ range (X.card+1), (∑ W ∈ X.powersetCard w, f W) * (b:ℚ)^(X.card-w)) /
  (1+(b:ℚ))^X.card

lemma avg_nat {α : Type*} (X : Finset α) (b : ℕ) (f : Finset α → ℕ) :
    avg X b (fun W => (f W : ℚ)) = (sampleWeight X b f : ℚ)/(1+(b:ℚ))^X.card := by
  simp [avg, sampleWeight]
lemma avg_const {α : Type*} (X : Finset α) (b : ℕ) (c : ℚ) :
    avg X b (fun _ => c) = c := by
  have den : (0:ℚ) < (1+b)^X.card := by positivity
  apply (div_eq_iff den.ne').mpr
  conv_rhs => rw [add_pow]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro w _
  simp only [sum_const, card_powersetCard, nsmul_eq_mul, one_pow, one_mul]
  ring
lemma avg_add {α : Type*} (X : Finset α) (b : ℕ) (f g : Finset α → ℚ) :
    avg X b (fun W => f W + g W) = avg X b f + avg X b g := by
  simp [avg, sum_add_distrib, add_mul, add_div]
lemma avg_mono {α : Type*} (X : Finset α) (b : ℕ) {f g : Finset α → ℚ}
    (h : ∀ W, f W ≤ g W) : avg X b f ≤ avg X b g := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (sum_le_sum fun W _ => h W) (by positivity)

/-- Evaluate a payoff on the union of l independent samples. -/
def rounds {α : Type*} [DecidableEq α] (X : Finset α) (b : ℕ) :
    ℕ → (Finset α → ℚ) → ℚ
  | 0, f => f ∅
  | l+1, f => avg X b fun W => rounds X b l fun V => f (W ∪ V)

lemma rounds_mono {α : Type*} [DecidableEq α] (X : Finset α) (b l : ℕ)
    {f g : Finset α → ℚ} (h : ∀ V, f V ≤ g V) : rounds X b l f ≤ rounds X b l g := by
  induction l generalizing f g with
  | zero => exact h ∅
  | succ l ih => exact avg_mono X b fun W => ih fun V => h (W ∪ V)
lemma rounds_const {α : Type*} [DecidableEq α] (X : Finset α) (b l : ℕ) (c : ℚ) :
    rounds X b l (fun _ => c) = c := by
  induction l with
  | zero => rfl
  | succ l ih => simpa only [rounds, ih] using avg_const X b c

def allowance : ℕ → ℚ
  | 0 => 0
  | k+1 => allowance k + (1/4:ℚ)^(k+1)
lemma allowance_mono : Monotone allowance :=
  monotone_nat_of_le_succ fun k => by rw [allowance]; exact le_add_of_nonneg_right (by positivity)
lemma allowance_lt (k : ℕ) : allowance k < 1/3 := by
  have identity (n : ℕ) : 3*allowance n + (1/4:ℚ)^n = 1 := by
    induction n with
    | zero => norm_num [allowance]
    | succ n ih => rw [allowance, pow_succ]; linarith
  have := identity k
  have : 0 < (1/4:ℚ)^k := by positivity
  linarith

/-- The missing-mass induction. Each surviving index certifies the existence
of an original set inside the union of all samples. -/
theorem spread_rounds {α ι : Type*} [DecidableEq α] [Fintype ι]
    (X : Finset α) (A : ι → Finset α) (k R M b l : ℕ) (hb : 0 < b) (hR : 64*b ≤ R)
    (depth : k < 2^l) (inside : ∀ i, A i ⊆ X) (rank : ∀ i, (A i).card ≤ k)
    (spread : ∀ T : Finset α, (univ.filter (fun i => T ⊆ A i)).card * R^T.card ≤ M) :
    (Fintype.card ι : ℚ) ≤ rounds X b l (fun V => if ∃ i, A i ⊆ V then (M : ℚ) else 0)
      + (M:ℚ)*allowance k := by
  classical
  induction l generalizing ι k with
  | zero =>
    have hk : k = 0 := by simpa using depth
    subst k
    simp only [rounds, allowance, mul_zero, add_zero]
    by_cases hi : Nonempty ι
    · have hem : A hi.some = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (rank _))
      rw [if_pos ⟨hi.some, by rw [hem]⟩]
      exact_mod_cast (by simpa using spread ∅ : Fintype.card ι ≤ M)
    · have : IsEmpty ι := not_nonempty_iff.mp hi
      simp
  | succ l ih =>
    by_cases hz : k = 0
    · subst k
      have small : 0 < 2^l := Nat.pow_pos (by decide)
      have prev := ih A 0 small inside rank spread
      have simple : (fun V : Finset α => if ∃ i, A i ⊆ V then (M:ℚ) else 0) =
          (fun _ => if Nonempty ι then (M:ℚ) else 0) := by
        funext V
        congr 1
        apply propext
        constructor
        · rintro ⟨i,_⟩; exact ⟨i⟩
        · rintro ⟨i⟩
          exact ⟨i, (card_eq_zero.mp (Nat.eq_zero_of_le_zero (rank i))) ▸ empty_subset _⟩
      rwa [simple, rounds_const] at prev ⊢
    obtain ⟨D, cert, loss⟩ := one_round X A inside rank hb hR spread
    let bad (W : Finset α) := (univ.filter fun i => k < 2*(D W i).card).card
    let value (V : Finset α) : ℚ := if ∃ i, A i ⊆ V then M else 0
    have hk : k/2 < 2^l := by rw [pow_succ] at depth; omega
    have localBound (W : Finset α) : (Fintype.card ι : ℚ) ≤
        rounds X b l (fun V => value (W ∪ V)) + (M:ℚ)*allowance (k/2) + (bad W:ℚ) := by
      let G := univ.filter fun i => ¬ k < 2*(D W i).card
      let a (i : G) := D W i
      have sp (T : Finset α) : (univ.filter fun i : G => T ⊆ a i).card * R^T.card ≤ M := by
        apply le_trans _ (spread T)
        apply Nat.mul_le_mul_right
        apply card_le_card_of_injOn (fun i : G => i.val)
        · intro i hi
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans (cert W i).1⟩
        · exact Subtype.val_injective.injOn
      have smallRank (i : G) : (a i).card ≤ k/2 := by
        have h := (mem_filter.mp i.property).2
        dsimp [a]
        omega
      have h := ih a (k/2) hk (fun i => (cert W i).1.trans (inside i)) smallRank sp
      have inc : rounds X b l (fun V => if ∃ i, a i ⊆ V then (M:ℚ) else 0) ≤
          rounds X b l (fun V => value (W ∪ V)) := by
        apply rounds_mono
        intro V
        by_cases hv : ∃ i, a i ⊆ V
        · obtain ⟨i, hi⟩ := hv
          obtain ⟨j, hj⟩ := (cert W i).2
          simp [value, show ∃ i, a i ⊆ V from ⟨i,hi⟩,
            show ∃ j, A j ⊆ W ∪ V from ⟨j,hj.trans (union_subset_union_right hi)⟩]
        · simp only [if_neg hv, value]; split <;> positivity
      have counts : Fintype.card G + bad W = Fintype.card ι := by
        rw [Fintype.card_coe]
        simpa [G,bad, Nat.add_comm] using
          (card_filter_add_card_filter_not (s := (univ : Finset ι)) (p := fun i => k < 2*(D W i).card))
      have hc : (Fintype.card ι : ℚ) = Fintype.card G + (bad W : ℚ) := by exact_mod_cast counts.symm
      linarith
    have hav := avg_mono X b localBound
    rw [avg_const, avg_add, avg_add, avg_const, avg_nat] at hav
    have bound : (sampleWeight X b bad : ℚ) / (1+(b:ℚ))^X.card ≤ (M:ℚ)*(1/4:ℚ)^k := by
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ ≤ ((1+(b:ℚ))^X.card * M) / 4^k := by
          apply (le_div_iff₀ (by positivity)).mpr
          exact_mod_cast loss
        _ = _ := by rw [div_pow, one_pow]; ring
    have hallow : allowance (k/2) + (1/4:ℚ)^k ≤ allowance k := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
      change _ ≤ allowance j + _
      exact add_le_add (allowance_mono (by omega)) le_rfl
    change _ ≤ avg X b (fun W => rounds X b l fun V => value (W ∪ V)) + _
    nlinarith [mul_le_mul_of_nonneg_left hallow (Nat.cast_nonneg M : (0:ℚ) ≤ M)]

end SunflowerSpread

namespace SunflowerSpread
open Finset
open scoped Classical BigOperators

lemma avg_scale {α : Type*} (X : Finset α) (b : ℕ) (c : ℚ) (f : Finset α → ℚ) :
    avg X b (fun W => c*f W) = c*avg X b f := by
  simp only [avg, ← mul_sum, mul_assoc, mul_div_assoc]
lemma rounds_scale {α : Type*} [DecidableEq α] (X : Finset α) (b l : ℕ) (c : ℚ)
    (f : Finset α → ℚ) : rounds X b l (fun V => c*f V) = c*rounds X b l f := by
  induction l generalizing f with
  | zero => rfl
  | succ l ih =>
    simp only [rounds]
    simp_rw [ih (fun V => f (_ ∪ V))]
    exact avg_scale _ _ _ _

theorem hit_rounds {α ι : Type*} [DecidableEq α] [Fintype ι] [Nonempty ι]
    (X : Finset α) (A : ι → Finset α) (k R b l : ℕ) (inside : ∀ i, A i ⊆ X)
    (rank : ∀ i, (A i).card ≤ k) (hb : 0 < b) (dep : k < 2^l) (hR : 64*b ≤ R)
    (spread : ∀ T : Finset α, (univ.filter (fun i => T ⊆ A i)).card * R^T.card ≤ Fintype.card ι) :
    (2/3:ℚ) < rounds X b l (fun V => if ∃ i, A i ⊆ V then 1 else 0) := by
  classical
  let M := Fintype.card ι
  let f (V : Finset α) : ℚ := if ∃ i, A i ⊆ V then 1 else 0
  have big := spread_rounds X A k R M b l hb hR dep inside rank spread
  have eqPay : (fun V : Finset α => if ∃ i, A i ⊆ V then (M:ℚ) else 0) = fun V => (M:ℚ)*f V := by
    funext V
    by_cases h : ∃ i, A i ⊆ V <;> simp [f,h]
  rw [eqPay, rounds_scale] at big
  change 2/3 < rounds X b l f
  have pos : (0:ℚ) < M := by exact_mod_cast Fintype.card_pos (α := ι)
  have bound : (M:ℚ)*allowance k < M*(1/3:ℚ) := mul_lt_mul_of_pos_left (allowance_lt _) pos
  apply lt_of_mul_lt_mul_left (a := (M:ℚ)) _ pos.le
  change (M:ℚ) ≤ _ at big
  linarith

theorem logarithmic_hit {α ι : Type*} [DecidableEq α] [Fintype ι] [Nonempty ι]
    (X : Finset α) (A : ι → Finset α) (k R : ℕ) (inside : ∀ i, A i ⊆ X)
    (rank : ∀ i, (A i).card ≤ k) (hR : 192 * (k.log2+1) ≤ R)
    (spread : ∀ T : Finset α, (univ.filter (fun i => T ⊆ A i)).card * R^T.card ≤ Fintype.card ι) :
    (2/3:ℚ) < rounds X (3*(k.log2+1)-1) (k.log2+1) (fun V => if ∃ i, A i ⊆ V then 1 else 0) := by
  exact hit_rounds X A k R _ _ inside rank (by omega) Nat.lt_log2_self (by omega) spread

#print axioms logarithmic_hit
end SunflowerSpread
