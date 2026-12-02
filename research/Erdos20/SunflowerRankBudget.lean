module
public import Mathlib
@[expose] public section

/-! The split-rank budget from @ellisjr's four-site certificate (#36454),
using the crossing invariant of Naslund, Singh and Green. Two opposite new
matching letters give two disjoint copies of every old binomial term. -/
namespace SunflowerRank
open Finset

def budget (k n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n+1), n.choose i * min ((4^k)^(n-i)) ((4^k)^i)

private theorem doubled_choose (n i : ℕ) : 2 * n.choose i ≤ (n+2).choose (i+1) := by
  rw [Nat.choose_succ_succ, Nat.choose_succ_succ]
  have h : n.choose i ≤ (n+1).choose i := Nat.choose_le_succ n i
  simp only [Nat.succ_eq_add_one] at *
  omega

/-- Adding one letter of each matching raises the budget by at least
twice the squared wire dimension, uniformly in the old power. -/
theorem two_more_letters (k n : ℕ) : 2 * 4^k * budget k n ≤ budget k (n+2) := by
  let D := 4^k
  let t := fun (l i : ℕ) => l.choose i * min (D^(l-i)) (D^i)
  change 2*D*(∑ i ∈ range (n+1), t n i) ≤ ∑ i ∈ range (n+3), t (n+2) i
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ range (n+1), t (n+2) (i+1) := by
      apply Finset.sum_le_sum
      intro i hi
      have ei : n+2-(i+1) = n-i+1 := by have := mem_range.mp hi; omega
      dsimp only [t]
      rw [ei, pow_succ, pow_succ, min_mul_mul_right]
      have h := Nat.mul_le_mul_right (min (D^(n-i)) (D^i)*D) (doubled_choose n i)
      calc
        _ = (2 * n.choose i) * (min (D^(n-i)) (D^i) * D) := by ac_rfl
        _ ≤ _ := h
    _ ≤ _ := by
      have first := Finset.sum_range_succ' (t (n+2)) (n+1)
      have last := Finset.sum_range_succ (t (n+2)) (n+2)
      rw [last, first]
      omega

/-- At C=16 the smallest budget per unit of target dimension among powers
n≥2 is attained at n=3 and is exactly 769/128. -/
theorem sharp_higher_power_floor (n : ℕ) (hn : 2 ≤ n) :
    769 * 16^n ≤ 128 * (16 * budget 4 n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · omega
    rcases n with _ | n
    · omega
    rcases n with _ | n
    · decide
    rcases n with _ | n
    · decide
    have prev := ih (n+2) (by omega) (by omega)
    have step := two_more_letters 4 (n+2)
    change 512 * budget 4 (n+2) ≤ budget 4 (n+4) at step
    change 769 * 16^(n+2+2) ≤ 128 * (16 * budget 4 (n+4))
    rw [pow_add]
    omega

theorem third_power_tests :
    769 * 16^3 = 128 * (16 * budget 4 3) ∧ 16 * budget 4 3 < 31^3 := by decide

private theorem middle_terms (m : ℕ) :
    m.centralBinom * 256^m ≤ budget 4 (2*m) ∧
    (m+1).centralBinom * 256^m ≤ budget 4 (2*m+1) := by
  constructor
  · unfold budget
    have term := Finset.single_le_sum (f := fun i : ℕ => (2*m).choose i *
      min ((256:ℕ)^(2*m-i)) (256^i)) (fun _ _ => Nat.zero_le _) (a := m)
      (mem_range.mpr (show m < 2*m+1 by omega))
    simpa only [show (4:ℕ)^4 = 256 by decide, show 2*m-m=m by omega, min_self, Nat.centralBinom_eq_two_mul_choose] using term
  · let f := fun i : ℕ => (2*m+1).choose i * min ((256:ℕ)^(2*m+1-i)) (256^i)
    have sub : ({m,m+1} : Finset ℕ) ⊆ range (2*m+2) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      exact mem_range.mpr (by omega)
    have lower := Finset.sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => Nat.zero_le _)
    have powle : (256:ℕ)^m ≤ 256^(m+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have split : (m+1).centralBinom = (2*m+1).choose m + (2*m+1).choose (m+1) := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2*(m+1)=2*m+1+1 by omega, Nat.choose_succ_succ]
    rw [split, Nat.add_mul]
    simpa [budget, show (4:ℕ)^4 = 256 by decide, f,show m ≠ m+1 by omega, show 2*m+1-m=m+1 by omega,
      show 2*m+1-(m+1)=m by omega, min_eq_left powle, min_eq_right powle] using lower

private theorem middle_growth (j : ℕ) (hj : 8 ≤ j) :
    961 * j.centralBinom ≤ 256 * (j+1).centralBinom := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < j+1 by omega)
  calc
    _ = ((j+1)*961)*j.centralBinom := by ring
    _ ≤ (256*(2*(2*j+1)))*j.centralBinom := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [mul_assoc, ← Nat.succ_mul_centralBinom_succ]; ring

private theorem optimistic_middle (m : ℕ) :
    31^(2*m) ≤ 26*(m.centralBinom*256^m) ∧
    31^(2*m+1) ≤ 26*((m+1).centralBinom*256^m) := by
  induction m with
  | zero => decide
  | succ j ih =>
    by_cases small : j < 8
    · interval_cases j <;> decide
    have propagate {a b p : ℕ} (old : 31^p ≤ 26*(a*256^j)) (step : 961*a ≤ 256*b) :
        31^(p+2) ≤ 26*(b*256^(j+1)) := by
      calc
        _ = 961*31^p := by rw [pow_add]; ring
        _ ≤ 961*(26*(a*256^j)) := Nat.mul_le_mul_left _ old
        _ = (26*256^j)*(961*a) := by ring
        _ ≤ (26*256^j)*(256*b) := Nat.mul_le_mul_left _ step
        _ = _ := by rw [pow_succ]; ring
    constructor
    · simpa only [show 2*(j+1)=2*j+2 by omega] using propagate ih.1 (middle_growth j (by omega))
    · simpa only [show 2*(j+1)+1=2*j+1+2 by omega] using propagate ih.2 (middle_growth (j+1) (by omega))

/-- Even if the one-copy certified lower bound 31 multiplied perfectly at every
power, the resulting numerical test could exclude precisely the copy counts
below 26. Multiplicativity of crossing rank is not assumed or proved. -/
theorem numerical_power_test_iff (C : ℕ) :
    (∀ n : ℕ, 0 < n → 31^n ≤ C * budget 4 n) ↔ 26 ≤ C := by
  constructor
  · intro h
    have ex := h 13 (by decide)
    have b : budget 4 13 = 968858414410897922 := by decide
    rw [b] at ex
    norm_num1 at ex
    omega
  · intro h n _
    let m := n/2
    have p := optimistic_middle m
    have t := middle_terms m
    have cases : n = 2*m ∨ n = 2*m+1 := by dsimp [m]; omega
    rcases cases with e | e
    · rw [e]
      exact p.1.trans (Nat.mul_le_mul h t.1)
    · rw [e]
      exact p.2.trans (Nat.mul_le_mul h t.2)

end SunflowerRank
#print axioms SunflowerRank.two_more_letters
#print axioms SunflowerRank.sharp_higher_power_floor
#print axioms SunflowerRank.numerical_power_test_iff
