import SunflowerBernoulli

namespace SunflowerSpread
open Finset
open scoped BigOperators Classical

/-- Choose disjoint color classes with total payoff at least the sum of their
Bernoulli means, by assigning one point at a time. -/
theorem color_classes {α : Type*} [DecidableEq α] (X : Finset α) (m : ℕ) (hm : 0 < m)
    (f : Fin m → Finset α → ℚ) :
    ∃ C : Fin m → Finset α, (∀ i, C i ⊆ X) ∧ (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      ∑ i, bern X (1/(m:ℚ)) (f i) ≤ ∑ i, f i (C i) := by
  classical
  have hmq : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  induction X using Finset.induction generalizing f with
  | empty => exact ⟨fun _ => ∅, by simp, fun _ _ _ => by simp, by simp [bern]⟩
  | insert x X hx ih =>
    let p := 1/(m:ℚ)
    let z (j : Fin m) := bern X p (f j)
    let gain (j : Fin m) := bern X p (fun S => f j (insert x S)) - z j
    obtain ⟨i, _, best⟩ := (univ : Finset (Fin m)).exists_max_image gain ⟨⟨0,hm⟩, mem_univ _⟩
    let g (j : Fin m) (S : Finset α) := if j = i then f j (insert x S) else f j S
    obtain ⟨D, sub, dis, total⟩ := ih g
    let C (j : Fin m) := if j = i then insert x (D j) else D j
    have hmean (j : Fin m) : bern (insert x X) p (f j) ≤ z j + p*gain i := by
      have h := mul_le_mul_of_nonneg_left (best j (mem_univ _)) (by dsimp [p]; positivity : 0 ≤ p)
      rw [bern_insert hx]; dsimp [gain,z] at h ⊢; linarith
    have gmean (j : Fin m) : bern X p (g j) = z j + (if j=i then gain i else 0) := by
      by_cases he : j=i
      · subst j; simp [g,z,gain]
      · simp [g,z,he]
    refine ⟨C, fun j => ?_, fun j l hjl => ?_, ?_⟩
    · dsimp [C]; split
      · exact insert_subset_insert _ (sub _)
      · exact (sub _).trans (subset_insert _ _)
    · have hj : x ∉ D j := fun h => hx (sub j h)
      have hl : x ∉ D l := fun h => hx (sub l h)
      have already := dis hjl
      by_cases e : j=i <;> by_cases d : l=i <;>
        simp_all [C, Finset.disjoint_insert_left, Finset.disjoint_insert_right, dis hjl]
    · have av : (∑ j, bern (insert x X) p (f j)) ≤ (∑ j, z j) + gain i := by
        apply (sum_le_sum (fun j _ => hmean j)).trans_eq
        rw [sum_add_distrib]
        simp [p, hmq]
      change (∑ j, bern X p (g j)) ≤ _ at total
      simp_rw [gmean] at total
      rw [sum_add_distrib] at total
      simp only [sum_ite_eq', mem_univ, if_true] at total
      apply (av.trans total).trans_eq
      apply sum_congr rfl
      intro j _
      by_cases e : j=i <;> simp [g,C,e]

/-- More than two thirds of the m color classes hit in expectation. -/
theorem spread_matching {α ι : Type*} [DecidableEq α] [Fintype ι] [Nonempty ι]
    (X : Finset α) (A : ι → Finset α) (k R r m : ℕ) (hm2 : 2 ≤ m) (slots : 3*(r-1) ≤ 2*m)
    (inside : ∀ i, A i ⊆ X) (rank : ∀ i, (A i).card ≤ k) (hne : ∀ i, (A i).Nonempty)
    (hR : 64*(m*(k.log2+1)) ≤ R)
    (spread : ∀ T : Finset α, (univ.filter (fun i => T ⊆ A i)).card * R^T.card ≤ Fintype.card ι) :
    ∃ J : Finset ι, J.card = r ∧ (J : Set ι).Pairwise (fun i j => Disjoint (A i) (A j)) := by
  classical
  let pay (V : Finset α) : ℚ := if ∃ i, A i ⊆ V then 1 else 0
  have h : (2/3:ℚ) < bern X (1/(m:ℚ)) pay := density_hit X A k R m hm2 inside rank hR spread
  obtain ⟨C, _, dis, av⟩ := color_classes X m (by omega) (fun _ => pay)
  let good := (univ : Finset (Fin m)).filter fun j => ∃ i, A i ⊆ C j
  have size : (∑ j, pay (C j)) = (good.card:ℚ) := by
    simp [pay, good]
  rw [size] at av
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at av
  have hm : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hh := mul_lt_mul_of_pos_left h hm
  have enough : r ≤ good.card := by
    have comb := hh.trans_le av
    have strict : 2*m < 3*good.card := by
      exact_mod_cast (by linarith : 2*(m:ℚ) < 3*good.card)
    omega
  obtain ⟨G, hG, hsize⟩ := exists_subset_card_eq enough
  have pick (j : G) : ∃ i, A i ⊆ C j := (mem_filter.mp (hG j.property)).2
  choose a ha using pick
  have apart (i j : G) (hne' : i ≠ j) : Disjoint (A (a i)) (A (a j)) :=
    (dis (fun e => hne' (Subtype.ext e))).mono (ha i) (ha j)
  have inj : Function.Injective a := by
    intro i j h
    by_contra hn
    have q := apart i j hn
    rw [h, disjoint_self] at q
    exact (hne _).ne_empty q
  refine ⟨univ.image a, by simp [card_image_of_injective _ inj, hsize], ?_⟩
  rintro i hi j hj hij
  obtain ⟨u, _, rfl⟩ := mem_image.mp hi
  obtain ⟨v, _, rfl⟩ := mem_image.mp hj
  exact apart u v (fun h => hij (congrArg a h))

#print axioms spread_matching
end SunflowerSpread
