import SunflowerAdapter
import OAI.Combinatorics.Sunflower.Transfer

/-!
Conditional connection to OpenAI's unmodified word-to-set transfer at
openai/math revision 3344da59991ed94f9ba711217b29c1d760badfa6.
-/
namespace SunflowerAdapter
open OAI.Combinatorics.Sunflower

theorem forces_of_word_bound {s D : ℕ}
    (bound : ∀ k m (W : Finset (Fin k → Fin m)), WordFree s W → W.card ≤ D^k) :
    ∃ C : ℕ, 1 ≤ C ∧ Forces s C := by
  classical
  obtain ⟨C, hC, sets⟩ := fixedBase_of_wordBound.{0} bound
  exact ⟨C, hC, fun k α F => sets k α F⟩

theorem desk_of_cofinal_words
    (words : ∀ r : ℕ, ∃ s D, r ≤ s ∧ ∀ k m (W : Finset (Fin k → Fin m)),
      WordFree s W → W.card ≤ D^k) : type_of% @Erdos20.erdos_20 := by
  apply desk_of_cofinal
  intro r
  obtain ⟨s,D,hrs,h⟩ := words r
  obtain ⟨C,hC,force⟩ := forces_of_word_bound h
  exact ⟨s,C,hrs,hC,force⟩

#print axioms OAI.Combinatorics.Sunflower.fixedBase_of_wordBound
#print axioms desk_of_cofinal_words
end SunflowerAdapter
