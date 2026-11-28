import SunflowerWordAdapter
import SunflowerConditionalPort

/-!
The conditional spectral port is due to @TheWaler (Theorem), PR #4572, following
@JamesSlash's reduction. OpenAI supplied the underlying word comparison and
word-to-set transfer. @ubuwaits identified the all-positive-anchor bridge in
desk note #26154. Here anchors need only occur at unbounded indices.
-/

-- uses note #26154
namespace SunflowerAdapter
open OAI.Combinatorics.Sunflower

theorem desk_of_cofinal_anchors
    (anchors : ∀ N : ℕ, ∃ n, N ≤ n ∧ PlanarPoint (Placement.embedding n)) :
    type_of% @Erdos20.erdos_20 := by
  apply desk_of_cofinal_words
  intro r
  obtain ⟨n, hr, hp⟩ := anchors r
  obtain ⟨D, _, bound⟩ := fixedBase_words n hp
  exact ⟨n+2, D, by omega, bound⟩

#print axioms desk_of_cofinal_anchors
end SunflowerAdapter
