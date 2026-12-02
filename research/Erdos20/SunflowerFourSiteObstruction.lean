import MergedTensorComparison
import SunflowerAnchorExtension

/-! @ellisjr's four-site tensor certificate in #36454 builds on @ubuwaits's
matching comparison, Arth Singh's swap lemmas, Evan Green's rank bound, and
OpenAI's strict comparison. The anchor reconstruction uses @JamesSlash's
geometry ports. The word comparison is @TheWaler's port of OpenAI's proof. -/
namespace SunflowerAdapter
open OAI.Combinatorics.Sunflower
theorem fresh_anchor_from_tensor_failure (h : TensorComparison.remaining) (m : ℕ) :
    PlanarPoint (Placement.embedding m) :=
  all_anchors_of_nonTree (TensorComparison.nonTree h) m

theorem desk_from_tensor_failure (h : TensorComparison.remaining) : type_of% @Erdos20.erdos_20 :=
  desk_of_cofinal_anchors fun n => ⟨n, le_rfl, fresh_anchor_from_tensor_failure h n⟩

end SunflowerAdapter

#print axioms SunflowerAdapter.fresh_anchor_from_tensor_failure
#print axioms SunflowerAdapter.desk_from_tensor_failure
