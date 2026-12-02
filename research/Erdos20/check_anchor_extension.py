"""Compose the pinned Left to Solve geometry submissions in one Lean environment."""
import hashlib
from pathlib import Path
import re

# Files are raw .lean sources. The audit document lists their commits and paths.
blobs = {
    "R": "b6a85a15c9224897e9f69f12e8b78773786bea4d",
    "Flat": "bfcb8dd45ba71fc64f455e6c341be5101ecc8f87",
    "H1": "5f572165082fd4e9d034ec66fce021f78862455b",
    "H2": "d807813ad0c86674b31b94b36b07c8400b881cda",
    "H3": "2ecda4dde7e70616f1fb7b2275c540ddef1c3180",
    "H4": "7ac8da0ec8139553e83f7b1e9b9b601767af0ffb",
}


def checked_source(path, blob):
    raw = path.read_bytes()
    if hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() != blob:
        raise SystemExit(f"unexpected proof blob in {path}")
    return raw.decode()


def replay(here, build, check, released, sources, matching=None):
    ports = {tag: checked_source(sources / (tag + ".source"), blob) for tag, blob in blobs.items()}

    def generated(module, source, reports=()):
        relative = Path(module.replace(".", "/") + ".lean")
        path = build / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source)
        check(build, relative, reports)

    # The independent submissions have local copies of the same helper names.
    # Export their shared desk types and give each proof its own private module.
    for suffix in ("", ".H2.R1", ".H2.R1.H1.R1", ".H2.R1.H1.R1.H2.R1"):
        desk = "Erdos20.erdos_20.R1" + suffix
        if suffix == ".H2.R1.H1.R1.H2.R1":
            source = ports["R"]
        else:
            source = (here.parents[1] / "reductions" / (desk + ".lean")).read_text()
        end = list(re.finditer(r"^import .+$", source, flags=re.M))[-1].end()
        imports = re.sub(r"^import ", "public import ", source[:end], flags=re.M)
        generated("OMAReductions.R_" + desk.replace(".", "_"),
                  "module\n" + imports + "\n@[expose] public section\n" + source[end:])

    for tag in ("Flat", "H1", "H2", "H3", "H4"):
        source = re.sub(r"^import ", "import all ", ports[tag], flags=re.M)
        source = source.replace("import all OMAReductions.", "public import OMAReductions.")
        name = "GeometryPorts.proof" + tag
        source = source.replace("theorem OMA.solution :", f"public theorem {name} :")
        generated("Reviewed" + tag, "module\n" + source + f"\n#print axioms {name}\n", (name,))

    # Bind the existing coordinate/class conversions to the very same definitions
    # used in the sunflower port. No proof of spectral existence is supplied here.
    coord = ports["H4"].split("\nnamespace OMAPort\n", 1)[1]
    coord = coord.split("/-- The wire distance of the statement", 1)[0]
    generated("SunflowerCoordinate", "import SunflowerConditionalPort\nnamespace OMAPort\n" +
              coord + "\nend glue\nend OMAPort\n")
    grouping = released("OAI/LinearAlgebra/SpectralBooks/TensorGroupCompose.lean")
    grouping = grouping[grouping.index("\n/-!"):]
    constant = ports["H1"].split("omit [Nonempty J] in\ntheorem Raw.group_const_restricts_one", 1)[1]
    constant = constant.split("@[simp] theorem rawWireDistance_self", 1)[0]
    generated("SunflowerGroupComposition", "import SunflowerConditionalPort\n" + grouping + """
namespace OAI.LinearAlgebra.SpectralBooks.SiteTensor
noncomputable section
variable {I J : Type} {K : Type*} [Fintype I] [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
omit [Nonempty J] in
theorem Raw.group_const_restricts_one""" + constant + "\nend\nend OAI.LinearAlgebra.SpectralBooks.SiteTensor\n")

    reports = {
        "Geometry": ("no_pairPrice_pullback", "canonical_corner_prices_change", "adjacent_step_cannot_land"),
        "Grouping": ("grouped_point_fails_larger_anchor",),
        "Packing": ("rectangle_rows_bound",),
        "Seed": ("nonTree_of_cornerApproximation", "anchor_of_coordinate_plane"),
        "Extension": ("anchor_of_four_wire_defect", "anchor_of_anchor", "cofinal_anchors_iff_four_site_approximation",
                      "desk_of_four_site_approximation"),
    }
    for module, names in reports.items():
        check(here, Path(f"SunflowerAnchor{module}.lean"), tuple("SunflowerAdapter." + n for n in names))

    if matching is None:
        return
    reduction = checked_source(matching / "ellisjr-R2.source", "0559d54c05fc293c33a8c443d38e4b5a6c82d41c")
    strict = checked_source(matching / "EllisStrict.source", "b395f5994de5f89187aa71a7099c0b95736f428c")
    desk = "R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R2"
    imports, source = reduction.split("\n", 1)
    generated("OMAReductions." + desk, "module\npublic " + imports + "\n@[expose] public section\n" + source)
    # Keep the port's helper names local and export its exact restriction predicate.
    strict = strict.replace("import OMAReductions.", "public import OMAReductions.", 1)
    strict = strict.replace("theorem OMA.solution :", "public theorem TensorComparison.strict :")
    generated("MergedTensorComparison", "module\n" + strict + """
public def TensorComparison.remaining : Prop :=
  ∀ C : ℕ, 16 ≤ C → ∃ n : ℕ, 0 < n ∧ ¬ OMA.FourSiteRanks.Test 4 C n
public theorem TensorComparison.nonTree (h : TensorComparison.remaining) :
    OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1.H1 :=
  OMA.GreenSupport.four_point_of_signed_real_failure (OMA.GreenSupport.remaining_iff_signed_real.mp h)
#print axioms TensorComparison.nonTree
""", ("TensorComparison.nonTree",))
    check(here, Path("SunflowerFourSiteObstruction.lean"), (
        "SunflowerAdapter.fresh_anchor_from_tensor_failure", "SunflowerAdapter.desk_from_tensor_failure",
    ))

    check_swap_cases(here, check)


def check_swap_cases(here, check):
    # These modules use the exact private helper definitions in @ellisjr's proof.
    # Lean qualifies their axiom reports with the enclosing module's private name.
    for module, names in {
        "SunflowerSwapEquality": ("SunflowerSwap.cover_overlap", "SunflowerSwap.step_defect_one",
                                  "SunflowerSwap.balanced_defects", "SunflowerSwap.defect_one_alternatives"),
        "SunflowerSwapXor": ("SunflowerXor.balanced", "SunflowerXor.no_sixteen",
                             "SunflowerXor.no_xor_split_sixteen", "SunflowerXor.eight_split",
                             "SunflowerXor.eight_without_incident_peak"),
        "SunflowerSwapSupport": ("SunflowerSwap.supported_sixteen",),
    }.items():
        check(here, Path(module + ".lean"), tuple(f"_private.{module}.0.{name}" for name in names))
    check(here, Path("SunflowerMixedWord.lean"), (
        "SunflowerMixed.word_entry", "SunflowerMixed.joint_rank", "SunflowerMixed.saturated_columns",
        "SunflowerMixed.incompatible_slices",
    ))
