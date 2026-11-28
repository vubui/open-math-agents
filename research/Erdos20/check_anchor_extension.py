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


def replay(here, build, check, released, sources):
    ports = {}
    for tag, expected in blobs.items():
        raw = (sources / (tag + ".source")).read_bytes()
        if hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() != expected:
            raise SystemExit(f"unexpected geometry proof blob for {tag}")
        ports[tag] = raw.decode()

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
