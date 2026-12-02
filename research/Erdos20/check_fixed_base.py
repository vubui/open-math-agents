"""Replay the conditional adapters against an openai/math checkout and PR #4572's source."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[1]
checker = repo / ".oma/formal-conjectures"
release = "3344da59991ed94f9ba711217b29c1d760badfa6"
port_blob = "292028e9cbf3218e8404bb7c5d60216930800a3b"
desk_revision = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
mathlib_revision = "0df444a360eaa60ab8c11dca51a86af692955474"
if len(sys.argv) not in (3, 4, 5):
    raise SystemExit("usage: check_fixed_base.py OPENAI_MATH_CHECKOUT PR4572_SOURCE [GEOMETRY_SOURCES [MATCHING_SOURCES]]")
authors = Path(sys.argv[1]).resolve()
port = Path(sys.argv[2]).read_bytes()
if hashlib.sha1(f"blob {len(port)}\0".encode() + port).hexdigest() != port_blob:
    raise SystemExit("expected the PR #4572 source from 5589df772152438e2b768fcd02053dc78d1bda47")

# Read the immutable release objects even when the checkout has local modifications.
def released(path):
    return subprocess.check_output(
        ["git", "-C", authors, "show", f"{release}:lean/{path}"], text=True
    )

env = dict(os.environ)
env["PATH"] = str(repo / ".oma/lean-4.33.1-darwin_aarch64/bin") + os.pathsep + env["PATH"]
for directory, revision in ((checker, desk_revision), (checker / ".lake/packages/mathlib", mathlib_revision)):
    actual = subprocess.check_output(["git", "-C", directory, "rev-parse", "HEAD"], text=True).strip()
    if actual != revision:
        raise SystemExit(f"unexpected revision {actual} in {directory}")
version = subprocess.check_output(["lean", "--version"], env=env, text=True)
if not version.startswith("Lean (version 4.33.1,"):
    raise SystemExit(f"unexpected Lean version: {version}")
lean_path = subprocess.check_output(
    ["lake", "env", "printenv", "LEAN_PATH"], env=env, cwd=checker, text=True
).strip()
with tempfile.TemporaryDirectory(prefix="sunflower-adapter-") as tmp:
    build = Path(tmp)
    env["LEAN_PATH"] = tmp + os.pathsep + lean_path

    def check(root, relative, expected_reports=()):
        obj = (build / relative).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run(
            ["lean", "-j1", "-R", root, "-o", obj, root / relative],
            cwd=checker, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        for name in expected_reports:
            report = re.search(rf"^'{re.escape(name)}' depends on axioms: \[([^\]]*)\]$", result.stdout, re.M)
            if not report or {axiom.strip() for axiom in report[1].split(",")} != {"propext", "Classical.choice", "Quot.sound"}:
                raise SystemExit(f"unexpected or missing axiom report for {name}")

    folder = Path("OAI/Combinatorics/Sunflower")
    for module in ("Basic", "ColorCount", "Rounding", "Transfer"):
        name = folder / f"{module}.lean"
        (build / name).parent.mkdir(parents=True, exist_ok=True)
        (build / name).write_text(released(name))
        check(build, name)
    check(here, Path("SunflowerAdapter.lean"), ("SunflowerAdapter.desk_of_cofinal", "SunflowerAdapter.desk_of_published"))
    check(here, Path("SunflowerWordAdapter.lean"), (
        "OAI.Combinatorics.Sunflower.fixedBase_of_wordBound", "SunflowerAdapter.desk_of_cofinal_words",
    ))

    def signature(text):
        return text.split("theorem erdosRadoSunflower ", 1)[1].split(" := by", 1)[0]

    header = signature(released(folder / "FixedBase.lean"))
    if header != signature(released("ComparatorChallenges/Sunflower.lean")):
        raise SystemExit("the solution and challenge headers differ")
    binders, body = header.split(" :\n", 1)
    generated = (
        "import SunflowerAdapter\n\n/-! Release signature check at universe zero. -/\n"
        "open scoped Classical\ndef ReleasedSignature : Prop := ∀ "
        + binders.replace("(hr :", "(_hr :") + ",\n" + body.replace("Type u", "Type")
        + "\nexample : ReleasedSignature = (∀ r, 3 ≤ r → ∃ C, 1 ≤ C ∧ SunflowerAdapter.Forces r C) := rfl\n"
        "theorem checkedReleaseAdapter : ReleasedSignature → type_of% @Erdos20.erdos_20 :=\n"
        "  SunflowerAdapter.desk_of_published\n#print axioms checkedReleaseAdapter\n"
    )
    (build / "SunflowerSignature.lean").write_text(generated)
    check(build, Path("SunflowerSignature.lean"), ("checkedReleaseAdapter",))

    # Use the word-bound portion of TheWaler's port. Supply Basic and Rounding
    # from the original release above so the port shares Transfer's declarations.
    source = port.decode().split("-- ===== module OAI.Adapter =====", 1)[0]
    source = source.replace("import OMAReductions.R_Erdos20_erdos_20_R1_H2_R1",
                            "import OAI.Combinatorics.Sunflower.Transfer")
    for module in ("Basic", "Rounding"):
        marker = f"-- ===== module OAI.Combinatorics.Sunflower.{module} ====="
        source, count = re.subn(re.escape(marker) + r".*?(?=-- ===== module )",
                                "", source, flags=re.S)
        if count != 1:
            raise SystemExit(f"expected one {module} section")
    (build / "SunflowerConditionalPort.lean").write_text(
        source + "\n#print axioms OAI.Combinatorics.Sunflower.fixedBase_words\n"
    )
    check(build, Path("SunflowerConditionalPort.lean"), ("OAI.Combinatorics.Sunflower.fixedBase_words",))
    check(here, Path("SunflowerAnchorAdapter.lean"), ("SunflowerAdapter.desk_of_cofinal_anchors",))

    if len(sys.argv) >= 4:
        from check_anchor_extension import replay
        replay(here, build, check, released, Path(sys.argv[3]), Path(sys.argv[4]) if len(sys.argv) == 5 else None)
