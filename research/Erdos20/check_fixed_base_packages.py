"""Replay the two external package branches imported by OpenAI's fixed-base proof."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if len(sys.argv) != 5:
    raise SystemExit(
        "usage: check_fixed_base_packages.py PATCHED_LEMMATA_ROOT PATCHED_FIXEDPOINT_ROOT "
        "PR4572_SOURCE MATHLIB_434_EXTERIOR_BASIC"
    )
lemmata, fixedpoint, port, exterior = map(Path, sys.argv[1:])
repo = Path(__file__).resolve().parents[2]
audit = Path(__file__).with_name("SunflowerPackageAudit.lean")
env = dict(os.environ)
env["PATH"] = str(repo / ".oma/lean-4.33.1-darwin_aarch64/bin") + os.pathsep + env["PATH"]
checker = repo / ".oma/formal-conjectures"
if not subprocess.check_output(["lean", "--version"], env=env, text=True).startswith("Lean (version 4.33.1,"):
    raise SystemExit("expected the desk Lean pin")
pin = subprocess.check_output(["git", "-C", checker / ".lake/packages/mathlib", "rev-parse", "HEAD"], text=True)
if pin.strip() != "0df444a360eaa60ab8c11dca51a86af692955474":
    raise SystemExit("expected the desk Mathlib pin")
lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=checker, env=env, text=True).strip()


def pinned_blob(path, expected):
    data = path.read_bytes()
    if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != expected:
        raise SystemExit(f"unexpected Git blob: {path}")
    return data.decode()


# The three conditional-expression lemmas are TheWaler's port of OpenAI's sources.
port_source = pinned_blob(port, "292028e9cbf3218e8404bb7c5d60216930800a3b")
compat = port_source.split("-- ===== module OAI.Compat =====", 1)[1].split("-- ===== module", 1)[0]
# Reuse the two exterior-algebra proofs from the release's Mathlib revision.
ext_source = pinned_blob(exterior, "e2a814c043d81108cb7adeb5d8f4c9e6f0d91d22")
anticomm = ext_source.split("section anticomm\n", 1)[1].split("end anticomm", 1)[0]
imports = re.compile(r"^(?:public )?import ((?:Lemmata|FixedPointTheorems)\.[.\w]+)$", re.M)
sources = {}


def visit(name):
    if name in sources:
        return
    root = lemmata / "lean" if name.startswith("Lemmata.") else fixedpoint
    source = (root / (name.replace(".", "/") + ".lean")).read_text()
    for dependency in imports.findall(source):
        visit(dependency)
    sources[name] = source


for name in imports.findall(audit.read_text()):
    visit(name)
digest = hashlib.sha256()
for name, source in sorted(sources.items()):
    digest.update(name.encode() + b"\0" + source.encode() + b"\0")
if digest.hexdigest() != "f7f6c04709bbf683be0baff8db8bf51bbefc7f3947abdb6f4e22faf1793a8eba":
    raise SystemExit("expected the 42 package sources with the November 24 release patches applied")

with tempfile.TemporaryDirectory(prefix="sunflower-packages-") as tmp:
    build = Path(tmp)
    env["LEAN_PATH"] = tmp + os.pathsep + lean_path

    def compile_module(name, source):
        file = build / (name.replace(".", "/") + ".lean")
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(source)
        subprocess.run(["lean", "-j1", "-R", build, "-o", file.with_suffix(".olean"), file],
                       env=env, cwd=checker, check=True)

    compile_module("DeskCompat", "module\npublic import Mathlib.Init\n@[expose] public section\n" + compat)
    compile_module("DeskFock", """module
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.Data.List.Sort
@[expose] public section
namespace ExteriorAlgebra
variable (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
""" + anticomm + """
end ExteriorAlgebra
theorem List.sortedLT_append {α : Type*} [LinearOrder α] {l m : List α} :
    (l ++ m).SortedLT ↔ l.SortedLT ∧ m.SortedLT ∧ ∀ a ∈ l, ∀ b ∈ m, a < b := by
  simp only [List.sortedLT_iff_pairwise, List.pairwise_append]
""")
    for name, source in sources.items():
        if name.startswith("Lemmata."):
            additions = "public import DeskCompat\n"
            if name in {"Lemmata.FockCircuits.KernelCoevaluation", "Lemmata.FockCircuits.Matching"}:
                additions += "public import DeskFock\n"
            source = source.replace("module\n", "module\n" + additions, 1)
            source = source.replace("List.sortedLT_nil", "List.sortedLT_iff_pairwise")
            source = re.sub(r"(?m)^( *)(induction [^\n]+ using TensorProduct\.)inductionOn with$",
                            r"\1\2induction_on with\n\1| zero => simp", source)
        compile_module(name, source)
    subprocess.run(["lean", "-j1", audit.resolve()], env=env, cwd=checker, check=True)
