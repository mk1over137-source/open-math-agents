"""Check the standalone proof inside the pinned Lean project with lake env python3."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "physics" / "proofs" / "sharp-quantum-bell-setting-bound.lean"
THEOREM = "OMA.Physics.sharp_quantum_bell_setting_bound.main"
FC_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
OPTIONS = ["-j4", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]

def check_revision(path, expected, name):
    actual = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
    if actual != expected:
        raise SystemExit(f"Unexpected {name} revision {actual}. Expected {expected}.")
    print(name, actual, flush=True)

def main():
    check_revision(".", FC_COMMIT, "formal-conjectures")
    check_revision(".lake/packages/mathlib", MATHLIB_COMMIT, "Mathlib")
    subprocess.run(["lean", "--version"], check=True)
    data = SOURCE.read_bytes()
    print("Proof SHA-256", hashlib.sha256(data).hexdigest(), flush=True)
    if re.search(rb"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b|^\s*#eval\b", data, re.M):
        raise SystemExit("Unexpected declaration or placeholder. Inspect the proof source.")
    with tempfile.TemporaryDirectory(prefix="bell-check-") as raw:
        directory = Path(raw)
        lean = directory / "BellSharp.lean"
        lean.write_bytes(data)
        env = dict(os.environ)
        env["LEAN_PATH"] = str(directory) + os.pathsep + env["LEAN_PATH"]
        subprocess.run(["lean", *OPTIONS, "-R", raw, "-o", str(lean.with_suffix(".olean")),
                        str(lean)], check=True, env=env)
        print("Standalone proof compiled with warnings treated as errors.", flush=True)
        audit = directory / "BellAudit.lean"
        audit.write_text(f"import BellSharp\n#check {THEOREM}\n#print axioms {THEOREM}\n")
        output = subprocess.check_output(["lean", *OPTIONS, "-R", raw, str(audit)], env=env, text=True)
        print(output, end="", flush=True)
        match = re.search(re.escape("'" + THEOREM + "' depends on axioms: ") + r"\[([^\]]*)\]", output)
        if not match or set(match.group(1).split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit("Unexpected axiom audit.")
        subprocess.run(["leanchecker", "-v", "BellSharp"], env=env, check=True)
        print("Lean kernel replay of the proof module passed.", flush=True)
    print("Running the separate finite examples.", flush=True)
    subprocess.run(["python3", "-I", str(HERE / "check_bell.py")], check=True)

if __name__ == "__main__":
    main()
