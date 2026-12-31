"""Check file integrity or rebuild the Lean proofs with Python 3.11+ and lake env."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

root = Path(__file__).resolve().parent
os.chdir(root)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--hash-only", action="store_true", help="check SHA-256 without running Lean")
parser.add_argument("--final", action="store_true", help="check key results after lake build")
parser.add_argument("--new", action="store_true", help="check the seven reading modules after lake build")
parser.add_argument("--geometry", action="store_true", help="check the eleven orbit modules after lake build")
parser.add_argument("--periods", action="store_true", help="check the 15 period modules after lake build")
opts = parser.parse_args()
manifest = Path("SHA256SUMS").read_text(encoding="utf8").splitlines()
for line in manifest:
    expected, filename = line.split("  ", 1)
    if (not (root / filename).resolve().is_relative_to(root)) or hashlib.sha256(Path(filename).read_bytes()).hexdigest() != expected:
        raise SystemExit(f"Integrity check failed for {filename}")
print(f"SHA-256 verified for {len(manifest)} files.", flush=True)
if opts.hash_only:
    raise SystemExit(0)
cfg = tomllib.loads(Path("lakefile.toml").read_text(encoding="utf8"))
targets = cfg["defaultTargets"]
if targets != [v["name"] for v in cfg["lean_lib"]]:
    raise SystemExit("Inconsistent lakefile.toml targets")
if opts.new:
    targets = targets[304:311]
if opts.geometry:
    targets = cfg["defaultTargets"][311:322]
if opts.periods:
    targets = cfg["defaultTargets"][322:]
if opts.final:
    targets = ["UnboundedSpectralTheorem", "LatticeStability", "PaperOneSpectral", "ReadingConsequences", "OrbitRotation", "OrbitBridge", "OrbitInputs", "OrbitReadout", "PeriodBridge", "PeriodSynthesis", "PeriodStability", "PeriodCommutant"]
version = subprocess.check_output(["lean", "--version"], encoding="utf8").strip()
if "version 4.19.0," not in version:
    raise SystemExit("Please use Lean 4.19.0 as selected by lean-toolchain")
print(version)
n = 0
with tempfile.TemporaryDirectory(prefix="ctc-lean-") as tmp:
    env = os.environ.copy()
    env["LEAN_PATH"] = tmp + os.pathsep + env.get("LEAN_PATH", "")
    for mod in targets:
        filename = mod + ".lean"
        run = subprocess.run(["lean", "-j", "3", "-DwarningAsError=true",
                              "-o", str(Path(tmp) / (mod + ".olean")), filename],
                             env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8")
        reports = [s for s in run.stdout.splitlines() if "depends on axioms:" in s]
        count = len(re.findall(r"^#print axioms ", Path(filename).read_text(encoding="utf-8-sig"), re.M))
        if (run.returncode or not count or len(reports) != count or
                any(not s.endswith("[propext, Classical.choice, Quot.sound]") for s in reports)):
            print(run.stdout)
            raise SystemExit(f"Compilation or dependency check failed for {filename}")
        print(f"{filename}   OK   {count} dependency reports", flush=True)
        n += count
print(f"Verified {len(targets)} modules and {n} dependency reports.")
