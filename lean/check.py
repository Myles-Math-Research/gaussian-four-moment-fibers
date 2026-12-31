"""Build, type-check fixed targets, test weaker replacements and replay.
Use a Lean 4.33.1 environment providing the pinned mathlib imports.
Option --fresh also replays Main and its imports from scratch.
"""
from pathlib import Path
import argparse, hashlib, os, re, shutil, subprocess, tempfile

here = Path(__file__).resolve().parent
names = ("Problem Model Pair Jet Target Lower Coordinates Recovery Rank Homogeneous "
         "Padding Line Chart Certificates Blocks Range Inputs Main").split()
allowed = {"propext", "Classical.choice", "Quot.sound"}
fixed = """import Main
open GFM
variable {K : Type} [Field K] [CharZero K] (n k : ℕ)
example : Conversion n K := acceptedConversion
example : GFM.Block.Claim (Fin k) K := GFM.Block.accepted
example : GFM.Cert.KernelClaim K K (Fin n) (Fin k) := GFM.Cert.accepted
example : FourMoments n k K := four_moments n k
example : TwoSolutions n K := two_solutions n
example : Acceptance (Fin k) (Vec n K) K := accepted
example : PairAcceptance n (Vec n K) K := acceptedPair n
"""
prefix = """import Main
open GFM
variable {K X I : Type} [Field K] [CharZero K] [Fintype I]
variable (L Q : (X → K) → Prop) (p : ListData I X K)
"""
bad = {
    "orbit inclusion only": """example (weak : ∀ q, Legal L Q q → Orbit p q → Same p q) :
  FiberClaim L Q p := weak""",
    "second point without exhaustion": """example
    (weak : ∃ r, Legal L Q r ∧ Same p r ∧ ¬ Relabel p r) :
  TwoClaim L Q p := weak""",
    "extra regularity of rival": """example
    (weak : ∀ q, Legal L Q q → Independent q.g → (Same p q ↔ Orbit p q)) :
  FiberClaim L Q p := weak""",
    "no distinction modulo permutations": """example
    (weak : ∃ r, Legal L Q r ∧ Same p r ∧
      ∀ q, Legal L Q q → Same p q → Relabel p q ∨ Relabel r q) :
  TwoClaim L Q p := weak""",
    "source in place of image": """example
    (weak : General (I := I) (Legal L Q) (FiberClaim L Q)) :
  OrbitTarget I L Q := weak""",
    "coordinates without injectivity": """example (n : ℕ)
    (weak : ∀ l g : Vec n K → K, LinN l ∧ QuadN g ↔
      ∃ c : Component n K, l = lin c.mean ∧ g = conditional c) :
  Conversion n K := weak""",
}

def need(condition, msg):
    if not condition:
        raise RuntimeError(msg)

def run(cmd, wd, env, code=None, negative=False):
    result = subprocess.run(cmd, input=code, text=True, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            env=env, cwd=wd)
    out = result.stdout
    if negative:
        need(result.returncode != 0 and out.count("error:") == 1 and
             "Type mismatch" in out and "weak" in out, out)
    else:
        print(out, end="", flush=True)
        need(result.returncode == 0 and "warning:" not in out and "error:" not in out, cmd)
    return out

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true")
    args = parser.parse_args()
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    version = run(["lean", "--version"], here, env)
    need("version 4.33.1," in version, "unexpected Lean version")
    deps = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix="gfm-lean-") as root:
        wd = Path(root)
        env["LEAN_PATH"] = os.pathsep.join([str(wd)] + deps)
        need(set(here.glob("*.lean")) == {here/(m+".lean") for m in names}, "module set")
        checked = set()
        for m in names:
            path = wd/(m+".lean")
            shutil.copyfile(here/path.name, path)
            text = path.read_text(encoding="utf-8")
            print(m, hashlib.sha256(path.read_bytes()).hexdigest(), flush=True)
            need(not re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b", text), m)
            for module in re.findall(r"^import +([\w.]+)", text, re.M):
                need(module.startswith("Mathlib.") or module in checked, module)
            out = run(["lean","-j1","-o",m+".olean",path.name], wd, env)
            found = re.findall(r"'(.+?)' depends on axioms: \[([^\]]*)\]", out, re.S)
            need(len(found) == text.count("#print axioms "), (m,found))
            for decl, axioms in found:
                need(set(re.split(r",\s*",axioms)) <= allowed, (decl,axioms))
            checked.add(m)
        run(["lean","-j1","--stdin"], wd, env, fixed)
        print("accepted all fixed statements", flush=True)
        for label, test in bad.items():
            run(["lean","-j1","--stdin"], wd, env, prefix+test+"\n", negative=True)
            print("rejected",label,flush=True)
        replay = env.copy()
        if os.getenv("GFM_REPLAY_SYSROOT"):
            replay["LEAN_SYSROOT"] = os.environ["GFM_REPLAY_SYSROOT"]
        for m in names:
            log = run(["leanchecker","-v",m], wd, replay)
            need("replaying "+m in log.splitlines(),m)
        if args.fresh:
            log = run(["leanchecker","-v","--fresh","Main"], wd, replay)
            need("replaying Main with --fresh" in log.splitlines(), "fresh replay")
    print("PASS",flush=True)

if __name__ == "__main__":
    main()
