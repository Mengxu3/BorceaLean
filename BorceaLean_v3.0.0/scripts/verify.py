"""Check all source digests. With Lean available, rebuild and audit the full project."""
import argparse
import concurrent.futures as futures
from contextlib import nullcontext
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_dependencies import graph
from update_checksums import check as verify_checksums

root = Path(__file__).resolve().parents[1]
os.chdir(root)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--manifest", action="store_true", help="only check the hashes and import graph")
parser.add_argument("--jobs", type=int, default=1, help="number of Lean processes")
parser.add_argument("--threads", type=int, default=1, help="threads in each Lean process")
parser.add_argument("--resume", type=Path, metavar="DIR",
                    help="keep verified modules in a private local directory and resume after interruption")
args = parser.parse_args()
if min(args.jobs, args.threads) < 1:
    parser.error("positive process and thread counts are required")
verify_checksums()
paths,deps,order = graph()
modules = {m:p.relative_to(root) for m,p in paths.items()}
print(f"PASS — checked project imports for {len(order)} Lean modules", flush=True)
if args.manifest:
    raise SystemExit(0)

# Prioritize long chains while running independent certificate modules in parallel.
children = {m: [] for m in modules}
for name, imports in deps.items():
    for dep in imports:
        children[dep].append(name)
height = {}
for m in reversed(order):
    height[m] = 1 + max((height[n] for n in children[m]), default=0)

# A clean build is the default. Only a user-selected cache is reusable.
version = subprocess.check_output(["lean", "--version"])
print(version.decode().strip(), flush=True)
tag = hashlib.sha256(version + Path("SHA256SUMS").read_bytes()).hexdigest()
if args.resume:
    folder = args.resume.resolve() / tag
    folder.mkdir(parents=True, exist_ok=True)
    context = nullcontext(str(folder))
else:
    context = tempfile.TemporaryDirectory(prefix="borcea-")
with context as tmp:
    env = os.environ.copy()
    entries = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep)
               if p and not (Path(p)/"Borcea").exists()]
    env["LEAN_PATH"] = os.pathsep.join([tmp, *entries])
    env.pop("LEAN_SRC_PATH", None)
    lean = ["lean", "-s65536", "-j" + str(args.threads), "-DElab.async=false"]
    def check(name):
        path = modules[name]
        target = Path(tmp) / path.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        marker = target.with_suffix(".verified")
        if args.resume:
            if marker.is_file() and target.is_file():
                if marker.read_text() == hashlib.sha256(target.read_bytes()).hexdigest():
                    return
            marker.unlink(missing_ok=True)
        subprocess.run(lean + ["-o", str(target), str(path)], check=True, env=env)
        if args.resume:
            marker.write_text(hashlib.sha256(target.read_bytes()).hexdigest())
    pending = set(modules)
    done = set()
    running = {}
    with futures.ThreadPoolExecutor(args.jobs) as ex:
        while pending or running:
            ready = sorted((m for m in pending if deps[m] <= done),
                           key=lambda m: (-height[m], -len(children[m]), m))
            for name in ready[:args.jobs - len(running)]:
                pending.remove(name)
                print(f"[{len(order)-len(pending)}/{len(order)}] {name}", flush=True)
                running[ex.submit(check, name)] = name
            for job in futures.wait(running, return_when=futures.FIRST_COMPLETED).done:
                job.result()
                done.add(running.pop(job))
    for audit in ["VerifyMainDefinitions.lean", "VerifyManuscript.lean", "VerifyAll.lean"]:
        subprocess.run(lean + [audit], check=True, env=env)
print("PASS source build and axiom audit for the all-degree theorem")
