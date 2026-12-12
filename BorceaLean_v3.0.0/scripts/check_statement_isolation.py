"""Compile the public interface from scratch, without the project or its build products."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]

def main():
    env = os.environ.copy()
    if not env.get("LEAN_PATH"):
        subprocess.run(["lake", "env", "python3", str(Path(__file__).resolve())],
                       cwd=root, check=True)
        return
    paths = []
    for entry in env["LEAN_PATH"].split(os.pathsep):
        if not entry:
            continue
        p = Path(entry).resolve()
        if p in (root, root / ".lake/build/lib/lean") or (p / "Borcea").exists():
            continue
        paths.append(str(p))
    with tempfile.TemporaryDirectory(prefix="variance-interface-") as scratch:
        d = Path(scratch)
        (d / "Borcea").mkdir()
        shutil.copyfile(root / "lean-toolchain", d / "lean-toolchain")
        env["LEAN_PATH"] = os.pathsep.join([str(d), *paths])
        env.pop("LEAN_SRC_PATH", None)
        for filename in ["Borcea/MainDefinitions.lean", "Borcea/MainStatements.lean",
                         "VerifyMainDefinitions.lean"]:
            src = Path(filename)
            shutil.copyfile(root / src, d / src)
            subprocess.run(["lean", "-j1", "-o", str(src.with_suffix(".olean")), filename],
                           cwd=d, env=env, check=True)
    print("PASS — compiled both public files with no project proof files available.")

if __name__ == "__main__":
    main()
