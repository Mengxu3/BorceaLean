#!/usr/bin/env python3
"""Create or verify SHA256SUMS for the distribution, with stable relative paths."""
from pathlib import Path
from hashlib import sha256
import argparse
import sys

root = Path(__file__).resolve().parents[1]
manifest = root / "SHA256SUMS"
top = [".gitignore", ".gitattributes", "lean-toolchain", "lakefile.lean",
       "lake-manifest.json", "README.md", "Borcea.lean", "VerifyAll.lean",
       "VerifyManuscript.lean", "VerifyMainDefinitions.lean"]
patterns = ["Borcea/*.lean", "scripts/*.py", "docs/*.md", ".github/workflows/*.yml",
            "manuscript/*.tex", "manuscript/*.pdf", "manuscript/*.md",
            "verification/*.log", "verification/*.md", "verification/*.txt"]
def entries():
    files = {root/f for f in top}
    for pattern in patterns:
        files.update(root.glob(pattern))
    return {p.relative_to(root).as_posix():sha256(p.read_bytes()).hexdigest() for p in sorted(files)}

def check():
    now = entries()
    recorded = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        value,name = line.split("  ",1)
        if name in recorded:
            raise SystemExit("Duplicate hash entry "+name)
        recorded[name] = value
    bad = sorted(p for p in now.keys()|recorded.keys() if now.get(p)!=recorded.get(p))
    if bad:
        raise SystemExit("Changed, missing or unlisted files\n"+"\n".join(bad))
    print(f"PASS — SHA-256 hashes for {len(now)} files")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    if parser.parse_args().check:
        check()
    else:
        content = "".join(f"{h}  {p}\n" for p,h in entries().items())
        manifest.write_bytes(content.encode("utf-8"))
        check()
