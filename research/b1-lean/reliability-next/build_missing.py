"""Build the requested missing Mathlib modules from the pinned local source."""
import os
import re
import subprocess
import sys
from pathlib import Path

mathlib, lean, build = map(Path, sys.argv[1:4])
search_dirs = [Path(p) for p in os.environ["LEAN_PATH"].split(os.pathsep)]
visiting = set()
complete = set()

# Lean uses the first package root on LEAN_PATH for all of Mathlib.
if any(not any((root / (name.replace(".", "/") + ".olean")).exists()
               for root in search_dirs) for name in sys.argv[4:]):
    cached = mathlib / ".lake/build/lib/lean"
    for folder, directories, files in os.walk(cached / "Mathlib"):
        source_dir = Path(folder)
        target_dir = build / source_dir.relative_to(cached)
        target_dir.mkdir(parents=True, exist_ok=True)
        for file in files:
            target = target_dir / file
            if not target.exists():
                target.symlink_to(source_dir / file)


def ensure_module(name):
    if name in complete:
        return
    object_file = Path(name.replace(".", "/") + ".olean")
    if any((root / object_file).is_file() for root in search_dirs):
        complete.add(name)
        return
    source = mathlib / object_file.with_suffix(".lean")
    if name in visiting or not source.is_file():
        raise RuntimeError(f"Cannot resolve {name}")
    visiting.add(name)
    for dep in re.findall(r"^(?:public |private )?import\s+(\S+)", source.read_text(), re.M):
        ensure_module(dep)
    dest = build / object_file
    dest.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run([str(lean), f"--root={mathlib}", "-o", str(dest), str(source)], check=True)
    visiting.remove(name)
    complete.add(name)


for name in sys.argv[4:]:
    ensure_module(name)
