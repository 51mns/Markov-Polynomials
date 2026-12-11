"""Verify every tracked distribution file against the release manifest."""
from hashlib import sha256
from pathlib import Path

root = Path(__file__).resolve().parents[1]
manifest = root / "SHA256SUMS"
seen = set()
for line in manifest.read_text(encoding="utf-8").splitlines():
    digest, name = line.split("  ", 1)
    path = Path(name)
    if path.is_absolute() or ".." in path.parts or name in seen:
        raise SystemExit(f"Invalid manifest entry {name!r}")
    seen.add(name)
    file = root / path
    if not file.is_file() or file.is_symlink():
        raise SystemExit(f"Missing or non-regular file: {name}")
    if sha256(file.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"SHA-256 mismatch: {name}")
if not seen:
    raise SystemExit("Empty manifest")
print(f"SHA-256 verified for {len(seen)} entries.")
