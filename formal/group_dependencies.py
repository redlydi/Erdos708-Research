"""Join coverage obligations to the actual local dependency graph produced by the Lean audit."""
import json
from pathlib import Path

evidence = json.loads(Path("formal-evidence.json").read_text())
coverage = json.loads(Path("formal/coverage.json").read_text())
local = evidence["local_dependencies"]

def reachable(roots):
    seen, pending = set(), list(roots)
    while pending:
        n = pending.pop()
        if n in seen:
            continue
        seen.add(n)
        pending.extend(local.get(n, []))
    return sorted(seen)

groups = []
for row in coverage:
    if row["status"] in ("FORMALLY VERIFIED", "OPEN"):
        continue
    roots = row["declarations"]
    missing = [r for r in roots if r not in local]
    if missing:
        raise ValueError(f"Missing local proof graph roots for {row['id']}: {missing}")
    groups.append(dict(id=row["id"], status=row["status"], roots=roots,
                       local_transitive_dependencies=reachable(roots),
                       remaining=row["limitations"]))
Path("formal-group-dependencies.json").write_text(json.dumps(
    dict(commit=evidence["commit"], ci_run=evidence["ci_run"], groups=groups),
    ensure_ascii=False, indent=2) + "\n")
