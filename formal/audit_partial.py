"""Audit newly built independent modules when the full aggregate build fails.

The main build remains mandatory and failing. This produces separate, scoped
evidence only for the successful modules at the current checkout.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

rows = json.loads(Path("formal/theorems.json").read_text())
build_log = Path("lean-build.log")
if not build_log.exists():
    print("No build log; no partial evidence")
    raise SystemExit(0)
built = set(re.findall(r"\bBuilt Erdos708\.(\w+)\b", build_log.read_text()))
declared = set()
for path in Path("Erdos708").glob("*.lean"):
    source = path.read_text()
    if re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe)\b", source):
        raise SystemExit(f"Untrusted declaration or placeholder in {path}")
    ns = re.search(r"^namespace (\w+)", source, re.M)[1]
    declared.update(ns + "." + n for n in re.findall(r"^theorem (\w+)", source, re.M))
if {r["id"] for r in rows} != declared or len(rows) != len(declared):
    raise SystemExit("Local declarations differ from the theorem register")
selected = [r for r in rows if r["status"] != "FORMALLY VERIFIED"
            and Path(r["lean_file"]).stem in built]
if not selected:
    print("No newly built declarations to audit")
    raise SystemExit(0)
for row in selected:
    if row["statement"] not in Path(row["lean_file"]).read_text():
        raise SystemExit(f"Stale statement for {row['id']}")
imports = "".join(f"import Erdos708.{m}\n" for m in
                  sorted({Path(r["lean_file"]).stem for r in selected}))

def lean(query):
    with tempfile.NamedTemporaryFile(mode="w", suffix=".lean") as f:
        f.write(query)
        f.flush()
        return subprocess.check_output(["lake", "env", "lean", f.name], text=True)

log = lean(imports + "".join("#print axioms " + r["id"] + "\n" for r in selected))
print(log)
allowed = {"Classical.choice", "propext", "Quot.sound"}
for row in selected:
    m = re.search("^'" + re.escape(row["id"]) +
                  r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", log, re.M)
    if not m:
        raise SystemExit(f"Missing audit for {row['id']}")
    # Lean can wrap longer axiom lists across multiple output lines.
    axioms = [name.strip() for name in m[1].split(",")] if m[1] else []
    if set(axioms) - allowed:
        raise SystemExit(f"Unexpected axioms for {row['id']}: {axioms}")
    row.update(status="FORMALLY VERIFIED", axioms=axioms)
graph_source = Path("formal/Dependencies.lean").read_text()
graph_log = lean(imports + graph_source.removeprefix("import Erdos708\n"))
graph = dict(json.loads(line) for line in graph_log.splitlines())
if any(r["id"] not in graph for r in selected):
    raise SystemExit("Missing local declaration in dependency graph")
sha = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
run = os.environ.get("GITHUB_RUN_ID")
Path("formal-partial-evidence.json").write_text(json.dumps(dict(
    scope="successful independent modules only; aggregate build not certified",
    commit=sha, ci_run=f"https://github.com/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{run}" if run else None,
    theorems=selected, local_dependencies=graph), ensure_ascii=False, indent=2) + "\n")
print(f"Partial kernel and dependency audit passed for {len(selected)} new declarations")
