"""Audit each registered local theorem against the built Lean environment."""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

rows = json.loads(Path("formal/theorems.json").read_text())
names = [row["id"] for row in rows]
declared = set()
for path in Path("Erdos708").glob("*.lean"):
    source = path.read_text()
    if re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe)\b", source):
        raise SystemExit(f"Untrusted declaration or placeholder in {path}")
    ns = re.search(r"^namespace (\w+)", source, re.M)[1]
    declared.update(ns + "." + n for n in re.findall(r"^theorem (\w+)", source, re.M))
if set(names) != declared or len(names) != len(declared):
    raise SystemExit("Local declarations differ from the theorem register")

with tempfile.NamedTemporaryFile(mode="w", suffix=".lean") as query:
    query.write("import Erdos708\n" + "".join("#print axioms " + n + "\n" for n in names))
    query.flush()
    log = subprocess.check_output(["lake", "env", "lean", query.name], text=True)
print(log)
allowed = {"Classical.choice", "propext", "Quot.sound"}
for row in rows:
    matched = re.search("^'" + re.escape(row["id"]) +
        r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", log, re.M)
    if not matched:
        raise SystemExit(f"Missing axiom report for {row['id']}")
    # Lean can wrap longer axiom lists across multiple output lines.
    axioms = [name.strip() for name in matched[1].split(",")] if matched[1] else []
    if set(axioms) - allowed:
        raise SystemExit(f"Unexpected axioms for {row['id']}: {axioms}")
    if row["status"] == "FORMALLY VERIFIED" and set(row["axioms"]) != set(axioms):
        raise SystemExit(f"Registered axiom list differs for {row['id']}")
    # The kernel checks the implication as stated. Application status is
    # assessed separately in coverage.json, including any missing inputs.
    row.update(status="FORMALLY VERIFIED", axioms=axioms)
# Record the local declaration graph, including private proof steps.
graph_log = subprocess.check_output(
    ["lake", "env", "lean", "formal/Dependencies.lean"], text=True
)
graph = dict(json.loads(line) for line in graph_log.splitlines())
for name in names:
    if name not in graph:
        raise SystemExit(f"{name} is not defined in the project modules")
sha = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
run = os.environ.get("GITHUB_RUN_ID")
Path("formal-evidence.json").write_text(json.dumps(dict(commit=sha,
    ci_run=f"https://github.com/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{run}" if run else None,
    theorems=rows, local_dependencies=graph), ensure_ascii=False, indent=2) + "\n")
