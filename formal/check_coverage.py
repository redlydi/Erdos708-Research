"""Check result-level evidence and render the English report index."""

from collections import Counter
import json
from pathlib import Path
import sys

STATUSES = {"FORMALLY VERIFIED", "CONDITIONALLY VERIFIED", "PARTIALLY VERIFIED",
            "PROOF GAP", "UNVERIFIED", "OPEN"}


def load(name):
    return json.loads(Path(name).read_text())


def check(rows, declarations):
    ids = set()
    for row in rows:
        name = row["id"]
        status = row["status"]
        if name in ids or status not in STATUSES:
            raise ValueError(f"Invalid ID or status for {name}")
        ids.add(name)
        if not Path(row["source"]).is_file():
            raise ValueError(f"Missing original source for {name}")
        if status.endswith(" VERIFIED") and not row["declarations"]:
            raise ValueError(f"No proof reference for {name}")
        if status != "FORMALLY VERIFIED" and not row["limitations"].strip():
            raise ValueError(f"Missing limitation for {name}")
        for ref in row["declarations"]:
            proof = declarations[ref]
            if proof["status"] != "FORMALLY VERIFIED" or not proof["commit"] or not proof["ci_run"]:
                raise ValueError(f"No confirmed evidence for {ref}")
    expected = {str(p) for p in Path("reports").glob("*/*") if p.suffix in {".md", ".pdf"}}
    if expected != {row["source"] for row in rows}:
        raise ValueError("Report set differs from the coverage index")


def render(rows, declarations):
    counts = Counter(r["status"] for r in rows)
    lines = ["# Verification by report", "",
             "Each row covers the named result or group only. Shared lemmas appear under more than one report. "
             "The counts describe rows, not independent theorems. Open questions outside these reports are tracked in the [target register](../formal/targets.json).",
             "", "A proof link on a partial row covers only a component. A conditional row links a checked implication and lists the inputs still required for the application. "
             "An unverified row makes no judgment about the written proof.", "",
             " · ".join(f"{n} {s.lower()}" for s, n in sorted(counts.items())), ""]
    group = None
    for row in rows:
        source = Path(row["source"])
        if source.parent.name != group:
            group = source.parent.name
            lines.extend([f"## {group}", "", "| Report and location | Result | Status | Proofs and limits |",
                          "|---|---|---|---|"])
        links = []
        for name in row["declarations"]:
            file = declarations[name]["lean_file"]
            link = f"[{Path(file).stem}](../{file})"
            if link not in links:
                links.append(link)
        text = " ".join(links + [row["limitations"]]).strip()
        title = source.stem.removeprefix("erdos708-").replace("-", " ")
        lines.append(f"| [{title}](../{source}) {row['location']} | {row['result']} | {row['status']} | {text} |")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    rows = load("formal/coverage.json")
    declarations = {r["id"]: r for r in load("formal/theorems.json")}
    for name, entry in declarations.items():
        if not entry["statement"] or entry["statement"] not in Path(entry["lean_file"]).read_text():
            raise ValueError(f"Stale statement for {name}")
    check(rows, declarations)
    for target in load("formal/targets.json"):
        if target["status"] not in STATUSES:
            raise ValueError(target["id"])
        for name in target.get("verified_components", []):
            if declarations[name]["status"] != "FORMALLY VERIFIED":
                raise ValueError(name)
    path = Path("docs/report-coverage.md")
    result = render(rows, declarations)
    if sys.argv[1:] == ["--write"]:
        path.write_text(result)
    elif path.read_text() != result:
        raise SystemExit("Regenerate the index with python3 formal/check_coverage.py --write")
    print(f"Checked {len(rows)} rows across {len(set(r['source'] for r in rows))} reports")
