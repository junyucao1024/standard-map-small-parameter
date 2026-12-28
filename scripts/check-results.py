#!/usr/bin/env python3
"""Check the Challenge types and report the Solution axioms with ordinary Lean."""

import json
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
NAMESPACE = "SmallParameterStandardMap"


def checks(challenge, names):
    # Keep the definitions in a fresh namespace. Each missing proof is filled
    # by the corresponding Solution theorem, so Lean checks the type as written.
    start = "namespace " + NAMESPACE + "\n"
    end = "end " + NAMESPACE
    if challenge.count(start) != 1 or not challenge.rstrip().endswith(end):
        raise SystemExit("Unexpected Challenge namespace")
    body = challenge.split(start, 1)[1].rsplit(end, 1)[0]
    found = []

    def supply(match):
        name = NAMESPACE + "." + match.group(1)
        found.append(name)
        return match.group(0).removesuffix("sorry") + "exact _root_." + name

    body = re.sub(r"^theorem (\w+) :[^\n]*\n(?:(?!^theorem ).*\n)*?  sorry$",
                  supply, body, flags=re.MULTILINE)
    if sorted(names) != sorted(found) or re.search(r"\bsorry\b", body):
        raise SystemExit("Challenge declarations differ from comparator.json")
    return "\n".join([
        "import Solution",
        "namespace StatementCheck",
        body,
        "end StatementCheck",
        *("#print axioms " + name for name in names),
    ]) + "\n"


def main():
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    names = config["theorem_names"]
    challenge = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    source = checks(challenge, names)
    proc = subprocess.run(
        ["lake", "env", "lean", "-DautoImplicit=false", "--stdin"],
        cwd=ROOT, input=source, text=True, stdout=subprocess.PIPE,
    )
    print(proc.stdout, end="")
    if proc.returncode:
        return proc.returncode

    permitted = set(config["permitted_axioms"])
    for name in names:
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]",
                          proc.stdout)
        if not match:
            raise SystemExit("Missing axiom report for " + name)
        extra = {a.strip() for a in match.group(1).split(",")} - permitted
        if extra:
            raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
    print(f"Lean checked all {len(names)} statements and their axiom lists.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
