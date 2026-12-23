"""Check the Lean sources and the committed inventory without network access."""
import csv
import hashlib
import json
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def main():
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.35.0", "Unexpected Lean version")
    package = tomllib.loads(read("lakefile.toml"))
    lock = json.loads(read("lake-manifest.json"))
    for packages in (package["require"], lock["packages"]):
        revs = [x["rev"] for x in packages if x["name"] == "mathlib"]
        require(revs == [MATHLIB], "Unexpected Mathlib revision")

    config = json.loads(read("comparator.json"))
    require(set(config["permitted_axioms"]) == ALLOWED, "Unexpected axiom policy")
    expected = config["theorem_names"]
    require(expected and len(set(expected)) == len(expected), "Missing or duplicate targets")
    challenge = read(config["challenge_module"] + ".lean")
    solution = read(config["solution_module"] + ".lean")
    require(len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 100000,
            "Challenge exceeds the size limit")
    imports = re.findall(r"^(?:public )?import (\S+)", challenge, re.M)
    require(imports and all(m.split(".")[0] in {"Mathlib", "Std", "Init"} for m in imports),
            "Check challenge imports")
    require(len(re.findall(r"\bsorry\b", challenge)) == len(expected), "Check challenge placeholders")
    require(re.findall(r"^#print axioms (\S+)", solution, re.M) == expected, "Axiom audit out of sync")
    for decl in expected:
        name = re.escape(decl.rsplit(".", 1)[-1])
        require(re.search(r"\btheorem\s+(?:[\w.]+\.)?" + name + r"\b", challenge),
                f"Missing statement for {decl}")

    with (ROOT / "provenance/sources.tsv").open(encoding="utf-8") as file:
        inventory = {row["path"]: row["sha256"] for row in csv.DictReader(file, delimiter="\t")}
    sources = {f.relative_to(ROOT).as_posix() for f in ROOT.rglob("*.lean")
               if not any(part.startswith(".") for part in f.relative_to(ROOT).parts)}
    require(sources == set(inventory), f"Source inventory differs at {sorted(sources ^ set(inventory))}")
    for path in sorted(sources):
        raw = (ROOT / path).read_bytes()
        require(hashlib.sha256(raw).hexdigest() == inventory[path], f"Source changed at {path}")
        require(len(raw.splitlines()) <= 10000, f"Long source file {path}")
        require(re.search(rb"(?m)^module\s*$", raw), f"Missing module header in {path}")
        if path != "Challenge.lean":
            require(not re.search(rb"(?m)^(?:public )?import Challenge\b", raw),
                    f"Proof imports the challenge in {path}")
    print(f"Checked {len(sources)} Lean files and {len(expected)} comparison targets.")


if __name__ == "__main__":
    main()
