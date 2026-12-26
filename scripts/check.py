#!/usr/bin/env python3
"""Local repository audit for the standalone FCI Lean 4 project (Python 3.11+).

This inspects the extracted sources, including unreferenced modules, checks
canonical license and metadata consistency, and verifies the recorded input
manifest. It is separate from the Lean constant-map audit and from Palomar's
own checks.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parent.parent
TOOLCHAIN = "leanprover/lean4:v4.36.0"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
LICENSE_SHA256 = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
WITNESS_SHA256 = "88557d98b19ef8dc92dc3ab32cba0abffc314ebae909450548ddb4515b7bb830"
BOSON_WITNESS_SHA256 = "a5ac657fb84d60b9c05c10ec4b1f6b9820cc4f7de370ed3e158706ee76e8bb09"
CHECKER = "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de"
ARCHIVE = "21f6c1950765a2fcfd34d9925904fe0032f85ca0601df147037b38b3fe0a1ce6"
PIN = "e6254aed82dfc3bace3b4a7109c2c29a1cca56e8"
MANIFEST_PATH = ROOT / "docs" / "verification" / "sources.sha256"

TABLES = {
    "checker-revisions.json": "ec6dd967f0c48435dbf2f5ae7d84920f21051751250f0169c9e6f925f5cddfe1",
    "toolchains.json": "81732acc24d0c61c2d8e3dd59cd71152633d4a91d0b26c5b10a63bf335fc3ce1",
    "verso-toolchains.json": "1976b8dc7cd357fba6d7d316175f3f5109edb0bfb5a19367b2d6d11de9fb3798",
    "execution-profiles.json": "445857509658639c56c62bd605cb2a423a38cc68e9a36339af965b74cf30a434",
    "taxonomies/arxiv-categories.json": "3b339cf140a914c50bab39b1c44df2437ce3984bd09bb2150fcb0edd60eda776",
    "taxonomies/msc2020-codes.json": "b4de69f1f562da01e0f4580cecc0ab36098f5297bb7cdd669c8ec3b0d3606060",
}

PROOF_SUPPORT_INPUTS = {
    "lean-toolchain",
    "lake-manifest.json",
    "lakefile.toml",
    "comparator.json",
    "inputs/witness.json",
    "inputs/boson_witness.json",
    "scripts/generate.py",
    "scripts/four.py",
    "scripts/bose.py",
}

EXTRA_MANIFEST_INPUTS = {
    "LICENSE",
    "CITATION.cff",
    "formalization.yaml",
    ".github/workflows/palomar-preflight.yml",
    "scripts/check.py",
    "scripts/verify.sh",
    "scripts/compare.sh",
    "scripts/interface.sh",
    "scripts/cache.sh",
    "scripts/policy.sh",
    "scripts/prepare-checker.sh",
    "scripts/render.sh",
    "scripts/verso_setup.py",
}


def need(ok: bool, msg: str) -> None:
    if not ok:
        raise ValueError(msg)


def digest(path: Path) -> str:
    h = sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def no_duplicates(pairs: list[tuple[str, object]]) -> dict[str, object]:
    data: dict[str, object] = {}
    for k, v in pairs:
        need(k not in data, f"duplicate key {k}")
        data[k] = v
    return data


def read_json(path: Path) -> dict:
    return json.loads(path.read_bytes(), object_pairs_hook=no_duplicates)


def snapshot():
    for path in sorted(ROOT.iterdir()):
        if path.name in (".git", ".lake"):
            continue
        yield path
        if not path.is_symlink() and path.is_dir():
            yield from sorted(path.rglob("*"))


def check_author_entry(entry: object, label: str) -> None:
    if isinstance(entry, str):
        need(bool(entry.strip()), f"empty {label} string")
        return
    need(isinstance(entry, dict), f"invalid {label} entry")
    need(isinstance(entry.get("name"), str) and bool(entry["name"].strip()), f"missing name in {label}")
    if "orcid" in entry:
        need(bool(re.fullmatch(r"\d{4}-\d{4}-\d{4}-\d{3}[\dX]", str(entry["orcid"]))), "bad orcid format")


def sources() -> tuple[int, dict[str, str]]:
    size = count = slots = file_count = 0
    longest = (0, "")
    combined = sha256()
    lean_hash = sha256()
    proofs = sha256()
    manifest_rows: dict[str, str] = {}

    for p in snapshot():
        name = p.relative_to(ROOT).as_posix()
        need(not p.is_symlink(), f"symlink in checkout {name}")
        if p.is_dir():
            need(p.name not in (".git", ".lake", "__pycache__"), f"nested build or repository {name}")
            continue
        need(p.is_file(), f"special file {name}")
        file_count += 1
        size += p.stat().st_size
        need(size <= 500 * 1024 ** 2, "checkout over 500 MiB")
        d = digest(p)
        data = (d + "  " + name + "\n").encode()
        combined.update(data)
        if p.suffix == ".lean":
            lean_hash.update(data)
        if p.suffix == ".lean" or name in PROOF_SUPPORT_INPUTS:
            proofs.update(data)
        if p.suffix == ".lean" or name in PROOF_SUPPORT_INPUTS or name in EXTRA_MANIFEST_INPUTS:
            manifest_rows[name] = d
        if p.suffix != ".lean":
            continue
        count += 1
        raw = p.read_bytes()
        lines = raw.count(b"\n") + int(bool(raw) and not raw.endswith(b"\n"))
        longest = max(longest, (lines, name))
        need(lines <= 10000, f"too many lines {name}")
        text = raw.decode()
        need(text.splitlines()[0].strip() == "module", f"module header {name}")
        if name == "Challenge.lean":
            need(lines <= 1000 and len(raw) <= 100 * 1024, "challenge cap")
            print(f"Challenge {lines} lines, {len(raw)} bytes")
        if name.startswith("scripts/"):
            continue
        for mod in re.findall(r"(?m)^(?:public )?import (\S+)", text):
            need(
                mod.startswith("Mathlib.")
                or (name == "Axioms.lean" and mod == "Solution")
                or (
                    name != "Challenge.lean"
                    and mod.startswith("FCI.")
                    and ROOT.joinpath(*mod.split(".")).with_suffix(".lean").is_file()
                ),
                f"unexpected import {mod} in {name}",
            )
        bans = r"\b(?:sorryAx|axiom|native_decide|ofReduceBool|implemented_by)\b|^\s*admit\b"
        need(not re.search(bans, text, flags=re.M), f"forbidden proof token in {name}")
        found = len(re.findall(r"\bsorry\b", text))
        if name == "Challenge.lean":
            need(found == len(re.findall(r"(?m)^  sorry$", text)), "unexpected hole placement")
            slots = found
        else:
            need(found == 0, f"hole in {name}")

    inputs_hash = sha256()
    for name in sorted(manifest_rows):
        inputs_hash.update((manifest_rows[name] + "  " + name + "\n").encode())

    print(f"regular source payload {size} bytes, {file_count} files, {count} Lean files, longest {longest}")
    print("all paths+hashes", combined.hexdigest())
    print("Lean SHA256", lean_hash.hexdigest())
    print("proof inputs", proofs.hexdigest())
    print("Inputs SHA256", inputs_hash.hexdigest())
    return slots, manifest_rows


def check(slots: int) -> dict:
    c = read_json(ROOT / "comparator.json")
    need(set(c) == {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"},
         "unexpected comparator fields")
    need(c["challenge_module"] == "Challenge" and c["solution_module"] == "Solution", "module names")
    n = c["theorem_names"]
    need(bool(slots) and slots == len(n) == len(set(n)) and c["permitted_axioms"] == AXIOMS,
         "comparator targets/axioms")
    need(re.findall(r"(?m)^#print axioms (\S+)$", (ROOT / "Axioms.lean").read_text()) == n,
         "missing #print axioms")
    for name in ("README.md", "LICENSE", "CITATION.cff", "Challenge.lean", "Solution.lean"):
        need((ROOT / name).stat().st_size > 0, name)
    need(digest(ROOT / "LICENSE") == LICENSE_SHA256, "Apache-2.0 text changed")
    need(digest(ROOT / "inputs/witness.json") == WITNESS_SHA256, "contact input")
    need(digest(ROOT / "inputs/boson_witness.json") == BOSON_WITNESS_SHA256, "boson input")
    m = read_json(ROOT / "formalization.yaml")  # JSON is a YAML 1.2 subset
    need(m["version"] == "v0.4", "metadata version")
    p = m["project"]
    need(0 < len(p["name"]) <= 300 and 0 < len(p["description"]) <= 10000, "title/abstract")
    need(p["license"] == "Apache-2.0", "license")
    for label in ("authors", "responsible_maintainers"):
        need(isinstance(p[label], list) and bool(p[label]), label)
        for entry in p[label]:
            check_author_entry(entry, label)
    for kind in ("arxiv", "msc2020"):
        codes = m["classification"][kind]
        need(1 <= len(codes) <= 8 and len(set(codes)) == len(codes), kind)
    need(bool(m["review"]["status"]) and bool(m["automation"]["methods"]) and all(
        item["method"] for item in m["automation"]["methods"]), "production")
    srcs = m["sources"]
    need(isinstance(srcs, list) and bool(srcs), "sources")
    need(
        any(x.get("type") == "original-proof" or x.get("relationship") == "formalizes" for x in srcs),
        "missing primary provenance source",
    )
    for x in srcs:
        need(bool(x.get("title")), "source title")
        need(x.get("type") in ("original-proof", "paper", "book", "preprint", "other"), "source type")
        need(x.get("relationship") in ("formalizes", "adapts", "background", "other"), "source relationship")
    st = m["status"]
    need(st["axioms"] == AXIOMS and st["sorry_count"] == st["sorry_in_definitions"] == 0,
         "reported status")
    need(m["alignment"]["targets"] == [e["declaration"] for e in st["main_results"]] == n,
         "metadata declarations")
    for e in st["main_results"]:
        path = (ROOT / e["file"]).resolve()
        need(path.is_relative_to(ROOT) and path.suffix == ".lean" and path.name != "Challenge.lean",
             "solution path")
        short = re.escape(e["declaration"].split(".")[-1])
        need(bool(re.search(r"(?m)^theorem " + short + r"\b", path.read_text())),
             f"missing {short} in {path}")
        need(e["comparator_config"] == "comparator.json" and not e["literature_dependencies"]
             and e["axioms"] == AXIOMS and e["sorry_count"] == 0, short)
    print(f"{len(n)} targets, metadata, license, provenance and contact inputs OK")
    return m


def check_manifest(manifest_rows: dict[str, str], write: bool) -> None:
    expected_text = "".join(f"{manifest_rows[name]}  {name}\n" for name in sorted(manifest_rows))
    if write:
        MANIFEST_PATH.parent.mkdir(parents=True, exist_ok=True)
        MANIFEST_PATH.write_text(expected_text, encoding="utf-8")
        print(f"Wrote manifest {MANIFEST_PATH.relative_to(ROOT)} ({len(manifest_rows)} entries)")
        return
    need(MANIFEST_PATH.is_file(), f"missing manifest {MANIFEST_PATH.relative_to(ROOT)}")
    actual_text = MANIFEST_PATH.read_text(encoding="utf-8")
    need(actual_text == expected_text, "manifest mismatch against docs/verification/sources.sha256")
    print(f"Manifest OK ({len(manifest_rows)} entries match docs/verification/sources.sha256)")


def pins(installed: bool) -> None:
    need((ROOT / "lean-toolchain").read_text().strip() == TOOLCHAIN, "Lean version")
    lake = tomllib.loads((ROOT / "lakefile.toml").read_text())
    need(lake["require"] == [{"name": "mathlib", "scope": "leanprover-community", "rev": "v4.36.0"}],
         "lakefile dependencies")
    manifest = read_json(ROOT / "lake-manifest.json")
    packages = manifest["packages"]
    need(len(packages) == len({item["name"] for item in packages}), "duplicate package")
    need(manifest["packagesDir"] == ".lake/packages" and
         any(item["name"] == "mathlib" and item["rev"] == MATHLIB for item in packages),
         "manifest pin")
    for p in packages:
        need(p["type"] == "git" and not p["subDir"] and bool(re.fullmatch(
             r"https://github.com/[A-Za-z0-9_-]+/[A-Za-z0-9_.-]+", p["url"])) and
             bool(re.fullmatch(r"[0-9a-f]{40}", p["rev"])) and bool(re.fullmatch(
             r"[A-Za-z0-9_-]+", p["name"])), "non-public or unpinned dependency")
        if installed:
            pkg = ROOT / ".lake/packages" / p["name"]
            rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=pkg, text=True).strip()
            need(rev == p["rev"], f"wrong revision {pkg.name}")
            subprocess.run(["git", "diff", "--quiet", "HEAD", "--"], cwd=pkg, check=True)
        print(p["name"], p["rev"])


def registry(path: Path, metadata: dict) -> None:
    for name, target in TABLES.items():
        need(digest(path / name) == target, f"unexpected snapshot for {name}")
    print("PalomarSubmission", PIN)
    table = read_json(path / "checker-revisions.json")["checkers"][TOOLCHAIN]
    print("checker", table)
    need(table["binary_sha256"]["con-ron"] == CHECKER and table["archive_sha256"] == ARCHIVE
         and table["release_tag"] == "v4.37.0-rc2" and
         table["release_commit"] == "97c12b4b3a30da846df0acb6ea9bedffa21428ea", "con-ron")
    if "CON_RON" in os.environ:
        need(digest(Path(os.environ["CON_RON"])) == CHECKER, "con-ron executable")
        print("verified binary", CHECKER)
    if "CON_RON_ARCHIVE" in os.environ:
        need(digest(Path(os.environ["CON_RON_ARCHIVE"])) == ARCHIVE, "con-ron archive")
        print("verified archive", ARCHIVE)
    for code, name in (("arxiv", "arxiv-categories"), ("msc2020", "msc2020-codes")):
        groups = read_json(path / ("taxonomies/" + name + ".json"))
        for category in metadata["classification"][code]:
            print(category, groups[category])
    lean = read_json(path / "toolchains.json")
    need(lean["minimum"] == "v4.35.0-rc2" and "v4.36.0" not in lean["excluded"], "toolchain window")
    renderer = read_json(path / "verso-toolchains.json")["toolchains"]["v4.36.0"]
    need(renderer["commit"] == "6674cf83c82a2c260bf5827d44e58f26568f7cbe", "Verso")
    print("Verso", renderer["commit"])
    profiles = read_json(path / "execution-profiles.json")
    print(profiles["default"], profiles["profiles"][profiles["default"]]["limits"])


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--installed", action="store_true")
    ap.add_argument("--policy", type=Path)
    ap.add_argument("--manifest", action="store_true")
    ap.add_argument("--write-manifest", action="store_true")
    args = ap.parse_args()
    slots, manifest_rows = sources()
    md = check(slots)
    pins(args.installed)
    if args.write_manifest:
        check_manifest(manifest_rows, write=True)
    elif args.manifest:
        check_manifest(manifest_rows, write=False)
    if args.policy:
        registry(args.policy, md)
    print("Local static audit complete")
