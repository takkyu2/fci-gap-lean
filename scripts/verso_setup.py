#!/usr/bin/env python3
"""Local rendering only. Run on the dedicated VM, outside the project checkout."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

project = Path(__file__).resolve().parent.parent
parser = argparse.ArgumentParser()
parser.add_argument("work", type=Path)
parser.add_argument("toolchains", type=Path)
args = parser.parse_args()
work = args.work.resolve()
if work.is_relative_to(project) or project.is_relative_to(work):
    raise SystemExit("use an independent empty workspace")
work.mkdir(exist_ok=False)
packages = work / ".lake" / "packages"
packages.mkdir(parents=True)
os.environ.update(GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_NOSYSTEM="1", GIT_TERMINAL_PROMPT="0")
table = args.toolchains.read_bytes()
if sha256(table).hexdigest() != "1976b8dc7cd357fba6d7d316175f3f5109edb0bfb5a19367b2d6d11de9fb3798":
    raise SystemExit("expected the pinned PalomarSubmission verso-toolchains.json")
entry = json.loads(table)["toolchains"]["v4.36.0"]
rev = entry["commit"]
if rev != "6674cf83c82a2c260bf5827d44e58f26568f7cbe":
    raise SystemExit("unexpected Verso revision")


def get(p, cached=False):
    name, url, revision = (p[k] for k in ("name", "url", "rev"))
    if (not re.fullmatch(r"[A-Za-z0-9_-]+", name)
            or not re.fullmatch(r"https://github.com/[A-Za-z0-9_-]+/[A-Za-z0-9_.-]+", url)
            or not re.fullmatch(r"[0-9a-f]{40}", revision)):
        raise ValueError("invalid pinned dependency")
    dest = packages / name
    print(name, revision, flush=True)
    if cached:
        source = project / ".lake" / "packages" / name
        subprocess.run(["cp", "-a", "--reflink=auto", source, dest], check=True)
    else:
        subprocess.run(["git", "init", "-q", dest], check=True)
        subprocess.run(["git", "remote", "add", "origin", url], cwd=dest, check=True)
        subprocess.run(["git", "fetch", "-q", "--depth=1", "--no-tags", "origin", revision],
                       cwd=dest, check=True)
        subprocess.run(["git", "checkout", "-q", "--detach", revision], cwd=dest, check=True)
    if subprocess.check_output(["git", "rev-parse", "HEAD"], text=True, cwd=dest).strip() != revision:
        raise ValueError("wrong revision "+name)
    subprocess.run(["git", "diff", "--quiet", "HEAD", "--"], cwd=dest, check=True)


verso = dict(url="https://github.com/PalomarRegistry/verso.git", type="git", subDir=None, scope="",
             rev=rev, name="verso", manifestFile="lake-manifest.json", inputRev=rev, inherited=False,
             configFile="lakefile.lean")
get(verso)
for p in ["lean-toolchain", "Challenge.lean"]:
    shutil.copyfile(project / p, work / p)
if (packages/"verso/lean-toolchain").read_text().strip() != (work/"lean-toolchain").read_text().strip():
    raise ValueError("different Lean toolchains")
data = json.loads((project/"lake-manifest.json").read_text())
merged = {p["name"]: p for p in data["packages"]}
for p in merged.values():
    get(p, cached=True)
for p in json.loads((packages/"verso/lake-manifest.json").read_text())["packages"]:
    prev = merged.get(p["name"])
    if prev:
        if any(prev[k] != p[k] for k in ("url","rev","configFile","subDir")):
            raise ValueError("dependency conflict")
    else:
        p["inherited"] = True
        get(p)
        merged[p["name"]] = p
merged["verso"] = verso
data.update(name="PalomarChallengeRender", packages=[merged[k] for k in sorted(merged)],
            fixedToolchain=False, lakeDir=".lake", packagesDir=".lake/packages")
(work/"lake-manifest.json").write_text(json.dumps(data, indent=2)+"\n")
config = ['name = "PalomarChallengeRender"', 'defaultTargets = ["Challenge"]', '']
for name in ("mathlib", "verso"):
    package = merged[name]
    url = package["url"].removesuffix(".git") + ".git"
    config.extend(["[[require]]", f'name = "{name}"', f'git = "{url}"',
                   f'rev = "{package["rev"]}"', ""])
config.extend(['[[lean_lib]]', 'name = "Challenge"', 'srcDir = "."', 'roots = ["Challenge"]', ""])
(work/"lakefile.toml").write_text("\n".join(config))
print("Challenge SHA-256", sha256((work/"Challenge.lean").read_bytes()).hexdigest())
