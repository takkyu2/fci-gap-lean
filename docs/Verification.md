# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Clean 27-target log](verification/clean27.log) ·
[Cache log](verification/cache27.log) ·
[Verso render log](verification/render27.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the clean Linux verification of all 27 comparison targets
and the standalone static contract audit of this repository. All 1,522 Lean
source files, both integer witness JSON tables, the three certificate
generator scripts, the Lean toolchain pin, the Lake manifest and config, and
[`comparator.json`](../comparator.json) are byte-for-byte identical to the
clean 27-target verification run recorded in
[`docs/verification/clean27.log`](verification/clean27.log), preserving the
exact proof-input fingerprint
`128c3486d606c8da010adf7a0d7b32b0cefe62164c2c5f969c95b4ab1830693a`.

## Observed timings and resource usage

The clean verification ran on 2026-12-26 UTC on an `x86_64` Linux host under a
cgroup v2 scope capped at 16 vCPU and 32 GiB RAM (matching Palomar's default
`palomar-namespace-16x32-v1` runner limits: 31.4 GiB host memory floor and
19,800 s execution budget), with Linux bubblewrap (`bwrap`) sandboxing enabled
throughout Lake Comparator and Verso HTML rendering.

| Stage | Elapsed time | Outcome |
| --- | ---: | --- |
| Cache preparation ([`cache27.log`](verification/cache27.log), outside clock) | 45.65 s | 100 Mathlib roots (3,363 cached `.olean` files); `lake-manifest.json` unchanged |
| Certificate reproduction (`generate.py`, `four.py`, `bose.py`) | 0.61 s | Byte-exact match for `Input.lean`, `D1`–`D26`, `Bose/Cert/Input.lean`, `D0`–`D17` |
| Clean build, axiom audit, and `Interface.lean` check | 3,475.98 s | 9,783 jobs; 1,519 solution modules; 20,732 logical declarations; 198 model declarations and 27 target types match |
| Lake Comparator dual-kernel replay | 1,431.91 s | `con-ron --jobs=2 --verified` accepted 81,686 declarations at +308.63 s; Lean default kernel accepted at +1,431.75 s |
| End-to-end verification ([`clean27.log`](verification/clean27.log)) | 4,911 s | Exit status 0; cgroup peak 14,857,994,240 B (13.84 GiB); max single-process RSS 8,447,120 KiB; 0 OOM events |
| Independent Verso HTML render ([`render27.log`](verification/render27.log), outside clock) | 208.76 s | Network-isolated `bwrap`; all 27 qualified theorem anchors and displayed names verified in HTML |

The project build directory `.lake/build` occupied 3.3 GiB. All 27 comparison
targets depend exclusively on Lean's three standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

## Scope of verification stages

1. **Static source and metadata audit (`scripts/check.py`).**
   Checks regular source payload size against the 500 MiB cap, verifies that
   every `.lean` file begins with `module` and respects the 10,000-line limit
   (`Challenge.lean` at 991 physical lines and 58,477 bytes is within the
   1,000-line / 100 KiB limit), rejects symlinks and forbidden tokens
   (`sorryAx`, `axiom`, `native_decide`, `ofReduceBool`, `implemented_by`,
   `admit`), confirms that `sorry` appears exclusively at the 27 statement
   slots in `Challenge.lean`, verifies verbatim Apache-2.0 `LICENSE` text and
   both witness JSON digests, checks `formalization.yaml` v0.4 metadata and
   `comparator.json` consistency, validates all 9 pinned dependencies in
   `lake-manifest.json`, and checks the SHA-256 manifest in
   [`docs/verification/sources.sha256`](verification/sources.sha256).
2. **Untrusted certificate regeneration (`generate.py`, `four.py`, `bose.py`).**
   Regenerates the integer witness tables (`FCI/Cert/Input.lean`,
   `FCI/Cert/D1.lean`–`D26.lean`, `FCI/Bose/Cert/Input.lean`,
   `FCI/Bose/Cert/D0.lean`–`D17.lean`) from `inputs/witness.json` and
   `inputs/boson_witness.json` and checks byte-for-byte identity. Python is
   outside the trusted computing base: Lean verifies every integer inequality
   directly via kernel reduction (`decide +kernel`).
3. **Clean build, axiom audit, and constant-map inspection (`scripts/interface.sh`).**
   Builds `Solution` and `Challenge` from an empty `.lake/build` directory,
   runs `Axioms.lean` on all 27 targets, and runs `scripts/Interface.lean` over
   separate environments forked from the same pinned Mathlib base. The audit
   checked all 1,519 solution modules and 20,732 logical declarations
   (15,858 theorems and 3,984 definitions), confirmed exact body-for-body
   equality of all 198 named model declarations across `Challenge` and
   `Solution`, and verified exact type agreement for all 27 statement slots.
4. **Sandboxed dual-kernel Lake Comparator replay (`scripts/compare.sh`).**
   Verifies that the committed [`comparator.json`](../comparator.json) omits
   `external_kernels`, writes a temporary configuration enabling
   `con-ron --jobs=2 --verified` (using the official Palomar-pinned
   `v4.37.0-rc2` binary, SHA-256 `ef724495...`), and executes
   `lake comparator` with Linux `bwrap` isolation enabled. Both `con-ron`
   (81,686 exported declarations) and Lean's default kernel independently
   accepted the same `Solution` export (`Your solution is okay!`).
5. **Isolated Verso HTML rendering (`scripts/verso_setup.py`, `scripts/render.sh`).**
   Builds `Challenge:literate` and executes `verso-html` inside a
   network-isolated bubblewrap sandbox using the Palomar-pinned Verso revision
   `6674cf83c82a2c260bf5827d44e58f26568f7cbe`, confirming that all 27 qualified
   target anchors and display names appear in the rendered HTML.

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Linux verification host | `x86_64-unknown-linux-gnu`, 16 vCPU / 32 GiB cgroup v2 scope |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| PalomarSubmission snapshot | `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8` |
| Pinned `con-ron` release | `v4.37.0-rc2` (`97c12b4b3a30da846df0acb6ea9bedffa21428ea`), binary SHA-256 `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| Pinned Verso commit | `6674cf83c82a2c260bf5827d44e58f26568f7cbe` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0) |
| `Challenge.lean` SHA-256 | `4754f4f0b7b2574f3a4b84c38c71e51253beccf4a3b781e306a76233ed1d1639` (991 lines, 58,477 bytes, 16 Mathlib imports) |
| `Solution.lean` SHA-256 | `15cf427947fb29fb039bdb912a70ee61dc35a97301e7fbdc5d305e048f5aec11` |
| `comparator.json` SHA-256 | `46c5bb5dd3a0fd9f6144fe65065ae6c91040b275d8b19a7185b0649cfde3bbc5` |
| `proof inputs` SHA-256 | `128c3486d606c8da010adf7a0d7b32b0cefe62164c2c5f969c95b4ab1830693a` (all 1,522 `.lean` files + 9 build/witness inputs) |
| `Lean SHA256` (1,522 `.lean` files) | `829f9a6e6dd6921a61307168a9c5d7f5be47093aabb5b62b12936af891645bc4` |
| `Inputs SHA256` (1,544 manifest inputs) | `473b32672a2c9a37f6656bd3ac748c33d3c83a4f0c6f6e78546dce102f1eca95` |

## Reproducing the checks

Offline manifest and certificate checks require only Python 3.11+:

```sh
python3 -B scripts/check.py --manifest
python3 -B scripts/generate.py --check
python3 -B scripts/four.py --check
python3 -B scripts/bose.py --check
```

To repeat the full Linux verification from an extracted checkout, set `work` to
an existing empty absolute directory outside the repository and run:

```sh
. "$HOME/.elan/env"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export FCI_POLICY="$work/tables"
export COMPARATOR_BWRAP="$(command -v bwrap)"
bash scripts/policy.sh "$FCI_POLICY"
bash scripts/prepare-checker.sh "$work/release"
export CON_RON_ARCHIVE="$work/release/lean-4.37.0-rc2-linux.tar.zst"
export CON_RON="$work/release/lean-4.37.0-rc2-linux/bin/con-ron"
bash scripts/cache.sh > "$work/cache.log" 2>&1
bash scripts/verify.sh > "$work/verify.log" 2>&1
python3 -B scripts/verso_setup.py "$work/render" "$FCI_POLICY/verso-toolchains.json"
bash scripts/render.sh "$work/render" > "$work/render.log" 2>&1
```

## PalomarSubmission static checks

Using a clean checkout of
[`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8)
at commit `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`, we ran its
[metadata validator](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/scripts/submission_contract.py),
[source inspector](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/scripts/source_requirements.py),
and
[comparator and manifest checks](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/scripts/verify_submission.py)
locally against this standalone repository. As recorded in
[`docs/verification/registry.log`](verification/registry.log), all static
checks passed: `v0.4` metadata (`original`, `substantive-development`), ORCID
checksum extraction, arXiv and MSC2020 classifications, 27 targets with 3
permitted axioms and no `external_kernels`, verbatim Apache-2.0 `LICENSE`
matching `CITATION.cff` and `formalization.yaml`, 9 pinned packages, and all
1,522 `module` Lean files with `Challenge.lean` importing only 16 pinned
`Mathlib.*` submodules within the 1,000-line / 100 KiB cap (991 physical lines,
58,477 bytes).

These checks constitute a local self-assessment. Official Palomar Registry
preflight, hosted registry verification, independent peer review, and registry
acceptance are not claimed.
