<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="BPFCert v1.0.0: Proof-Carrying Linux eBPF Abstract Interpreter" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/inSeas0n/bpfcert-frontier/releases/tag/v1.1.0"><img src="https://img.shields.io/github/v/release/inSeas0n/bpfcert-frontier?style=flat-square&color=1a73e8&label=Release" alt="Release v1.1.0"></a>
  <a href="https://doi.org/10.5281/zenodo.25316889"><img src="https://img.shields.io/badge/v1.1.0_DOI-10.5281%2Fzenodo.25316889-1a73e8?style=flat-square" alt="v1.1.0 DOI"></a>
  <a href="https://github.com/inSeas0n/bpfcert-frontier/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/bpfcert-frontier/ci.yml?branch=main&style=flat-square&label=CI" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT_%2F_CC0--1.0-188038?style=flat-square" alt="Licenses: MIT and CC0-1.0"></a>
  <a href="https://jordanendres.com/systems"><img src="https://img.shields.io/badge/Hub-jordanendres.com-7472fe?style=flat-square" alt="Systems Hub"></a>
  <a href="llms.txt"><img src="https://img.shields.io/badge/Agent_Index-llms.txt-0f9d58?style=flat-square" alt="Agent Index"></a>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`kernelguard-frontier`](https://github.com/inSeas0n/kernelguard-frontier) · [`dred-egglog`](https://github.com/inSeas0n/dred-egglog) · [`lattice-simd`](https://github.com/inSeas0n/lattice-simd) · [Agent Index](llms.txt) · [All Repos](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

# BPFCert (`v1.1.0`): Proof-Carrying Linux eBPF Abstract Interpreter

**3-Stage Zero-TCB Linux eBPF Verifier (`tnum_step` + Exact 3-Slab 5-Domain + Flow-Sensitive `EqSat-AI` + Header-Only `C++20 AVX-512` + `CGO_ENABLED=0` Go + Pure-`Init` Lean 4.37.0, Strictly `0 B` GPU)**

Author: **Jordan D. Endres** (`Independent Researcher`, ORCID [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X), [jordanendres.com](https://jordanendres.com)) · **Technical Monograph (`CC-BY-4.0`):** [Preprint PDF (`v1.0.0`)](https://github.com/inSeas0n/bpfcert-frontier/releases/download/v1.0.0/bpfcert-frontier-v1.0.0.pdf) · [LaTeX Source (`paper/main.tex`)](paper/main.tex)

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, or Alphabet Inc. Any references to Gemini or Google products denote third-party tools used or evaluated; all trademarks belong to their respective owners.

---

## Why BPFCert?

Linux eBPF verification sits at the intersection of three hard structural walls: (1) non-relational abstract domains suffer false rejections on XDP/Cilium pointer-offset chains and miss 64/32 wrap-gap emptiness, (2) historical verifier CVEs (`CVE-2020-8835` through `CVE-2024-41009`) stem from uncertified reduced-product and subregister transfer bugs, and (3) in-kernel C/SMT verifiers remain a large uncertified Trusted Computing Base.

**BPFCert** closes all three walls strictly on CPU (`0 B` GPU):
1. **Header-Only `C++20 AVX-512` `ZMM16` Engine (`include/bpfcert/`):** 16-lane `uint32_t` `tnum_step32` and constructive 3-slab 5-domain joint emptiness kernels with scalar fallback (`0 / 120,015` cross-engine bit mismatches).
2. **Zero-Dep Go (`CGO_ENABLED=0`) Verifier & `EqSat-AI` Engine (`go/`):** Full 5-domain abstract interpreter (`tnum x u64 x s64 x u32 x s32`), flow-sensitive wrap-free relational `EqSat-AI`, fail-closed opcode guards, and standalone zero-axiom Lean 4.37.0 certificate emitter.
3. **Pure-`Init` Lean 4.37.0 Meta-Theory + 64-Bit Z3 `QF_BV` CVE Oracle (`lean/` + `src/bpfcert/`):** `46/46` audited theorems (`9` literally zero-axiom), `9/9` failing negative controls (`rc = 1`), and bit-exact 64-bit CVE exploit-witness synthesis.

---

## 1-Line Drop-In Quickstart (CLI & Python Loader Gate)

```bash
# Install (CPU-only, zero GPU)
uv sync --extra dev

# Verify an eBPF program JSON (exit 0 = SAFE, 1 = UNSAFE, 2 = UNSUPPORTED_FAIL_CLOSED)
uv run --no-sync bpfcert verify program.json --emit-lean certs/

# Run all 8 historical Linux eBPF verifier CVE exploit + cure proofs (Z3 QF_BV(64))
uv run --no-sync bpfcert audit-cves

# Print sealed Phase-1 audit summary
uv run --no-sync bpfcert audit-summary
```

```python
from bpfcert import guard_ebpf_program

# 1-line fail-closed eBPF loader gate with optional standalone zero-axiom Lean 4.37.0 cert:
safe_prog = guard_ebpf_program(program_dict, emit_lean_dir="certs/")
```

---

## Sealed Phase-0 & Phase-1 Verification Results (`0 B` GPU)

Pinned by SHA-256 manifests in `bench/manifests/` and recorded in `bench/results/phase1_audit_report.json` and `bench/results/PHASE1_AUDIT_SUMMARY.md`:

| Verification Axis | Measured Outcome |
| :--- | :--- |
| **Phase-0 Lean 4.37.0 Tower (`T1`–`T4`)** | **`46 / 46`** Pure-`Init` theorems (`9` empty-axiom, `0` Mathlib, `0` `sorryAx`, `0` `bv_decide`) + **`9 / 9`** failing negative controls (`rc = 1`) |
| **Cohort A (`14` XDP / Cilium / TLV / Ringbuf / ALU32)** | Baseline `6/14` SAFE -> **BPFCert Full `14/14` SAFE (`8/8` false rejections eliminated)**; `51.2%` dead-path state reduction on `a07`; Go `p50 = 10.44 us`; **`14/14` zero-axiom Lean certs (`p50 = 588 ms`)** |
| **Cohort B (`8` historical Linux verifier CVEs)** | **`8 / 8`** Z3 `QF_BV(64)` buggy exploit witnesses (`sat`) + **`8 / 8`** cured universal proofs (`unsat`) + **`8 / 8`** Go regressions + zero-axiom Lean CVE witness bundle (`553 ms`) |
| **Cohort C (`16` adversarial attacks + tamper tests)** | **`16 / 16` caught (`100.0%`, `0` FN)** + hash & obligation cert-tamper rejected · Combined (`A+B+C`): **`TP = 22, FP = 0, TN = 24, FN = 0` (`100.0%`)** |
| **Cross-Engine Bit-Exact Parity (`120,015` states)** | **`0` mismatches** across C++ AVX-512, C++ scalar, Go, Python, and Z3 |
| **`C++20 AVX-512 ZMM16` vs. Scalar (`n_boot = 5,000`)** | `tnum_step32_batch[65536]`: **`30.43x`** (`10.0 us` vs `304.3 us`, CI `[28.34x, 31.11x]`) · `box64_32`: **`3.62x`** · `reg5d`: **`8.40x`** (`247.4 us` vs `2,077.6 us`) |

---

## v1.1.0 Go Verifier Performance (Wave G5-FrontierVNext)

`v1.1.0` hardens the `CGO_ENABLED=0` Go verifier with `noscan` register files, zero-allocation state pooling, and optional `GOEXPERIMENT=simd` AVX-512 kernels (10-round ABBA vs. `v1.0.0`, Ryzen 7 9800X3D, `0` external Go deps, 100% Lean/Z3 parity):

| Benchmark | `v1.0.0` (`v1`) | `v1.1.0` (`v1`) | `v1.1.0` (`v4+simd`) | Allocs (`v1.0.0 -> v1.1.0`) |
| :--- | :---: | :---: | :---: | :---: |
| `VerifyBranchHeavyXDPFull` | `955.8 us` | **`171.2 us` (`5.58x`)** | **`171.5 us` (`5.57x`, `p=1.83e-4`)** | `10,392 -> 50` (`1,663 KB -> 44.8 KB`) |
| `VerifyCiliumAliasedFull` | `6.75 us` | `5.48 us` (`1.23x`) | **`5.10 us` (`1.33x`, `p=1.83e-4`)** | `65 -> 14` (`17.0 KB -> 13.0 KB`) |

```bash
# Opt-in AVX-512 build (Go 1.27+, strictly CGO_ENABLED=0, kernel32.dll-only on Windows)
CGO_ENABLED=0 GOAMD64=v4 GOEXPERIMENT=simd go -C go build -trimpath -o ../build/bpfcert ./cmd/bpfcert
```

---

## Reproducing All Checks Locally (`0 B` GPU)

```bash
# 1. Build native C++20 kernels + CGO_ENABLED=0 Go binary (Windows: scripts/build_native.ps1)
#    Linux: g++ -O3 -std=c++20 -DBPFCERT_BUILD_DLL -DBPFCERT_FORCE_SCALAR -Iinclude -shared -fPIC src/native/bpfcert_dll.cpp -o build/bpfcert_scalar.so
CGO_ENABLED=0 go -C go build -trimpath -o ../build/bpfcert ./cmd/bpfcert
CGO_ENABLED=0 go -C go test -v ./...

# 2. Lean 4.37.0 Pure-Init T1-T4 tower & axiom audit
lake -d lean build
lake -d lean env lean -D warningAsError=true -D warn.sorry=true lean/VerifyAxioms.lean

# 3. Full Python test suite (Phase-0 Lean+Z3, Phase-1 E2E parity/cohorts/CVEs, Drop-In Shim & CLI)
uv run --no-sync python -m pytest -v
```

---

## Licensing & Acknowledgments

- **Code (`include/`, `src/`, `go/`, `bench/*.py`, `scripts/`, `tests/`):** `MIT` (verbatim SPDX in [LICENSE](LICENSE)).
- **Formal Proofs, Certificates & Sealed Audit Data (`lean/`, `bench/manifests/`, `bench/results/`):** `CC0-1.0` (verbatim SPDX in [LICENSE-DATA-CC0](LICENSE-DATA-CC0)).
- **Technical Monograph & Paper Sources (`paper/`):** `CC-BY-4.0` (verbatim SPDX in [LICENSE-DOCS-CC-BY-4.0](LICENSE-DOCS-CC-BY-4.0)).
- **AI Assistance Disclosure:** Developed with AI assistance from **Gemini 4 Neon xHigh**; all mathematical theorems, 64-bit Z3 `QF_BV` witnesses, emitted Lean 4.37.0 certificates, and C++/Go/Python verification tests were machine-checked independently on CPU.
