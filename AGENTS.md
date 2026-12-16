# BPFCert Agent Invariants

- **Strict `0 B` GPU Wall (`H1`):** Run all C++, Go, Z3, Python, and Lean 4.37.0 checks strictly on CPU (`CUDA_VISIBLE_DEVICES="-1"`).
- **Zero-TCB Pure-`Init` Lean 4.37.0 (`H2`):** Every `.lean` proof and emitted cert compiles standalone under `lean -D warningAsError=true -D warn.sorry=true` with `0` Mathlib, `0` `sorryAx`, `0` `native_decide`, `0` `bv_decide`; emitted certs must report empty `#print axioms`.
- **Soundness & Wrap Guards (`H3`):** Enforce `hi32` guard on 64-to-32 truncation (`CVE-2020-8835`), non-null branch promotion on `PtrOrNull` (`CVE-2022-23222`), emptiness pruning before `reg_bounds_sync` (`CVE-2023-2163`), and `no_wrap` on `EqSat-AI` offsets; fail closed on unsupported opcodes.
- **Zero-Dep Native & Go (`H4`):** Keep `include/bpfcert/` header-only C++20 and `go/go.mod` stdlib-only (`CGO_ENABLED=0`); enforce `0` bit-mismatches across scalar, AVX-512, Go, Python, and Z3.
- **Verify:** `CGO_ENABLED=0 go -C go test ./...`, `lake -d lean build`, `uv run --no-sync ruff check src tests bench`, `uv run --no-sync python -m pytest -v`.
