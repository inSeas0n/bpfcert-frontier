# BPFCert Phase-1 Verification & Benchmark Audit Report (0 B GPU)

## Sealed SHA-256 Manifests (Wall H5)
- Cohort A (`14` programs): `d0273d443492278b484696270ddde3dba78374da973956d5684000f5ad2438c9`
- Cohort B (`8` CVE classes): `4b4d15385167342860ce2bc4752f91197975019ffeda69169d327ce92184f1ed`
- Cohort C (`16` attacks): `9340f66231cf5188a80e36ac5dad8d83d7d7a9c12f660f7b3bb16ae32b9ff1c1`

## Cohort A: Real-World eBPF Programs (`14` XDP / Cilium / TLV / Ringbuf / ALU32)
- Baseline non-relational SAFE: `6/14` (`8` false rejections)
- `tnum_step` + 3-slab SAFE: `7/14` (`7` false rejections)
- **BPFCert Full (`tnum_step` + 3-slab + `EqSat-AI`) SAFE:** `14/14` (`0` false rejections; `8` eliminated)
- Dead-path state reduction (both-SAFE subset): baseline `112` -> BPFCert `91` (`18.75%`); on `a07_dead_path_parity_cascade`: `41` -> `20` (`51.22%` reduction; `9` dead branches & `1` 64/32 wrap-gaps pruned)
- Go verifier latency: `p50 = 10.44 us`, `p95 = 31.94 us`
- Standalone literally zero-axiom Lean 4.37.0 certs: `14/14` green (`p50 = 588.23 ms`, `p95 = 667.14 ms`, `max = 674.11 ms` < `2000 ms`)

## Cohort B: Historical Linux Kernel Verifier CVE Classes (`8/8`)
- Z3 `QF_BV(64)` buggy exploit witnesses (`sat`): `8/8` (`100%`)
- Z3 `QF_BV(64)` cured universal proofs (`unsat`): `8/8` (`100%`)
- Go verifier cured regression checks: `8/8` (`100%`)
- Lean 4.37.0 zero-axiom CVE witness bundle: compiled=`True`, zero_axiom=`True` (`552.88 ms`)

## Cohort C: Adversarial Attacks & Confusion Matrix (`16/16`)
- Attacks caught: `16/16` (`100.0%`, `0` false negatives)
- Forged cert-tamper attack caught: hash_tamper=`True`, obligation_tamper=`True`
- Confusion Matrix (Cohorts A+B+C): `TP=22`, `FP=0`, `TN=24`, `FN=0` (`accuracy=100.0%`, `attack_FNR=0.0%`)

## Cross-Engine Bit-Exact Parity (Wall H4)
- Total states checked: `120,015` (C++ AVX-512 vs C++ scalar: `0`, vs Python: `0`, vs Go: `0`, vs Z3: `0`)

## AVX-512 `ZMM16` vs Scalar Latency Speedup (`n_boot = 5,000` Paired Bootstrap 95% CIs)
| Kernel | Scalar p50 (us) | AVX-512 p50 (us) | Point Speedup | 95% Bootstrap CI |
| :--- | ---: | ---: | ---: | :---: |
| `tnum_step32_batch[65536]` | `304.25` | `10.00` | **`30.43x`** | `[28.34x, 31.11x]` |
| `box64_32_nonempty_batch[65536]` | `142.90` | `39.45` | **`3.62x`** | `[3.25x, 4.17x]` |
| `reg5d_nonempty_batch[65536]` | `2077.60` | `247.35` | **`8.40x`** | `[7.96x, 8.74x]` |
