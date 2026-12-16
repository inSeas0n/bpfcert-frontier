// BPFCert Pillar II — Thin C-ABI Bridge Header for MSVC DLL Exports
// (Zero external runtime dependencies; compiled into bpfcert_avx512.dll & bpfcert_scalar.dll).
//
// SPDX-License-Identifier: MIT
#pragma once

#include "reg_state_5d.hpp"
#include "tnum_step_zmm16.hpp"

#include <cstddef>
#include <cstdint>

#if defined(_WIN32)
#if defined(BPFCERT_BUILD_DLL)
#define BPFCERT_API __declspec(dllexport)
#else
#define BPFCERT_API __declspec(dllimport)
#endif
#else
#define BPFCERT_API __attribute__((visibility("default")))
#endif

extern "C" {

// Returns 1 if compiled with AVX-512 ZMM16 kernel, 0 for scalar fallback.
BPFCERT_API int32_t bpfcert_isa_mode(void) noexcept;

// Batch 32-bit tnum_step over N lanes (arbitrary N supported via masked tail).
BPFCERT_API void bpfcert_tnum_step32_batch(
    const uint32_t* v,
    const uint32_t* m,
    const uint32_t* lo,
    uint32_t* out_y,
    uint8_t* out_ok,
    uint64_t n
) noexcept;

// Batch 64-bit tnum_step over N lanes (scalar reference for cross-engine parity).
BPFCERT_API void bpfcert_tnum_step64_batch(
    const uint64_t* v,
    const uint64_t* m,
    const uint64_t* lo,
    uint64_t* out_y,
    uint8_t* out_ok,
    uint64_t n
) noexcept;

// Batch 3-slab 64/32 joint emptiness over split uint32_t SoA arrays.
BPFCERT_API void bpfcert_box64_32_nonempty_batch(
    const uint32_t* hv, const uint32_t* hm,
    const uint32_t* lv, const uint32_t* lm,
    const uint32_t* hA, const uint32_t* lA,
    const uint32_t* hB, const uint32_t* lB,
    const uint32_t* a,  const uint32_t* b,
    uint8_t* out_nonempty,
    uint64_t n
) noexcept;

// Batch full 5-domain (tnum x u64 x s64 x u32 x s32) joint emptiness over SoA arrays.
BPFCERT_API void bpfcert_reg5d_nonempty_batch(
    const uint64_t* tnum_val, const uint64_t* tnum_mask,
    const uint64_t* umin,     const uint64_t* umax,
    const int64_t*  smin,     const int64_t*  smax,
    const uint32_t* u32_min,  const uint32_t* u32_max,
    const int32_t*  s32_min,  const int32_t*  s32_max,
    uint8_t* out_nonempty,
    uint64_t n
) noexcept;

// Batch 64-bit certified tnum_add for cross-engine parity verification.
BPFCERT_API void bpfcert_tnum_add64_batch(
    const uint64_t* av, const uint64_t* am,
    const uint64_t* bv, const uint64_t* bm,
    uint64_t* out_v,    uint64_t* out_m,
    uint64_t n
) noexcept;

// Batch 64-bit certified tnum_sub / and / or / xor for cross-engine parity verification.
BPFCERT_API void bpfcert_tnum_bitwise_batch(
    int32_t op, // 0=add, 1=sub, 2=and, 3=or, 4=xor
    const uint64_t* av, const uint64_t* am,
    const uint64_t* bv, const uint64_t* bm,
    uint64_t* out_v,    uint64_t* out_m,
    uint64_t n
) noexcept;

} // extern "C"

#if defined(BPFCERT_IMPLEMENT_C_ABI)

extern "C" {

BPFCERT_API int32_t bpfcert_isa_mode(void) noexcept {
#if BPFCERT_HAS_AVX512
    return 1;
#else
    return 0;
#endif
}

BPFCERT_API void bpfcert_tnum_step32_batch(
    const uint32_t* v,
    const uint32_t* m,
    const uint32_t* lo,
    uint32_t* out_y,
    uint8_t* out_ok,
    uint64_t n
) noexcept {
    if (!v || !m || !lo || !out_y || !out_ok || n == 0) {
        return;
    }
    bpfcert::tnum_step32_batch(v, m, lo, out_y, out_ok, static_cast<std::size_t>(n));
}

BPFCERT_API void bpfcert_tnum_step64_batch(
    const uint64_t* v,
    const uint64_t* m,
    const uint64_t* lo,
    uint64_t* out_y,
    uint8_t* out_ok,
    uint64_t n
) noexcept {
    if (!v || !m || !lo || !out_y || !out_ok || n == 0) {
        return;
    }
    const std::size_t count = static_cast<std::size_t>(n);
    for (std::size_t i = 0; i < count; ++i) {
        const bpfcert::StepResult64 r = bpfcert::tnum_step64_scalar(v[i], m[i], lo[i]);
        out_y[i]  = r.value;
        out_ok[i] = r.ok ? 1u : 0u;
    }
}

BPFCERT_API void bpfcert_box64_32_nonempty_batch(
    const uint32_t* hv, const uint32_t* hm,
    const uint32_t* lv, const uint32_t* lm,
    const uint32_t* hA, const uint32_t* lA,
    const uint32_t* hB, const uint32_t* lB,
    const uint32_t* a,  const uint32_t* b,
    uint8_t* out_nonempty,
    uint64_t n
) noexcept {
    if (!hv || !hm || !lv || !lm || !hA || !lA || !hB || !lB || !a || !b || !out_nonempty || n == 0) {
        return;
    }
    bpfcert::box64_32_nonempty_batch(
        hv, hm, lv, lm, hA, lA, hB, lB, a, b,
        out_nonempty, static_cast<std::size_t>(n));
}

BPFCERT_API void bpfcert_reg5d_nonempty_batch(
    const uint64_t* tnum_val, const uint64_t* tnum_mask,
    const uint64_t* umin,     const uint64_t* umax,
    const int64_t*  smin,     const int64_t*  smax,
    const uint32_t* u32_min,  const uint32_t* u32_max,
    const int32_t*  s32_min,  const int32_t*  s32_max,
    uint8_t* out_nonempty,
    uint64_t n
) noexcept {
    if (!tnum_val || !tnum_mask || !umin || !umax || !smin || !smax ||
        !u32_min || !u32_max || !s32_min || !s32_max || !out_nonempty || n == 0) {
        return;
    }
    bpfcert::reg5d_nonempty_batch(
        tnum_val, tnum_mask, umin, umax, smin, smax,
        u32_min, u32_max, s32_min, s32_max,
        out_nonempty, static_cast<std::size_t>(n));
}

BPFCERT_API void bpfcert_tnum_add64_batch(
    const uint64_t* av, const uint64_t* am,
    const uint64_t* bv, const uint64_t* bm,
    uint64_t* out_v,    uint64_t* out_m,
    uint64_t n
) noexcept {
    if (!av || !am || !bv || !bm || !out_v || !out_m || n == 0) {
        return;
    }
    const std::size_t count = static_cast<std::size_t>(n);
    for (std::size_t i = 0; i < count; ++i) {
        const bpfcert::Tnum64 r = bpfcert::tnum_add64({av[i], am[i]}, {bv[i], bm[i]});
        out_v[i] = r.val;
        out_m[i] = r.mask;
    }
}

BPFCERT_API void bpfcert_tnum_bitwise_batch(
    int32_t op,
    const uint64_t* av, const uint64_t* am,
    const uint64_t* bv, const uint64_t* bm,
    uint64_t* out_v,    uint64_t* out_m,
    uint64_t n
) noexcept {
    if (!av || !am || !bv || !bm || !out_v || !out_m || n == 0) {
        return;
    }
    const std::size_t count = static_cast<std::size_t>(n);
    for (std::size_t i = 0; i < count; ++i) {
        const bpfcert::Tnum64 a{av[i], am[i]};
        const bpfcert::Tnum64 b{bv[i], bm[i]};
        bpfcert::Tnum64 r{0ULL, ~0ULL};
        switch (op) {
            case 0: r = bpfcert::tnum_add64(a, b); break;
            case 1: r = bpfcert::tnum_sub64(a, b); break;
            case 2: r = bpfcert::tnum_and64(a, b); break;
            case 3: r = bpfcert::tnum_or64(a, b);  break;
            case 4: r = bpfcert::tnum_xor64(a, b); break;
            default: break;
        }
        out_v[i] = r.val;
        out_m[i] = r.mask;
    }
}

} // extern "C"

#endif // BPFCERT_IMPLEMENT_C_ABI
