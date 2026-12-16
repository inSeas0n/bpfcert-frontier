// BPFCert Pillar II — Zero-Dep Header-Only C++20 AVX-512 ZMM16 & Scalar
// tnum_step32 / 3-Slab 5-Domain Joint Emptiness Kernel.
//
// Implements exact O(1) loop-free 32-bit/64-bit tnum_step (arXiv:2611.23584)
// and BPFCert's 3-slab 64/32 joint emptiness theorem (BPFCert.T2.box64_32_nonEmpty_iff)
// across 16 uint32_t lanes simultaneously on AVX-512 (ZMM16), with scalar fallback
// and 0 bit-mismatch parity.
//
// SPDX-License-Identifier: MIT
#pragma once

#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>

#if defined(_MSC_VER)
#pragma float_control(precise, on, push)
#pragma fp_contract(off)
#include <intrin.h>
#include <immintrin.h>
#elif defined(__GNUC__) || defined(__clang__)
#pragma STDC FP_CONTRACT OFF
#if defined(__x86_64__) || defined(_M_X64) || defined(__i386__)
#include <immintrin.h>
#endif
#endif

#if !defined(BPFCERT_FORCE_SCALAR)
#if (defined(__AVX512F__) && defined(__AVX512CD__)) || defined(BPFCERT_FORCE_AVX512)
#define BPFCERT_HAS_AVX512 1
#else
#define BPFCERT_HAS_AVX512 0
#endif
#else
#define BPFCERT_HAS_AVX512 0
#endif

namespace bpfcert {

struct StepResult32 {
    uint32_t value;
    bool ok;
};

struct StepResult64 {
    uint64_t value;
    bool ok;
};

// ============================================================================
// Exact O(1) Scalar tnum_step32 / tnum_step64
// ============================================================================

// Unchecked core matching Lean T1.tnumStepNat & Z3 _tnum_step_bv.
// Precondition: (v & m) == 0 && lo <= (v | m).
[[nodiscard]] constexpr inline uint32_t tnum_step32_unchecked(uint32_t v, uint32_t m, uint32_t lo) noexcept {
    const uint32_t conflict = (lo ^ v) & ~m;
    if (conflict == 0u) {
        return lo;
    }
    const uint32_t b        = 0x80000000u >> std::countl_zero(conflict);
    const uint32_t low_mask = (b - 1u) | b;
    const uint32_t hi_m     = m & ~low_mask;
    if ((v & b) != 0u) {
        return (lo & hi_m) | v;
    }
    const uint32_t next_hi = ((lo | ~hi_m) + 1u) & hi_m;
    return next_hi | v;
}

[[nodiscard]] constexpr inline StepResult32 tnum_step32_scalar(uint32_t v, uint32_t m, uint32_t lo) noexcept {
    if ((v & m) != 0u || lo > (v | m)) {
        return StepResult32{0u, false};
    }
    return StepResult32{tnum_step32_unchecked(v, m, lo), true};
}

[[nodiscard]] constexpr inline uint64_t tnum_step64_unchecked(uint64_t v, uint64_t m, uint64_t lo) noexcept {
    const uint64_t conflict = (lo ^ v) & ~m;
    if (conflict == 0ULL) {
        return lo;
    }
    const uint64_t b        = 0x8000000000000000ULL >> std::countl_zero(conflict);
    const uint64_t low_mask = (b - 1ULL) | b;
    const uint64_t hi_m     = m & ~low_mask;
    if ((v & b) != 0ULL) {
        return (lo & hi_m) | v;
    }
    const uint64_t next_hi = ((lo | ~hi_m) + 1ULL) & hi_m;
    return next_hi | v;
}

[[nodiscard]] constexpr inline StepResult64 tnum_step64_scalar(uint64_t v, uint64_t m, uint64_t lo) noexcept {
    if ((v & m) != 0ULL || lo > (v | m)) {
        return StepResult64{0ULL, false};
    }
    return StepResult64{tnum_step64_unchecked(v, m, lo), true};
}

[[nodiscard]] constexpr inline bool tnum_nonempty32_scalar(uint32_t v, uint32_t m, uint32_t lo, uint32_t hi) noexcept {
    if ((v & m) != 0u || lo > hi || lo > (v | m)) {
        return false;
    }
    return tnum_step32_unchecked(v, m, lo) <= hi;
}

[[nodiscard]] constexpr inline bool tnum_nonempty64_scalar(uint64_t v, uint64_t m, uint64_t lo, uint64_t hi) noexcept {
    if ((v & m) != 0ULL || lo > hi || lo > (v | m)) {
        return false;
    }
    return tnum_step64_unchecked(v, m, lo) <= hi;
}

// Exact 3-slab 64-bit/32-bit joint emptiness (BPFCert.T2.box64_32_nonEmpty_iff).
[[nodiscard]] constexpr inline bool box64_32_nonempty_scalar(
    uint32_t hv, uint32_t hm,
    uint32_t lv, uint32_t lm,
    uint32_t hA, uint32_t lA,
    uint32_t hB, uint32_t lB,
    uint32_t a,  uint32_t b
) noexcept {
    if ((hv & hm) != 0u || (lv & lm) != 0u) {
        return false;
    }
    if (hA > hB || (hA == hB && lA > lB) || a > b) {
        return false;
    }
    const uint32_t lo_start_A = (lA > a) ? lA : a;
    const uint32_t lo_end_B   = (lB < b) ? lB : b;
    const bool hA_in_h = ((hA & ~hm) == hv);
    if (hA == hB) {
        return hA_in_h && tnum_nonempty32_scalar(lv, lm, lo_start_A, lo_end_B);
    }
    // hA < hB strictly: hA + 1 cannot overflow uint32_t and hB - 1 cannot underflow.
    if (hA_in_h && tnum_nonempty32_scalar(lv, lm, lo_start_A, b)) {
        return true;
    }
    if ((hA + 1u) < hB &&
        tnum_nonempty32_scalar(hv, hm, hA + 1u, hB - 1u) &&
        tnum_nonempty32_scalar(lv, lm, a, b)) {
        return true;
    }
    const bool hB_in_h = ((hB & ~hm) == hv);
    if (hB_in_h && tnum_nonempty32_scalar(lv, lm, a, lo_end_B)) {
        return true;
    }
    return false;
}

[[nodiscard]] constexpr inline bool box64_32_nonempty_u64_scalar(
    uint64_t v, uint64_t m,
    uint64_t A, uint64_t B,
    uint32_t a, uint32_t b
) noexcept {
    return box64_32_nonempty_scalar(
        static_cast<uint32_t>(v >> 32), static_cast<uint32_t>(m >> 32),
        static_cast<uint32_t>(v),       static_cast<uint32_t>(m),
        static_cast<uint32_t>(A >> 32), static_cast<uint32_t>(A),
        static_cast<uint32_t>(B >> 32), static_cast<uint32_t>(B),
        a, b
    );
}

// ============================================================================
// AVX-512 ZMM16 (16-lane uint32_t) Branchless Kernel
// ============================================================================
#if BPFCERT_HAS_AVX512

// 16-lane branchless tnum_step32 using vpternlogd + vplzcntd + vpsrlvd.
// Truth tables (A=0xF0, B=0xCC, C=0xAA):
//   0x14 = (A ^ B) & ~C
//   0xEA = (A & B) | C
//   0xF3 = A | ~B
[[nodiscard]] static inline __m512i tnum_step32_zmm16(
    __m512i v, __m512i m, __m512i lo
) noexcept {
    const __m512i one     = _mm512_set1_epi32(1);
    const __m512i msb_bit = _mm512_set1_epi32(static_cast<int>(0x80000000u));

    const __m512i conflict       = _mm512_ternarylogic_epi32(lo, v, m, 0x14);
    const __mmask16 has_conflict = _mm512_test_epi32_mask(conflict, conflict);

    const __m512i lz = _mm512_lzcnt_epi32(conflict);
    const __m512i b  = _mm512_srlv_epi32(msb_bit, lz);

    const __m512i low_mask = _mm512_or_si512(b, _mm512_sub_epi32(b, one));
    const __m512i hi_m     = _mm512_andnot_si512(low_mask, m);

    const __m512i y_up = _mm512_ternarylogic_epi32(lo, hi_m, v, 0xEA);

    const __m512i lo_or_not_him = _mm512_ternarylogic_epi32(lo, hi_m, lo, 0xF3);
    const __m512i next_hi_plus  = _mm512_add_epi32(lo_or_not_him, one);
    const __m512i y_carry       = _mm512_ternarylogic_epi32(next_hi_plus, hi_m, v, 0xEA);

    const __mmask16 v_has_b = _mm512_test_epi32_mask(v, b);
    const __m512i stepped   = _mm512_mask_mov_epi32(y_carry, v_has_b, y_up);
    return _mm512_mask_mov_epi32(lo, has_conflict, stepped);
}

// 16-lane exact 3-slab 64/32 joint emptiness kernel (only 3 tnum_step32_zmm16 calls!).
[[nodiscard]] static inline __mmask16 box64_32_nonempty_zmm16(
    __m512i hv, __m512i hm,
    __m512i lv, __m512i lm,
    __m512i hA, __m512i lA,
    __m512i hB, __m512i lB,
    __m512i a,  __m512i b
) noexcept {
    const __m512i one = _mm512_set1_epi32(1);

    const __mmask16 wf_hi    = _mm512_testn_epi32_mask(hv, hm);
    const __mmask16 wf_lo    = _mm512_testn_epi32_mask(lv, lm);
    const __mmask16 hA_eq_hB = _mm512_cmp_epu32_mask(hA, hB, _MM_CMPINT_EQ);
    const __mmask16 hA_lt_hB = _mm512_cmp_epu32_mask(hA, hB, _MM_CMPINT_LT);
    const __mmask16 lA_le_lB = _mm512_cmp_epu32_mask(lA, lB, _MM_CMPINT_LE);
    const __mmask16 A_le_B   = static_cast<__mmask16>(hA_lt_hB | (hA_eq_hB & lA_le_lB));
    const __mmask16 a_le_b   = _mm512_cmp_epu32_mask(a, b, _MM_CMPINT_LE);
    const __mmask16 valid    = static_cast<__mmask16>(wf_hi & wf_lo & A_le_B & a_le_b);

    const __m512i hv_max = _mm512_or_si512(hv, hm);
    const __m512i lv_max = _mm512_or_si512(lv, lm);

    const __mmask16 hA_in_h = _mm512_cmp_epu32_mask(_mm512_andnot_si512(hm, hA), hv, _MM_CMPINT_EQ);
    const __mmask16 hB_in_h = _mm512_cmp_epu32_mask(_mm512_andnot_si512(hm, hB), hv, _MM_CMPINT_EQ);

    const __m512i lo_start_A = _mm512_max_epu32(lA, a);
    const __m512i lo_end_B   = _mm512_min_epu32(lB, b);

    // Call #1: step_loA = tnum_step32(lv, lm, max(lA, a)) — shared by same_hi and slab1.
    const __m512i step_loA        = tnum_step32_zmm16(lv, lm, lo_start_A);
    const __mmask16 loA_le_lvmax  = _mm512_cmp_epu32_mask(lo_start_A, lv_max, _MM_CMPINT_LE);

    const __mmask16 loA_le_endB      = _mm512_cmp_epu32_mask(lo_start_A, lo_end_B, _MM_CMPINT_LE);
    const __mmask16 step_loA_le_endB = _mm512_cmp_epu32_mask(step_loA, lo_end_B, _MM_CMPINT_LE);
    const __mmask16 same_hi          = static_cast<__mmask16>(
        hA_eq_hB & hA_in_h & loA_le_endB & loA_le_lvmax & step_loA_le_endB);

    const __mmask16 loA_le_b      = _mm512_cmp_epu32_mask(lo_start_A, b, _MM_CMPINT_LE);
    const __mmask16 step_loA_le_b = _mm512_cmp_epu32_mask(step_loA, b, _MM_CMPINT_LE);
    const __mmask16 slab1         = static_cast<__mmask16>(
        hA_lt_hB & hA_in_h & loA_le_b & loA_le_lvmax & step_loA_le_b);

    // Call #2: step_a = tnum_step32(lv, lm, a) — shared by slab2 and slab3.
    const __m512i step_a         = tnum_step32_zmm16(lv, lm, a);
    const __mmask16 a_le_lvmax   = _mm512_cmp_epu32_mask(a, lv_max, _MM_CMPINT_LE);
    const __mmask16 step_a_le_b  = _mm512_cmp_epu32_mask(step_a, b, _MM_CMPINT_LE);
    const __mmask16 t32_ab       = static_cast<__mmask16>(a_le_b & a_le_lvmax & step_a_le_b);

    const __mmask16 a_le_endB      = _mm512_cmp_epu32_mask(a, lo_end_B, _MM_CMPINT_LE);
    const __mmask16 step_a_le_endB = _mm512_cmp_epu32_mask(step_a, lo_end_B, _MM_CMPINT_LE);
    const __mmask16 slab3          = static_cast<__mmask16>(
        hA_lt_hB & hB_in_h & a_le_endB & a_le_lvmax & step_a_le_endB);

    // Call #3: step_hmid = tnum_step32(hv, hm, hA + 1) — slab2 middle word check.
    const __m512i hA_p1            = _mm512_add_epi32(hA, one);
    const __m512i hB_m1            = _mm512_sub_epi32(hB, one);
    const __mmask16 has_mid        = static_cast<__mmask16>(
        hA_lt_hB & _mm512_cmp_epu32_mask(hA_p1, hB, _MM_CMPINT_LT));
    const __m512i step_hmid        = tnum_step32_zmm16(hv, hm, hA_p1);
    const __mmask16 hAp1_le_hvmax  = _mm512_cmp_epu32_mask(hA_p1, hv_max, _MM_CMPINT_LE);
    const __mmask16 step_h_le_hBm1 = _mm512_cmp_epu32_mask(step_hmid, hB_m1, _MM_CMPINT_LE);
    const __mmask16 slab2          = static_cast<__mmask16>(
        has_mid & hAp1_le_hvmax & step_h_le_hBm1 & t32_ab);

    return static_cast<__mmask16>(valid & (same_hi | slab1 | slab2 | slab3));
}

// Helper: unpack __mmask16 into 16 uint8_t bytes (0 or 1).
static inline void store_mask16_u8(__mmask16 mask, uint8_t* dst) noexcept {
    // Convert 16 mask bits into 16 0x00/0x01 bytes using AVX-512BW or pure AVX-512F + storeu.
#if defined(__AVX512BW__) && defined(__AVX512VL__)
    const __m128i ones = _mm_set1_epi8(1);
    const __m128i res  = _mm_maskz_mov_epi8(mask, ones);
    _mm_storeu_si128(reinterpret_cast<__m128i*>(dst), res);
#else
    for (int k = 0; k < 16; ++k) {
        dst[k] = static_cast<uint8_t>((mask >> k) & 1u);
    }
#endif
}

#endif // BPFCERT_HAS_AVX512

// ============================================================================
// Batch Dispatch Functions (Arbitrary N with Masked Tail Support)
// ============================================================================

inline void tnum_step32_batch(
    const uint32_t* v,
    const uint32_t* m,
    const uint32_t* lo,
    uint32_t* out_y,
    uint8_t* out_ok,
    std::size_t n
) noexcept {
    std::size_t i = 0;
#if BPFCERT_HAS_AVX512
    const __m512i zero = _mm512_setzero_si512();
    for (; i + 16 <= n; i += 16) {
        const __m512i vv   = _mm512_loadu_si512(v + i);
        const __m512i mm   = _mm512_loadu_si512(m + i);
        const __m512i lolo = _mm512_loadu_si512(lo + i);

        const __mmask16 wf     = _mm512_testn_epi32_mask(vv, mm);
        const __m512i vmax     = _mm512_or_si512(vv, mm);
        const __mmask16 in_rng = _mm512_cmp_epu32_mask(lolo, vmax, _MM_CMPINT_LE);
        const __mmask16 ok     = static_cast<__mmask16>(wf & in_rng);

        const __m512i stepped = tnum_step32_zmm16(vv, mm, lolo);
        const __m512i clean_y = _mm512_mask_mov_epi32(zero, ok, stepped);

        _mm512_storeu_si512(out_y + i, clean_y);
        store_mask16_u8(ok, out_ok + i);
    }
    if (i < n) {
        const std::size_t rem = n - i;
        const __mmask16 tail  = static_cast<__mmask16>((1u << rem) - 1u);
        const __m512i vv      = _mm512_maskz_loadu_epi32(tail, v + i);
        const __m512i mm      = _mm512_maskz_loadu_epi32(tail, m + i);
        const __m512i lolo    = _mm512_maskz_loadu_epi32(tail, lo + i);

        const __mmask16 wf     = _mm512_testn_epi32_mask(vv, mm);
        const __m512i vmax     = _mm512_or_si512(vv, mm);
        const __mmask16 in_rng = _mm512_cmp_epu32_mask(lolo, vmax, _MM_CMPINT_LE);
        const __mmask16 ok     = static_cast<__mmask16>(wf & in_rng & tail);

        const __m512i stepped = tnum_step32_zmm16(vv, mm, lolo);
        const __m512i clean_y = _mm512_mask_mov_epi32(zero, ok, stepped);

        _mm512_mask_storeu_epi32(out_y + i, tail, clean_y);
        alignas(16) uint8_t ok_buf[16];
        store_mask16_u8(ok, ok_buf);
        std::memcpy(out_ok + i, ok_buf, rem);
    }
#else
    for (; i < n; ++i) {
        const StepResult32 r = tnum_step32_scalar(v[i], m[i], lo[i]);
        out_y[i]  = r.value;
        out_ok[i] = r.ok ? 1u : 0u;
    }
#endif
}

inline void box64_32_nonempty_batch(
    const uint32_t* hv, const uint32_t* hm,
    const uint32_t* lv, const uint32_t* lm,
    const uint32_t* hA, const uint32_t* lA,
    const uint32_t* hB, const uint32_t* lB,
    const uint32_t* a,  const uint32_t* b,
    uint8_t* out_nonempty,
    std::size_t n
) noexcept {
    std::size_t i = 0;
#if BPFCERT_HAS_AVX512
    for (; i + 16 <= n; i += 16) {
        const __mmask16 ne = box64_32_nonempty_zmm16(
            _mm512_loadu_si512(hv + i), _mm512_loadu_si512(hm + i),
            _mm512_loadu_si512(lv + i), _mm512_loadu_si512(lm + i),
            _mm512_loadu_si512(hA + i), _mm512_loadu_si512(lA + i),
            _mm512_loadu_si512(hB + i), _mm512_loadu_si512(lB + i),
            _mm512_loadu_si512(a + i),  _mm512_loadu_si512(b + i)
        );
        store_mask16_u8(ne, out_nonempty + i);
    }
    if (i < n) {
        const std::size_t rem = n - i;
        const __mmask16 tail  = static_cast<__mmask16>((1u << rem) - 1u);
        const __mmask16 ne = box64_32_nonempty_zmm16(
            _mm512_maskz_loadu_epi32(tail, hv + i), _mm512_maskz_loadu_epi32(tail, hm + i),
            _mm512_maskz_loadu_epi32(tail, lv + i), _mm512_maskz_loadu_epi32(tail, lm + i),
            _mm512_maskz_loadu_epi32(tail, hA + i), _mm512_maskz_loadu_epi32(tail, lA + i),
            _mm512_maskz_loadu_epi32(tail, hB + i), _mm512_maskz_loadu_epi32(tail, lB + i),
            _mm512_maskz_loadu_epi32(tail, a + i),  _mm512_maskz_loadu_epi32(tail, b + i)
        );
        alignas(16) uint8_t ne_buf[16];
        store_mask16_u8(static_cast<__mmask16>(ne & tail), ne_buf);
        std::memcpy(out_nonempty + i, ne_buf, rem);
    }
#else
    for (; i < n; ++i) {
        out_nonempty[i] = box64_32_nonempty_scalar(
            hv[i], hm[i], lv[i], lm[i],
            hA[i], lA[i], hB[i], lB[i],
            a[i], b[i]
        ) ? 1u : 0u;
    }
#endif
}

} // namespace bpfcert

#if defined(_MSC_VER)
#pragma float_control(pop)
#endif
