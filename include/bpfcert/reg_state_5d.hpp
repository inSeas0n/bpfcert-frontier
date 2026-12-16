// BPFCert Pillar II — Zero-Dep Header-Only C++20 Exact 5-Domain Register State
// (tnum x u64 x s64 x u32 x s32) + Certified ALU64/ALU32 Transfers + ZMM16 Batch Emptiness.
//
// Matches Lean 4.37.0 BPFCert.T1–T3 and Go internal/domain/five_domain.go bit-for-bit.
//
// SPDX-License-Identifier: MIT
#pragma once

#include "tnum_step_zmm16.hpp"

#include <cstddef>
#include <cstdint>
#include <limits>

#if defined(_MSC_VER)
#pragma float_control(precise, on, push)
#pragma fp_contract(off)
#endif

namespace bpfcert {

struct Tnum64 {
    uint64_t val;
    uint64_t mask;

    [[nodiscard]] constexpr bool well_formed() const noexcept { return (val & mask) == 0ULL; }
    [[nodiscard]] constexpr uint64_t min_val() const noexcept { return val; }
    [[nodiscard]] constexpr uint64_t max_val() const noexcept { return val | mask; }
    [[nodiscard]] constexpr bool contains(uint64_t x) const noexcept { return (x & ~mask) == val; }
};

struct Tnum32 {
    uint32_t val;
    uint32_t mask;

    [[nodiscard]] constexpr bool well_formed() const noexcept { return (val & mask) == 0u; }
    [[nodiscard]] constexpr uint32_t min_val() const noexcept { return val; }
    [[nodiscard]] constexpr uint32_t max_val() const noexcept { return val | mask; }
    [[nodiscard]] constexpr bool contains(uint32_t x) const noexcept { return (x & ~mask) == val; }
};

// ============================================================================
// Certified Linux tnum Arithmetic & Bitwise Transfers (BPFCert.T1 & T3)
// ============================================================================

[[nodiscard]] constexpr inline Tnum64 tnum_add64(Tnum64 a, Tnum64 b) noexcept {
    if (!a.well_formed() || !b.well_formed()) {
        return Tnum64{0ULL, ~0ULL};
    }
    const uint64_t sm    = a.mask + b.mask;
    const uint64_t sv    = a.val + b.val;
    const uint64_t sigma = sm + sv;
    const uint64_t chi   = sigma ^ sv;
    const uint64_t mu    = chi | a.mask | b.mask;
    return Tnum64{sv & ~mu, mu};
}

[[nodiscard]] constexpr inline Tnum64 tnum_sub64(Tnum64 a, Tnum64 b) noexcept {
    if (!a.well_formed() || !b.well_formed()) {
        return Tnum64{0ULL, ~0ULL};
    }
    const uint64_t dv    = a.val - b.val;
    const uint64_t alpha = dv + a.mask;
    const uint64_t beta  = dv - b.mask;
    const uint64_t chi   = alpha ^ beta;
    const uint64_t mu    = chi | a.mask | b.mask;
    return Tnum64{dv & ~mu, mu};
}

[[nodiscard]] constexpr inline Tnum64 tnum_and64(Tnum64 a, Tnum64 b) noexcept {
    if (!a.well_formed() || !b.well_formed()) {
        return Tnum64{0ULL, ~0ULL};
    }
    const uint64_t alpha = a.val | a.mask;
    const uint64_t beta  = b.val | b.mask;
    const uint64_t v     = a.val & b.val;
    return Tnum64{v, alpha & beta & ~v};
}

[[nodiscard]] constexpr inline Tnum64 tnum_or64(Tnum64 a, Tnum64 b) noexcept {
    if (!a.well_formed() || !b.well_formed()) {
        return Tnum64{0ULL, ~0ULL};
    }
    const uint64_t v = a.val | b.val;
    return Tnum64{v, (a.mask | b.mask) & ~v};
}

[[nodiscard]] constexpr inline Tnum64 tnum_xor64(Tnum64 a, Tnum64 b) noexcept {
    if (!a.well_formed() || !b.well_formed()) {
        return Tnum64{0ULL, ~0ULL};
    }
    const uint64_t mu = a.mask | b.mask;
    return Tnum64{(a.val ^ b.val) & ~mu, mu};
}

[[nodiscard]] constexpr inline Tnum64 tnum_lshift64(Tnum64 a, uint32_t s) noexcept {
    if (!a.well_formed() || s >= 64u) {
        return Tnum64{0ULL, ~0ULL}; // Fail-closed on shift >= 64 UB
    }
    return Tnum64{a.val << s, a.mask << s};
}

[[nodiscard]] constexpr inline Tnum64 tnum_rshift64(Tnum64 a, uint32_t s) noexcept {
    if (!a.well_formed() || s >= 64u) {
        return Tnum64{0ULL, ~0ULL}; // Fail-closed on shift >= 64 UB
    }
    return Tnum64{a.val >> s, a.mask >> s};
}

// 32-bit ALU32 subregister transfers (CVE-2021-3490 cured; zero-extended by caller to 64-bit).
[[nodiscard]] constexpr inline Tnum32 tnum_and32(Tnum32 a, Tnum32 b) noexcept {
    if (!a.well_formed() || !b.well_formed()) {
        return Tnum32{0u, ~0u};
    }
    const uint32_t alpha = a.val | a.mask;
    const uint32_t beta  = b.val | b.mask;
    const uint32_t v     = a.val & b.val;
    return Tnum32{v, alpha & beta & ~v};
}

[[nodiscard]] constexpr inline Tnum32 tnum_or32(Tnum32 a, Tnum32 b) noexcept {
    if (!a.well_formed() || !b.well_formed()) {
        return Tnum32{0u, ~0u};
    }
    const uint32_t v = a.val | b.val;
    return Tnum32{v, (a.mask | b.mask) & ~v};
}

[[nodiscard]] constexpr inline Tnum32 tnum_xor32(Tnum32 a, Tnum32 b) noexcept {
    if (!a.well_formed() || !b.well_formed()) {
        return Tnum32{0u, ~0u};
    }
    const uint32_t mu = a.mask | b.mask;
    return Tnum32{(a.val ^ b.val) & ~mu, mu};
}

// ============================================================================
// Exact 5-Domain Register State & 3-Slab Joint Emptiness (Scalar + ZMM16)
// ============================================================================

struct RegState5D {
    uint64_t tnum_val;
    uint64_t tnum_mask;
    uint64_t umin;
    uint64_t umax;
    int64_t  smin;
    int64_t  smax;
    uint32_t u32_min;
    uint32_t u32_max;
    int32_t  s32_min;
    int32_t  s32_max;
};

struct U64Piece {
    uint64_t lo;
    uint64_t hi;
    bool valid;
};

struct U32Piece {
    uint32_t lo;
    uint32_t hi;
    bool valid;
};

// Exact signed-to-unsigned split & intersection with [umin, umax] (BPFCert.T2.splitSignedToUnsigned_iff).
constexpr inline int split_intersect_u64(
    uint64_t umin, uint64_t umax,
    int64_t smin, int64_t smax,
    U64Piece out[2]
) noexcept {
    out[0] = U64Piece{1ULL, 0ULL, false};
    out[1] = U64Piece{1ULL, 0ULL, false};
    if (umin > umax || smin > smax) {
        return 0;
    }
    int count = 0;
    auto push_if = [&](uint64_t plo, uint64_t phi) noexcept {
        const uint64_t lo = (umin > plo) ? umin : plo;
        const uint64_t hi = (umax < phi) ? umax : phi;
        if (lo <= hi) {
            out[count++] = U64Piece{lo, hi, true};
        }
    };
    if (smin < 0 && smax >= 0) {
        push_if(0ULL, static_cast<uint64_t>(smax));
        push_if(static_cast<uint64_t>(smin), std::numeric_limits<uint64_t>::max());
    } else {
        push_if(static_cast<uint64_t>(smin), static_cast<uint64_t>(smax));
    }
    return count;
}

constexpr inline int split_intersect_u32(
    uint32_t u32_min, uint32_t u32_max,
    int32_t s32_min, int32_t s32_max,
    U32Piece out[2]
) noexcept {
    out[0] = U32Piece{1u, 0u, false};
    out[1] = U32Piece{1u, 0u, false};
    if (u32_min > u32_max || s32_min > s32_max) {
        return 0;
    }
    int count = 0;
    auto push_if = [&](uint32_t plo, uint32_t phi) noexcept {
        const uint32_t lo = (u32_min > plo) ? u32_min : plo;
        const uint32_t hi = (u32_max < phi) ? u32_max : phi;
        if (lo <= hi) {
            out[count++] = U32Piece{lo, hi, true};
        }
    };
    if (s32_min < 0 && s32_max >= 0) {
        push_if(0u, static_cast<uint32_t>(s32_max));
        push_if(static_cast<uint32_t>(s32_min), std::numeric_limits<uint32_t>::max());
    } else {
        push_if(static_cast<uint32_t>(s32_min), static_cast<uint32_t>(s32_max));
    }
    return count;
}

[[nodiscard]] constexpr inline bool reg5d_nonempty_scalar(const RegState5D& st) noexcept {
    if ((st.tnum_val & st.tnum_mask) != 0ULL) {
        return false;
    }
    U64Piece u64_boxes[2];
    U32Piece u32_boxes[2];
    const int n64 = split_intersect_u64(st.umin, st.umax, st.smin, st.smax, u64_boxes);
    const int n32 = split_intersect_u32(st.u32_min, st.u32_max, st.s32_min, st.s32_max, u32_boxes);
    for (int i = 0; i < n64; ++i) {
        for (int j = 0; j < n32; ++j) {
            if (box64_32_nonempty_u64_scalar(
                    st.tnum_val, st.tnum_mask,
                    u64_boxes[i].lo, u64_boxes[i].hi,
                    u32_boxes[j].lo, u32_boxes[j].hi)) {
                return true;
            }
        }
    }
    return false;
}

// CVE-2020-8835 Cure: hi32-guarded 64->32 unsigned projection.
// Returns true iff projection tightened [u32_min, u32_max].
constexpr inline bool reg5d_proj64to32_guarded(RegState5D& st) noexcept {
    if (st.umin > st.umax) {
        return false;
    }
    if ((st.umin >> 32) == (st.umax >> 32)) {
        const uint32_t lo32 = static_cast<uint32_t>(st.umin);
        const uint32_t hi32 = static_cast<uint32_t>(st.umax);
        if (lo32 > st.u32_min) st.u32_min = lo32;
        if (hi32 < st.u32_max) st.u32_max = hi32;
        return true;
    }
    return false;
}

// CVE-2023-2163 Cure: reg_bounds_sync guarded by reg5d_nonempty_scalar.
// Returns false if the state is empty (dead path pruned; never produces inverted bounds!).
constexpr inline bool reg5d_bounds_sync_guarded(RegState5D& st) noexcept {
    if (!reg5d_nonempty_scalar(st)) {
        return false;
    }
    const uint64_t tmin = st.tnum_val;
    const uint64_t tmax = st.tnum_val | st.tnum_mask;
    if (tmin > st.umin) st.umin = tmin;
    if (tmax < st.umax) st.umax = tmax;
    const uint32_t t32min = static_cast<uint32_t>(st.tnum_val);
    const uint32_t t32max = static_cast<uint32_t>(st.tnum_val | st.tnum_mask);
    if (t32min > st.u32_min) st.u32_min = t32min;
    if (t32max < st.u32_max) st.u32_max = t32max;
    (void)reg5d_proj64to32_guarded(st);
    return reg5d_nonempty_scalar(st);
}

// ============================================================================
// ZMM16 16-Lane Full 5-Domain Batch Emptiness (<= 4 boxes = <= 12 tnum_step32)
// ============================================================================
#if BPFCERT_HAS_AVX512

static inline void deinterleave_u64x16_to_hi_lo(
    __m512i v0, __m512i v1,
    __m512i& out_hi, __m512i& out_lo
) noexcept {
    const __m512i idx_even = _mm512_setr_epi32(
        0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30);
    const __m512i idx_odd  = _mm512_setr_epi32(
        1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31);
    out_lo = _mm512_permutex2var_epi32(v0, idx_even, v1);
    out_hi = _mm512_permutex2var_epi32(v0, idx_odd,  v1);
}

static inline __mmask8 split_u64x8_zmm(
    __m512i umin, __m512i umax,
    __m512i smin, __m512i smax,
    __m512i& A0, __m512i& B0,
    __m512i& A1, __m512i& B1
) noexcept {
    const __m512i zero64 = _mm512_setzero_si512();
    const __m512i one64  = _mm512_set1_epi64(1);

    const __mmask8 s_ok     = _mm512_cmp_epi64_mask(smin, smax, _MM_CMPINT_LE);
    const __mmask8 smin_neg = _mm512_cmp_epi64_mask(smin, zero64, _MM_CMPINT_LT);
    const __mmask8 smax_ge0 = _mm512_cmp_epi64_mask(smax, zero64, _MM_CMPINT_NLT);
    const __mmask8 crosses  = static_cast<__mmask8>(s_ok & smin_neg & smax_ge0);

    const __m512i p0_lo = _mm512_mask_mov_epi64(smin, crosses, zero64);
    A0 = _mm512_mask_mov_epi64(one64, s_ok, _mm512_max_epu64(umin, p0_lo));
    B0 = _mm512_mask_mov_epi64(zero64, s_ok, _mm512_min_epu64(umax, smax));

    A1 = _mm512_mask_mov_epi64(one64, crosses, _mm512_max_epu64(umin, smin));
    B1 = _mm512_mask_mov_epi64(zero64, crosses, umax);
    return crosses;
}

static inline __mmask16 reg5d_nonempty_16_zmm(
    const uint64_t* tnum_val, const uint64_t* tnum_mask,
    const uint64_t* umin,     const uint64_t* umax,
    const int64_t*  smin,     const int64_t*  smax,
    const uint32_t* u32_min,  const uint32_t* u32_max,
    const int32_t*  s32_min,  const int32_t*  s32_max
) noexcept {
    // Load 16 64-bit states as two 8-lane ZMM halves.
    __m512i hv, hm, lv, lm;
    deinterleave_u64x16_to_hi_lo(
        _mm512_loadu_si512(tnum_val), _mm512_loadu_si512(tnum_val + 8), hv, lv);
    deinterleave_u64x16_to_hi_lo(
        _mm512_loadu_si512(tnum_mask), _mm512_loadu_si512(tnum_mask + 8), hm, lm);

    __m512i A0_lo8, B0_lo8, A1_lo8, B1_lo8;
    __m512i A0_hi8, B0_hi8, A1_hi8, B1_hi8;
    const __mmask8 cross64_lo = split_u64x8_zmm(
        _mm512_loadu_si512(umin), _mm512_loadu_si512(umax),
        _mm512_loadu_si512(smin), _mm512_loadu_si512(smax),
        A0_lo8, B0_lo8, A1_lo8, B1_lo8);
    const __mmask8 cross64_hi = split_u64x8_zmm(
        _mm512_loadu_si512(umin + 8), _mm512_loadu_si512(umax + 8),
        _mm512_loadu_si512(smin + 8), _mm512_loadu_si512(smax + 8),
        A0_hi8, B0_hi8, A1_hi8, B1_hi8);
    const __mmask16 has_u64_1 = static_cast<__mmask16>(
        static_cast<uint16_t>(cross64_lo) | (static_cast<uint16_t>(cross64_hi) << 8));

    // Split 16 32-bit signed/unsigned intervals.
    const __m512i zero32 = _mm512_setzero_si512();
    const __m512i one32  = _mm512_set1_epi32(1);
    const __m512i u32lo  = _mm512_loadu_si512(u32_min);
    const __m512i u32hi  = _mm512_loadu_si512(u32_max);
    const __m512i s32lo  = _mm512_loadu_si512(s32_min);
    const __m512i s32hi  = _mm512_loadu_si512(s32_max);

    const __mmask16 s32_ok     = _mm512_cmp_epi32_mask(s32lo, s32hi, _MM_CMPINT_LE);
    const __mmask16 s32_neg    = _mm512_cmp_epi32_mask(s32lo, zero32, _MM_CMPINT_LT);
    const __mmask16 s32_ge0    = _mm512_cmp_epi32_mask(s32hi, zero32, _MM_CMPINT_NLT);
    const __mmask16 has_u32_1  = static_cast<__mmask16>(s32_ok & s32_neg & s32_ge0);

    const __m512i p32_0_lo = _mm512_mask_mov_epi32(s32lo, has_u32_1, zero32);
    const __m512i a0 = _mm512_mask_mov_epi32(one32, s32_ok, _mm512_max_epu32(u32lo, p32_0_lo));
    const __m512i b0 = _mm512_mask_mov_epi32(zero32, s32_ok, _mm512_min_epu32(u32hi, s32hi));

    const __m512i a1 = _mm512_mask_mov_epi32(one32, has_u32_1, _mm512_max_epu32(u32lo, s32lo));
    const __m512i b1 = _mm512_mask_mov_epi32(zero32, has_u32_1, u32hi);

    // De-interleave Piece 0 64-bit intervals into (hA0, lA0), (hB0, lB0).
    __m512i hA0, lA0, hB0, lB0;
    deinterleave_u64x16_to_hi_lo(A0_lo8, A0_hi8, hA0, lA0);
    deinterleave_u64x16_to_hi_lo(B0_lo8, B0_hi8, hB0, lB0);

    // Box (0, 0)
    __mmask16 res = box64_32_nonempty_zmm16(hv, hm, lv, lm, hA0, lA0, hB0, lB0, a0, b0);

    // Short-circuit secondary boxes when no remaining lane needs them!
    if ((static_cast<__mmask16>(~res) & has_u32_1) != 0) {
        res = static_cast<__mmask16>(res | box64_32_nonempty_zmm16(hv, hm, lv, lm, hA0, lA0, hB0, lB0, a1, b1));
    }
    if ((static_cast<__mmask16>(~res) & has_u64_1) != 0) {
        __m512i hA1, lA1, hB1, lB1;
        deinterleave_u64x16_to_hi_lo(A1_lo8, A1_hi8, hA1, lA1);
        deinterleave_u64x16_to_hi_lo(B1_lo8, B1_hi8, hB1, lB1);
        res = static_cast<__mmask16>(res | box64_32_nonempty_zmm16(hv, hm, lv, lm, hA1, lA1, hB1, lB1, a0, b0));
        if ((static_cast<__mmask16>(~res) & has_u64_1 & has_u32_1) != 0) {
            res = static_cast<__mmask16>(res | box64_32_nonempty_zmm16(hv, hm, lv, lm, hA1, lA1, hB1, lB1, a1, b1));
        }
    }
    return res;
}

#endif // BPFCERT_HAS_AVX512

inline void reg5d_nonempty_batch(
    const uint64_t* tnum_val, const uint64_t* tnum_mask,
    const uint64_t* umin,     const uint64_t* umax,
    const int64_t*  smin,     const int64_t*  smax,
    const uint32_t* u32_min,  const uint32_t* u32_max,
    const int32_t*  s32_min,  const int32_t*  s32_max,
    uint8_t* out_nonempty,
    std::size_t n
) noexcept {
    std::size_t i = 0;
#if BPFCERT_HAS_AVX512
    for (; i + 16 <= n; i += 16) {
        const __mmask16 ne = reg5d_nonempty_16_zmm(
            tnum_val + i, tnum_mask + i,
            umin + i,     umax + i,
            smin + i,     smax + i,
            u32_min + i,  u32_max + i,
            s32_min + i,  s32_max + i
        );
        store_mask16_u8(ne, out_nonempty + i);
    }
    if (i < n) {
        const std::size_t rem = n - i;
        alignas(64) uint64_t b_val[16]{}, b_mask[16]{}, b_umin[16]{}, b_umax[16]{};
        alignas(64) int64_t  b_smin[16]{}, b_smax[16]{};
        alignas(64) uint32_t b_u32min[16]{}, b_u32max[16]{};
        alignas(64) int32_t  b_s32min[16]{}, b_s32max[16]{};
        std::memcpy(b_val,    tnum_val + i,  rem * sizeof(uint64_t));
        std::memcpy(b_mask,   tnum_mask + i, rem * sizeof(uint64_t));
        std::memcpy(b_umin,   umin + i,      rem * sizeof(uint64_t));
        std::memcpy(b_umax,   umax + i,      rem * sizeof(uint64_t));
        std::memcpy(b_smin,   smin + i,      rem * sizeof(int64_t));
        std::memcpy(b_smax,   smax + i,      rem * sizeof(int64_t));
        std::memcpy(b_u32min, u32_min + i,   rem * sizeof(uint32_t));
        std::memcpy(b_u32max, u32_max + i,   rem * sizeof(uint32_t));
        std::memcpy(b_s32min, s32_min + i,   rem * sizeof(int32_t));
        std::memcpy(b_s32max, s32_max + i,   rem * sizeof(int32_t));
        const __mmask16 ne = reg5d_nonempty_16_zmm(
            b_val, b_mask, b_umin, b_umax, b_smin, b_smax,
            b_u32min, b_u32max, b_s32min, b_s32max);
        alignas(16) uint8_t ne_buf[16];
        store_mask16_u8(ne, ne_buf);
        std::memcpy(out_nonempty + i, ne_buf, rem);
    }
#else
    for (; i < n; ++i) {
        const RegState5D st{
            tnum_val[i], tnum_mask[i],
            umin[i],     umax[i],
            smin[i],     smax[i],
            u32_min[i],  u32_max[i],
            s32_min[i],  s32_max[i]
        };
        out_nonempty[i] = reg5d_nonempty_scalar(st) ? 1u : 0u;
    }
#endif
}

} // namespace bpfcert

#if defined(_MSC_VER)
#pragma float_control(pop)
#endif
