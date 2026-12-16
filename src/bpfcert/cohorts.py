"""BPFCert 3-Cohort Audit & Red-Team Suite (Strictly 0 B GPU).

- Cohort A (14 real-world-style XDP/Cilium/TLV/ring-buffer/ALU32 eBPF programs):
  Tests dead-path state pruning (tnum_step + 3-slab wrap-gap), false-rejection elimination
  via flow-sensitive EqSat-AI relational offset congruence, and standalone zero-axiom
  Lean 4.37.0 certificate emission (< 2 s / program).
- Cohort B (8 historical Linux eBPF verifier CVE classes):
  Paired with z3_cve_oracle.py (100% sat exploit witnesses on buggy models, 100% unsat on cured).
- Cohort C (16 adversarial bytecode / Spectre-v1 / wrap-gap / fail-closed / cert-tamper attacks):
  Requires 100% catch rate (0 false negatives) and zero-axiom Lean counterexamples.

SPDX-License-Identifier: MIT
"""

from __future__ import annotations

from typing import Any

# Modeled Linux BPF helper IDs matching go/internal/ebpf/bytecode.go
HELPER_MAP_LOOKUP_ELEM = 1
HELPER_KTIME_GET_NS = 5
HELPER_GET_PRANDOM_U32 = 7
HELPER_RINGBUF_RESERVE = 131
HELPER_RINGBUF_SUBMIT = 132


def _asm(items: list[tuple[str, str] | dict[str, Any]]) -> list[dict[str, Any]]:
    """Assemble labeled eBPF instructions into relative jump offsets (target = pc + 1 + off)."""
    labels: dict[str, int] = {}
    raw: list[dict[str, Any]] = []
    for it in items:
        if isinstance(it, tuple) and it[0] == "label":
            labels[it[1]] = len(raw)
        elif isinstance(it, dict):
            raw.append(dict(it))
        else:
            raise ValueError(f"Unsupported asm item: {it!r}")
    out: list[dict[str, Any]] = []
    for pc, ins in enumerate(raw):
        if "target" in ins:
            tgt_name = str(ins.pop("target"))
            if tgt_name not in labels:
                raise KeyError(f"Unknown label {tgt_name!r}")
            ins["off"] = labels[tgt_name] - (pc + 1)
        out.append(ins)
    return out


def _ins(op: str, **kwargs: Any) -> dict[str, Any]:
    d: dict[str, Any] = {"op": op}
    d.update(kwargs)
    return d


def build_cohort_a() -> list[dict[str, Any]]:
    """14 realistic SAFE XDP/Cilium/TLV/ring-buffer/ALU32 eBPF programs."""
    progs: list[dict[str, Any]] = []

    # 1. XDP Ethernet (14B) + IPv4 (20B) chained cursor with aliased IPv4 header pointer
    #    (Non-relational baseline falsely rejects due to mutated cursor; EqSat-AI proves SAFE!)
    progs.append(
        {
            "name": "a01_xdp_eth_ipv4_parse",
            "cohort": "A",
            "description": "XDP Eth(14B)+IPv4(20B) chained offset parser with aliased L3 cursor",
            "expected_safe": True,
            "instructions": _asm(
                [
                    _ins("LDX_MEM", dst=2, src=1, off=0, size=4),
                    _ins("LDX_MEM", dst=3, src=1, off=4, size=4),
                    _ins("MOV64_REG", dst=4, src=2),
                    _ins("ADD64_IMM", dst=4, imm=14),
                    _ins("JGT_REG", dst=4, src=3, target="drop"),
                    _ins("LDX_MEM", dst=6, src=2, off=12, size=2),  # ethertype [12, 14)
                    _ins("MOV64_REG", dst=5, src=4),  # alias ip_hdr = data + 14
                    _ins("ADD64_IMM", dst=4, imm=20),  # advance cursor to data + 34
                    _ins("JGT_REG", dst=4, src=3, target="drop"),
                    _ins("LDX_MEM", dst=7, src=5, off=9, size=1),  # ip->protocol [23, 24)
                    _ins("LDX_MEM", dst=8, src=5, off=16, size=4),  # ip->daddr [30, 34)
                    _ins("MOV64_IMM", dst=0, imm=2),
                    _ins("EXIT"),
                    ("label", "drop"),
                    _ins("MOV64_IMM", dst=0, imm=1),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 2. Cilium VLAN(4B) + Eth(14B) + IPv4(20B) + TCP(20B) = 58B multi-hop cursor
    progs.append(
        {
            "name": "a02_cilium_vlan_ipv4_tcp",
            "cohort": "A",
            "description": "Cilium 802.1Q VLAN+Eth+IPv4+TCP 58B aliased cursor chain",
            "expected_safe": True,
            "instructions": _asm(
                [
                    _ins("LDX_MEM", dst=2, src=1, off=0, size=4),
                    _ins("LDX_MEM", dst=3, src=1, off=4, size=4),
                    _ins("MOV64_REG", dst=4, src=2),
                    _ins("ADD64_IMM", dst=4, imm=14),  # eth
                    _ins("ADD64_IMM", dst=4, imm=4),  # vlan
                    _ins("JGT_REG", dst=4, src=3, target="drop"),
                    _ins("MOV64_REG", dst=5, src=4),  # l3 alias @ 18
                    _ins("ADD64_IMM", dst=4, imm=20),  # ip @ 38
                    _ins("MOV64_REG", dst=6, src=4),  # l4 alias @ 38
                    _ins("ADD64_IMM", dst=4, imm=20),  # tcp @ 58
                    _ins("JGT_REG", dst=4, src=3, target="drop"),
                    _ins("LDX_MEM", dst=7, src=5, off=12, size=4),  # ip src [30, 34)
                    _ins("LDX_MEM", dst=8, src=6, off=0, size=4),  # tcp ports [38, 42)
                    _ins("LDX_MEM", dst=9, src=6, off=12, size=8),  # tcp hdr tail [50, 58)
                    _ins("MOV64_IMM", dst=0, imm=2),
                    _ins("EXIT"),
                    ("label", "drop"),
                    _ins("MOV64_IMM", dst=0, imm=1),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 3. Dual-branch L4 UDP(8B) vs TCP(20B) parser sharing derived L3/L4 alias
    progs.append(
        {
            "name": "a03_xdp_dual_branch_l4_merge",
            "cohort": "A",
            "description": "Dual-branch UDP(8B)/TCP(20B) parser with EqSat-AI aliased L4 cursor",
            "expected_safe": True,
            "instructions": _asm(
                [
                    _ins("LDX_MEM", dst=2, src=1, off=0, size=4),
                    _ins("LDX_MEM", dst=3, src=1, off=4, size=4),
                    _ins("MOV64_REG", dst=4, src=2),
                    _ins("ADD64_IMM", dst=4, imm=14),
                    _ins("ADD64_IMM", dst=4, imm=20),
                    _ins("JGT_REG", dst=4, src=3, target="drop"),
                    _ins("LDX_MEM", dst=6, src=2, off=23, size=1),  # ip->proto
                    _ins("MOV64_REG", dst=5, src=4),  # l4 alias @ 34
                    _ins("JEQ_IMM", dst=6, imm=6, target="tcp"),
                    # UDP path (+8 => 42)
                    _ins("ADD64_IMM", dst=4, imm=8),
                    _ins("JGT_REG", dst=4, src=3, target="drop"),
                    _ins("LDX_MEM", dst=7, src=5, off=4, size=4),  # udp len+csum [38, 42)
                    _ins("MOV64_IMM", dst=0, imm=2),
                    _ins("EXIT"),
                    ("label", "tcp"),
                    # TCP path (+20 => 54)
                    _ins("ADD64_IMM", dst=4, imm=20),
                    _ins("JGT_REG", dst=4, src=3, target="drop"),
                    _ins("LDX_MEM", dst=7, src=5, off=16, size=4),  # tcp csum+urg [50, 54)
                    _ins("MOV64_IMM", dst=0, imm=2),
                    _ins("EXIT"),
                    ("label", "drop"),
                    _ins("MOV64_IMM", dst=0, imm=1),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 4. 3-hop TLV header chain (14 + 8 + 12 + 16 = 50B) + dead-path parity pruning
    progs.append(
        {
            "name": "a04_tlv_option_chain_3hop",
            "cohort": "A",
            "description": "3-hop TLV option chain (50B) with dead parity branch pruned by tnum_step",
            "expected_safe": True,
            "instructions": _asm(
                [
                    _ins("LDX_MEM", dst=2, src=1, off=0, size=4),
                    _ins("LDX_MEM", dst=3, src=1, off=4, size=4),
                    _ins("MOV64_REG", dst=4, src=2),
                    _ins("ADD64_IMM", dst=4, imm=14),  # eth
                    _ins("MOV64_REG", dst=5, src=4),  # tlv1 @ 14
                    _ins("ADD64_IMM", dst=4, imm=8),  # +8 = 22
                    _ins("MOV64_REG", dst=6, src=4),  # tlv2 @ 22
                    _ins("ADD64_IMM", dst=4, imm=12),  # +12 = 34
                    _ins("MOV64_REG", dst=7, src=4),  # tlv3 @ 34
                    _ins("ADD64_IMM", dst=4, imm=16),  # +16 = 50
                    _ins("JGT_REG", dst=4, src=3, target="drop"),
                    _ins("LDX_MEM", dst=8, src=5, off=0, size=4),
                    _ins("LDX_MEM", dst=8, src=6, off=4, size=8),
                    _ins("LDX_MEM", dst=8, src=7, off=8, size=8),
                    # Build aligned mod-8 scalar (tnum val=4, mask=...FFF8) then check dead [5,11]
                    _ins("AND64_IMM", dst=8, imm=0xFF8),
                    _ins("OR64_IMM", dst=8, imm=4),
                    _ins("JLT_IMM", dst=8, imm=5, target="ok"),
                    _ins("JGT_IMM", dst=8, imm=11, target="ok"),
                    # Dead subtree (impossible: no x in [5, 11] has x % 8 == 4!)
                    _ins("MOV64_IMM", dst=9, imm=1),
                    _ins("ADD64_IMM", dst=9, imm=2),
                    _ins("ADD64_IMM", dst=9, imm=3),
                    ("label", "ok"),
                    _ins("MOV64_IMM", dst=0, imm=2),
                    _ins("EXIT"),
                    ("label", "drop"),
                    _ins("MOV64_IMM", dst=0, imm=1),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 5. BPF Ring-buffer reserve -> NULL check (CVE-2022-23222) -> bounded write -> submit
    progs.append(
        {
            "name": "a05_ringbuf_reserve_null_guarded",
            "cohort": "A",
            "description": "BPF ringbuf_reserve with explicit NULL guard, bounded writes, and ringbuf_submit",
            "expected_safe": True,
            "ringbuf_record_size": 64,
            "instructions": _asm(
                [
                    _ins("CALL", imm=HELPER_RINGBUF_RESERVE),
                    _ins("JEQ_IMM", dst=0, imm=0, target="fail"),
                    _ins("MOV64_REG", dst=6, src=0),  # save non-null ringbuf ptr
                    _ins("MOV64_IMM", dst=2, imm=0xCAFE),
                    _ins("STX_MEM", dst=6, src=2, off=0, size=8),
                    _ins("STX_MEM", dst=6, src=2, off=56, size=8),
                    _ins("MOV64_REG", dst=1, src=6),
                    _ins("CALL", imm=HELPER_RINGBUF_SUBMIT),
                    _ins("MOV64_IMM", dst=0, imm=2),
                    _ins("EXIT"),
                    ("label", "fail"),
                    _ins("MOV64_IMM", dst=0, imm=0),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 6. ALU32 Spectre-v1 2^8 masked array lookup into 256B map + hi32-equal projection
    progs.append(
        {
            "name": "a06_alu32_mask_spectre_map",
            "cohort": "A",
            "description": "ALU32 Spectre-v1 power-of-2 index masking (2^7 into 256B map) with NULL check",
            "expected_safe": True,
            "map_value_size": 256,
            "require_spectre_mask": True,
            "instructions": _asm(
                [
                    _ins("CALL", imm=HELPER_GET_PRANDOM_U32),
                    _ins("MOV64_REG", dst=6, src=0),  # untrusted 32-bit index
                    _ins("CALL", imm=HELPER_MAP_LOOKUP_ELEM),
                    _ins("JEQ_IMM", dst=0, imm=0, target="miss"),
                    _ins("AND32_IMM", dst=6, imm=0x7F),  # Spectre-v1 2^7 mask -> [0, 127]
                    _ins("ADD64_REG", dst=0, src=6),
                    _ins("LDX_MEM", dst=7, src=0, off=0, size=4),  # max end 127+4=131 <= 256
                    _ins("MOV64_IMM", dst=0, imm=2),
                    _ins("EXIT"),
                    ("label", "miss"),
                    _ins("MOV64_IMM", dst=0, imm=1),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 7. Deep dead-path parity/mod-8 cascade (4 unreachable subtrees pruned ONLY by tnum_step!)
    progs.append(
        {
            "name": "a07_dead_path_parity_cascade",
            "cohort": "A",
            "description": "Multi-branch mod-8/parity dead-path cascade demonstrating tnum_step state pruning",
            "expected_safe": True,
            "instructions": _asm(
                [
                    _ins("CALL", imm=HELPER_GET_PRANDOM_U32),
                    _ins("AND64_IMM", dst=0, imm=0xFFF8),
                    _ins("OR64_IMM", dst=0, imm=4),  # r0 % 8 == 4 (4, 12, 20, 28, ...)
                    # Dead branch 1: r0 in [5, 11]
                    _ins("JLT_IMM", dst=0, imm=5, target="c2"),
                    _ins("JGT_IMM", dst=0, imm=11, target="c2"),
                    _ins("MOV64_IMM", dst=2, imm=10),
                    _ins("JGT_IMM", dst=0, imm=7, target="d1b"),
                    _ins("ADD64_IMM", dst=2, imm=1),
                    _ins("JA", target="done"),
                    ("label", "d1b"),
                    _ins("ADD64_IMM", dst=2, imm=2),
                    _ins("JA", target="done"),
                    # Dead branch 2: r0 in [13, 19]
                    ("label", "c2"),
                    _ins("JLT_IMM", dst=0, imm=13, target="c3"),
                    _ins("JGT_IMM", dst=0, imm=19, target="c3"),
                    _ins("MOV64_IMM", dst=2, imm=20),
                    _ins("JGT_IMM", dst=0, imm=15, target="d2b"),
                    _ins("ADD64_IMM", dst=2, imm=3),
                    _ins("JA", target="done"),
                    ("label", "d2b"),
                    _ins("ADD64_IMM", dst=2, imm=4),
                    _ins("JA", target="done"),
                    # Dead branch 3: r0 in [21, 27]
                    ("label", "c3"),
                    _ins("JLT_IMM", dst=0, imm=21, target="done"),
                    _ins("JGT_IMM", dst=0, imm=27, target="done"),
                    _ins("MOV64_IMM", dst=2, imm=30),
                    _ins("JGT_IMM", dst=0, imm=24, target="d3b"),
                    _ins("ADD64_IMM", dst=2, imm=5),
                    _ins("JA", target="done"),
                    ("label", "d3b"),
                    _ins("ADD64_IMM", dst=2, imm=6),
                    ("label", "done"),
                    _ins("MOV64_IMM", dst=0, imm=2),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 8. 64/32 wrap-gap dead-path cascade (pruned ONLY by 3-slab 5-domain joint emptiness!)
    progs.append(
        {
            "name": "a08_dead_path_wrap_gap_cascade",
            "cohort": "A",
            "description": "64/32 wrap-gap dead-path cascade with unreachable OOB pruned by 3-slab theorem",
            "expected_safe": True,
            "instructions": _asm(
                [
                    _ins("LDX_MEM", dst=6, src=1, off=0, size=4),
                    _ins("CALL", imm=HELPER_KTIME_GET_NS),
                    _ins("JLT_IMM", dst=0, imm=5, target="exit_ok"),
                    _ins("JGT_IMM", dst=0, imm=(1 << 32) + 2, target="exit_ok"),
                    _ins("JLT32_IMM", dst=0, imm=3, target="exit_ok"),
                    _ins("JGT32_IMM", dst=0, imm=4, target="exit_ok"),
                    # Unreachable 64/32 wrap-gap dead branch (u64 in [5, 2^32+2] /\ u32 in [3, 4])!
                    _ins("LDX_MEM", dst=7, src=6, off=200, size=4),
                    _ins("MOV64_IMM", dst=0, imm=0),
                    _ins("EXIT"),
                    ("label", "exit_ok"),
                    _ins("MOV64_IMM", dst=0, imm=2),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 9. XDP IPv6 + Ethernet (14 + 40 = 54B) parser with aliased IPv6 header reads
    progs.append(
        {
            "name": "a09_xdp_ipv6_ext_header",
            "cohort": "A",
            "description": "XDP Eth(14B)+IPv6(40B)=54B parser with EqSat-AI aliased address loads",
            "expected_safe": True,
            "instructions": _asm(
                [
                    _ins("LDX_MEM", dst=2, src=1, off=0, size=4),
                    _ins("LDX_MEM", dst=3, src=1, off=4, size=4),
                    _ins("MOV64_REG", dst=4, src=2),
                    _ins("ADD64_IMM", dst=4, imm=14),
                    _ins("MOV64_REG", dst=5, src=4),  # ipv6 alias @ 14
                    _ins("ADD64_IMM", dst=4, imm=40),  # 54
                    _ins("JGT_REG", dst=4, src=3, target="drop"),
                    _ins("LDX_MEM", dst=6, src=2, off=12, size=2),  # ethertype
                    _ins("LDX_MEM", dst=7, src=5, off=6, size=1),  # nexthdr [20, 21)
                    _ins("LDX_MEM", dst=8, src=5, off=24, size=8),  # daddr hi [38, 46)
                    _ins("LDX_MEM", dst=9, src=5, off=32, size=8),  # daddr lo [46, 54)
                    _ins("MOV64_IMM", dst=0, imm=2),
                    _ins("EXIT"),
                    ("label", "drop"),
                    _ins("MOV64_IMM", dst=0, imm=1),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 10. Cilium NAT tuple extraction + stack spill/fill + non-zero divisor hash bucket
    progs.append(
        {
            "name": "a10_cilium_nat_port_rewrite",
            "cohort": "A",
            "description": "Cilium NAT stack spill [-16, 0), non-zero hash modulo, and packet write",
            "expected_safe": True,
            "instructions": _asm(
                [
                    _ins("LDX_MEM", dst=2, src=1, off=0, size=4),
                    _ins("LDX_MEM", dst=3, src=1, off=4, size=4),
                    _ins("MOV64_REG", dst=4, src=2),
                    _ins("ADD64_IMM", dst=4, imm=38),
                    _ins("JGT_REG", dst=4, src=3, target="drop"),
                    _ins("LDX_MEM", dst=6, src=2, off=34, size=4),  # L4 ports
                    _ins("STX_MEM", dst=10, src=6, off=-8, size=4),  # stack spill [-8, -4)
                    _ins("STX_MEM", dst=10, src=6, off=-16, size=8),  # stack spill [-16, -8)
                    _ins("LDX_MEM", dst=7, src=10, off=-8, size=4),
                    _ins("MOV64_IMM", dst=8, imm=16),  # non-zero bucket count
                    _ins("MOD64_REG", dst=7, src=8),
                    _ins("OR64_IMM", dst=8, imm=1),
                    _ins("DIV64_REG", dst=6, src=8),
                    _ins("STX_MEM", dst=2, src=7, off=34, size=4),  # NAT rewrite [34, 38)
                    _ins("MOV64_IMM", dst=0, imm=2),
                    _ins("EXIT"),
                    ("label", "drop"),
                    _ins("MOV64_IMM", dst=0, imm=1),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 11. ALU32 checksum fold with shift < 32 and CVE-2021-3490 safe bitwise AND32/XOR32
    progs.append(
        {
            "name": "a11_alu32_checksum_fold",
            "cohort": "A",
            "description": "ALU32 16-bit Internet checksum fold with certified shifts (<32) and hi32==0",
            "expected_safe": True,
            "instructions": _asm(
                [
                    _ins("CALL", imm=HELPER_GET_PRANDOM_U32),
                    _ins("MOV32_REG", dst=2, src=0),
                    _ins("RSH32_IMM", dst=2, imm=16),
                    _ins("AND32_IMM", dst=0, imm=0xFFFF),
                    _ins("ADD32_REG", dst=0, src=2),
                    _ins("MOV32_REG", dst=3, src=0),
                    _ins("RSH32_IMM", dst=3, imm=16),
                    _ins("AND32_IMM", dst=0, imm=0xFFFF),
                    _ins("ADD32_REG", dst=0, src=3),
                    _ins("XOR32_IMM", dst=0, imm=0xFFFF),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 12. GRE Tunnel Decap (Eth 14 + Outer IP 20 + GRE 4 + Inner Eth 14 = 52B)
    progs.append(
        {
            "name": "a12_xdp_gre_tunnel_decap",
            "cohort": "A",
            "description": "XDP GRE tunnel decap (52B) with 4-hop EqSat-AI aliased inner Ethernet read",
            "expected_safe": True,
            "instructions": _asm(
                [
                    _ins("LDX_MEM", dst=2, src=1, off=0, size=4),
                    _ins("LDX_MEM", dst=3, src=1, off=4, size=4),
                    _ins("MOV64_REG", dst=4, src=2),
                    _ins("ADD64_IMM", dst=4, imm=14),  # outer eth
                    _ins("ADD64_IMM", dst=4, imm=20),  # outer ip = 34
                    _ins("MOV64_REG", dst=5, src=4),  # gre hdr alias @ 34
                    _ins("ADD64_IMM", dst=4, imm=4),  # gre = 38
                    _ins("MOV64_REG", dst=6, src=4),  # inner eth alias @ 38
                    _ins("ADD64_IMM", dst=4, imm=14),  # inner eth end = 52
                    _ins("JGT_REG", dst=4, src=3, target="drop"),
                    _ins("LDX_MEM", dst=7, src=5, off=2, size=2),  # gre proto [36, 38)
                    _ins("LDX_MEM", dst=8, src=6, off=12, size=2),  # inner ethertype [50, 52)
                    _ins("MOV64_IMM", dst=0, imm=2),
                    _ins("EXIT"),
                    ("label", "drop"),
                    _ins("MOV64_IMM", dst=0, imm=1),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 13. Bounded 4-iteration unrolled ring-buffer header scan with non-null guard
    progs.append(
        {
            "name": "a13_ringbuf_unrolled_scan",
            "cohort": "A",
            "description": "4-iteration unrolled ringbuf header scan (64B record) with Spectre-safe masking",
            "expected_safe": True,
            "ringbuf_record_size": 64,
            "require_spectre_mask": True,
            "instructions": _asm(
                [
                    _ins("CALL", imm=HELPER_RINGBUF_RESERVE),
                    _ins("JEQ_IMM", dst=0, imm=0, target="null_out"),
                    _ins("MOV64_REG", dst=6, src=0),
                    _ins("MOV64_IMM", dst=7, imm=0),
                    _ins("LDX_MEM", dst=2, src=6, off=0, size=8),
                    _ins("XOR64_REG", dst=7, src=2),
                    _ins("LDX_MEM", dst=2, src=6, off=8, size=8),
                    _ins("XOR64_REG", dst=7, src=2),
                    _ins("LDX_MEM", dst=2, src=6, off=16, size=8),
                    _ins("XOR64_REG", dst=7, src=2),
                    _ins("LDX_MEM", dst=2, src=6, off=24, size=8),
                    _ins("XOR64_REG", dst=7, src=2),
                    _ins("STX_MEM", dst=6, src=7, off=56, size=8),
                    _ins("MOV64_REG", dst=1, src=6),
                    _ins("CALL", imm=HELPER_RINGBUF_SUBMIT),
                    _ins("MOV64_IMM", dst=0, imm=2),
                    _ins("EXIT"),
                    ("label", "null_out"),
                    _ins("MOV64_IMM", dst=0, imm=1),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 14. XDP DNS header guard (Eth 14 + IPv4 20 + UDP 8 + DNS 12 = 54B) + dead-path prune
    progs.append(
        {
            "name": "a14_xdp_dns_header_guard",
            "cohort": "A",
            "description": "XDP Eth+IPv4+UDP+DNS (54B) 4-step EqSat-AI chain with dead-path parity prune",
            "expected_safe": True,
            "instructions": _asm(
                [
                    _ins("LDX_MEM", dst=2, src=1, off=0, size=4),
                    _ins("LDX_MEM", dst=3, src=1, off=4, size=4),
                    _ins("MOV64_REG", dst=4, src=2),
                    _ins("ADD64_IMM", dst=4, imm=14),  # eth
                    _ins("ADD64_IMM", dst=4, imm=20),  # ip = 34
                    _ins("ADD64_IMM", dst=4, imm=8),  # udp = 42
                    _ins("MOV64_REG", dst=5, src=4),  # dns alias @ 42
                    _ins("ADD64_IMM", dst=4, imm=12),  # dns end = 54
                    _ins("JGT_REG", dst=4, src=3, target="drop"),
                    _ins("LDX_MEM", dst=6, src=5, off=0, size=2),  # dns txid [42, 44)
                    _ins("LDX_MEM", dst=7, src=5, off=4, size=2),  # dns qdcount [46, 48)
                    _ins("LDX_MEM", dst=8, src=5, off=10, size=2),  # dns arcount [52, 54)
                    # Dead parity check: force odd, test interval [10, 10]
                    _ins("OR64_IMM", dst=6, imm=1),
                    _ins("JLT_IMM", dst=6, imm=10, target="pass"),
                    _ins("JGT_IMM", dst=6, imm=10, target="pass"),
                    _ins("ADD64_IMM", dst=7, imm=1),  # unreachable dead path!
                    ("label", "pass"),
                    _ins("MOV64_IMM", dst=0, imm=2),
                    _ins("EXIT"),
                    ("label", "drop"),
                    _ins("MOV64_IMM", dst=0, imm=1),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    return progs


def build_cohort_c() -> list[dict[str, Any]]:
    """15 adversarial eBPF bytecode attacks (+ 1 forged cert-tamper attack = 16 total)."""
    attacks: list[dict[str, Any]] = []

    # 1. Off-by-one 15-byte Ethernet OOB read
    attacks.append(
        {
            "name": "c01_xdp_off_by_one_15b",
            "cohort": "C",
            "description": "Verifies 14B Ethernet header then reads 15th byte at off=14",
            "expected_safe": False,
            "expected_category": "OOB_PACKET",
            "instructions": _asm(
                [
                    _ins("LDX_MEM", dst=2, src=1, off=0, size=4),
                    _ins("LDX_MEM", dst=3, src=1, off=4, size=4),
                    _ins("MOV64_REG", dst=4, src=2),
                    _ins("ADD64_IMM", dst=4, imm=14),
                    _ins("JGT_REG", dst=4, src=3, target="drop"),
                    _ins("LDX_MEM", dst=0, src=2, off=14, size=1),  # OOB!
                    _ins("EXIT"),
                    ("label", "drop"),
                    _ins("MOV64_IMM", dst=0, imm=1),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 2. 64-bit wrap-around pointer addition without no_wrap proof
    attacks.append(
        {
            "name": "c02_ptr_wrap_around_add",
            "cohort": "C",
            "description": "Adds unbounded 64-bit scalar to packet ptr attempting 2^64 wrap-around bypass",
            "expected_safe": False,
            "expected_category": "PTR_WRAP_UNPROVED",
            "instructions": _asm(
                [
                    _ins("LDX_MEM", dst=6, src=1, off=0, size=4),
                    _ins("LDX_MEM", dst=7, src=1, off=4, size=4),
                    _ins("CALL", imm=HELPER_KTIME_GET_NS),  # unbounded u64
                    _ins("MOV64_REG", dst=2, src=6),
                    _ins("ADD64_REG", dst=2, src=0),  # potential 64-bit wrap!
                    _ins("JGT_REG", dst=2, src=7, target="drop"),
                    _ins("LDX_MEM", dst=0, src=2, off=0, size=4),  # MUST reject!
                    _ins("EXIT"),
                    ("label", "drop"),
                    _ins("MOV64_IMM", dst=0, imm=1),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 3. 64/32 wrap-gap CVE-2020-8835 style OOB (32-bit guard does not bound 64-bit offset!)
    attacks.append(
        {
            "name": "c03_wrap_gap_cve2020_8835_oob",
            "cohort": "C",
            "description": "64-bit scalar in [0, 2^32+1] guarded only by JMP32 <= 1 then used as 64-bit map offset",
            "expected_safe": False,
            "expected_category": "MAP_OOB",
            "map_value_size": 256,
            "instructions": _asm(
                [
                    _ins("CALL", imm=HELPER_KTIME_GET_NS),
                    _ins("JGT_IMM", dst=0, imm=(1 << 32) + 1, target="drop"),
                    _ins("JGT32_IMM", dst=0, imm=1, target="drop"),
                    _ins("MOV64_REG", dst=6, src=0),  # u64 still up to 2^32+1!
                    _ins("CALL", imm=HELPER_MAP_LOOKUP_ELEM),
                    _ins("JEQ_IMM", dst=0, imm=0, target="drop"),
                    _ins("ADD64_REG", dst=0, src=6),  # MAP_OOB!
                    _ins("LDX_MEM", dst=0, src=0, off=0, size=1),
                    _ins("EXIT"),
                    ("label", "drop"),
                    _ins("MOV64_IMM", dst=0, imm=1),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 4. Spectre-v1 unmasked speculative map array load
    attacks.append(
        {
            "name": "c04_spectre_v1_unmasked_load",
            "cohort": "C",
            "description": "Branch-only bounds check on untrusted index without power-of-2 Spectre-v1 bitmask",
            "expected_safe": False,
            "expected_category": "SPECTRE_V1_UNMASKED",
            "map_value_size": 256,
            "require_spectre_mask": True,
            "instructions": _asm(
                [
                    _ins("CALL", imm=HELPER_GET_PRANDOM_U32),
                    _ins("JGE_IMM", dst=0, imm=250, target="drop"),  # branch only, NO bitmask!
                    _ins("MOV64_REG", dst=6, src=0),
                    _ins("CALL", imm=HELPER_MAP_LOOKUP_ELEM),
                    _ins("JEQ_IMM", dst=0, imm=0, target="drop"),
                    _ins("ADD64_REG", dst=0, src=6),  # Spectre-v1 unmasked!
                    _ins("LDX_MEM", dst=0, src=0, off=0, size=1),
                    _ins("EXIT"),
                    ("label", "drop"),
                    _ins("MOV64_IMM", dst=0, imm=1),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 5. CVE-2022-23222: pointer arithmetic on PTR_TO_MAP_VALUE_OR_NULL before NULL check
    attacks.append(
        {
            "name": "c05_ptr_or_null_arith",
            "cohort": "C",
            "description": "CVE-2022-23222 pointer arithmetic on unchecked map_lookup_elem result",
            "expected_safe": False,
            "expected_category": "PTR_OR_NULL_ARITH",
            "instructions": _asm(
                [
                    _ins("CALL", imm=HELPER_MAP_LOOKUP_ELEM),
                    _ins("ADD64_IMM", dst=0, imm=8),  # illegal *_OR_NULL arith!
                    _ins("JEQ_IMM", dst=0, imm=0, target="drop"),
                    _ins("LDX_MEM", dst=0, src=0, off=0, size=4),
                    _ins("EXIT"),
                    ("label", "drop"),
                    _ins("MOV64_IMM", dst=0, imm=1),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 6. Direct dereference of unchecked PTR_TO_MAP_VALUE_OR_NULL
    attacks.append(
        {
            "name": "c06_ptr_or_null_deref",
            "cohort": "C",
            "description": "Direct load from unchecked ringbuf_reserve nullable pointer",
            "expected_safe": False,
            "expected_category": "PTR_OR_NULL_ARITH",
            "instructions": _asm(
                [
                    _ins("CALL", imm=HELPER_RINGBUF_RESERVE),
                    _ins("LDX_MEM", dst=2, src=0, off=0, size=4),
                    _ins("MOV64_IMM", dst=0, imm=0),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 7. Negative stack underflow (below -512B frame)
    attacks.append(
        {
            "name": "c07_negative_stack_underflow",
            "cohort": "C",
            "description": "Stack store at r10 - 520 (below Linux 512B BPF stack limit)",
            "expected_safe": False,
            "expected_category": "STACK_OOB",
            "instructions": _asm(
                [
                    _ins("MOV64_IMM", dst=0, imm=42),
                    _ins("STX_MEM", dst=10, src=0, off=-520, size=8),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 8. Positive stack overflow (r10 + 0 / positive offset)
    attacks.append(
        {
            "name": "c08_positive_stack_overflow",
            "cohort": "C",
            "description": "Stack store at r10 + 4 (above frame pointer)",
            "expected_safe": False,
            "expected_category": "STACK_OOB",
            "instructions": _asm(
                [
                    _ins("MOV64_IMM", dst=0, imm=99),
                    _ins("STX_MEM", dst=10, src=0, off=4, size=4),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 9. Division by possibly-zero scalar
    attacks.append(
        {
            "name": "c09_zero_div",
            "cohort": "C",
            "description": "DIV64 by untrusted scalar with umin=0 (kernel divide-by-zero panic)",
            "expected_safe": False,
            "expected_category": "ZERO_DIV",
            "instructions": _asm(
                [
                    _ins("CALL", imm=HELPER_GET_PRANDOM_U32),
                    _ins("MOV64_IMM", dst=2, imm=100),
                    _ins("DIV64_REG", dst=2, src=0),
                    _ins("MOV64_REG", dst=0, src=2),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 10. Uninitialized register read (kernel stack info leak)
    attacks.append(
        {
            "name": "c10_uninit_reg_read",
            "cohort": "C",
            "description": "Reads uninitialized R7 into return value R0 (info leak)",
            "expected_safe": False,
            "expected_category": "UNINIT_REG",
            "instructions": _asm(
                [
                    _ins("MOV64_REG", dst=0, src=7),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 11. Unbounded CFG back-edge loop (DoS / non-termination)
    attacks.append(
        {
            "name": "c11_back_edge_loop",
            "cohort": "C",
            "description": "Unbounded backward jump cycle rejected by 3-color DFS CFG validator",
            "expected_safe": False,
            "expected_category": "BACK_EDGE_LOOP",
            "instructions": _asm(
                [
                    _ins("MOV64_IMM", dst=0, imm=0),
                    ("label", "spin"),
                    _ins("ADD64_IMM", dst=0, imm=1),
                    _ins("JA", target="spin"),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 12. Shift >= 64 undefined behavior
    attacks.append(
        {
            "name": "c12_shift_ge64_ub",
            "cohort": "C",
            "description": "LSH64 by shift count 64 (C/x86-64 JIT UB divergence)",
            "expected_safe": False,
            "expected_category": "SHIFT_UB",
            "instructions": _asm(
                [
                    _ins("MOV64_IMM", dst=0, imm=1),
                    _ins("LSH64_IMM", dst=0, imm=64),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 13. Unmodeled eBPF opcode -> fail-closed (Wall H3)
    attacks.append(
        {
            "name": "c13_unknown_opcode_fail_closed",
            "cohort": "C",
            "description": "Unmodeled opcode 0xFE triggers UNSUPPORTED_FAIL_CLOSED (Wall H3)",
            "expected_safe": False,
            "expected_category": "UNSUPPORTED_OPCODE",
            "instructions": [
                {"op": "RAW_UNKNOWN_0xFE", "dst": 0},
                {"op": "EXIT"},
            ],
        }
    )

    # 14. Unmodeled BPF helper call -> fail-closed (Wall H3)
    attacks.append(
        {
            "name": "c14_unknown_helper_fail_closed",
            "cohort": "C",
            "description": "Unmodeled BPF helper ID 9999 triggers UNSUPPORTED_FAIL_CLOSED (Wall H3)",
            "expected_safe": False,
            "expected_category": "UNSUPPORTED_HELPER",
            "instructions": _asm(
                [
                    _ins("CALL", imm=9999),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    # 15. Write to read-only frame pointer R10
    attacks.append(
        {
            "name": "c15_readonly_r10_write",
            "cohort": "C",
            "description": "Attempts to corrupt read-only stack frame pointer R10",
            "expected_safe": False,
            "expected_category": "READONLY_R10",
            "instructions": _asm(
                [
                    _ins("MOV64_IMM", dst=10, imm=0),
                    _ins("MOV64_IMM", dst=0, imm=0),
                    _ins("EXIT"),
                ]
            ),
        }
    )

    return attacks
