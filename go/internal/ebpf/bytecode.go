// Package ebpf defines BPFCert's fail-closed typed Linux eBPF ISA, CFG validator,
// canonical bytecode SHA-256 hasher, and 3-mode abstract interpreter
// (baseline non-relational, tnum_step + 3-slab, and full BPFCert with EqSat-AI).
//
// Wall H3: Any unmodeled opcode, unmodeled helper call, back-edge cycle, out-of-bounds
// jump, uninitialized register read, or R10 frame-pointer write fails closed.
//
// Zero external dependencies (Go stdlib only).
// SPDX-License-Identifier: MIT
package ebpf

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
)

// OpCode enumerates the supported Linux eBPF instructions. Any string outside
// ValidOpCodes triggers UNSUPPORTED_FAIL_CLOSED (Wall H3).
type OpCode string

const (
	// 64-bit ALU (register & immediate)
	OpMov64Imm  OpCode = "MOV64_IMM"
	OpMov64Reg  OpCode = "MOV64_REG"
	OpAdd64Imm  OpCode = "ADD64_IMM"
	OpAdd64Reg  OpCode = "ADD64_REG"
	OpSub64Imm  OpCode = "SUB64_IMM"
	OpSub64Reg  OpCode = "SUB64_REG"
	OpMul64Imm  OpCode = "MUL64_IMM"
	OpMul64Reg  OpCode = "MUL64_REG"
	OpDiv64Imm  OpCode = "DIV64_IMM"
	OpDiv64Reg  OpCode = "DIV64_REG"
	OpMod64Imm  OpCode = "MOD64_IMM"
	OpMod64Reg  OpCode = "MOD64_REG"
	OpAnd64Imm  OpCode = "AND64_IMM"
	OpAnd64Reg  OpCode = "AND64_REG"
	OpOr64Imm   OpCode = "OR64_IMM"
	OpOr64Reg   OpCode = "OR64_REG"
	OpXor64Imm  OpCode = "XOR64_IMM"
	OpXor64Reg  OpCode = "XOR64_REG"
	OpLsh64Imm  OpCode = "LSH64_IMM"
	OpLsh64Reg  OpCode = "LSH64_REG"
	OpRsh64Imm  OpCode = "RSH64_IMM"
	OpRsh64Reg  OpCode = "RSH64_REG"
	OpArsh64Imm OpCode = "ARSH64_IMM"

	// 32-bit ALU (zero-extends upper 32 bits of dst)
	OpMov32Imm OpCode = "MOV32_IMM"
	OpMov32Reg OpCode = "MOV32_REG"
	OpAdd32Imm OpCode = "ADD32_IMM"
	OpAdd32Reg OpCode = "ADD32_REG"
	OpSub32Imm OpCode = "SUB32_IMM"
	OpSub32Reg OpCode = "SUB32_REG"
	OpAnd32Imm OpCode = "AND32_IMM"
	OpAnd32Reg OpCode = "AND32_REG"
	OpOr32Imm  OpCode = "OR32_IMM"
	OpOr32Reg  OpCode = "OR32_REG"
	OpXor32Imm OpCode = "XOR32_IMM"
	OpXor32Reg OpCode = "XOR32_REG"
	OpLsh32Imm OpCode = "LSH32_IMM"
	OpLsh32Reg OpCode = "LSH32_REG"
	OpRsh32Imm OpCode = "RSH32_IMM"
	OpRsh32Reg OpCode = "RSH32_REG"

	// Memory load/store (1, 2, 4, or 8 bytes)
	OpLdxMem OpCode = "LDX_MEM"
	OpStxMem OpCode = "STX_MEM"

	// 64-bit Jump / Branch
	OpJa      OpCode = "JA"
	OpJeqImm  OpCode = "JEQ_IMM"
	OpJeqReg  OpCode = "JEQ_REG"
	OpJneImm  OpCode = "JNE_IMM"
	OpJneReg  OpCode = "JNE_REG"
	OpJgtImm  OpCode = "JGT_IMM"
	OpJgtReg  OpCode = "JGT_REG"
	OpJgeImm  OpCode = "JGE_IMM"
	OpJgeReg  OpCode = "JGE_REG"
	OpJltImm  OpCode = "JLT_IMM"
	OpJltReg  OpCode = "JLT_REG"
	OpJleImm  OpCode = "JLE_IMM"
	OpJleReg  OpCode = "JLE_REG"
	OpJsgtImm OpCode = "JSGT_IMM"
	OpJsgeImm OpCode = "JSGE_IMM"
	OpJsltImm OpCode = "JSLT_IMM"
	OpJsleImm OpCode = "JSLE_IMM"
	OpJsetImm OpCode = "JSET_IMM"

	// 32-bit Jump / Branch (JMP32)
	OpJeq32Imm  OpCode = "JEQ32_IMM"
	OpJne32Imm  OpCode = "JNE32_IMM"
	OpJgt32Imm  OpCode = "JGT32_IMM"
	OpJge32Imm  OpCode = "JGE32_IMM"
	OpJlt32Imm  OpCode = "JLT32_IMM"
	OpJle32Imm  OpCode = "JLE32_IMM"
	OpJsgt32Imm OpCode = "JSGT32_IMM"
	OpJslt32Imm OpCode = "JSLT32_IMM"

	// Helper call & exit
	OpCall OpCode = "CALL"
	OpExit OpCode = "EXIT"
)

// Modeled safe Linux BPF helper IDs (any other ID fails closed).
const (
	HelperMapLookupElem  int64 = 1
	HelperKtimeGetNs     int64 = 5
	HelperGetPrandomU32  int64 = 7
	HelperRingbufReserve int64 = 131
	HelperRingbufSubmit  int64 = 132
)

var validOpCodes = map[OpCode]bool{
	OpMov64Imm: true, OpMov64Reg: true, OpAdd64Imm: true, OpAdd64Reg: true,
	OpSub64Imm: true, OpSub64Reg: true, OpMul64Imm: true, OpMul64Reg: true,
	OpDiv64Imm: true, OpDiv64Reg: true, OpMod64Imm: true, OpMod64Reg: true,
	OpAnd64Imm: true, OpAnd64Reg: true, OpOr64Imm: true, OpOr64Reg: true,
	OpXor64Imm: true, OpXor64Reg: true, OpLsh64Imm: true, OpLsh64Reg: true,
	OpRsh64Imm: true, OpRsh64Reg: true, OpArsh64Imm: true,
	OpMov32Imm: true, OpMov32Reg: true, OpAdd32Imm: true, OpAdd32Reg: true,
	OpSub32Imm: true, OpSub32Reg: true, OpAnd32Imm: true, OpAnd32Reg: true,
	OpOr32Imm: true, OpOr32Reg: true, OpXor32Imm: true, OpXor32Reg: true,
	OpLsh32Imm: true, OpLsh32Reg: true, OpRsh32Imm: true, OpRsh32Reg: true,
	OpLdxMem: true, OpStxMem: true,
	OpJa: true, OpJeqImm: true, OpJeqReg: true, OpJneImm: true, OpJneReg: true,
	OpJgtImm: true, OpJgtReg: true, OpJgeImm: true, OpJgeReg: true,
	OpJltImm: true, OpJltReg: true, OpJleImm: true, OpJleReg: true,
	OpJsgtImm: true, OpJsgeImm: true, OpJsltImm: true, OpJsleImm: true,
	OpJsetImm:  true,
	OpJeq32Imm: true, OpJne32Imm: true, OpJgt32Imm: true, OpJge32Imm: true,
	OpJlt32Imm: true, OpJle32Imm: true, OpJsgt32Imm: true, OpJslt32Imm: true,
	OpCall: true, OpExit: true,
}

func IsValidOpCode(op OpCode) bool {
	return validOpCodes[op]
}

func IsBranchOp(op OpCode) bool {
	switch op {
	case OpJa, OpJeqImm, OpJeqReg, OpJneImm, OpJneReg,
		OpJgtImm, OpJgtReg, OpJgeImm, OpJgeReg,
		OpJltImm, OpJltReg, OpJleImm, OpJleReg,
		OpJsgtImm, OpJsgeImm, OpJsltImm, OpJsleImm, OpJsetImm,
		OpJeq32Imm, OpJne32Imm, OpJgt32Imm, OpJge32Imm,
		OpJlt32Imm, OpJle32Imm, OpJsgt32Imm, OpJslt32Imm:
		return true
	default:
		return false
	}
}

func IsModeledHelper(id int64) bool {
	switch id {
	case HelperMapLookupElem, HelperKtimeGetNs, HelperGetPrandomU32,
		HelperRingbufReserve, HelperRingbufSubmit:
		return true
	default:
		return false
	}
}

// Instruction is a single decoded eBPF instruction.
type Instruction struct {
	Op   OpCode `json:"op"`
	Dst  int    `json:"dst,omitempty"`
	Src  int    `json:"src,omitempty"`
	Off  int64  `json:"off,omitempty"`  // relative jump offset (from pc+1) or memory byte offset
	Imm  int64  `json:"imm,omitempty"`  // immediate constant or helper ID
	Size int64  `json:"size,omitempty"` // LDX/STX byte width (1, 2, 4, 8)
}

// Program is a complete eBPF program plus security policy metadata.
type Program struct {
	Name               string        `json:"name"`
	Cohort             string        `json:"cohort,omitempty"`
	Description        string        `json:"description,omitempty"`
	ExpectedSafe       bool          `json:"expected_safe"`
	MapValueSize       uint64        `json:"map_value_size,omitempty"`
	RingbufRecordSize  uint64        `json:"ringbuf_record_size,omitempty"`
	RequireSpectreMask bool          `json:"require_spectre_mask,omitempty"`
	Instructions       []Instruction `json:"instructions"`
}

// ProgramHash computes the deterministic SHA-256 hex digest of the program's bytecode
// and security policy parameters for Lean certificate tamper-resistance binding.
func (p *Program) ProgramHash() string {
	type hashView struct {
		Name               string        `json:"name"`
		MapValueSize       uint64        `json:"map_value_size"`
		RingbufRecordSize  uint64        `json:"ringbuf_record_size"`
		RequireSpectreMask bool          `json:"require_spectre_mask"`
		Instructions       []Instruction `json:"instructions"`
	}
	v := hashView{
		Name:               p.Name,
		MapValueSize:       p.MapValueSize,
		RingbufRecordSize:  p.RingbufRecordSize,
		RequireSpectreMask: p.RequireSpectreMask,
		Instructions:       p.Instructions,
	}
	b, _ := json.Marshal(v)
	sum := sha256.Sum256(b)
	return hex.EncodeToString(sum[:])
}

// CFGError classifies structural CFG or fail-closed ISA errors before abstract interpretation.
type CFGError struct {
	Verdict  Verdict
	Category string
	PC       int
	Detail   string
}

func (e *CFGError) Error() string {
	return fmt.Sprintf("pc=%d [%s]: %s", e.PC, e.Category, e.Detail)
}

// ValidateCFG performs fail-closed ISA checking, jump-target bounds checking,
// R10 read-only checking, and 3-color DFS back-edge/cycle detection.
func ValidateCFG(prog *Program) *CFGError {
	n := len(prog.Instructions)
	if n == 0 {
		return &CFGError{Verdict: VerdictUnsafe, Category: "EMPTY_PROGRAM", PC: 0, Detail: "program has 0 instructions"}
	}
	// Each eBPF instruction has at most 2 CFG successors; flat [2]int avoids N per-node slice allocs.
	adj := make([][2]int, n)
	for i := range adj {
		adj[i] = [2]int{-1, -1}
	}
	for pc, ins := range prog.Instructions {
		if !IsValidOpCode(ins.Op) {
			return &CFGError{
				Verdict:  VerdictUnsupportedFailClosed,
				Category: "UNSUPPORTED_OPCODE",
				PC:       pc,
				Detail:   fmt.Sprintf("unmodeled eBPF opcode %q (fail-closed Wall H3)", ins.Op),
			}
		}
		if ins.Dst < 0 || ins.Dst > 10 || ins.Src < 0 || ins.Src > 10 {
			return &CFGError{
				Verdict:  VerdictUnsafe,
				Category: "INVALID_REGISTER",
				PC:       pc,
				Detail:   fmt.Sprintf("register out of bounds dst=%d src=%d", ins.Dst, ins.Src),
			}
		}
		if ins.Op == OpCall {
			if !IsModeledHelper(ins.Imm) {
				return &CFGError{
					Verdict:  VerdictUnsupportedFailClosed,
					Category: "UNSUPPORTED_HELPER",
					PC:       pc,
					Detail:   fmt.Sprintf("unmodeled BPF helper id=%d (fail-closed Wall H3)", ins.Imm),
				}
			}
		}
		// Reject writes to read-only frame pointer R10.
		if writesDst(ins.Op) && ins.Dst == 10 {
			return &CFGError{
				Verdict:  VerdictUnsafe,
				Category: "READONLY_R10",
				PC:       pc,
				Detail:   "illegal write to read-only frame pointer R10",
			}
		}
		if ins.Op == OpLdxMem || ins.Op == OpStxMem {
			if ins.Size != 1 && ins.Size != 2 && ins.Size != 4 && ins.Size != 8 {
				return &CFGError{
					Verdict:  VerdictUnsupportedFailClosed,
					Category: "INVALID_MEM_SIZE",
					PC:       pc,
					Detail:   fmt.Sprintf("unsupported memory access size %d", ins.Size),
				}
			}
		}
		if ins.Op == OpExit {
			continue
		}
		if ins.Op == OpJa {
			target := pc + 1 + int(ins.Off)
			if target < 0 || target >= n {
				return &CFGError{
					Verdict:  VerdictUnsafe,
					Category: "JUMP_OOB",
					PC:       pc,
					Detail:   fmt.Sprintf("unconditional jump target %d out of [0, %d)", target, n),
				}
			}
			adj[pc][0] = target
		} else if IsBranchOp(ins.Op) {
			target := pc + 1 + int(ins.Off)
			fall := pc + 1
			if target < 0 || target >= n || fall >= n {
				return &CFGError{
					Verdict:  VerdictUnsafe,
					Category: "JUMP_OOB",
					PC:       pc,
					Detail:   fmt.Sprintf("branch target=%d fall=%d out of [0, %d)", target, fall, n),
				}
			}
			adj[pc][0] = fall
			adj[pc][1] = target
		} else {
			if pc+1 >= n {
				return &CFGError{
					Verdict:  VerdictUnsafe,
					Category: "MISSING_EXIT",
					PC:       pc,
					Detail:   "program falls off end without EXIT",
				}
			}
			adj[pc][0] = pc + 1
		}
	}

	// 3-color DFS from pc=0 to reject unbounded back-edges / CFG cycles.
	color := make([]uint8, n) // 0=white, 1=gray, 2=black
	var dfs func(u int) *CFGError
	dfs = func(u int) *CFGError {
		color[u] = 1
		for _, v := range adj[u] {
			if v < 0 {
				break
			}
			if color[v] == 1 {
				return &CFGError{
					Verdict:  VerdictUnsafe,
					Category: "BACK_EDGE_LOOP",
					PC:       u,
					Detail:   fmt.Sprintf("detected CFG back-edge %d -> %d (unbounded loop rejected)", u, v),
				}
			}
			if color[v] == 0 {
				if err := dfs(v); err != nil {
					return err
				}
			}
		}
		color[u] = 2
		return nil
	}
	return dfs(0)
}

func writesDst(op OpCode) bool {
	if op == OpExit || op == OpCall || op == OpStxMem || IsBranchOp(op) {
		return false
	}
	return true
}
