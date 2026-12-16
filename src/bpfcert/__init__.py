# SPDX-License-Identifier: MIT
"""BPFCert: Proof-Carrying Linux eBPF Abstract Interpreter (Phase-0/1 package)."""

from __future__ import annotations

from bpfcert.shim import (
    BPFCertViolationError,
    guard_ebpf_program,
    verify_program,
    verify_program_file,
)

__all__ = [
    "BPFCertViolationError",
    "__version__",
    "guard_ebpf_program",
    "verify_program",
    "verify_program_file",
]
__version__ = "1.0.0"
