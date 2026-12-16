// Thin translation unit exporting BPFCert's header-only C++20 kernels as a zero-dep C-ABI DLL.
#define BPFCERT_BUILD_DLL 1
#define BPFCERT_IMPLEMENT_C_ABI 1
#include "bpfcert/c_abi_bridge.hpp"
