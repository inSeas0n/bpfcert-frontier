<#
.SYNOPSIS
Compiles zero-dep BPFCert C++20 AVX-512 ZMM16 and scalar fallback DLLs via MSVC.
#>
[CmdletBinding()]
param()

$ErrorActionPreference = 'Stop'
$env:CUDA_VISIBLE_DEVICES = '-1'

$repoRoot = Split-Path -Parent $PSScriptRoot
$buildDir = Join-Path $repoRoot 'build'
$incDir   = Join-Path $repoRoot 'include'
$srcFile  = Join-Path $repoRoot 'src\native\bpfcert_dll.cpp'
$vcvars   = 'C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat'

if (-not (Test-Path $vcvars)) {
    throw "MSVC vcvars64.bat not found at $vcvars"
}
New-Item -ItemType Directory -Force -Path $buildDir | Out-Null

$avxDll    = Join-Path $buildDir 'bpfcert_avx512.dll'
$scalarDll = Join-Path $buildDir 'bpfcert_scalar.dll'
$avxObj    = Join-Path $buildDir 'bpfcert_avx512.obj'
$scalarObj = Join-Path $buildDir 'bpfcert_scalar.obj'

$cmdAvx = "`"$vcvars`" >nul && cl /nologo /O2 /arch:AVX512 /std:c++20 /fp:precise /EHsc /W4 /WX /MT /LD /DBPFCERT_FORCE_AVX512=1 /I`"$incDir`" `"$srcFile`" /Fo`"$avxObj`" /Fe:`"$avxDll`""
Write-Host "[build_native] Compiling AVX-512 ZMM16 DLL..."
cmd /c $cmdAvx
if ($LASTEXITCODE -ne 0) { throw "AVX-512 DLL compilation failed (rc=$LASTEXITCODE)" }

$cmdScalar = "`"$vcvars`" >nul && cl /nologo /O2 /std:c++20 /fp:precise /EHsc /W4 /WX /MT /LD /DBPFCERT_FORCE_SCALAR=1 /I`"$incDir`" `"$srcFile`" /Fo`"$scalarObj`" /Fe:`"$scalarDll`""
Write-Host "[build_native] Compiling scalar fallback DLL..."
cmd /c $cmdScalar
if ($LASTEXITCODE -ne 0) { throw "Scalar DLL compilation failed (rc=$LASTEXITCODE)" }

Write-Host "[build_native] OK: $avxDll ($((Get-Item $avxDll).Length) B), $scalarDll ($((Get-Item $scalarDll).Length) B)"
