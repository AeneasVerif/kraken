module

import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.AsmV2.Sound
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Driver
import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.Sound
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Examples.Kissat.Src.PropSearch
meta import Kraken.X64.PrintATT
meta import Kraken.X64.PrintIntel

/-!
# End-to-End x86-64 Prefetch Compilation & ELF Emission Test (`PrefetchX64Test`)

Verifies C0 `c0_prefetch0`/`c0_prefetch1` -> full `Driver.compileFnFlat x64Target.toIsa`
optimizer + legalization + register allocation + x64 isel -> AT&T & Intel assembly containing
`prefetcht0` and `prefetcht1` -> `Amd64.AsmV2.assembleX64` -> `Elf64` object bytes.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.PrefetchX64Test

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Asm LeanQbe.T.Frontend.C0

c0_decl! pfx64 "
u64 pf_x64_fn(const u64 *p, const u64 *q) {
  c0_prefetch0(p);
  c0_prefetch0(p);
  c0_prefetch1(q);
  c0_prefetch1((const void *)4096ULL);
  return (u64)p + (u64)q;
}
"

private meta def countSubstr (haystack needle : String) : Nat :=
  if needle.isEmpty then 0 else (haystack.splitOn needle).length - 1

run_meta do
  let dirs ← match Driver.compileFnFlat x64Target.toIsa x64LegalTarget pf_x64_fn with
    | .ok ds => pure ds
    | .error e => throwError "x64 compileFnFlat failed: {e}"
  let att := "\n".intercalate (dirs.map Kraken.X64.ATT.directive)
  let intel := "\n".intercalate (dirs.map toString)
  let n0Att := countSubstr att "prefetcht0"
  let n1Att := countSubstr att "prefetcht1"
  let n0Intel := countSubstr intel "prefetcht0"
  let n1Intel := countSubstr intel "prefetcht1"
  if n0Att < 2 then
    throwError "expected >= 2 prefetcht0 in AT&T asm (got {n0Att}):\n{att}"
  if n1Att < 2 then
    throwError "expected >= 2 prefetcht1 in AT&T asm (got {n1Att}):\n{att}"
  if n0Intel < 2 || n1Intel < 2 then
    throwError "expected >= 2 prefetcht0 & prefetcht1 in Intel asm:\n{intel}"
  let blob ← match assembleX64 dirs (some "pf_x64_fn") with
    | .ok b => pure b
    | .error e => throwError "assembleX64 failed: {e}"
  if !blob.verifyDigest then
    throwError "assembleX64 CodeBlob digest failed"
  let elf ← match serializeCodeBlobElf64 blob "pf_x64_fn" with
    | .ok b => pure b
    | .error e => throwError "serializeCodeBlobElf64 failed: {e}"
  if elf.size < 64 || elf.get! 0 != 0x7f || elf.get! 1 != 0x45 then
    throwError "invalid ELF64 header emitted for pf_x64_fn"
  -- Verify PR-K1b prefetch emission in `Kissat.Src.PropSearch.kissat_search_propagate`.
  let some propFn :=
    LeanQbe.T.Examples.Kissat.Src.PropSearch.fns.find? (·.name == "kissat_search_propagate")
    | throwError "missing kissat_search_propagate in Kissat.Src.PropSearch.fns"
  let propDirs ← match Driver.compileFnFlat x64Target.toIsa x64LegalTarget propFn with
    | .ok ds => pure ds
    | .error e => throwError "x64 compileFnFlat kissat_search_propagate failed: {e}"
  let propAtt := "\n".intercalate (propDirs.map Kraken.X64.ATT.directive)
  let kp0 := countSubstr propAtt "prefetcht0"
  let kp1 := countSubstr propAtt "prefetcht1"
  if kp0 < 1 || kp1 < 1 then
    throwError "expected >= 1 prefetcht0 & prefetcht1 in kissat_search_propagate (got {kp0}, {kp1})"
  IO.println <|
    s!"OK (PrefetchX64Test): prefetcht0={n0Att}, prefetcht1={n1Att}, " ++
    s!"code={blob.bytes.size}B, elf={elf.size}B | kissat_search_propagate t0={kp0} t1={kp1}"

end LeanQbeTest.T.PrefetchX64Test
