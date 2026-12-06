module

import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Arm64.AsmV2.Sound
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Driver
import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.Sound
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Examples.Kissat.Src.PropSearch
meta import Kraken.AArch64.Print

/-!
# End-to-End AArch64 Prefetch Compilation & ELF Emission Test (`PrefetchArm64Test`)

Verifies C0 `c0_prefetch0`/`c0_prefetch1` -> full `Driver.compileFnFlat armTarget.toIsa`
optimizer + legalization + register allocation + Arm64 isel -> AArch64 assembly containing
`prfm pldl1keep` and `prfm pldl2keep` -> `Arm64.AsmV2.assembleArm64` -> `Elf64` object bytes.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.PrefetchArm64Test

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Asm LeanQbe.T.Frontend.C0

c0_decl! pfarm64 "
u64 pf_arm64_fn(const u64 *p, const u64 *q) {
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
  let dirs ← match Driver.compileFnFlat armTarget.toIsa armLegalTarget pf_arm64_fn with
    | .ok ds => pure ds
    | .error e => throwError "arm64 compileFnFlat failed: {e}"
  let asmStr := Kraken.AArch64.print dirs
  let n0 := countSubstr asmStr "prfm pldl1keep"
  let n1 := countSubstr asmStr "prfm pldl2keep"
  if n0 < 2 then
    throwError "expected >= 2 'prfm pldl1keep' in Arm64 asm (got {n0}):\n{asmStr}"
  if n1 < 2 then
    throwError "expected >= 2 'prfm pldl2keep' in Arm64 asm (got {n1}):\n{asmStr}"
  let blob ← match assembleArm64 dirs with
    | .ok b => pure b
    | .error e => throwError "assembleArm64 failed: {e}"
  let elf ← match serializeElf64
      { mach := .aarch64
        text := blob.bytes
        textAlign := 16
        syms :=
          [ { name := "pf_arm64_fn"
              textOff := 0
              isGlobal := true
              isDefined := true
              size := blob.bytes.size
              isFunc := true } ]
        mapSyms := [{ name := "$x", textOff := 0 }]
        emitTextSectionSym := true } with
    | .ok b => pure b
    | .error e => throwError "serializeElf64 failed: {e}"
  if elf.size < 64 || elf.get! 0 != 0x7f || elf.get! 1 != 0x45 then
    throwError "invalid ELF64 header emitted for pf_arm64_fn"
  -- Verify PR-K1b prefetch emission in `Kissat.Src.PropSearch.kissat_search_propagate`.
  let some propFn :=
    LeanQbe.T.Examples.Kissat.Src.PropSearch.fns.find? (·.name == "kissat_search_propagate")
    | throwError "missing kissat_search_propagate in Kissat.Src.PropSearch.fns"
  let propDirs ← match Driver.compileFnFlat armTarget.toIsa armLegalTarget propFn with
    | .ok ds => pure ds
    | .error e => throwError "arm64 compileFnFlat kissat_search_propagate failed: {e}"
  let propAsm := Kraken.AArch64.print propDirs
  let kp0 := countSubstr propAsm "prfm pldl1keep"
  let kp1 := countSubstr propAsm "prfm pldl2keep"
  if kp0 < 1 || kp1 < 1 then
    throwError "expected >= 1 pldl1keep & pldl2keep in kissat_search_propagate (got {kp0}, {kp1})"
  IO.println <|
    s!"OK (PrefetchArm64Test): pldl1keep={n0}, pldl2keep={n1}, " ++
    s!"code={blob.bytes.size}B, elf={elf.size}B | kissat_search_propagate l1={kp0} l2={kp1}"

end LeanQbeTest.T.PrefetchArm64Test
