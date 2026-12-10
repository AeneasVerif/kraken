module

import LeanQbe.T.Examples.VecPairDemo
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.BenchAbi
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.BenchmarkCertKit
import LeanQbe.T.Driver
import LeanQbe.T.PrintC
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.MainLemmas
import LeanQbe.T.MainSplice
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Common.StrUtil
meta import Lean
meta import LeanQbe.T.Examples.VecPairDemo
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import LeanQbe.T.Driver
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.StrUtil

/-!
# End-to-End Verification & Parity Suite for `.pair` SIMD Demo (`VecPairDemoTest`)

Verifies all three facets of `LeanQbe.T.Examples.VecPairDemo`:
1. **`FastInterp` `.pair` gap & scalarized parity:** Raw `.pair`-typed IR (`vecPairDemoMod`) is
   rejected by `FastInterp.compile`, while the EXACT same IR lowered through
   `Fn.legal LegalTarget.scalar64` → `fiPrepassNoInl` compiles cleanly into `Verified6`
   bundles (`vecMixVerified6?`, `vecArxVerified6?`) and matches pure Lean specs bit-for-bit
   (`runFastInterp`, `Verified6.fuse`, `runFastInterpPacked`).
2. **Native Kraken x86-64 vector codegen:** `vecPairDemoMod` compiles under `x64Target`
   (`x64LegalTarget`) into genuine native vector instructions (`movups`, `vpaddd`, `vpsrld`,
   `pshufd`, `pblendw`, `vpternlogd`, `vprord`, `vmovq`) — verified both on `compiled.code`
   and on `Driver.compileFns`, with `#eval` inspecting the exact emitted AT&T assembly.
3. **End-to-end machine-code soundness (`≤ std3`) & host execution parity:** Proves closed
   SysV x86-64 `x64Target.FnSpec` + `Eventually (step1 compiled.host.exe)` + concrete
   non-vacuous execution witness, `#assert_std3`-checked, plus live host x86-64 execution
   comparing native Kraken SIMD vs scalar C0 (`PrintC`) vs `FastInterp` (`V.fuse`/`V.pack64`)
   vs pure Lean on multiple block counts and a 64 KiB stream benchmark.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.VecPairDemoTest

open Std.ExtHashMap
open Kraken.X64
open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.VecPairDemo

/-! ## 1. String & Test-Vector Meta Helpers -/

section MetaHelpers

open LeanQbeTest.T.Common.StrUtil (strContains)

meta def mkPatternBytes (n : Nat) (mul add : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    out := out.push (UInt8.ofNat ((i * mul + add) % 256))
  pure out

end MetaHelpers

open LeanQbeTest.T.Common.StrUtil (strContains)

/-! ## 2. `FastInterp` `.pair` Gap, Scalarization Bridge, & Verified Parity -/

-- Raw `.pair` IR is not directly accepted by `FastInterp.compile`: scalarization is required.
#guard (FastInterp.compile vecPairDemoMod).isOk == false

-- After `LegalTarget.scalar64` + `fiPrepassNoInl`, `FastInterp.compile` succeeds cleanly.
#guard (FastInterp.compile vecPairDemoFiMod).isOk == true
#guard vecMixVerified6?.isSome == true
#guard vecArxVerified6?.isSome == true

/-- End-to-end `FastInterp` (`Verified6`, fused, and `pack64`) bit-for-bit parity with pure Lean
`vecMixBytes`. -/
theorem vecMix_fastInterp_eq_spec {V : FastInterp.Verified6}
    (hV : vecMixVerified6? = some V)
    (bs1 bs2 : ByteArray)
    (hv : 16 ≤ bs2.size ∧ bs1.size % 16 = 0)
    (hFit : bs1.size + bs2.size + bs1.size < USize.size) :
    FastInterp.runFastInterp V bs1 bs2 bs1.size
        ((vecMixVerified6?_spec hV).1.symm ▸ trivial) hFit =
      (1, ⟨(vecMixBytes bs1.data.toList bs2.data.toList).toArray⟩) ∧
    FastInterp.runFastInterp V.fuse bs1 bs2 bs1.size
        ((vecMixVerified6?_spec hV).1.symm ▸ trivial) hFit =
      (1, ⟨(vecMixBytes bs1.data.toList bs2.data.toList).toArray⟩) ∧
    FastInterp.runFastInterpPacked V V.pack64 bs1 bs2 bs1.size
        ((vecMixVerified6?_spec hV).1.symm ▸ trivial) hFit =
      (1, ⟨(vecMixBytes bs1.data.toList bs2.data.toList).toArray⟩) := by
  obtain ⟨hPre, hPost⟩ := vecMixVerified6?_spec hV
  have husize : USize.size ≤ 2 ^ 64 := USize.size_le
  have hl1 : bs1.data.toList.length = bs1.size := Array.length_toList
  have hl2 : bs2.data.toList.length = bs2.size := Array.length_toList
  have h1 : FastInterp.runFastInterp V bs1 bs2 bs1.size (hPre.symm ▸ trivial) hFit =
      (1, ⟨(vecMixBytes bs1.data.toList bs2.data.toList).toArray⟩) := by
    have he := FastInterp.runFastInterp_eq_expected V bs1 bs2 bs1.size (hPre.symm ▸ trivial) hFit
      (expected := fun a b _ => (1#64, vecMixBytes a b))
      (fun r m' hm' => by
        rw [hPost] at hm'
        have hvList : 16 ≤ bs2.data.toList.length ∧ bs1.data.toList.length % 16 = 0 := by
          rw [hl1, hl2]; exact hv
        have hlt64 :
            bs1.data.toList.length + bs2.data.toList.length + bs1.data.toList.length < 2 ^ 64 := by
          omega
        exact vecMixPost_loadBytes hvList hm' hlt64)
    simpa using he
  have h2 : FastInterp.runFastInterp V.fuse bs1 bs2 bs1.size (hPre.symm ▸ trivial) hFit =
      (1, ⟨(vecMixBytes bs1.data.toList bs2.data.toList).toArray⟩) := by
    have he :=
      FastInterp.runFastInterp_eq_expected V.fuse bs1 bs2 bs1.size (hPre.symm ▸ trivial) hFit
        (expected := fun a b _ => (1#64, vecMixBytes a b))
        (fun r m' hm' => by
          change V.Post bs1.data.toList bs2.data.toList bs1.size r m' at hm'
          rw [hPost] at hm'
          have hvList : 16 ≤ bs2.data.toList.length ∧ bs1.data.toList.length % 16 = 0 := by
            rw [hl1, hl2]; exact hv
          have hlt64 :
              bs1.data.toList.length + bs2.data.toList.length + bs1.data.toList.length <
                2 ^ 64 := by
            omega
          exact vecMixPost_loadBytes hvList hm' hlt64)
    simpa using he
  have h3 : FastInterp.runFastInterpPacked V V.pack64 bs1 bs2 bs1.size (hPre.symm ▸ trivial) hFit =
      (1, ⟨(vecMixBytes bs1.data.toList bs2.data.toList).toArray⟩) := by
    change FastInterp.runFastInterpPackedWith V V.pack64 bs1 bs2 bs1.size (hPre.symm ▸ trivial) hFit
        (fun rc mem' => (rc, FastInterp.extractOut bs1.size bs2.size bs1.size mem')) = _
    rw [FastInterp.runFastInterpPackedWith_eq
      V V.pack64 bs1 bs2 bs1.size (hPre.symm ▸ trivial) hFit]
    exact h1
  exact ⟨h1, h2, h3⟩

/-- End-to-end `FastInterp` (`Verified6`, fused, and `pack64`) bit-for-bit parity with pure Lean
`vecArxBridgeBytes`. -/
theorem vecArx_fastInterp_eq_spec {V : FastInterp.Verified6}
    (hV : vecArxVerified6? = some V)
    (bs1 bs2 : ByteArray)
    (hv : 16 ≤ bs1.size ∧ 16 ≤ bs2.size)
    (hFit : bs1.size + bs2.size + 16 < USize.size) :
    FastInterp.runFastInterp V bs1 bs2 16
        ((vecArxVerified6?_spec hV).1.symm ▸ trivial) hFit =
      (1, ⟨(vecArxBridgeBytes bs1.data.toList bs2.data.toList).toArray⟩) ∧
    FastInterp.runFastInterp V.fuse bs1 bs2 16
        ((vecArxVerified6?_spec hV).1.symm ▸ trivial) hFit =
      (1, ⟨(vecArxBridgeBytes bs1.data.toList bs2.data.toList).toArray⟩) ∧
    FastInterp.runFastInterpPacked V V.pack64 bs1 bs2 16
        ((vecArxVerified6?_spec hV).1.symm ▸ trivial) hFit =
      (1, ⟨(vecArxBridgeBytes bs1.data.toList bs2.data.toList).toArray⟩) := by
  obtain ⟨hPre, hPost⟩ := vecArxVerified6?_spec hV
  have hl1 : bs1.data.toList.length = bs1.size := Array.length_toList
  have hl2 : bs2.data.toList.length = bs2.size := Array.length_toList
  have h1 : FastInterp.runFastInterp V bs1 bs2 16 (hPre.symm ▸ trivial) hFit =
      (1, ⟨(vecArxBridgeBytes bs1.data.toList bs2.data.toList).toArray⟩) := by
    have he := FastInterp.runFastInterp_eq_expected V bs1 bs2 16 (hPre.symm ▸ trivial) hFit
      (expected := fun a b _ => (1#64, vecArxBridgeBytes a b))
      (fun r m' hm' => by
        rw [hPost] at hm'
        have hvList : 16 ≤ bs1.data.toList.length ∧ 16 ≤ bs2.data.toList.length := by
          rw [hl1, hl2]; exact hv
        exact vecArxPost_loadBytes hvList hm')
    simpa using he
  have h2 : FastInterp.runFastInterp V.fuse bs1 bs2 16 (hPre.symm ▸ trivial) hFit =
      (1, ⟨(vecArxBridgeBytes bs1.data.toList bs2.data.toList).toArray⟩) := by
    have he := FastInterp.runFastInterp_eq_expected V.fuse bs1 bs2 16 (hPre.symm ▸ trivial) hFit
      (expected := fun a b _ => (1#64, vecArxBridgeBytes a b))
      (fun r m' hm' => by
        change V.Post bs1.data.toList bs2.data.toList 16 r m' at hm'
        rw [hPost] at hm'
        have hvList : 16 ≤ bs1.data.toList.length ∧ 16 ≤ bs2.data.toList.length := by
          rw [hl1, hl2]; exact hv
        exact vecArxPost_loadBytes hvList hm')
    simpa using he
  have h3 : FastInterp.runFastInterpPacked V V.pack64 bs1 bs2 16 (hPre.symm ▸ trivial) hFit =
      (1, ⟨(vecArxBridgeBytes bs1.data.toList bs2.data.toList).toArray⟩) := by
    change FastInterp.runFastInterpPackedWith V V.pack64 bs1 bs2 16 (hPre.symm ▸ trivial) hFit
        (fun rc mem' => (rc, FastInterp.extractOut bs1.size bs2.size 16 mem')) = _
    rw [FastInterp.runFastInterpPackedWith_eq V V.pack64 bs1 bs2 16 (hPre.symm ▸ trivial) hFit]
    exact h1
  exact ⟨h1, h2, h3⟩

-- Concrete `#guard` runtime parity on `FastInterp` (`raw`, `.fuse`, and `pack64`)
-- across multi-block & invalid sizes:
#guard
  match hV : vecMixVerified6? with
  | none => false
  | some V =>
    let key := mkPatternBytes 16 17 5
    let msg := mkPatternBytes 48 31 9
    let bad := mkPatternBytes 17 3 1
    if hFit : msg.size + key.size + msg.size < USize.size then
      if hFitBad : bad.size + key.size + 32 < USize.size then
        let hPre : V.Pre msg.data.toList key.data.toList msg.size := by
          have hp := (vecMixVerified6?_spec hV).1; rw [hp]; trivial
        let expect : UInt64 × ByteArray :=
          (1, ⟨(vecMixBytes msg.data.toList key.data.toList).toArray⟩)
        let Vf := V.fuse
        let hPreF : Vf.Pre msg.data.toList key.data.toList msg.size := hPre
        let rRaw := FastInterp.runFastInterp V msg key msg.size hPre hFit
        let rFuse := FastInterp.runFastInterp Vf msg key msg.size hPreF hFit
        let rPack := FastInterp.runFastInterpPacked V V.pack64 msg key msg.size hPre hFit
        let hPreBad : V.Pre bad.data.toList key.data.toList 32 := by
          have hp := (vecMixVerified6?_spec hV).1; rw [hp]; trivial
        let rBad := FastInterp.runFastInterpRc V bad key 32 hPreBad hFitBad
        (rRaw.1 == expect.1) && (rRaw.2 == expect.2) &&
        (rFuse.1 == expect.1) && (rFuse.2 == expect.2) &&
        (rPack.1 == expect.1) && (rPack.2 == expect.2) &&
        (rBad == 0)
      else false
    else false

#guard
  match hV : vecArxVerified6? with
  | none => false
  | some V =>
    let b1 := mkPatternBytes 16 41 3
    let b2 := mkPatternBytes 16 73 19
    if hFit : b1.size + b2.size + 16 < USize.size then
      let hPre : V.Pre b1.data.toList b2.data.toList 16 := by
        have hp := (vecArxVerified6?_spec hV).1; rw [hp]; trivial
      let expect : UInt64 × ByteArray :=
        (1, ⟨(vecArxBridgeBytes b1.data.toList b2.data.toList).toArray⟩)
      let rRaw := FastInterp.runFastInterp V b1 b2 16 hPre hFit
      let rFuse := FastInterp.runFastInterp V.fuse b1 b2 16 hPre hFit
      let rPack := FastInterp.runFastInterpPacked V V.pack64 b1 b2 16 hPre hFit
      (rRaw.1 == expect.1) && (rRaw.2 == expect.2) &&
      (rFuse.1 == expect.1) && (rFuse.2 == expect.2) &&
      (rPack.1 == expect.1) && (rPack.2 == expect.2)
    else false

/-! ## 3. Native Kraken x86-64 Compilation, Instruction Verification, & Machine Soundness -/

splice_module_hints vecPairDemoHints (x64Isa) x64LegalTarget vecPairDemoMod.fns

theorem compiled_check :
    checkCompile x64Target x64Layout x64LegalTarget [] [] 0
      vecPairDemoMod.fns vecPairDemoHints 2048 = true := by
  t_kernel_rfl

/-- Verified Kraken x86-64 compiled module for `vecMixStream` + `vecArxBridge`. -/
def compiled :
    Compiled x64Target x64LegalTarget [] [] 0 vecPairDemoMod.fns vecPairDemoHints 2048 :=
  compileChecked x64Target x64Layout x64LegalTarget x64LabelClean
    [] [] 0 vecPairDemoMod.fns vecPairDemoHints 2048 compiled_check

private theorem vecPairDemo_supportsSource_all :
    vecPairDemoMod.fns.all (fun f => (f.earlyOpt).body.supportsSource x64LegalTarget) = true := by
  t_kernel_rfl

theorem vecPairDemo_supports_x64 :
    ∀ f ∈ vecPairDemoMod.fns, (f.earlyOpt).body.supportsSource x64LegalTarget = true :=
  supportsAll_to_forall vecPairDemo_supportsSource_all

-- Verify `Driver.compileFns` emits genuine vector instructions (`xmm` SIMD, zero scalarized
-- `movq` / offset-4/8/12 GPR load/store loops in `vecMixStream`):
#guard
  match Driver.compileFns (x64Isa) x64LegalTarget [vecMixStreamFn] with
  | .error _ => false
  | .ok code =>
      let s := Driver.emitAsm toATTAligned [vecMixStreamFn] code
      strContains s "movups" &&
      strContains s "vpaddd" &&
      strContains s "vpsrld" &&
      strContains s "pshufd" &&
      strContains s "pblendw" &&
      strContains s "%xmm" &&
      !(strContains s "movq") &&
      !(strContains s "4(%") &&
      !(strContains s "8(%") &&
      !(strContains s "12(%")

#guard
  match Driver.compileFns (x64Isa) x64LegalTarget vecPairDemoMod.fns with
  | .error _ => false
  | .ok code =>
      let s := Driver.emitAsm toATTAligned vecPairDemoMod.fns code
      strContains s "movups" &&
      strContains s "vpaddd" &&
      strContains s "vpsrld" &&
      strContains s "pshufd" &&
      strContains s "pblendw" &&
      strContains s "vpternlogd" &&
      strContains s "vprord" &&
      strContains s "vmovq" &&
      strContains s "%xmm"

private def dirHasMovups : Directive → Bool
  | .instr (.avx _ _ (.movups _ _)) | .instr (.avx _ _ (.vmovups _ _)) => true
  | _ => false

private def dirHasVpaddd : Directive → Bool
  | .instr (.avx _ _ (.vpaddd _ _ _)) => true
  | _ => false

private def dirHasVpsrld : Directive → Bool
  | .instr (.avx _ _ (.vpsrld _ _ _)) => true
  | _ => false

private def dirHasPshufd : Directive → Bool
  | .instr (.avx _ _ (.pshufd _ _ _)) => true
  | _ => false

private def dirHasPblendw : Directive → Bool
  | .instr (.avx _ _ (.pblendw _ _ _)) => true
  | _ => false

private def dirHasVpternlogd : Directive → Bool
  | .instr (.avx _ _ (.vpternlogd _ _ _ _)) => true
  | _ => false

private def dirHasVprord : Directive → Bool
  | .instr (.avx _ _ (.vprord _ _ _)) => true
  | _ => false

private def dirHasVmovq : Directive → Bool
  | .instr (.avx _ _ (.vmovq _ _)) => true
  | .instr (.avx _ _ (.vmovIn .W64 _ _)) => true
  | .instr (.avx _ _ (.vmovOut .W64 _ _)) => true
  | _ => false

private def vecPairDemoCompiledCode : List Directive :=
  match compileWith x64Isa x64LegalTarget vecPairDemoMod.fns vecPairDemoHints with
  | .ok c => c
  | .error _ => []

private theorem compiled_code_eq : compiled.code = vecPairDemoCompiledCode := by
  dsimp only [vecPairDemoCompiledCode]
  rw [compiled.compile_eq]

private theorem compiled_simd_check_bool :
    (vecPairDemoCompiledCode.any dirHasMovups &&
     vecPairDemoCompiledCode.any dirHasVpaddd &&
     vecPairDemoCompiledCode.any dirHasVpsrld &&
     vecPairDemoCompiledCode.any dirHasPshufd &&
     vecPairDemoCompiledCode.any dirHasPblendw &&
     vecPairDemoCompiledCode.any dirHasVpternlogd &&
     vecPairDemoCompiledCode.any dirHasVprord &&
     vecPairDemoCompiledCode.any dirHasVmovq) = true := by
  t_kernel_rfl

-- Also prove on the verified `compiled.code` AST inside the Lean kernel (`≤ std3`, `t_kernel_rfl`):
theorem compiled_emits_native_simd :
    compiled.code.any dirHasMovups = true ∧
    compiled.code.any dirHasVpaddd = true ∧
    compiled.code.any dirHasVpsrld = true ∧
    compiled.code.any dirHasPshufd = true ∧
    compiled.code.any dirHasPblendw = true ∧
    compiled.code.any dirHasVpternlogd = true ∧
    compiled.code.any dirHasVprord = true ∧
    compiled.code.any dirHasVmovq = true := by
  rw [compiled_code_eq]
  have h := compiled_simd_check_bool
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private abbrev vecHost : _root_.Host := compiled.host
attribute [local instance] vecHost

private theorem vecPairDemoEnv_x_irrel_test {name : Sym} {as rs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X X' : XPost}
    (h : vecPairDemoEnv name as rs xs m Q X) :
    vecPairDemoEnv name as rs xs m Q X' := by
  unfold vecPairDemoEnv at h ⊢
  split at h <;> simp only [vecMixContract, vecArxContract] at h ⊢ <;> exact h

/-- Closed SysV x86-64 `Defined` + `FnSpec` for functions in `vecPairDemoMod` on `compiled.host`. -/
theorem vecPairDemo_x64_fnspec {f : Fn} (hf : f ∈ vecPairDemoMod.fns)
    (has : x64LegalTarget.legalSig f.as = f.as)
    (hrs : x64LegalTarget.legalSig f.rs = f.rs) :
    x64Target.Defined compiled.host f.name ∧
      x64Target.FnSpec compiled.host f.name
        (vecPairDemoEnv f.name f.as f.rs) (compiled.bound f.name) 0 :=
  compiled.fnSpec_host_src vecPairDemoMod rfl vecPairDemoEnv vecPairDemoMod_checkAcyclic
    vecPairDemoMod_wf vecPairDemo_supports_x64 vecPairDemoEnv_sound hf has hrs
    (fun _ _ _ _ _ h => vecPairDemoEnv_x_irrel_test h)

/-- Full SysV x86-64 machine-code theorem for `vecMixStream` (`Eventually (step1 host.exe)`):
transforms `bs1` into `vecMixBytes bs1 bs2` at `po` and returns `rax = 1#64`. -/
theorem vecMixStream_x64_eventually
    (p1 p2 po : BitVec 64) (bs1 bs2 : List UInt8)
    (hv : 16 ≤ bs2.length ∧ bs1.length % 16 = 0)
    (hb1 : bs1.length < 2 ^ 64) (hb2 : bs2.length < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = p1)
    (hrsi : s.regs.get64 .rsi = BitVec.ofNat 64 bs1.length)
    (hrdx : s.regs.get64 .rdx = p2)
    (hrcx : s.regs.get64 .rcx = BitVec.ofNat 64 bs2.length)
    (hr8 : s.regs.get64 .r8 = po)
    (hr9 : s.regs.get64 .r9 = BitVec.ofNat 64 bs1.length)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ region po bs1.length) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (compiled.bound "vecMixStream"))
          (compiled.bound "vecMixStream") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 compiled.host.exe)
      (fun st =>
        st.pc = ra ∧
        st.data.regs.get64 .rax = 1#64 ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.dmem =⋆
          (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ bytes po (vecMixBytes bs1 bs2)) ⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (compiled.bound "vecMixStream"))
            (compiled.bound "vecMixStream" + 8) ⋆ R))
      ⟨s, Kraken.Labels.label! "vecMixStream"⟩ := by
  have hfn : x64Target.FnSpec compiled.host "vecMixStream"
      (vecPairDemoEnv "vecMixStream" [i64, i64, i64, i64, i64, i64] [i64])
      (compiled.bound "vecMixStream") 0 :=
    (vecPairDemo_x64_fnspec List.mem_cons_self rfl rfl).2
  refine abi_of_returns_ret1_sep x64BenchAbi compiled.host hfn s ra R
    (x64BenchAbi.argsIn_6 hrdi hrsi hrdx hrcx hr8 hr9) hsp hmem ?_
  intro m hm
  refine ⟨bs1, bs2, bs1.length, emp, rfl, rfl, rfl, hb1, hb2, hb1, (by rwa [sep_emp]), ?_⟩
  intro rc m' hpost
  have hv' : 16 ≤ bs2.length ∧ bs1.length % 16 = 0 ∧ bs1.length ≤ bs1.length :=
    ⟨hv.1, hv.2, Nat.le_refl _⟩
  simp only [ite_eq_left hv', Nat.sub_self, sep_emp] at hpost
  rcases hpost with ⟨rfl, hm'⟩
  refine ⟨rfl, ?_⟩
  rw [region_zero, sep_emp] at hm'
  exact sep_cast hm' (by ac_rfl)

/-- Full SysV x86-64 machine-code theorem for `vecArxBridge` (`Eventually (step1 host.exe)`):
transforms 16 bytes at `(p1, p2)` via ARX + `.pair` bridges (`v4i32 ↔ v2i32 × v2i32 ↔ i32 × i32`)
and returns `rax = 1#64`. -/
theorem vecArxBridge_x64_eventually
    (p1 p2 po : BitVec 64) (bs1 bs2 : List UInt8)
    (hv : 16 ≤ bs1.length ∧ 16 ≤ bs2.length)
    (hb1 : bs1.length < 2 ^ 64) (hb2 : bs2.length < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = p1)
    (hrsi : s.regs.get64 .rsi = BitVec.ofNat 64 bs1.length)
    (hrdx : s.regs.get64 .rdx = p2)
    (hrcx : s.regs.get64 .rcx = BitVec.ofNat 64 bs2.length)
    (hr8 : s.regs.get64 .r8 = po)
    (hr9 : s.regs.get64 .r9 = 16#64)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ region po 16) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (compiled.bound "vecArxBridge"))
          (compiled.bound "vecArxBridge") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 compiled.host.exe)
      (fun st =>
        st.pc = ra ∧
        st.data.regs.get64 .rax = 1#64 ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.dmem =⋆
          (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ bytes po (vecArxBridgeBytes bs1 bs2)) ⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (compiled.bound "vecArxBridge"))
            (compiled.bound "vecArxBridge" + 8) ⋆ R))
      ⟨s, Kraken.Labels.label! "vecArxBridge"⟩ := by
  have hfn : x64Target.FnSpec compiled.host "vecArxBridge"
      (vecPairDemoEnv "vecArxBridge" [i64, i64, i64, i64, i64, i64] [i64])
      (compiled.bound "vecArxBridge") 0 :=
    (vecPairDemo_x64_fnspec (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl).2
  refine abi_of_returns_ret1_sep x64BenchAbi compiled.host hfn s ra R
    (x64BenchAbi.argsIn_6 hrdi hrsi hrdx hrcx hr8 hr9) hsp hmem ?_
  intro m hm
  refine ⟨bs1, bs2, 16, emp, rfl, rfl, rfl, hb1, hb2, by decide, (by rwa [sep_emp]), ?_⟩
  intro rc m' hpost
  have hv' : 16 ≤ bs1.length ∧ 16 ≤ bs2.length ∧ 16 ≤ 16 := ⟨hv.1, hv.2, Nat.le_refl _⟩
  simp only [ite_eq_left hv', Nat.sub_self, sep_emp] at hpost
  rcases hpost with ⟨rfl, hm'⟩
  refine ⟨rfl, ?_⟩
  rw [region_zero, sep_emp] at hm'
  exact sep_cast hm' (by ac_rfl)

/-- Concrete non-vacuous execution witness for `vecMixStream` on `compiled.host` (`Mem 64` at
`0x1000#64`), proving satisfiability of all preconditions and exact final `dmem` output. -/
theorem vecMixStream_x64_concrete_witness
    (bs1 bs2 : List UInt8) (hv : 16 ≤ bs2.length ∧ bs1.length % 16 = 0)
    (hfit : bs1.length + bs2.length + bs1.length ≤ 8192) :
    let initBytes := bs1 ++ bs2 ++ List.replicate bs1.length 0
    let p1 := 0x1000#64
    let p2 := 0x1000#64 + BitVec.ofNat 64 bs1.length
    let po := 0x1000#64 + BitVec.ofNat 64 (bs1.length + bs2.length)
    let xs : Tup Val [i64, i64, i64, i64, i64, i64] :=
      (p1, BitVec.ofNat 64 bs1.length, p2, BitVec.ofNat 64 bs2.length, po,
        BitVec.ofNat 64 bs1.length, ())
    Eventually (step1 compiled.host.exe)
      (fun st =>
        st.pc = x64BenchAbi.init.ra0 ∧
        st.data.regs.get64 .rax = 1#64 ∧
        (st.data.dmem =⋆
          (bytes p1 bs1 ⋆ bytes p2 bs2 ⋆ bytes po (vecMixBytes bs1 bs2)) ⋆
          x64BenchAbi.initExitFrame (compiled.bound "vecMixStream") ⋆ emp))
      (x64Target.mach.mkState
        (x64BenchAbi.init.initState (compiled.bound "vecMixStream") initBytes xs)
        (x64Target.mach.labelAddr compiled.host "vecMixStream")) := by
  have hfn : x64Target.FnSpec compiled.host "vecMixStream"
      (vecPairDemoEnv "vecMixStream" [i64, i64, i64, i64, i64, i64] [i64])
      (compiled.bound "vecMixStream") 0 :=
    (vecPairDemo_x64_fnspec List.mem_cons_self rfl rfl).2
  refine abi_run_ret1_sep_i64 x64BenchAbi compiled hfn
    (bs1 ++ bs2 ++ List.replicate bs1.length 0) _ 1#64 _ (by simp; omega) rfl ?_ (fun _ _ h => h)
  have h12 := Mem.At_append_sep bs1 bs2 0x1000#64 (by omega)
  have h123 := Mem.At_append_sep (bs1 ++ bs2) (List.replicate bs1.length 0) 0x1000#64
    (by simp; omega)
  rw [List.length_append] at h123
  rw [h12] at h123
  have hm0 : (Eq (bs1.At 0x1000#64) ⋆ Eq (bs2.At (0x1000#64 + BitVec.ofNat 64 bs1.length)) ⋆
      Eq ((List.replicate bs1.length 0).At (0x1000#64 + BitVec.ofNat 64 (bs1.length + bs2.length))))
      ((bs1 ++ bs2 ++ List.replicate bs1.length 0).At 0x1000#64) :=
    (congrFun h123 ((bs1 ++ bs2 ++ List.replicate bs1.length 0).At 0x1000#64)).mp rfl
  obtain ⟨m12, m3, hsep, hdisj, hm12, hm3⟩ := sep_iff.mp hm0
  have hmInit : (bytes 0x1000#64 bs1 ⋆ bytes (0x1000#64 + BitVec.ofNat 64 bs1.length) bs2 ⋆
      region (0x1000#64 + BitVec.ofNat 64 (bs1.length + bs2.length)) bs1.length)
      ((bs1 ++ bs2 ++ List.replicate bs1.length 0).At 0x1000#64) :=
    sep_iff.mpr ⟨m12, m3, hsep, hdisj, hm12, ⟨List.replicate bs1.length 0, by simp, hm3.symm⟩⟩
  refine ⟨bs1, bs2, bs1.length, emp, rfl, rfl, rfl, by omega, by omega, by omega,
    (by rw [sep_emp]; exact hmInit), ?_⟩
  intro rc m' hpost
  have hv' : 16 ≤ bs2.length ∧ bs1.length % 16 = 0 ∧ bs1.length ≤ bs1.length :=
    ⟨hv.1, hv.2, Nat.le_refl _⟩
  simp only [ite_eq_left hv', Nat.sub_self, sep_emp] at hpost
  rcases hpost with ⟨rfl, hm'⟩
  refine ⟨rfl, ?_⟩
  rw [region_zero, sep_emp] at hm'
  exact sep_cast hm' (by ac_rfl)

#assert_std3 vecPairDemoMod_ok
#assert_std3 vecPairDemoScalarMod_ok
#assert_std3 vecPairDemoFiMod_ok
#assert_std3 vecMixStream_scalar64_spec6At
#assert_std3 vecArxBridge_scalar64_spec6At
#assert_std3 vecMixFi_spec6At
#assert_std3 vecArxFi_spec6At
#assert_std3 vecMixPost_loadBytes
#assert_std3 vecArxPost_loadBytes
#assert_std3 vecPairDemo_x64_fnspec
#assert_std3 vecMixStream_x64_eventually
#assert_std3 vecArxBridge_x64_eventually
#assert_std3 vecMixStream_x64_concrete_witness
#assert_std3 compiled_emits_native_simd

-- `FastInterp` runtime parity theorems (`runFastInterp` / `V.fuse` / `V.pack64`) use runtime
-- `ByteArray` `@[extern]` primitives cleanly and depend only on `std3` axioms (0 `sorryAx`):
#assert_std3 vecMix_fastInterp_eq_spec
#assert_std3 vecArx_fastInterp_eq_spec

/-! ## 4. Live Host x86-64 Execution, Scalar C0 Differential Parity, & 64 KiB Benchmark -/

section HostParityBench

private meta def hexOfBytes (bs : ByteArray) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut out := ""
  for b in bs.data do
    let n := b.toNat
    out := out.push digits[n / 16]! |>.push digits[n % 16]!
  pure out

private meta def runChecked (cmd : String) (args : Array String) : IO String := do
  let res ← IO.Process.output { cmd := cmd, args := args }
  if res.exitCode != 0 then
    let msg := s!"{cmd} {args.toList} failed ({res.exitCode}):\n{res.stderr}\n{res.stdout}"
    throw <| IO.userError msg
  pure res.stdout

private meta def benchDriverC : String :=
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <string.h>\n" ++
  "#include <time.h>\n" ++
  "extern uint64_t vecMixStream(uint64_t p1, uint64_t l1,\n" ++
  "  uint64_t p2, uint64_t l2, uint64_t po, uint64_t n);\n" ++
  "extern uint64_t c0_vecMixStream(uint64_t p1, uint64_t l1,\n" ++
  "  uint64_t p2, uint64_t l2, uint64_t po, uint64_t n);\n" ++
  "static uint64_t ns_now(void) {\n" ++
  "  struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);\n" ++
  "  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;\n" ++
  "}\n" ++
  "static void fill_pat(uint8_t *buf, size_t n, uint32_t mul, uint32_t add) {\n" ++
  "  for (size_t i = 0; i < n; ++i) buf[i] = (uint8_t)((i * mul + add) & 0xFFU);\n" ++
  "}\n" ++
  "static void print_hex(const uint8_t *buf, size_t n) {\n" ++
  "  for (size_t i = 0; i < n; ++i) printf(\"%02x\", buf[i]);\n" ++
  "}\n" ++
  "int main(void) {\n" ++
  "  const size_t N64K = 65536;\n" ++
  "  const size_t NSMALL = 48;\n" ++
  "  uint8_t *key = malloc(16);\n" ++
  "  uint8_t *in_s = malloc(NSMALL + 1);\n" ++
  "  uint8_t *out_nat_s = malloc(NSMALL + 1);\n" ++
  "  uint8_t *out_c0_s = malloc(NSMALL + 1);\n" ++
  "  fill_pat(key, 16, 17, 5);\n" ++
  "  /* Test unaligned (+1) 48-byte input to exercise unaligned movups cleanly */\n" ++
  "  fill_pat(in_s + 1, NSMALL, 31, 9);\n" ++
  "  uint64_t rns = vecMixStream(\n" ++
  "    (uint64_t)(in_s + 1), NSMALL, (uint64_t)key, 16, (uint64_t)(out_nat_s + 1), NSMALL);\n" ++
  "  uint64_t rcs = c0_vecMixStream(\n" ++
  "    (uint64_t)(in_s + 1), NSMALL, (uint64_t)key, 16, (uint64_t)(out_c0_s + 1), NSMALL);\n" ++
  "  if (rns != 1 || rcs != 1 || memcmp(out_nat_s + 1, out_c0_s + 1, NSMALL) != 0) {\n" ++
  "    fprintf(stderr, \"small mismatch rns=%llu rcs=%llu\\n\",\n" ++
  "      (unsigned long long)rns, (unsigned long long)rcs);\n" ++
  "    return 2;\n" ++
  "  }\n" ++
  "  uint8_t *in64 = aligned_alloc(64, N64K);\n" ++
  "  uint8_t *out_nat = aligned_alloc(64, N64K);\n" ++
  "  uint8_t *out_c0 = aligned_alloc(64, N64K);\n" ++
  "  fill_pat(in64, N64K, 13, 7);\n" ++
  "  uint64_t rn = vecMixStream(\n" ++
  "    (uint64_t)in64, N64K, (uint64_t)key, 16, (uint64_t)out_nat, N64K);\n" ++
  "  uint64_t rc = c0_vecMixStream(\n" ++
  "    (uint64_t)in64, N64K, (uint64_t)key, 16, (uint64_t)out_c0, N64K);\n" ++
  "  if (rn != 1 || rc != 1 || memcmp(out_nat, out_c0, N64K) != 0) {\n" ++
  "    fprintf(stderr, \"64K mismatch rn=%llu rc=%llu\\n\",\n" ++
  "      (unsigned long long)rn, (unsigned long long)rc);\n" ++
  "    return 3;\n" ++
  "  }\n" ++
  "  /* Also check invalid length rejection */\n" ++
  "  if (vecMixStream((uint64_t)in64, 17, (uint64_t)key, 16,\n" ++
  "      (uint64_t)out_nat, N64K) != 0) return 4;\n" ++
  "  const int ITERS = 2000;\n" ++
  "  uint64_t t0 = ns_now();\n" ++
  "  volatile uint64_t sink = 0;\n" ++
  "  for (int i = 0; i < ITERS; ++i) {\n" ++
  "    sink ^= vecMixStream((uint64_t)in64, N64K, (uint64_t)key, 16, (uint64_t)out_nat, N64K);\n" ++
  "  }\n" ++
  "  uint64_t t1 = ns_now();\n" ++
  "  for (int i = 0; i < ITERS; ++i) {\n" ++
  "    sink ^= c0_vecMixStream(\n" ++
  "      (uint64_t)in64, N64K, (uint64_t)key, 16, (uint64_t)out_c0, N64K);\n" ++
  "  }\n" ++
  "  uint64_t t2 = ns_now();\n" ++
  "  printf(\"PARITY_OK\\nSMALL=\"); print_hex(out_nat_s + 1, NSMALL); printf(\"\\n\");\n" ++
  "  printf(\"HEAD64K=\"); print_hex(out_nat, 32); printf(\"\\n\");\n" ++
  "  printf(\"TAIL64K=\"); print_hex(out_nat + N64K - 32, 32); printf(\"\\n\");\n" ++
  "  printf(\"NATIVE_NS_PER_64K=%llu\\nC0_NS_PER_64K=%llu\\nSINK=%llu\\n\",\n" ++
  "    (unsigned long long)((t1 - t0) / ITERS),\n" ++
  "    (unsigned long long)((t2 - t1) / ITERS),\n" ++
  "    (unsigned long long)sink);\n" ++
  "  free(key); free(in_s); free(out_nat_s); free(out_c0_s);\n" ++
  "  free(in64); free(out_nat); free(out_c0);\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let x64Asm ← match Driver.compileFns (x64Isa) x64LegalTarget vecPairDemoMod.fns with
    | .ok code => pure (Driver.emitAsm toATTAligned vecPairDemoMod.fns code)
    | .error e => throw <| IO.userError s!"x64 compile failed: {e}"
  let c0Src ← match PrintC.ppModulePrefixed "c0_" vecPairDemoScalarMod.fns with
    | .ok src => pure src
    | .error e => throw <| IO.userError s!"PrintC failed: {e}"
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/vecpair_demo_test_{stamp}"
  IO.FS.createDirAll dir
  try
    let asmFile := dir / "vecpair_kraken.s"
    let c0File := dir / "vecpair_c0.c"
    let drvFile := dir / "vecpair_drv.c"
    let exeFile := dir / "vecpair_bench"
    IO.FS.writeFile asmFile x64Asm
    IO.FS.writeFile c0File c0Src
    IO.FS.writeFile drvFile benchDriverC
    let _ ← runChecked "gcc" #["-O2", "-I", "LeanQbe/T/Runtime",
      asmFile.toString, c0File.toString, drvFile.toString, "-o", exeFile.toString]
    let out ← runChecked exeFile.toString #[]
    let lines := out.splitOn "\n"
    let findVal (pfx : String) : IO String := do
      match lines.find? (·.startsWith pfx) with
      | some line => pure (line.replace pfx "")
      | none => throw <| IO.userError s!"missing prefix {pfx} in:\n{out}"
    let smallHex ← findVal "SMALL="
    let head64K ← findVal "HEAD64K="
    let tail64K ← findVal "TAIL64K="
    let nativeNs ← findVal "NATIVE_NS_PER_64K="
    let c0Ns ← findVal "C0_NS_PER_64K="
    let key := mkPatternBytes 16 17 5
    let msgSmall := mkPatternBytes 48 31 9
    let expectSmallHex := hexOfBytes ⟨(vecMixBytes msgSmall.data.toList key.data.toList).toArray⟩
    if smallHex != expectSmallHex then
      let msg :=
        s!"48-byte native/C0 vs Lean spec mismatch:\nnative={smallHex}\nlean  ={expectSmallHex}"
      throw <| IO.userError msg
    let msg64K := mkPatternBytes 65536 13 7
    let lean64K : ByteArray := ⟨(vecMixBytes msg64K.data.toList key.data.toList).toArray⟩
    let leanHead := hexOfBytes (lean64K.extract 0 32)
    let leanTail := hexOfBytes (lean64K.extract (65536 - 32) 65536)
    if head64K != leanHead || tail64K != leanTail then
      throw <| IO.userError "64KiB native/C0 vs Lean spec mismatch!"
    match hV : vecMixVerified6? with
    | none => throw <| IO.userError "vecMixVerified6? returned none"
    | some V =>
      if hFit64K : msg64K.size + key.size + msg64K.size < USize.size then
        let hPre64K : V.Pre msg64K.data.toList key.data.toList msg64K.size := by
          have hp := (vecMixVerified6?_spec hV).1
          rw [hp]
          trivial
        let Vf := V.fuse
        let pp := Vf.pack64
        let fiT0 ← IO.monoNanosNow
        let fiRes := FastInterp.runFastInterpPacked Vf pp msg64K key msg64K.size hPre64K hFit64K
        let fiT1 ← IO.monoNanosNow
        if fiRes.1 != 1 || fiRes.2 != lean64K then
          throw <| IO.userError "64KiB FastInterp vs native/Lean mismatch!"
        let fiNs := fiT1 - fiT0
        let msg1 := s!"[VecPairDemo 64KiB parity OK] native_x64_simd={nativeNs}ns " ++
          s!"c0_scalar_O2={c0Ns}ns fastinterp_pack64={fiNs}ns"
        let msg2 := "[VecPairDemo insns OK] x86-64 Kraken SIMD " ++
          "(movups/vpaddd/vpsrld/pshufd/pblendw + vpternlogd/vprord/vmovq) == " ++
          "C0 == FastInterp == Lean"
        IO.println msg1
        IO.println msg2
      else
        throw <| IO.userError "64KiB buffer exceeds USize"
  finally
    IO.FS.removeDirAll dir

end HostParityBench

end LeanQbeTest.T.VecPairDemoTest
