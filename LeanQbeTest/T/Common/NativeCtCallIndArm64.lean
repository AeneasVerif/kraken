/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.CtTrace
import LeanQbe.T.Arm64.Native.CtCheck
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# AArch64 Native Constant-Time Indirect Call (`BLR`) Test Module (`NativeCtCallIndArm64`)

Arch-isolated AArch64 helper (`0` X64 imports, `<= std3`) verifying `FN-2` Native CT support for
public-target indirect calls (`BLR xN`):
1. Positive: `BLR X9` with `.pub` target register and declared `indTargets := ["callee"]` passes
   `ctCheckProgInd = true` (`t_kernel_rfl`) and lifts via
   `arm64_byteSem_constantTime_of_ctCheckInd_prefix` to `tr₁ = tr₂`.
2. Negative: `BLR X0` with `.sec` target register is rejected (`= false`), legacy `ctCheckProg`
   (empty `indTargets`) rejects `BLR X9` (`= false`), and indirect branch `BR X1` remains rejected
   (`= false`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.NativeCtCallIndArm64

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64.Native LeanQbe.T.Arm64.AsmV2.NativeBridge

private noncomputable def entrySecX0PubX1 : CtEnv :=
  { gpr := fun | .X0 => .sec | .X1 => .pub | .X30 => .retAddr | _ => .pub
    sp := .spRel 0
    flags := .sec
    slots := [] }

private noncomputable def xreg64 (r : XReg) : RegOrZr .W64 := .low (.reg r) .W64
private noncomputable def xsp64 : RegOrSp .W64 := .low .SP .W64
private noncomputable def xregSp64 (r : XReg) : RegOrSp .W64 := .low (.reg r) .W64

private noncomputable def spZeroAddr : AddrExpr :=
  { base := xsp64, off := .imm { imm := .int64 0, index := none } }

private noncomputable def retX30 : Arm64Dir :=
  .instr { operation_size := .W64, operation := .RET (xreg64 .X30) }

/-- Clean AArch64 program with `callee` (`ADD X0, X0, #7; RET X30`) and `caller`
(`SUB SP, SP, #16; STR X30, [SP]; ADD X9, X1, #0; BLR X9; LDR X30, [SP]; ADD SP, SP, #16; RET`). -/
private noncomputable def posBlrProgArm64 : List Arm64Dir :=
  [ .label "callee"
  , .instr { operation_size := .W64
             operation := .ADD_e (xregSp64 .X0) (xregSp64 .X0)
               (.imm { imm := .int64 7, shift := .S0 }) }
  , retX30
  , .label "caller"
  , .instr { operation_size := .W64
             operation := .SUB_e xsp64 xsp64 (.imm { imm := .int64 16, shift := .S0 }) }
  , .instr { operation_size := .W64
             operation := .STR (xreg64 .X30) spZeroAddr }
  , .instr { operation_size := .W64
             operation := .ADD_e (xregSp64 .X9) (xregSp64 .X1)
               (.imm { imm := .int64 0, shift := .S0 }) }
  , .instr { operation_size := .W64
             operation := .BLR (xreg64 .X9) }
  , .instr { operation_size := .W64
             operation := .LDR (xreg64 .X30) (.addr spZeroAddr) }
  , .instr { operation_size := .W64
             operation := .ADD_e xsp64 xsp64 (.imm { imm := .int64 16, shift := .S0 }) }
  , retX30 ]

private noncomputable def calleeSpecArm64 : CtFnSpec :=
  { name := "callee", entryEnv := entrySecX0PubX1, postEnv := CtEnv.aapcsPostEnv,
    inv := [], frameBound := 16, indTargets := [] }

private noncomputable def callerSpecArm64 : CtFnSpec :=
  { name := "caller", entryEnv := entrySecX0PubX1, postEnv := CtEnv.aapcsPostEnv,
    inv := [], frameBound := 64, indTargets := ["callee"] }

private noncomputable def callerSpecNoIndArm64 : CtFnSpec :=
  { callerSpecArm64 with indTargets := [] }

public noncomputable def arm64PosPubBlrRes : Bool :=
  ctCheckProgInd [] [calleeSpecArm64, callerSpecArm64] posBlrProgArm64

public theorem arm64_pos_pub_blr_accepted : arm64PosPubBlrRes = true := by
  unfold arm64PosPubBlrRes; t_kernel_rfl
#assert_std3 arm64_pos_pub_blr_accepted

/-- Negative 1: `BLR X0` where `X0 = .sec` is rejected even with valid `indTargets`. -/
private noncomputable def negSecBlrProgArm64 : List Arm64Dir :=
  [ .label "callee"
  , retX30
  , .label "caller"
  , .instr { operation_size := .W64
             operation := .SUB_e xsp64 xsp64 (.imm { imm := .int64 16, shift := .S0 }) }
  , .instr { operation_size := .W64
             operation := .STR (xreg64 .X30) spZeroAddr }
  , .instr { operation_size := .W64
             operation := .BLR (xreg64 .X0) }
  , .instr { operation_size := .W64
             operation := .LDR (xreg64 .X30) (.addr spZeroAddr) }
  , .instr { operation_size := .W64
             operation := .ADD_e xsp64 xsp64 (.imm { imm := .int64 16, shift := .S0 }) }
  , retX30 ]

public noncomputable def arm64NegSecBlrRes : Bool :=
  ctCheckProgInd [] [calleeSpecArm64, callerSpecArm64] negSecBlrProgArm64

public theorem arm64_neg_sec_blr_rejected : arm64NegSecBlrRes = false := by
  unfold arm64NegSecBlrRes; t_kernel_rfl
#assert_std3 arm64_neg_sec_blr_rejected

/-- Negative 2: legacy `ctCheckProg` (empty `indTargets`) rejects `BLR X9`. -/
public noncomputable def arm64NegBlrLegacyRes : Bool :=
  ctCheckProg [] [calleeSpecArm64, callerSpecNoIndArm64] posBlrProgArm64

public theorem arm64_neg_blr_legacy_rejected : arm64NegBlrLegacyRes = false := by
  unfold arm64NegBlrLegacyRes; t_kernel_rfl
#assert_std3 arm64_neg_blr_legacy_rejected

/-- Negative 3: indirect branch `BR X1` remains rejected even under `ctCheckProgInd` with
`X1 = .pub`. -/
private noncomputable def negIndBrProgArm64 : List Arm64Dir :=
  [ .label "callee"
  , retX30
  , .label "caller"
  , .instr { operation_size := .W64, operation := .BR (xreg64 .X1) } ]

public noncomputable def arm64NegIndBrUnderIndRes : Bool :=
  ctCheckProgInd [] [calleeSpecArm64, callerSpecArm64] negIndBrProgArm64

public theorem arm64_neg_ind_br_under_ind_rejected : arm64NegIndBrUnderIndRes = false := by
  unfold arm64NegIndBrUnderIndRes; t_kernel_rfl
#assert_std3 arm64_neg_ind_br_under_ind_rejected

/-- End-to-end `byteSem` constant-time soundness witness for `posBlrProgArm64` on any loaded
AArch64 `CodeImage` satisfying `IndTargetsValid`: any two low-equivalent executions (varying
secret `X0`) emit the identical hardware `LeakTrace` (`tr₁ = tr₂`). -/
theorem arm64_pos_pub_blr_byteSem_ct
    {img : CodeImage} {baseAddr ra : Int64} {h : _root_.Host}
    {sp₀ : BitVec 64} {off : Nat}
    (hpref : posBlrProgArm64 <+: h.prog)
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hsz : img.text.size < 2 ^ 63)
    (hno : noLitAddrProg h.prog = true)
    (hraOut : RaOutsideImage baseAddr img.text.size ra)
    (hInd : IndTargetsValid arm64CtCheckCfg arm64CtCheckOps img baseAddr h posBlrProgArm64 []
      [calleeSpecArm64, callerSpecArm64])
    (hent : img.entry? "caller" = some off)
    {s₁ s₂ : MachineData} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (hlow : CtLowEq sp₀ [] ra callerSpecArm64.entryEnv s₁ s₂)
    (hsteps₁ : ByteStepsCT img baseAddr ra ⟨s₁, baseAddr + Int64.ofNat off⟩ tr₁ st₁')
    (hsteps₂ : ByteStepsCT img baseAddr ra ⟨s₂, baseAddr + Int64.ofNat off⟩ tr₂ st₂') :
    tr₁ = tr₂ :=
  arm64_byteSem_constantTime_of_ctCheckInd_prefix (scrBufs := [])
    hpref hload hsz hno hraOut (fun _ hi => nomatch hi)
    arm64_pos_pub_blr_accepted hInd
    (List.mem_cons_of_mem _ List.mem_cons_self) hent hlow hsteps₁ hsteps₂
#assert_std3 arm64_pos_pub_blr_byteSem_ct

private structure Arm64IndCallCtxData where
  img : CodeImage
  baseAddr : Int64
  ra : Int64
  h : _root_.Host
  sp₀ : BitVec 64
  off : Nat
  hpref : posBlrProgArm64 <+: h.prog
  hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h
  hsz : img.text.size < 2 ^ 63
  hno : noLitAddrProg h.prog = true
  hraOut : RaOutsideImage baseAddr img.text.size ra
  hInd : IndTargetsValid arm64CtCheckCfg arm64CtCheckOps img baseAddr h posBlrProgArm64 []
    [calleeSpecArm64, callerSpecArm64]
  hent : img.entry? "caller" = some off

/-- Arch-free opaque handle to a loaded AArch64 `posBlrProgArm64` image. -/
public def Arm64IndCallCtx : Type := Arm64IndCallCtxData

/-- Two low-equivalent `byteSem` runs of `posBlrProgArm64` emitting traces `tr₁`, `tr₂`. -/
public def Arm64IndCallPair (ctx : Arm64IndCallCtx) (tr₁ tr₂ : LeakTrace) : Prop :=
  ∃ (s₁ s₂ : MachineData) (st₁' st₂' : MachineState),
    CtLowEq ctx.sp₀ [] ctx.ra callerSpecArm64.entryEnv s₁ s₂ ∧
    ByteStepsCT ctx.img ctx.baseAddr ctx.ra ⟨s₁, ctx.baseAddr + Int64.ofNat ctx.off⟩ tr₁ st₁' ∧
    ByteStepsCT ctx.img ctx.baseAddr ctx.ra ⟨s₂, ctx.baseAddr + Int64.ofNat ctx.off⟩ tr₂ st₂'

public theorem arm64_indCall_constantTime (ctx : Arm64IndCallCtx) {tr₁ tr₂ : LeakTrace}
    (hp : Arm64IndCallPair ctx tr₁ tr₂) : tr₁ = tr₂ := by
  rcases hp with ⟨_, _, _, _, hlow, hs1, hs2⟩
  exact arm64_pos_pub_blr_byteSem_ct ctx.hpref ctx.hload ctx.hsz ctx.hno ctx.hraOut ctx.hInd
    ctx.hent hlow hs1 hs2
#assert_std3 arm64_indCall_constantTime

end LeanQbeTest.T.Common.NativeCtCallIndArm64
