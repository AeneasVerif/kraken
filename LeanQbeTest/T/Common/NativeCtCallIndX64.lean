/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.CtTrace
import LeanQbe.T.Amd64.Native.CtCheck
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# x86-64 Native Constant-Time Indirect Call (`call *%reg`) Test Module (`NativeCtCallIndX64`)

Arch-isolated x86-64 helper (`0` Arm64 imports, `<= std3`) verifying `FN-2` Native CT support for
public-target indirect calls (`call *%reg`):
1. Positive: `call *%rax` with `.pub` target register and declared `indTargets := ["callee"]`
   passes `ctCheckProgInd = true` (`t_kernel_rfl`) and lifts via
   `x64_byteSem_constantTime_of_ctCheckInd_prefix` to `tr₁ = tr₂`.
2. Negative: `call *%rdi` with `.sec` target register is rejected (`= false`), legacy
   `ctCheckProg` (empty `indTargets`) rejects `call *%rax` (`= false`), and indirect `jmp *%rsi`
   and memory-indirect `call *(%rsi)` remain rejected (`= false`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.NativeCtCallIndX64

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64.Native

private noncomputable def entrySecRdiPubRsi : CtEnv :=
  { gpr := fun | .rdi => .sec | .rsi => .pub | .rsp => .spRel 0 | _ => .pub
    zmm := fun _ => .sec
    flags := .sec
    slots := [(0, .retAddr)] }

private noncomputable def x64Reg64 (r : Reg64) : RegOrMem .W64 :=
  .reg (.low r .W64)

/-- Clean x86-64 program with `callee` (`mov rax, rdi; add rax, 7; ret`) and `caller`
(`sub rsp, 8; mov rax, rsi; call *%rax; add rsp, 8; ret`). -/
private noncomputable def posIndCallProgX64 : List X64Dir :=
  [ .label "callee"
  , .instr (.regular .W64 .W64 (.mov (x64Reg64 .rax) (.regOrMem (x64Reg64 .rdi))))
  , .instr (.regular .W64 .W64 (.add (x64Reg64 .rax) (.imm (.int64 7))))
  , .instr (.regular .W64 .W64 .ret)
  , .label "caller"
  , .instr (.regular .W64 .W64 (.sub (x64Reg64 .rsp) (.imm (.int64 8))))
  , .instr (.regular .W64 .W64 (.mov (x64Reg64 .rax) (.regOrMem (x64Reg64 .rsi))))
  , .instr (.regular .W64 .W64 (.call (.reg (.low .rax .W64))))
  , .instr (.regular .W64 .W64 (.add (x64Reg64 .rsp) (.imm (.int64 8))))
  , .instr (.regular .W64 .W64 .ret) ]

private noncomputable def calleeSpecX64 : CtFnSpec :=
  { name := "callee", entryEnv := entrySecRdiPubRsi, postEnv := CtEnv.sysvPostEnv,
    inv := [], frameBound := 16, indTargets := [] }

private noncomputable def callerSpecX64 : CtFnSpec :=
  { name := "caller", entryEnv := entrySecRdiPubRsi, postEnv := CtEnv.sysvPostEnv,
    inv := [], frameBound := 64, indTargets := ["callee"] }

private noncomputable def callerSpecNoIndX64 : CtFnSpec :=
  { callerSpecX64 with indTargets := [] }

public noncomputable def x64PosPubCallIndRes : Bool :=
  ctCheckProgInd [] [calleeSpecX64, callerSpecX64] posIndCallProgX64

public theorem x64_pos_pub_callInd_accepted : x64PosPubCallIndRes = true := by
  unfold x64PosPubCallIndRes; t_kernel_rfl
#assert_std3 x64_pos_pub_callInd_accepted

/-- Negative 1: indirect `call *%rdi` where `%rdi = .sec` is rejected even with valid
`indTargets`. -/
private noncomputable def negSecCallIndProgX64 : List X64Dir :=
  [ .label "callee"
  , .instr (.regular .W64 .W64 .ret)
  , .label "caller"
  , .instr (.regular .W64 .W64 (.sub (x64Reg64 .rsp) (.imm (.int64 8))))
  , .instr (.regular .W64 .W64 (.call (.reg (.low .rdi .W64))))
  , .instr (.regular .W64 .W64 (.add (x64Reg64 .rsp) (.imm (.int64 8))))
  , .instr (.regular .W64 .W64 .ret) ]

public noncomputable def x64NegSecCallIndRes : Bool :=
  ctCheckProgInd [] [calleeSpecX64, callerSpecX64] negSecCallIndProgX64

public theorem x64_neg_sec_callInd_rejected : x64NegSecCallIndRes = false := by
  unfold x64NegSecCallIndRes; t_kernel_rfl
#assert_std3 x64_neg_sec_callInd_rejected

/-- Negative 2: legacy `ctCheckProg` (empty `indTargets`) rejects `call *%rax`. -/
public noncomputable def x64NegCallIndLegacyRes : Bool :=
  ctCheckProg [] [calleeSpecX64, callerSpecNoIndX64] posIndCallProgX64

public theorem x64_neg_callInd_legacy_rejected : x64NegCallIndLegacyRes = false := by
  unfold x64NegCallIndLegacyRes; t_kernel_rfl
#assert_std3 x64_neg_callInd_legacy_rejected

/-- Negative 3: indirect jump `jmp *%rsi` remains rejected even under `ctCheckProgInd` with
`%rsi = .pub`. -/
private noncomputable def negIndJmpProgX64 : List X64Dir :=
  [ .label "callee"
  , .instr (.regular .W64 .W64 .ret)
  , .label "caller"
  , .instr (.regular .W64 .W64 (.jmp (.reg (.low .rsi .W64)))) ]

public noncomputable def x64NegIndJmpUnderIndRes : Bool :=
  ctCheckProgInd [] [calleeSpecX64, callerSpecX64] negIndJmpProgX64

public theorem x64_neg_ind_jmp_under_ind_rejected : x64NegIndJmpUnderIndRes = false := by
  unfold x64NegIndJmpUnderIndRes; t_kernel_rfl
#assert_std3 x64_neg_ind_jmp_under_ind_rejected

/-- Negative 4: memory-indirect `call *(%rsi)` remains rejected under `ctCheckProgInd`. -/
private noncomputable def negCallMemProgX64 : List X64Dir :=
  [ .label "callee"
  , .instr (.regular .W64 .W64 .ret)
  , .label "caller"
  , .instr (.regular .W64 .W64 (.sub (x64Reg64 .rsp) (.imm (.int64 8))))
  , .instr (.regular .W64 .W64 (.call (.mem { base := some (.reg .rsi), idx := none })))
  , .instr (.regular .W64 .W64 (.add (x64Reg64 .rsp) (.imm (.int64 8))))
  , .instr (.regular .W64 .W64 .ret) ]

public noncomputable def x64NegCallMemUnderIndRes : Bool :=
  ctCheckProgInd [] [calleeSpecX64, callerSpecX64] negCallMemProgX64

public theorem x64_neg_call_mem_under_ind_rejected : x64NegCallMemUnderIndRes = false := by
  unfold x64NegCallMemUnderIndRes; t_kernel_rfl
#assert_std3 x64_neg_call_mem_under_ind_rejected

/-- End-to-end `byteSem` constant-time soundness witness for `posIndCallProgX64` on any loaded
x86-64 `CodeImage` satisfying `IndTargetsValid`: any two low-equivalent executions (varying secret
`%rdi`) emit the identical hardware `LeakTrace` (`tr₁ = tr₂`). -/
theorem x64_pos_pub_callInd_byteSem_ct
    {img : CodeImage} {baseAddr ra : Int64} {h : _root_.Host}
    {sp₀ : BitVec 64} {off : Nat}
    (hpref : posIndCallProgX64 <+: h.prog)
    (hload : LeanQbe.T.Amd64.AsmV2.NativeBridge.X64V2CodeLoaded
      LeanQbe.T.Amd64.AsmV2.XedKrakenDecodeRel img baseAddr h)
    (hno : noBareRelLabelProg h.prog = true)
    (hraOut : RaOutsideImage baseAddr img.text.size ra)
    (hInd : IndTargetsValid x64CtCheckCfg x64CtCheckOps img baseAddr h posIndCallProgX64 []
      [calleeSpecX64, callerSpecX64])
    (hent : img.entry? "caller" = some off)
    {s₁ s₂ : MachineData} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (hlow : CtLowEq sp₀ [] ra callerSpecX64.entryEnv s₁ s₂)
    (hsteps₁ : ByteStepsCT img baseAddr ra ⟨s₁, baseAddr + Int64.ofNat off⟩ tr₁ st₁')
    (hsteps₂ : ByteStepsCT img baseAddr ra ⟨s₂, baseAddr + Int64.ofNat off⟩ tr₂ st₂') :
    tr₁ = tr₂ :=
  x64_byteSem_constantTime_of_ctCheckInd_prefix (scrBufs := [])
    hpref hload hno hraOut (fun _ hi => nomatch hi)
    x64_pos_pub_callInd_accepted hInd
    (List.mem_cons_of_mem _ List.mem_cons_self) hent hlow hsteps₁ hsteps₂
#assert_std3 x64_pos_pub_callInd_byteSem_ct

private structure X64IndCallCtxData where
  img : CodeImage
  baseAddr : Int64
  ra : Int64
  h : _root_.Host
  sp₀ : BitVec 64
  off : Nat
  hpref : posIndCallProgX64 <+: h.prog
  hload : LeanQbe.T.Amd64.AsmV2.NativeBridge.X64V2CodeLoaded
    LeanQbe.T.Amd64.AsmV2.XedKrakenDecodeRel img baseAddr h
  hno : noBareRelLabelProg h.prog = true
  hraOut : RaOutsideImage baseAddr img.text.size ra
  hInd : IndTargetsValid x64CtCheckCfg x64CtCheckOps img baseAddr h posIndCallProgX64 []
    [calleeSpecX64, callerSpecX64]
  hent : img.entry? "caller" = some off

/-- Arch-free opaque handle to a loaded x86-64 `posIndCallProgX64` image. -/
public def X64IndCallCtx : Type := X64IndCallCtxData

/-- Two low-equivalent `byteSem` runs of `posIndCallProgX64` emitting traces `tr₁`, `tr₂`. -/
public def X64IndCallPair (ctx : X64IndCallCtx) (tr₁ tr₂ : LeakTrace) : Prop :=
  ∃ (s₁ s₂ : MachineData) (st₁' st₂' : MachineState),
    CtLowEq ctx.sp₀ [] ctx.ra callerSpecX64.entryEnv s₁ s₂ ∧
    ByteStepsCT ctx.img ctx.baseAddr ctx.ra ⟨s₁, ctx.baseAddr + Int64.ofNat ctx.off⟩ tr₁ st₁' ∧
    ByteStepsCT ctx.img ctx.baseAddr ctx.ra ⟨s₂, ctx.baseAddr + Int64.ofNat ctx.off⟩ tr₂ st₂'

public theorem x64_indCall_constantTime (ctx : X64IndCallCtx) {tr₁ tr₂ : LeakTrace}
    (hp : X64IndCallPair ctx tr₁ tr₂) : tr₁ = tr₂ := by
  rcases hp with ⟨_, _, _, _, hlow, hs1, hs2⟩
  exact x64_pos_pub_callInd_byteSem_ct ctx.hpref ctx.hload ctx.hno ctx.hraOut ctx.hInd ctx.hent
    hlow hs1 hs2
#assert_std3 x64_indCall_constantTime

end LeanQbeTest.T.Common.NativeCtCallIndX64
