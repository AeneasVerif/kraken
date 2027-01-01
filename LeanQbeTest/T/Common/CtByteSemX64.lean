module

public import LeanQbeTest.T.Common.CtByteSemCommon
import LeanQbe.T.Amd64.Native.CtCheck
import LeanQbe.T.Amd64.Examples.NativeCurve25519Limbs
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCurve25519Limbs
meta import LeanQbe.T.Native.Std3Guard

/-!
# x86-64 `byteSem` Constant-Time Verification & Negative Rejection Suite (`CtByteSemX64`)

1. Positive `ctCheckProg` + `byteSem` constant-time theorems (`<= std3`) on actual compiled
   LeanQbe x86-64 Curve25519 machine bytes (`mul4x4`, `addMod25519`, `subMod25519`,
   `mul4x4_limbs`), plus non-vacuous totality + constant-time noninterference (`tr = L ≠ []`)
   across all 256-bit secret inputs `(a, b)`.
2. Eight negative rejection theorems (`= false` via `t_kernel_rfl`, `<= std3`): secret branch
   (`jcc`), secret-indexed load, secret-indexed store, variable-latency `div` & `idiv`, secret
   `.cl` shift count, indirect `jmp`/`call`, and `addMod25519_limbs` secret canonicality branch.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.CtByteSemX64

open Kraken.X64
open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Native.Curve25519Limbs
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeCurve25519Limbs
open LeanQbeTest.T.Common.CtByteSemCommon

/-! ## 1. Compiled x86-64 Curve25519 Multi-Kernel Image & `CtFnSpec` Certificates -/

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image curve25519CtX64 := curve25519Cert.code
  exports ["mul4x4", "addMod25519", "subMod25519", "mul4x4_limbs"]

public def x64ByteSem : NativeSem := byteSem
public def x64Curve25519CtImg : CodeImage := curve25519CtX64
public def x64Curve25519SharedImg : CodeImage := curve25519Img

private theorem curve25519CtX64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + (curve25519CtX64 : CodeImage).text.size < 2 ^ 64 →
      noBareRelLabelProg (curve25519CtX64.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck curve25519CtX64.check base).prog = true
  rw [(checkImage_loaded curve25519CtX64.check base hfit).1]
  t_kernel_rfl

private noncomputable def mul4x4CtSpec : CtFnSpec :=
  inferCtFnSpec [64] [] curve25519Cert.code "mul4x4"
    (CtEnv.ofNativeAbi (bignum3Abi 64)) CtEnv.sysvPostEnv

private noncomputable def addMod25519CtSpec : CtFnSpec :=
  inferCtFnSpec [32] [] curve25519Cert.code "addMod25519"
    (CtEnv.ofNativeAbi (bignum3Abi 32)) CtEnv.sysvPostEnv

private noncomputable def subMod25519CtSpec : CtFnSpec :=
  inferCtFnSpec [32] [] curve25519Cert.code "subMod25519"
    (CtEnv.ofNativeAbi (bignum3Abi 32)) CtEnv.sysvPostEnv

private noncomputable def mul4x4LimbsCtSpec : CtFnSpec :=
  inferCtFnSpec [64] [mul4x4CtSpec] curve25519Cert.code "mul4x4_limbs"
    (CtEnv.ofNativeAbi (curve25519Abi 64)) CtEnv.sysvPostEnv (frameBound := 512)

public noncomputable def x64Mul4x4CtOk : Bool :=
  ctCheckProg [64] [mul4x4CtSpec] curve25519Cert.code
public noncomputable def x64AddMod25519CtOk : Bool :=
  ctCheckProg [32] [addMod25519CtSpec] curve25519Cert.code
public noncomputable def x64SubMod25519CtOk : Bool :=
  ctCheckProg [32] [subMod25519CtSpec] curve25519Cert.code
public noncomputable def x64Mul4x4LimbsCtOk : Bool :=
  ctCheckProg [64] [mul4x4CtSpec, mul4x4LimbsCtSpec] curve25519Cert.code

public theorem x64_mul4x4_ctCheck_ok : x64Mul4x4CtOk = true := by
  unfold x64Mul4x4CtOk; t_kernel_rfl
#assert_std3 x64_mul4x4_ctCheck_ok

public theorem x64_addMod25519_ctCheck_ok : x64AddMod25519CtOk = true := by
  unfold x64AddMod25519CtOk; t_kernel_rfl
#assert_std3 x64_addMod25519_ctCheck_ok

public theorem x64_subMod25519_ctCheck_ok : x64SubMod25519CtOk = true := by
  unfold x64SubMod25519CtOk; t_kernel_rfl
#assert_std3 x64_subMod25519_ctCheck_ok

public theorem x64_mul4x4_limbs_ctCheck_ok : x64Mul4x4LimbsCtOk = true := by
  unfold x64Mul4x4LimbsCtOk; t_kernel_rfl
#assert_std3 x64_mul4x4_limbs_ctCheck_ok

/-! ## 2. Arch-Free `X64ArenaCtx` & `X64ExecCT` Packaging for Dual-Arch Export -/

private structure X64ArenaData (img : CodeImage) (entry : String) (abi : NativeAbi) where
  baseAddr : Int64
  off : Nat
  inBufs₀ : List (BitVec 64 × List UInt8)
  scrBufs : List (BitVec 64 × List UInt8)
  s₀ : MachineData
  ra : Int64
  mR : Mem 64
  hsz : img.text.size < 2 ^ 63
  hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64
  hent : img.entry? entry = some off
  hoff : off < img.text.size
  hconf₀ : X64ConformingCall img baseAddr abi (sized32Inputs 0 0) inBufs₀ scrBufs s₀ ra
    maxNativeStack (Eq mR)

private structure X64ArenaBox (img : CodeImage) (entry : String) (abi : NativeAbi) where
  inner : X64ArenaData img entry abi

/-- Arch-free opaque handle to a fixed x86-64 conforming call arena
`(baseAddr, sp₀, scrBufs, ra, mR)`. -/
public def X64ArenaCtx (img : CodeImage) (entry : String) (abi : NativeAbi) : Type :=
  X64ArenaBox img entry abi

/-- Leakage-instrumented x86-64 `byteSem` execution of `(img, entry, abi)` at arena `ctx`:
loads `ins` (with 32-byte secret buffers) into `ctx`'s input buffer addresses and steps via
`ByteStepsCT` until returning to `ctx.ra`, recording exact hardware `LeakTrace` `tr` and `obs`. -/
public def X64ExecCT {img : CodeImage} {entry : String} {abi : NativeAbi}
    (ctx : X64ArenaCtx img entry abi) (ins : NativeInputs) (tr : LeakTrace)
    (obs : NativeObs) : Prop :=
  let d := ctx.inner
  let inBufs := swapBufBytes d.inBufs₀ ins.toList
  ins.toList.map List.length = [32, 32] ∧
  ∃ (m : Mem 64) (st' : MachineState),
    let s : MachineData := { d.s₀ with dmem := m }
    X64ConformingCall img d.baseAddr abi ins inBufs d.scrBufs s d.ra maxNativeStack (Eq d.mR) ∧
    ByteStepsCT img d.baseAddr d.ra ⟨s, d.baseAddr + Int64.ofNat d.off⟩ tr st' ∧
    st'.data.regs.get64 .rax = obs.rc ∧
    ArenaReadsOuts st'.data.dmem d.scrBufs abi.outs obs.outs

private theorem x64_swap_conforming {img : CodeImage} {entry : String} {abi : NativeAbi}
    (d : X64ArenaData img entry abi) {ins : NativeInputs}
    (hlen : ins.toList.map List.length = [32, 32]) :
    let inBufs := swapBufBytes d.inBufs₀ ins.toList
    SameBufLayout d.inBufs₀ inBufs ∧
      ∃ m : Mem 64,
        X64ConformingCall img d.baseAddr abi ins inBufs d.scrBufs { d.s₀ with dmem := m }
          d.ra maxNativeStack (Eq d.mR) := by
  have hlenEq : ins.toList.map List.length = (sized32Inputs 0 0).toList.map List.length :=
    hlen.trans (sized32Inputs_lengths 0 0).symm
  have hszEq : ins.size = (sized32Inputs 0 0).size := by
    have := congrArg List.length hlenEq; simpa using this
  obtain ⟨hlay, hmatch⟩ := arenaMatchesInputs_swapBufBytes d.hconf₀.matches_inputs hlenEq
  obtain ⟨m, hm⟩ := sep_swap_inBufs hlay d.hconf₀.mem_sep
  refine ⟨hlay, m, {
    matches_inputs := hmatch
    matches_scratch := d.hconf₀.matches_scratch
    no_wrap_in := arenaNoWrap_of_sameLayout hlay d.hconf₀.no_wrap_in
    no_wrap_scr := d.hconf₀.no_wrap_scr
    abi_wf := hszEq.symm ▸ d.hconf₀.abi_wf
    ra_outside := d.hconf₀.ra_outside
    args_in := fun i hi h6 =>
      (d.hconf₀.args_in i hi h6).trans (evalNativeArg_eq_of_sameLayout hlay _).symm
    stack_pre := d.hconf₀.stack_pre
    mem_sep := hm }⟩

private theorem mkX64ArenaCtx {img : CodeImage} {entry : String} {abi : NativeAbi}
    (hsz : img.text.size < 2 ^ 63)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.text.size)
    (hdom₀ : nativeArenaDom abi maxNativeArenaBytes (sized32Inputs 0 0) = true) :
    Nonempty (X64ArenaCtx img entry abi) := by
  obtain ⟨baseAddr, off, inBufs₀, scrBufs, s₀, ra, R₀, hfit, hoffEq, hoffLt, hconfR⟩ :=
    conformingCall_of_dom x64Machine hsz hent (Nat.le_refl _) hdom₀
  obtain ⟨mf, mR, hu, hd, hmf, _⟩ := sep_iff.mp hconfR.mem_sep
  have hconf₀ : X64ConformingCall img baseAddr abi (sized32Inputs 0 0) inBufs₀ scrBufs s₀ ra
      maxNativeStack (Eq mR) :=
    { hconfR with mem_sep := sep_iff.mpr ⟨mf, mR, hu, hd, hmf, rfl⟩ }
  exact ⟨⟨{ baseAddr, off, inBufs₀, scrBufs, s₀, ra, mR, hsz, hfit,
            hent := hoffEq, hoff := hoffLt, hconf₀ }⟩⟩

/-- Every `X64ExecCT` execution projects to an official `CodeImage.Returns x64ByteSem` witness
with a strictly non-empty hardware leakage trace (`tr ≠ []`). -/
public theorem x64ExecCT_sound {img : CodeImage} {entry : String} {abi : NativeAbi}
    {ctx : X64ArenaCtx img entry abi} {ins : NativeInputs} {tr : LeakTrace} {obs : NativeObs}
    (hex : X64ExecCT ctx ins tr obs) :
    img.Returns x64ByteSem entry abi ins obs ∧ tr ≠ [] := by
  rcases hex with ⟨_, m, st', hconf, hsteps, hrax, houts⟩
  refine ⟨⟨ctx.inner.baseAddr, ctx.inner.off, swapBufBytes ctx.inner.inBufs₀ ins.toList,
    ctx.inner.scrBufs, { ctx.inner.s₀ with dmem := m }, ctx.inner.ra, Eq ctx.inner.mR, st',
    ctx.inner.hfit, ctx.inner.hsz, ctx.inner.hent, ctx.inner.hoff, hconf,
    hsteps.toByteSteps, hsteps.pc_eq_ra, hrax, houts⟩, ?_⟩
  have hnePc := entry_pc_ne_ra ctx.inner.hfit ctx.inner.hoff hconf.ra_outside
  cases hsteps with
  | refl hpc => exact absurd hpc hnePc
  | step _ hstep _ =>
    exact List.append_ne_nil_of_left_ne_nil (effectsTrace_ne_nil _ hstep) _
#assert_std3 x64ExecCT_sound

private theorem x64ExecCT_constantTime_of_ct {img : CodeImage} {hostOf : Int64 → _root_.Host}
    {entry : String} {abi : NativeAbi} {fns : List CtFnSpec} {fn : CtFnSpec}
    (hhost : HostsImage img curve25519Cert.code hostOf)
    (hnoRel : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noBareRelLabelProg (hostOf base).prog = true)
    (hct : ctCheckProg abi.scratch.toList fns curve25519Cert.code = true)
    (hfnMem : fn ∈ fns) (hname : fn.name = entry) (henv : fn.entryEnv = CtEnv.ofNativeAbi abi)
    (ctx : X64ArenaCtx img entry abi)
    {ins₁ ins₂ : NativeInputs} {tr₁ tr₂ : LeakTrace} {obs₁ obs₂ : NativeObs}
    (hex₁ : X64ExecCT ctx ins₁ tr₁ obs₁) (hex₂ : X64ExecCT ctx ins₂ tr₂ obs₂) :
    tr₁ = tr₂ := by
  rcases hex₁ with ⟨hlen₁, m₁, st₁', hconf₁, hsteps₁, _, _⟩
  rcases hex₂ with ⟨hlen₂, m₂, st₂', hconf₂, hsteps₂, _, _⟩
  have hlay : SameBufLayout (swapBufBytes ctx.inner.inBufs₀ ins₁.toList)
      (swapBufBytes ctx.inner.inBufs₀ ins₂.toList) :=
    (x64_swap_conforming ctx.inner hlen₁).1.symm.trans (x64_swap_conforming ctx.inner hlen₂).1
  have hent : img.entry? fn.name = some ctx.inner.off := hname ▸ ctx.inner.hent
  exact x64_conforming_constantTime_of_ctCheck hhost hnoRel hct hfnMem henv ctx.inner.hfit hent
    hconf₁ hconf₂ hlay rfl (fun _ _ => rfl) (by rintro _ _ rfl rfl; exact fun _ => Iff.rfl)
    hsteps₁ hsteps₂

/-! ## 3. Positive x86-64 `byteSem` Constant-Time Theorems on All 4 Curve25519 Kernels -/

private theorem x64CtImg_ok :
    ImageOk (curve25519CtX64 : CodeImage)
      ["mul4x4", "addMod25519", "subMod25519", "mul4x4_limbs"] :=
  ImageOk.of_checkValidNat curve25519CtX64.valid

private theorem x64SharedImg_ok :
    ImageOk (curve25519Img : CodeImage)
      ["mul4x4_limbs", "addMod25519_limbs", "subMod25519_limbs"] :=
  ImageOk.of_checkValidNat curve25519Img.valid

public theorem x64_mul4x4_arena_nonempty :
    Nonempty (X64ArenaCtx x64Curve25519CtImg "mul4x4" (bignum3Abi 64)) :=
  mkX64ArenaCtx x64CtImg_ok.size_lt (x64CtImg_ok.entry_ok "mul4x4" (by decide))
    (bignum3Dom_sized32 64 0 0 (by decide))
#assert_std3 x64_mul4x4_arena_nonempty

public theorem x64_addMod25519_arena_nonempty :
    Nonempty (X64ArenaCtx x64Curve25519CtImg "addMod25519" (bignum3Abi 32)) :=
  mkX64ArenaCtx x64CtImg_ok.size_lt (x64CtImg_ok.entry_ok "addMod25519" (by decide))
    (bignum3Dom_sized32 32 0 0 (by decide))
#assert_std3 x64_addMod25519_arena_nonempty

public theorem x64_subMod25519_arena_nonempty :
    Nonempty (X64ArenaCtx x64Curve25519CtImg "subMod25519" (bignum3Abi 32)) :=
  mkX64ArenaCtx x64CtImg_ok.size_lt (x64CtImg_ok.entry_ok "subMod25519" (by decide))
    (bignum3Dom_sized32 32 0 0 (by decide))
#assert_std3 x64_subMod25519_arena_nonempty

public theorem x64_mul4x4_byteSem_constantTime
    (ctx : X64ArenaCtx x64Curve25519CtImg "mul4x4" (bignum3Abi 64))
    {ins₁ ins₂ : NativeInputs} {tr₁ tr₂ : LeakTrace} {obs₁ obs₂ : NativeObs}
    (hex₁ : X64ExecCT ctx ins₁ tr₁ obs₁) (hex₂ : X64ExecCT ctx ins₂ tr₂ obs₂) :
    tr₁ = tr₂ :=
  x64ExecCT_constantTime_of_ct (fns := [mul4x4CtSpec]) (fn := mul4x4CtSpec)
    curve25519CtX64.loaded curve25519CtX64_noBareRelLabel (by t_kernel_rfl)
    List.mem_cons_self rfl rfl ctx hex₁ hex₂
#assert_std3 x64_mul4x4_byteSem_constantTime

public theorem x64_addMod25519_byteSem_constantTime
    (ctx : X64ArenaCtx x64Curve25519CtImg "addMod25519" (bignum3Abi 32))
    {ins₁ ins₂ : NativeInputs} {tr₁ tr₂ : LeakTrace} {obs₁ obs₂ : NativeObs}
    (hex₁ : X64ExecCT ctx ins₁ tr₁ obs₁) (hex₂ : X64ExecCT ctx ins₂ tr₂ obs₂) :
    tr₁ = tr₂ :=
  x64ExecCT_constantTime_of_ct (fns := [addMod25519CtSpec]) (fn := addMod25519CtSpec)
    curve25519CtX64.loaded curve25519CtX64_noBareRelLabel (by t_kernel_rfl)
    List.mem_cons_self rfl rfl ctx hex₁ hex₂
#assert_std3 x64_addMod25519_byteSem_constantTime

public theorem x64_subMod25519_byteSem_constantTime
    (ctx : X64ArenaCtx x64Curve25519CtImg "subMod25519" (bignum3Abi 32))
    {ins₁ ins₂ : NativeInputs} {tr₁ tr₂ : LeakTrace} {obs₁ obs₂ : NativeObs}
    (hex₁ : X64ExecCT ctx ins₁ tr₁ obs₁) (hex₂ : X64ExecCT ctx ins₂ tr₂ obs₂) :
    tr₁ = tr₂ :=
  x64ExecCT_constantTime_of_ct (fns := [subMod25519CtSpec]) (fn := subMod25519CtSpec)
    curve25519CtX64.loaded curve25519CtX64_noBareRelLabel (by t_kernel_rfl)
    List.mem_cons_self rfl rfl ctx hex₁ hex₂
#assert_std3 x64_subMod25519_byteSem_constantTime

public theorem x64_mul4x4_limbs_byteSem_constantTime
    (ctx : X64ArenaCtx x64Curve25519SharedImg "mul4x4_limbs" (curve25519Abi 64))
    {ins₁ ins₂ : NativeInputs} {tr₁ tr₂ : LeakTrace} {obs₁ obs₂ : NativeObs}
    (hex₁ : X64ExecCT ctx ins₁ tr₁ obs₁) (hex₂ : X64ExecCT ctx ins₂ tr₂ obs₂) :
    tr₁ = tr₂ :=
  x64ExecCT_constantTime_of_ct (fns := [mul4x4CtSpec, mul4x4LimbsCtSpec]) (fn := mul4x4LimbsCtSpec)
    curve25519Img.loaded curve25519_noBareRelLabel (by t_kernel_rfl)
    (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl ctx hex₁ hex₂
#assert_std3 x64_mul4x4_limbs_byteSem_constantTime

/-- **Non-vacuous x86-64 `byteSem` Constant-Time + Functional Totality Theorem**:
There exists a concrete conforming arena `ctx` and a single non-empty hardware leakage trace
`L` (`L ≠ []`) such that **for every pair of 256-bit secret integers `(a, b : Nat)`**, the
compiled x86-64 `mul4x4_limbs` binary terminates on `byteSem` with exact 512-bit product
`mul4x4Post` AND emits the **exact same hardware `LeakTrace` `L`**. -/
public theorem x64_mul4x4_limbs_byteSem_ct_total :
    ∃ (ctx : X64ArenaCtx x64Curve25519SharedImg "mul4x4_limbs" (curve25519Abi 64))
      (L : LeakTrace),
      L ≠ [] ∧
      ∀ a b : Nat,
        ∃ obs : NativeObs,
          X64ExecCT ctx (sized32Inputs a b) L obs ∧
          x64Curve25519SharedImg.Returns x64ByteSem "mul4x4_limbs" (curve25519Abi 64)
            (sized32Inputs a b) obs ∧
          mul4x4Post (sized32Inputs a b) obs := by
  have ⟨ctx⟩ := mkX64ArenaCtx x64SharedImg_ok.size_lt
    (x64SharedImg_ok.entry_ok "mul4x4_limbs" (by decide))
    (curve25519Dom_sized32 64 0 0 (by decide))
  have hrun : ∀ a b : Nat, ∃ tr obs,
      X64ExecCT ctx (sized32Inputs a b) tr obs ∧ mul4x4Post (sized32Inputs a b) obs := by
    intro a b
    obtain ⟨_, m, hconf⟩ := x64_swap_conforming ctx.inner (sized32Inputs_lengths a b)
    obtain ⟨tr, st', hsteps, outs, houts, hpost⟩ :=
      byteStepsCT_exists_of_spec mul4x4_x64_spec ctx.inner.hfit ctx.inner.hent ctx.inner.hoff
        (curve25519Dom_sized32 64 a b (by decide)) hconf
    exact ⟨tr, ⟨st'.data.regs.get64 .rax, outs⟩,
      ⟨sized32Inputs_lengths a b, m, st', hconf, hsteps, rfl, houts⟩, hpost⟩
  obtain ⟨L, obs₀, hex₀, _⟩ := hrun 0 0
  refine ⟨ctx, L, (x64ExecCT_sound hex₀).2, fun a b => ?_⟩
  obtain ⟨tr, obs, hex, hpost⟩ := hrun a b
  have heq : tr = L := x64_mul4x4_limbs_byteSem_constantTime ctx hex hex₀
  subst heq
  exact ⟨obs, hex, (x64ExecCT_sound hex).1, hpost⟩
#assert_std3 x64_mul4x4_limbs_byteSem_ct_total

/-! ## 4. Eight x86-64 Negative Rejection Theorems (`= false` via `t_kernel_rfl`) -/

private def sec1EntryX64 : CtEnv :=
  { gpr := fun | .rdi => .sec | .rsi => .pub | .rsp => .spRel 0 | _ => .pub
    zmm := fun _ => .sec, flags := .pub, slots := [(0, .retAddr)] }

private def mkNegSpecX64 (prog : List X64Dir) : CtFnSpec :=
  inferCtFnSpec [] [] prog "f" sec1EntryX64 CtEnv.sysvPostEnv

/-- Negative 1: conditional branch `jcc` on secret-tainted flags (`cmp rdi, 0; jz .L1`). -/
private def negBranchProgX64 : List X64Dir :=
  [.label "f",
   .instr (.regular .W64 .W64 (.cmp (.reg (.low .rdi .W64)) (.imm (.int64 0)))),
   .instr (.regular .W64 .W64 (.jcc .z "L1")),
   .label "L1", .instr (.regular .W64 .W64 .ret)]

public def x64NegSecretBranchRes : Bool :=
  ctCheckProg [] [mkNegSpecX64 negBranchProgX64] negBranchProgX64

public theorem x64_neg_secret_branch_rejected : x64NegSecretBranchRes = false := by
  unfold x64NegSecretBranchRes; t_kernel_rfl
#assert_std3 x64_neg_secret_branch_rejected

/-- Negative 2: secret-indexed memory load (`mov rax, [rsi + rdi*8]` with `rdi = .sec`). -/
private def negLoadProgX64 : List X64Dir :=
  [.label "f",
   .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64))
     (.regOrMem (.mem { base := some (.reg .rsi), idx := some { reg := .rdi, scale := .W64 } })))),
   .instr (.regular .W64 .W64 .ret)]

public def x64NegSecretLoadRes : Bool :=
  ctCheckProg [] [mkNegSpecX64 negLoadProgX64] negLoadProgX64

public theorem x64_neg_secret_load_rejected : x64NegSecretLoadRes = false := by
  unfold x64NegSecretLoadRes; t_kernel_rfl
#assert_std3 x64_neg_secret_load_rejected

/-- Negative 3: secret-indexed memory store (`mov [rsi + rdi*8], rax` with `rdi = .sec`). -/
private def negStoreProgX64 : List X64Dir :=
  [.label "f",
   .instr (.regular .W64 .W64 (.mov
     (.mem { base := some (.reg .rsi), idx := some { reg := .rdi, scale := .W64 } })
     (.regOrMem (.reg (.low .rax .W64))))),
   .instr (.regular .W64 .W64 .ret)]

public def x64NegSecretStoreRes : Bool :=
  ctCheckProg [] [mkNegSpecX64 negStoreProgX64] negStoreProgX64

public theorem x64_neg_secret_store_rejected : x64NegSecretStoreRes = false := by
  unfold x64NegSecretStoreRes; t_kernel_rfl
#assert_std3 x64_neg_secret_store_rejected

/-- Negative 4: variable-latency unsigned `div` instruction. -/
private def negDivProgX64 : List X64Dir :=
  [.label "f",
   .instr (.regular .W64 .W64 (.div (.reg (.low .rsi .W64)))),
   .instr (.regular .W64 .W64 .ret)]

public def x64NegDivRes : Bool :=
  ctCheckProg [] [mkNegSpecX64 negDivProgX64] negDivProgX64

public theorem x64_neg_div_rejected : x64NegDivRes = false := by
  unfold x64NegDivRes; t_kernel_rfl
#assert_std3 x64_neg_div_rejected

/-- Negative 5: variable-latency signed `idiv` instruction. -/
private def negIdivProgX64 : List X64Dir :=
  [.label "f",
   .instr (.regular .W64 .W64 (.idiv (.reg (.low .rsi .W64)))),
   .instr (.regular .W64 .W64 .ret)]

public def x64NegIdivRes : Bool :=
  ctCheckProg [] [mkNegSpecX64 negIdivProgX64] negIdivProgX64

public theorem x64_neg_idiv_rejected : x64NegIdivRes = false := by
  unfold x64NegIdivRes; t_kernel_rfl
#assert_std3 x64_neg_idiv_rejected

/-- Negative 6: secret shift count in `%cl` (`mov rcx, rdi; shl rax, cl` with `rdi = .sec`). -/
private def negShiftProgX64 : List X64Dir :=
  [.label "f",
   .instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rdi .W64))))),
   .instr (.regular .W64 .W64 (.shl (.reg (.low .rax .W64)) .cl)),
   .instr (.regular .W64 .W64 .ret)]

public def x64NegSecretShiftRes : Bool :=
  ctCheckProg [] [mkNegSpecX64 negShiftProgX64] negShiftProgX64

public theorem x64_neg_secret_shift_rejected : x64NegSecretShiftRes = false := by
  unfold x64NegSecretShiftRes; t_kernel_rfl
#assert_std3 x64_neg_secret_shift_rejected

/-- Negative 7: indirect jump (`jmp *%rsi`). -/
private def negIndJmpProgX64 : List X64Dir :=
  [.label "f", .instr (.regular .W64 .W64 (.jmp (.reg (.low .rsi .W64))))]

public def x64NegIndirectJmpRes : Bool :=
  ctCheckProg [] [mkNegSpecX64 negIndJmpProgX64] negIndJmpProgX64

public theorem x64_neg_indirect_jmp_rejected : x64NegIndirectJmpRes = false := by
  unfold x64NegIndirectJmpRes; t_kernel_rfl
#assert_std3 x64_neg_indirect_jmp_rejected

/-- Negative 8 (Real Compiled Code): `addMod25519_limbs` outer wrapper in `curve25519Cert.code`
branches (`jnz %lta`) on `< 2^255 - 19` of limbs loaded from `[pa]`, so when `[pa]` holds secret
bytes it is rejected (`= false`), whereas inner branchless `addMod25519` passes (`= true`). -/
private noncomputable def addMod25519LimbsBadSpec : CtFnSpec :=
  inferCtFnSpec [32] [addMod25519CtSpec] curve25519Cert.code "addMod25519_limbs"
    (CtEnv.ofNativeAbi (curve25519Abi 32)) CtEnv.sysvPostEnv (frameBound := 512)

public noncomputable def x64NegAddMod25519WrapperRes : Bool :=
  ctCheckProg [32] [addMod25519CtSpec, addMod25519LimbsBadSpec] curve25519Cert.code

public theorem x64_neg_addMod25519_limbs_wrapper_secret_branch_rejected :
    x64NegAddMod25519WrapperRes = false := by
  unfold x64NegAddMod25519WrapperRes; t_kernel_rfl
#assert_std3 x64_neg_addMod25519_limbs_wrapper_secret_branch_rejected

/-! ## 5. Byte-Decoded x86-64 `PREFETCHT0`/`PREFETCHT1` Real-Address CT Regression (R62 `P1-1`) -/

private def evalImmZero : Nat → ConstExpr → Except String (BitVec 32) := fun _ _ => .ok 0#32

private def encodeStraightLineBytes (insns : List Kraken.X64.Instr) : Option ByteArray :=
  let rec go : List Kraken.X64.Instr → List UInt8 → Option ByteArray
    | [], acc => some (ByteArray.mk acc.toArray)
    | ins :: rest, acc =>
      match encodeNonBranchPacket evalImmZero ins with
      | .ok pkt => go rest (acc ++ encodePacket pkt)
      | .error _ => none
  go insns []

private def decodeBytesToDirProg (bs : ByteArray) : Option (List X64Dir) :=
  let rec go (fuel off : Nat) (acc : List X64Dir) : Option (List X64Dir) :=
    if off ≥ bs.size then some ((.label "f") :: acc.reverse)
    else match fuel with
      | 0 => none
      | fuel' + 1 => do
        let slice := bs.extract off (min (off + 15) bs.size)
        let x ← decodeXed? slice
        let step ← decodeToKraken x
        if 1 ≤ step.len && off + step.len ≤ bs.size then
          go fuel' (off + step.len) (.instr step.instr :: acc)
        else none
  go bs.size 0 []

private def ctCheckDecodedBytes (bs : ByteArray) : Bool :=
  match decodeBytesToDirProg bs with
  | some prog => ctCheckProg [] [mkNegSpecX64 prog] prog
  | none => false

/-- Assembled machine bytes for `prefetcht0 (%rdi); ret` (`0f 18 0f c3`, `%rdi = .sec`). -/
private def prefetchT0SecretBytes : ByteArray := ByteArray.mk #[0x0f, 0x18, 0x0f, 0xc3]

/-- Assembled machine bytes for `prefetcht1 (%rdi); ret` (`0f 18 17 c3`, `%rdi = .sec`). -/
private def prefetchT1SecretBytes : ByteArray := ByteArray.mk #[0x0f, 0x18, 0x17, 0xc3]

/-- Assembled machine bytes for `prefetcht0 (%rsi); ret` (`0f 18 0e c3`, `%rsi = .pub`). -/
private def prefetchT0PubBytes : ByteArray := ByteArray.mk #[0x0f, 0x18, 0x0e, 0xc3]

public def x64BytePrefetchT0SecretRes : Bool := ctCheckDecodedBytes prefetchT0SecretBytes
public def x64BytePrefetchT1SecretRes : Bool := ctCheckDecodedBytes prefetchT1SecretBytes
public def x64BytePrefetchT0PubRes : Bool := ctCheckDecodedBytes prefetchT0PubBytes

/-- Assembling `prefetcht0 (%rdi)` and `prefetcht0 (%rsi)` produces exact `0f 18 0f` / `0f 18 0e`
bytes, verifying that `ctCheckDecodedBytes` exercises the real `AsmV2` -> XED -> `decodeToKraken`
byte path. -/
private theorem x64_byte_prefetch_encoding_matches :
    encodeStraightLineBytes
      [.regular .W64 .W64 (.prefetch .t0 { base := some (.reg .rdi), idx := none })] =
      some (ByteArray.mk #[0x0f, 0x18, 0x0f]) ∧
    encodeStraightLineBytes
      [.regular .W64 .W64 (.prefetch .t0 { base := some (.reg .rsi), idx := none })] =
      some (ByteArray.mk #[0x0f, 0x18, 0x0e]) := by
  exact ⟨by t_kernel_rfl, by t_kernel_rfl⟩
#assert_std3 x64_byte_prefetch_encoding_matches

/-- Byte-decoded `prefetcht0 (%rdi)` (`%rdi = .sec`) is rejected by byte-level CT checking. -/
public theorem x64_byte_prefetcht0_secret_rejected : x64BytePrefetchT0SecretRes = false := by
  unfold x64BytePrefetchT0SecretRes; t_kernel_rfl
#assert_std3 x64_byte_prefetcht0_secret_rejected

/-- Byte-decoded `prefetcht1 (%rdi)` (`%rdi = .sec`) is rejected by byte-level CT checking. -/
public theorem x64_byte_prefetcht1_secret_rejected : x64BytePrefetchT1SecretRes = false := by
  unfold x64BytePrefetchT1SecretRes; t_kernel_rfl
#assert_std3 x64_byte_prefetcht1_secret_rejected

/-- Byte-decoded `prefetcht0 (%rsi)` (`%rsi = .pub`) is accepted by byte-level CT checking. -/
public theorem x64_byte_prefetcht0_pub_accepted : x64BytePrefetchT0PubRes = true := by
  unfold x64BytePrefetchT0PubRes; t_kernel_rfl
#assert_std3 x64_byte_prefetcht0_pub_accepted

end LeanQbeTest.T.Common.CtByteSemX64
