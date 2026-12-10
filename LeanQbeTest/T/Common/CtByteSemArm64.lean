module

public import LeanQbeTest.T.Common.CtByteSemCommon
import LeanQbe.T.Arm64.Native.CtCheck
import LeanQbe.T.Arm64.Examples.NativeCurve25519Limbs
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCurve25519Limbs
meta import LeanQbe.T.Native.Std3Guard

/-!
# AArch64 `byteSem` Constant-Time Verification & Negative Rejection Suite (`CtByteSemArm64`)

1. Positive `ctCheckProg` + `byteSem` constant-time theorems (`<= std3`) on actual compiled
   LeanQbe AArch64 Curve25519 machine bytes (`mul4x4`, `addMod25519`, `subMod25519`,
   `mul4x4_limbs`), plus non-vacuous totality + constant-time noninterference (`tr = L ≠ []`)
   across all 256-bit secret inputs `(a, b)`.
2. Eight negative rejection theorems (`= false` via `t_kernel_rfl`, `<= std3`): secret
   conditional branch (`B_cond`), secret `CBZ`, secret-indexed load, secret-indexed store,
   variable-latency `UDIV` & `SDIV`, indirect branch `BR`, and `addMod25519_limbs` secret
   canonicality branch.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.CtByteSemArm64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Native.Curve25519Limbs
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.AsmV2.NativeBridge LeanQbe.T.Arm64.Native
open LeanQbe.T.Arm64.Examples.NativeCurve25519Limbs
open LeanQbeTest.T.Common.CtByteSemCommon

/-! ## 1. Compiled AArch64 Curve25519 Multi-Kernel Image & `CtFnSpec` Certificates -/

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check curve25519CtArm64 := curve25519Cert.code
  exports ["mul4x4", "addMod25519", "subMod25519", "mul4x4_limbs"]

public def arm64ByteSem : NativeSem := byteSem
public def arm64Curve25519CtImg : CodeImage := curve25519CtArm64.image
public def arm64Curve25519SharedImg : CodeImage := curve25519Img.image

private theorem curve25519CtArm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + curve25519CtArm64.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf curve25519CtArm64.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def mul4x4CtSpec : CtFnSpec :=
  inferCtFnSpec [64] [] curve25519Cert.code "mul4x4"
    (CtEnv.ofNativeAbi (bignum3Abi 64)) CtEnv.aapcsPostEnv

private noncomputable def addMod25519CtSpec : CtFnSpec :=
  inferCtFnSpec [32] [] curve25519Cert.code "addMod25519"
    (CtEnv.ofNativeAbi (bignum3Abi 32)) CtEnv.aapcsPostEnv

private noncomputable def subMod25519CtSpec : CtFnSpec :=
  inferCtFnSpec [32] [] curve25519Cert.code "subMod25519"
    (CtEnv.ofNativeAbi (bignum3Abi 32)) CtEnv.aapcsPostEnv

private noncomputable def mul4x4LimbsCtSpec : CtFnSpec :=
  inferCtFnSpec [64] [mul4x4CtSpec] curve25519Cert.code "mul4x4_limbs"
    (CtEnv.ofNativeAbi (curve25519Abi 64)) CtEnv.aapcsPostEnv (frameBound := 512)

public noncomputable def arm64Mul4x4CtOk : Bool :=
  ctCheckProg [64] [mul4x4CtSpec] curve25519Cert.code
public noncomputable def arm64AddMod25519CtOk : Bool :=
  ctCheckProg [32] [addMod25519CtSpec] curve25519Cert.code
public noncomputable def arm64SubMod25519CtOk : Bool :=
  ctCheckProg [32] [subMod25519CtSpec] curve25519Cert.code
public noncomputable def arm64Mul4x4LimbsCtOk : Bool :=
  ctCheckProg [64] [mul4x4CtSpec, mul4x4LimbsCtSpec] curve25519Cert.code

public theorem arm64_mul4x4_ctCheck_ok : arm64Mul4x4CtOk = true := by
  unfold arm64Mul4x4CtOk; t_kernel_rfl
#assert_std3 arm64_mul4x4_ctCheck_ok

public theorem arm64_addMod25519_ctCheck_ok : arm64AddMod25519CtOk = true := by
  unfold arm64AddMod25519CtOk; t_kernel_rfl
#assert_std3 arm64_addMod25519_ctCheck_ok

public theorem arm64_subMod25519_ctCheck_ok : arm64SubMod25519CtOk = true := by
  unfold arm64SubMod25519CtOk; t_kernel_rfl
#assert_std3 arm64_subMod25519_ctCheck_ok

public theorem arm64_mul4x4_limbs_ctCheck_ok : arm64Mul4x4LimbsCtOk = true := by
  unfold arm64Mul4x4LimbsCtOk; t_kernel_rfl
#assert_std3 arm64_mul4x4_limbs_ctCheck_ok

/-! ## 2. Arch-Free `Arm64ArenaCtx` & `Arm64ExecCT` Packaging for Dual-Arch Export -/

private structure Arm64ArenaData (img : CodeImage) (entry : String) (abi : NativeAbi) where
  baseAddr : Int64
  off : Nat
  inBufs₀ : List (BitVec 64 × List UInt8)
  scrBufs : List (BitVec 64 × List UInt8)
  s₀ : MachineData
  ra : Int64
  mR : Mem 64
  hsz : img.text.size < 2 ^ 63
  halign : baseAddr.toUInt64.toNat % 4 = 0
  hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64
  hent : img.entry? entry = some off
  hoff : off < img.text.size
  hconf₀ : Arm64ConformingCall img baseAddr abi (sized32Inputs 0 0) inBufs₀ scrBufs s₀ ra
    maxNativeStack (Eq mR)

private structure Arm64ArenaBox (img : CodeImage) (entry : String) (abi : NativeAbi) where
  inner : Arm64ArenaData img entry abi

/-- Arch-free opaque handle to a fixed AArch64 conforming call arena
`(baseAddr, SP₀, scrBufs, ra, mR)`. -/
public def Arm64ArenaCtx (img : CodeImage) (entry : String) (abi : NativeAbi) : Type :=
  Arm64ArenaBox img entry abi

/-- Leakage-instrumented AArch64 `byteSem` execution of `(img, entry, abi)` at arena `ctx`:
loads `ins` (with 32-byte secret buffers) into `ctx`'s input buffer addresses and steps via
`ByteStepsCT` until returning to `ctx.ra`, recording exact hardware `LeakTrace` `tr` and `obs`. -/
public def Arm64ExecCT {img : CodeImage} {entry : String} {abi : NativeAbi}
    (ctx : Arm64ArenaCtx img entry abi) (ins : NativeInputs) (tr : LeakTrace)
    (obs : NativeObs) : Prop :=
  let d := ctx.inner
  let inBufs := swapBufBytes d.inBufs₀ ins.toList
  ins.toList.map List.length = [32, 32] ∧
  ∃ (m : Mem 64) (st' : MachineState),
    let s : MachineData := { d.s₀ with dmem := m }
    Arm64ConformingCall img d.baseAddr abi ins inBufs d.scrBufs s d.ra maxNativeStack (Eq d.mR) ∧
    ByteStepsCT img d.baseAddr d.ra ⟨s, d.baseAddr + Int64.ofNat d.off⟩ tr st' ∧
    (st'.data.regs.getXReg .X0).toBitVec = obs.rc ∧
    ArenaReadsOuts st'.data.dmem d.scrBufs abi.outs obs.outs

private theorem arm64EffectsTrace_ne_nil (eff : Effects) {tr : LeakTrace} {st' : MachineState}
    (h : arm64EffectsTrace tr st' eff) : tr ≠ [] := by
  induction eff generalizing tr with
  | done a => rw [h.1]; exact List.cons_ne_nil _ _
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ => exact h.elim
  | undefined _ ih => rcases h with ⟨v, hv⟩; exact ih v hv
  | require_exec_access _ _ _ | require_read_access _ _ _ | require_write_access _ _ _ =>
    rcases h with ⟨_, rfl, _⟩; exact List.cons_ne_nil _ _

private theorem arm64_swap_conforming {img : CodeImage} {entry : String} {abi : NativeAbi}
    (d : Arm64ArenaData img entry abi) {ins : NativeInputs}
    (hlen : ins.toList.map List.length = [32, 32]) :
    let inBufs := swapBufBytes d.inBufs₀ ins.toList
    SameBufLayout d.inBufs₀ inBufs ∧
      ∃ m : Mem 64,
        Arm64ConformingCall img d.baseAddr abi ins inBufs d.scrBufs { d.s₀ with dmem := m }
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

private theorem mkArm64ArenaCtx {img : CodeImage} {entry : String} {abi : NativeAbi}
    (hsz : img.text.size < 2 ^ 63)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.text.size)
    (hdom₀ : nativeArenaDom abi maxNativeArenaBytes (sized32Inputs 0 0) = true) :
    Nonempty (Arm64ArenaCtx img entry abi) := by
  obtain ⟨_, off, inBufs₀, scrBufs, s₀, ra, R₀, _, hoffEq, hoffLt, hconfR⟩ :=
    conformingCall_of_dom arm64Machine hsz hent (Nat.le_refl _) hdom₀
  have ⟨baseAddr, halign, hfit, houtside⟩ : ∃ b : Int64,
      b.toUInt64.toNat % 4 = 0 ∧
      b.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      RaOutsideImage b img.text.size ra := by
    by_cases hlt : ra.toUInt64.toNat < 2 ^ 63
    · refine ⟨Int64.ofNat (2 ^ 63), ?_, ?_, Or.inl ?_⟩
      · change ((Int64.ofNat (2 ^ 63)).toBitVec.toNat) % 4 = 0
        rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
      · change ((Int64.ofNat (2 ^ 63)).toBitVec.toNat) + img.text.size < 2 ^ 64
        rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega
      · change ra.toUInt64.toNat < (Int64.ofNat (2 ^ 63)).toBitVec.toNat
        rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega
    · refine ⟨0, by decide, ?_, Or.inr ?_⟩
      · change 0 + img.text.size < 2 ^ 64; omega
      · change 0 + img.text.size < ra.toUInt64.toNat; omega
  obtain ⟨mf, mR, hu, hd, hmf, _⟩ := sep_iff.mp hconfR.mem_sep
  have hconf₀ : Arm64ConformingCall img baseAddr abi (sized32Inputs 0 0) inBufs₀ scrBufs s₀ ra
      maxNativeStack (Eq mR) :=
    { hconfR with
      ra_outside := houtside
      mem_sep := sep_iff.mpr ⟨mf, mR, hu, hd, hmf, rfl⟩ }
  exact ⟨⟨{ baseAddr, off, inBufs₀, scrBufs, s₀, ra, mR, hsz, halign, hfit,
            hent := hoffEq, hoff := hoffLt, hconf₀ }⟩⟩

/-- Every `Arm64ExecCT` execution projects to an official `CodeImage.Returns arm64ByteSem` witness
with a strictly non-empty hardware leakage trace (`tr ≠ []`). -/
public theorem arm64ExecCT_sound {img : CodeImage} {entry : String} {abi : NativeAbi}
    {ctx : Arm64ArenaCtx img entry abi} {ins : NativeInputs} {tr : LeakTrace} {obs : NativeObs}
    (hex : Arm64ExecCT ctx ins tr obs) :
    img.Returns arm64ByteSem entry abi ins obs ∧ tr ≠ [] := by
  rcases hex with ⟨_, m, st', hconf, hsteps, hx0, houts⟩
  refine ⟨⟨ctx.inner.baseAddr, ctx.inner.off, swapBufBytes ctx.inner.inBufs₀ ins.toList,
    ctx.inner.scrBufs, { ctx.inner.s₀ with dmem := m }, ctx.inner.ra, Eq ctx.inner.mR, st',
    ctx.inner.hfit, ctx.inner.hsz, ctx.inner.hent, ctx.inner.hoff, hconf,
    hsteps.toByteSteps, hsteps.pc_eq_ra, hx0, houts⟩, ?_⟩
  have hnePc := entry_pc_ne_ra ctx.inner.hfit ctx.inner.hoff hconf.ra_outside
  cases hsteps with
  | refl hpc => exact absurd hpc hnePc
  | step _ hstep _ =>
    exact List.append_ne_nil_of_left_ne_nil (arm64EffectsTrace_ne_nil _ hstep) _
#assert_std3 arm64ExecCT_sound

private theorem arm64ExecCT_constantTime_of_ct {img : CodeImage} {hostOf : Int64 → _root_.Host}
    {entry : String} {abi : NativeAbi} {fns : List CtFnSpec} {fn : CtFnSpec}
    (hhost : HostsImage img curve25519Cert.code hostOf)
    (hnoLit : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noLitAddrProg (hostOf base).prog = true)
    (hct : ctCheckProg abi.scratch.toList fns curve25519Cert.code = true)
    (hfnMem : fn ∈ fns) (hname : fn.name = entry) (henv : fn.entryEnv = CtEnv.ofNativeAbi abi)
    (ctx : Arm64ArenaCtx img entry abi)
    {ins₁ ins₂ : NativeInputs} {tr₁ tr₂ : LeakTrace} {obs₁ obs₂ : NativeObs}
    (hex₁ : Arm64ExecCT ctx ins₁ tr₁ obs₁) (hex₂ : Arm64ExecCT ctx ins₂ tr₂ obs₂) :
    tr₁ = tr₂ := by
  rcases hex₁ with ⟨hlen₁, m₁, st₁', hconf₁, hsteps₁, _, _⟩
  rcases hex₂ with ⟨hlen₂, m₂, st₂', hconf₂, hsteps₂, _, _⟩
  have hlay : SameBufLayout (swapBufBytes ctx.inner.inBufs₀ ins₁.toList)
      (swapBufBytes ctx.inner.inBufs₀ ins₂.toList) :=
    (arm64_swap_conforming ctx.inner hlen₁).1.symm.trans (arm64_swap_conforming ctx.inner hlen₂).1
  have hent : img.entry? fn.name = some ctx.inner.off := hname ▸ ctx.inner.hent
  exact arm64_conforming_constantTime_of_ctCheck ctx.inner.hsz hhost hnoLit hct hfnMem henv
    ctx.inner.hfit hent hconf₁ hconf₂ hlay rfl (fun _ _ => rfl)
    (by rintro _ _ rfl rfl; exact fun _ => Iff.rfl) hsteps₁ hsteps₂

/-! ## 3. Positive AArch64 `byteSem` Constant-Time Theorems on All 4 Curve25519 Kernels -/

private theorem arm64CtImg_ok :
    ImageOk curve25519CtArm64.image
      ["mul4x4", "addMod25519", "subMod25519", "mul4x4_limbs"] :=
  ImageOk.of_checkValidNat (checkImageCore_validNat curve25519CtArm64.core)

private theorem arm64SharedImg_ok :
    ImageOk curve25519Img.image
      ["mul4x4_limbs", "addMod25519_limbs", "subMod25519_limbs"] :=
  ImageOk.of_checkValidNat (checkImageCore_validNat curve25519Img.core)

public theorem arm64_mul4x4_arena_nonempty :
    Nonempty (Arm64ArenaCtx arm64Curve25519CtImg "mul4x4" (bignum3Abi 64)) :=
  mkArm64ArenaCtx arm64CtImg_ok.size_lt (arm64CtImg_ok.entry_ok "mul4x4" (by decide))
    (bignum3Dom_sized32 64 0 0 (by decide))
#assert_std3 arm64_mul4x4_arena_nonempty

public theorem arm64_addMod25519_arena_nonempty :
    Nonempty (Arm64ArenaCtx arm64Curve25519CtImg "addMod25519" (bignum3Abi 32)) :=
  mkArm64ArenaCtx arm64CtImg_ok.size_lt (arm64CtImg_ok.entry_ok "addMod25519" (by decide))
    (bignum3Dom_sized32 32 0 0 (by decide))
#assert_std3 arm64_addMod25519_arena_nonempty

public theorem arm64_subMod25519_arena_nonempty :
    Nonempty (Arm64ArenaCtx arm64Curve25519CtImg "subMod25519" (bignum3Abi 32)) :=
  mkArm64ArenaCtx arm64CtImg_ok.size_lt (arm64CtImg_ok.entry_ok "subMod25519" (by decide))
    (bignum3Dom_sized32 32 0 0 (by decide))
#assert_std3 arm64_subMod25519_arena_nonempty

public theorem arm64_mul4x4_byteSem_constantTime
    (ctx : Arm64ArenaCtx arm64Curve25519CtImg "mul4x4" (bignum3Abi 64))
    {ins₁ ins₂ : NativeInputs} {tr₁ tr₂ : LeakTrace} {obs₁ obs₂ : NativeObs}
    (hex₁ : Arm64ExecCT ctx ins₁ tr₁ obs₁) (hex₂ : Arm64ExecCT ctx ins₂ tr₂ obs₂) :
    tr₁ = tr₂ :=
  arm64ExecCT_constantTime_of_ct (fns := [mul4x4CtSpec]) (fn := mul4x4CtSpec)
    curve25519CtArm64.hosts curve25519CtArm64_noLitAddr (by t_kernel_rfl)
    List.mem_cons_self rfl rfl ctx hex₁ hex₂
#assert_std3 arm64_mul4x4_byteSem_constantTime

public theorem arm64_addMod25519_byteSem_constantTime
    (ctx : Arm64ArenaCtx arm64Curve25519CtImg "addMod25519" (bignum3Abi 32))
    {ins₁ ins₂ : NativeInputs} {tr₁ tr₂ : LeakTrace} {obs₁ obs₂ : NativeObs}
    (hex₁ : Arm64ExecCT ctx ins₁ tr₁ obs₁) (hex₂ : Arm64ExecCT ctx ins₂ tr₂ obs₂) :
    tr₁ = tr₂ :=
  arm64ExecCT_constantTime_of_ct (fns := [addMod25519CtSpec]) (fn := addMod25519CtSpec)
    curve25519CtArm64.hosts curve25519CtArm64_noLitAddr (by t_kernel_rfl)
    List.mem_cons_self rfl rfl ctx hex₁ hex₂
#assert_std3 arm64_addMod25519_byteSem_constantTime

public theorem arm64_subMod25519_byteSem_constantTime
    (ctx : Arm64ArenaCtx arm64Curve25519CtImg "subMod25519" (bignum3Abi 32))
    {ins₁ ins₂ : NativeInputs} {tr₁ tr₂ : LeakTrace} {obs₁ obs₂ : NativeObs}
    (hex₁ : Arm64ExecCT ctx ins₁ tr₁ obs₁) (hex₂ : Arm64ExecCT ctx ins₂ tr₂ obs₂) :
    tr₁ = tr₂ :=
  arm64ExecCT_constantTime_of_ct (fns := [subMod25519CtSpec]) (fn := subMod25519CtSpec)
    curve25519CtArm64.hosts curve25519CtArm64_noLitAddr (by t_kernel_rfl)
    List.mem_cons_self rfl rfl ctx hex₁ hex₂
#assert_std3 arm64_subMod25519_byteSem_constantTime

public theorem arm64_mul4x4_limbs_byteSem_constantTime
    (ctx : Arm64ArenaCtx arm64Curve25519SharedImg "mul4x4_limbs" (curve25519Abi 64))
    {ins₁ ins₂ : NativeInputs} {tr₁ tr₂ : LeakTrace} {obs₁ obs₂ : NativeObs}
    (hex₁ : Arm64ExecCT ctx ins₁ tr₁ obs₁) (hex₂ : Arm64ExecCT ctx ins₂ tr₂ obs₂) :
    tr₁ = tr₂ :=
  arm64ExecCT_constantTime_of_ct (fns := [mul4x4CtSpec, mul4x4LimbsCtSpec])
    (fn := mul4x4LimbsCtSpec)
    curve25519Img.hosts curve25519_noLitAddr (by t_kernel_rfl)
    (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl ctx hex₁ hex₂
#assert_std3 arm64_mul4x4_limbs_byteSem_constantTime

/-- **Non-vacuous AArch64 `byteSem` Constant-Time + Functional Totality Theorem**:
There exists a concrete conforming arena `ctx` and a single non-empty hardware leakage trace
`L` (`L ≠ []`) such that **for every pair of 256-bit secret integers `(a, b : Nat)`**, the
compiled AArch64 `mul4x4_limbs` binary terminates on `byteSem` with exact 512-bit product
`mul4x4Post` AND emits the **exact same hardware `LeakTrace` `L`**. -/
public theorem arm64_mul4x4_limbs_byteSem_ct_total :
    ∃ (ctx : Arm64ArenaCtx arm64Curve25519SharedImg "mul4x4_limbs" (curve25519Abi 64))
      (L : LeakTrace),
      L ≠ [] ∧
      ∀ a b : Nat,
        ∃ obs : NativeObs,
          Arm64ExecCT ctx (sized32Inputs a b) L obs ∧
          arm64Curve25519SharedImg.Returns arm64ByteSem "mul4x4_limbs" (curve25519Abi 64)
            (sized32Inputs a b) obs ∧
          mul4x4Post (sized32Inputs a b) obs := by
  have ⟨ctx⟩ := mkArm64ArenaCtx arm64SharedImg_ok.size_lt
    (arm64SharedImg_ok.entry_ok "mul4x4_limbs" (by decide))
    (curve25519Dom_sized32 64 0 0 (by decide))
  have hrun : ∀ a b : Nat, ∃ tr obs,
      Arm64ExecCT ctx (sized32Inputs a b) tr obs ∧ mul4x4Post (sized32Inputs a b) obs := by
    intro a b
    obtain ⟨_, m, hconf⟩ := arm64_swap_conforming ctx.inner (sized32Inputs_lengths a b)
    obtain ⟨tr, st', hsteps, outs, houts, hpost⟩ :=
      byteStepsCT_exists_of_spec mul4x4_arm64_spec ctx.inner.halign ctx.inner.hfit
        ctx.inner.hent ctx.inner.hoff (curve25519Dom_sized32 64 a b (by decide)) hconf
    exact ⟨tr, ⟨(st'.data.regs.getXReg .X0).toBitVec, outs⟩,
      ⟨sized32Inputs_lengths a b, m, st', hconf, hsteps, rfl, houts⟩, hpost⟩
  obtain ⟨L, obs₀, hex₀, _⟩ := hrun 0 0
  refine ⟨ctx, L, (arm64ExecCT_sound hex₀).2, fun a b => ?_⟩
  obtain ⟨tr, obs, hex, hpost⟩ := hrun a b
  have heq : tr = L := arm64_mul4x4_limbs_byteSem_constantTime ctx hex hex₀
  subst heq
  exact ⟨obs, hex, (arm64ExecCT_sound hex).1, hpost⟩
#assert_std3 arm64_mul4x4_limbs_byteSem_ct_total

/-! ## 4. Eight AArch64 Negative Rejection Theorems (`= false` via `t_kernel_rfl`) -/

private def sec1EntryArm64 : CtEnv :=
  { gpr := fun | .X0 => .sec | .X1 => .pub | .X30 => .retAddr | _ => .pub
    sp := .spRel 0, flags := .pub, slots := [] }

private def mkNegSpecArm64 (prog : List Arm64Dir) : CtFnSpec :=
  inferCtFnSpec [] [] prog "f" sec1EntryArm64 CtEnv.aapcsPostEnv

private def retX30 : Arm64Dir :=
  .instr { operation_size := .W64, operation := .RET (.low (.reg .X30) .W64) }

/-- Negative 1: conditional branch `B.EQ` on secret-tainted flags (`SUBS XZR, X0, #0; B.EQ L1`). -/
private def negBcondProgArm64 : List Arm64Dir :=
  [.label "f",
   .instr { operation_size := .W64,
            operation := .SUBS_e (.low .XZR .W64) (.low (.reg .X0) .W64)
              (.imm { imm := .int64 0, shift := .S0 }) },
   .instr { operation_size := .W64, operation := .B_cond .EQ (.label "L1") },
   .label "L1", retX30]

public def arm64NegSecretBcondRes : Bool :=
  ctCheckProg [] [mkNegSpecArm64 negBcondProgArm64] negBcondProgArm64

public theorem arm64_neg_secret_bcond_rejected : arm64NegSecretBcondRes = false := by
  unfold arm64NegSecretBcondRes; t_kernel_rfl
#assert_std3 arm64_neg_secret_bcond_rejected

/-- Negative 2: compare-and-branch `CBZ` on secret register `X0` (`CBZ X0, L1`). -/
private def negCbzProgArm64 : List Arm64Dir :=
  [.label "f",
   .instr { operation_size := .W64,
            operation := .CBZ (.low (.reg .X0) .W64) (.label "L1") },
   .label "L1", retX30]

public def arm64NegSecretCbzRes : Bool :=
  ctCheckProg [] [mkNegSpecArm64 negCbzProgArm64] negCbzProgArm64

public theorem arm64_neg_secret_cbz_rejected : arm64NegSecretCbzRes = false := by
  unfold arm64NegSecretCbzRes; t_kernel_rfl
#assert_std3 arm64_neg_secret_cbz_rejected

/-- Negative 3: secret-indexed memory load (`LDR X2, [X1, X0, UXTX #3]` with `X0 = .sec`). -/
private def secIdxAddrArm64 : AddrExpr :=
  { base := .low (.reg .X1) .W64
    off := .reg { reg := { w := .W64, reg := .low (.reg .X0) .W64 }
                  ext := { type := .UXTX, amount := .E3 } } }

private def negLoadProgArm64 : List Arm64Dir :=
  [.label "f",
   .instr { operation_size := .W64,
            operation := .LDR (.low (.reg .X2) .W64) (.addr secIdxAddrArm64) },
   retX30]

public def arm64NegSecretLoadRes : Bool :=
  ctCheckProg [] [mkNegSpecArm64 negLoadProgArm64] negLoadProgArm64

public theorem arm64_neg_secret_load_rejected : arm64NegSecretLoadRes = false := by
  unfold arm64NegSecretLoadRes; t_kernel_rfl
#assert_std3 arm64_neg_secret_load_rejected

/-- Negative 4: secret-indexed memory store (`STR X2, [X1, X0, UXTX #3]` with `X0 = .sec`). -/
private def negStoreProgArm64 : List Arm64Dir :=
  [.label "f",
   .instr { operation_size := .W64,
            operation := .STR (.low (.reg .X2) .W64) secIdxAddrArm64 },
   retX30]

public def arm64NegSecretStoreRes : Bool :=
  ctCheckProg [] [mkNegSpecArm64 negStoreProgArm64] negStoreProgArm64

public theorem arm64_neg_secret_store_rejected : arm64NegSecretStoreRes = false := by
  unfold arm64NegSecretStoreRes; t_kernel_rfl
#assert_std3 arm64_neg_secret_store_rejected

/-- Negative 5: variable-latency unsigned `UDIV` instruction. -/
private def negUdivProgArm64 : List Arm64Dir :=
  [.label "f",
   .instr { operation_size := .W64,
            operation := .UDIV (.low (.reg .X2) .W64) (.low (.reg .X1) .W64)
              (.low (.reg .X1) .W64) },
   retX30]

public def arm64NegUdivRes : Bool :=
  ctCheckProg [] [mkNegSpecArm64 negUdivProgArm64] negUdivProgArm64

public theorem arm64_neg_udiv_rejected : arm64NegUdivRes = false := by
  unfold arm64NegUdivRes; t_kernel_rfl
#assert_std3 arm64_neg_udiv_rejected

/-- Negative 6: variable-latency signed `SDIV` instruction. -/
private def negSdivProgArm64 : List Arm64Dir :=
  [.label "f",
   .instr { operation_size := .W64,
            operation := .SDIV (.low (.reg .X2) .W64) (.low (.reg .X1) .W64)
              (.low (.reg .X1) .W64) },
   retX30]

public def arm64NegSdivRes : Bool :=
  ctCheckProg [] [mkNegSpecArm64 negSdivProgArm64] negSdivProgArm64

public theorem arm64_neg_sdiv_rejected : arm64NegSdivRes = false := by
  unfold arm64NegSdivRes; t_kernel_rfl
#assert_std3 arm64_neg_sdiv_rejected

/-- Negative 7: indirect branch (`BR X1`). -/
private def negIndBrProgArm64 : List Arm64Dir :=
  [.label "f",
   .instr { operation_size := .W64, operation := .BR (.low (.reg .X1) .W64) }]

public def arm64NegIndirectBrRes : Bool :=
  ctCheckProg [] [mkNegSpecArm64 negIndBrProgArm64] negIndBrProgArm64

public theorem arm64_neg_indirect_br_rejected : arm64NegIndirectBrRes = false := by
  unfold arm64NegIndirectBrRes; t_kernel_rfl
#assert_std3 arm64_neg_indirect_br_rejected

/-- Negative 8 (Real Compiled Code): `addMod25519_limbs` outer wrapper in AArch64
`curve25519Cert.code` branches on `< 2^255 - 19` of limbs loaded from `[pa]`, so when `[pa]`
holds secret bytes it is rejected (`= false`), whereas inner branchless `addMod25519` passes
(`= true`). -/
private noncomputable def addMod25519LimbsBadSpec : CtFnSpec :=
  inferCtFnSpec [32] [addMod25519CtSpec] curve25519Cert.code "addMod25519_limbs"
    (CtEnv.ofNativeAbi (curve25519Abi 32)) CtEnv.aapcsPostEnv (frameBound := 512)

public noncomputable def arm64NegAddMod25519WrapperRes : Bool :=
  ctCheckProg [32] [addMod25519CtSpec, addMod25519LimbsBadSpec] curve25519Cert.code

public theorem arm64_neg_addMod25519_limbs_wrapper_secret_branch_rejected :
    arm64NegAddMod25519WrapperRes = false := by
  unfold arm64NegAddMod25519WrapperRes; t_kernel_rfl
#assert_std3 arm64_neg_addMod25519_limbs_wrapper_secret_branch_rejected

end LeanQbeTest.T.Common.CtByteSemArm64
