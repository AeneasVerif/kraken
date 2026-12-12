/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Examples.LeanKernel.Accel.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Proofs
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free `CoreVM` Native Procedure, `SoundInterp` Plug-In, & Certificate (`CoreVM.Cert`)

Zero ISA imports (`0` `Amd64` / `Arm64` imports, `<= std3` verified via `#assert_std3`):
1. `coreVmUnit : QbeUnit`: verified 15-function C0 `LQB0` 30-opcode interpreter unit.
2. `coreVmExecProc (workLen : Nat) : NativeProc`: arch-free verified C ABI procedure
   `lqb0_exec(mod_ptr, mod_len, in_ptr, in_len, work_ptr, cfg_ptr) -> status` refining
   `Lqb0.InterpSpec.runSafeLqb0` (and trapping cleanly on malformed modules, OOB memory accesses,
   64-bit wraparound, call-depth overflow, out-of-fuel, and undersized workspaces).
3. Arch-parametric `Realization sem coreVmUnit` lifting theorems (`coreVm_realized_sound`,
   `coreVm_realized_ok_eq_evalFuelFree`, `coreVm_realized_exists_returns`,
   `coreVm_realized_consistent`) valid for both x86-64 (`Amd64.Native.byteSem`) and AArch64
   (`Arm64.Native.byteSem`).
4. Direct `LK-S0` `Det.SoundInterp` plug-ins (`coreVmRealizedInterp` for any native `Realization`,
   and `coreVmQbeInterp` for machine-free QBE execution) proved equal to `evalFuelFree` via
   `Det.refInterp_eq_soundInterp` and `Det.evalFuelFree_eq_soundOutcome`.
5. Closed `CoreVmCert` bundle, witness `coreVmCert`, and `#assert_std3` kernel guards.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.CoreVM

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LeanKernel.Accel

/-! ## 1. Verified `QbeUnit`, Exports, `FlatModule`, & `ModuleNoStackAlloc` -/

/-- Verified 15-function C0 `LQB0` bytecode interpreter `QbeUnit`. -/
@[expose] public def coreVmUnit : QbeUnit :=
  ⟨coreVm_module, coreVmEnv, coreVmMod_ok⟩

/-- Exported C ABI entry symbols of `coreVmUnit`. -/
@[expose] public def coreVmExports : List Sym :=
  ["lqb0_exec"]

public theorem coreVmMod_externs : coreVmUnit.mod.externs = [] := rfl

public instance coreVmMod_noStackAlloc : ModuleNoStackAlloc coreVmUnit.mod :=
  ⟨by t_kernel_rfl⟩

/-- Pre-reified `FlatModule` for machine-free verified execution of `coreVmUnit`. -/
@[expose] public def coreVmFlatMod : FlatModule :=
  FlatModule.ofModule coreVmUnit.mod

/-! ## 2. 24-Byte Config Decoding & `SizedBytes` / `NatBytes` Bridges -/

public theorem decodeU64LE_cfg_scr {scrLen fuel workLen : Nat} (h : scrLen < u64Mod) :
    decodeU64LE ((encodeCoreVmCfg scrLen fuel workLen).take 8) = scrLen := by
  have htake : (encodeCoreVmCfg scrLen fuel workLen).take 8 = encodeU64LE scrLen := by
    simp [encodeCoreVmCfg, List.append_assoc, encodeU64LE_length]
  rw [htake, decodeU64LE_encodeU64LE, Nat.mod_eq_of_lt h]

public theorem decodeU64LE_cfg_fuel {scrLen fuel workLen : Nat} (h : fuel < u64Mod) :
    decodeU64LE (((encodeCoreVmCfg scrLen fuel workLen).drop 8).take 8) = fuel := by
  have hslice : ((encodeCoreVmCfg scrLen fuel workLen).drop 8).take 8 = encodeU64LE fuel := by
    simp [encodeCoreVmCfg, List.append_assoc, encodeU64LE_length]
  rw [hslice, decodeU64LE_encodeU64LE, Nat.mod_eq_of_lt h]

public theorem decodeU64LE_cfg_work {scrLen fuel workLen : Nat} (h : workLen < u64Mod) :
    decodeU64LE ((encodeCoreVmCfg scrLen fuel workLen).drop 16) = workLen := by
  have hdrop : (encodeCoreVmCfg scrLen fuel workLen).drop 16 = encodeU64LE workLen := by
    have hcat : encodeCoreVmCfg scrLen fuel workLen =
        (encodeU64LE scrLen ++ encodeU64LE fuel) ++ encodeU64LE workLen := rfl
    rw [hcat, List.drop_append_of_le_length (by simp [encodeU64LE_length])]
    simp [encodeU64LE_length]
  rw [hdrop, decodeU64LE_encodeU64LE, Nat.mod_eq_of_lt h]

public theorem encodeBytesU8_eq_native (bs : List UInt8) :
    encodeBytesU8 bs = LeanQbe.T.Native.encodeBytes bs :=
  encodeBytesNat_eq_native bs

public theorem encodeBytesU8_decodeBytes {n : Nat} (h : LeanQbe.T.Native.IsEncodedBytes n) :
    encodeBytesU8 (LeanQbe.T.Native.decodeBytes n) = n := by
  rw [encodeBytesU8_eq_native, LeanQbe.T.Native.encodeBytes_decodeBytes h]

private theorem maxArena_lt_pow64 : maxNativeArenaBytes < 2 ^ 64 := by
  unfold maxNativeArenaBytes
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 40 < 64)

private theorem list_sum3_le {xs : List (List UInt8)} (h : 3 ≤ xs.length) :
    (xs[0]'(by omega)).length + (xs[1]'(by omega)).length + (xs[2]'(by omega)).length ≤
      (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _⟩⟩⟩ <;> simp at h ⊢; omega

/-! ## 3. Parameterized `NativeAbi`, `NativeDom`, `NativePost`, `QbeCallSpec`, `NativeProc` -/

/-- C ABI of `lqb0_exec(mod_ptr, mod_len, in_ptr, in_len, work_ptr, cfg_ptr)` parameterized by the
allocated workspace byte length `workLen`, reading back the full workspace buffer `workBs'`. -/
@[expose] public def coreVmExecAbi (workLen : Nat) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .ptr 2]
    #[workLen] #[(0, workLen)]

/-- Decidable input domain for `lqb0_exec` at workspace capacity `workLen`:
arena fits in `maxNativeArenaBytes` (`2^40`), `cfgBs` is 24 bytes, and its declared `workLen` word
equals `workLen`. -/
@[expose] public def coreVmExecDom (workLen : Nat) : NativeDom :=
  fun ins =>
    nativeArenaDom (coreVmExecAbi workLen) maxNativeArenaBytes ins &&
      decide (ins[2]!.length = 24) &&
      decide (decodeU64LE (ins[2]!.drop 16) = workLen)

/-- Postcondition of `lqb0_exec` at workspace capacity `workLen`: full `CoreVmExecRel` agreement
with `InterpSpec.runSafeLqb0` on the read-back workspace `obs.outs[0]!`. -/
@[expose] public def coreVmExecPost (workLen : Nat) : NativePost :=
  fun ins obs =>
    obs.outs.size = 1 ∧
    CoreVmExecRel ins[0]! ins[1]!
      (decodeU64LE (ins[2]!.take 8))
      (decodeU64LE ((ins[2]!.drop 8).take 8))
      workLen obs.rc obs.outs[0]!

/-- Decode `(rc, outBuf)` from a successful (`obs.rc = 0`) `lqb0_exec` observation. -/
@[expose] public def decodeCoreVmOk (inLen : Nat) (obs : NativeObs) : Option (Nat × Nat) :=
  if obs.rc == lqb0StatusOk && obs.outs.size == 1 then
    let workBs := obs.outs[0]!
    let rc := decodeU64LE (workBs.take 8)
    let outLen := decodeU64LE ((workBs.drop 8).take 8)
    some (rc, encodeBytesU8 ((workBs.drop (vmResultHdrBytes + inLen)).take outLen))
  else
    none

public theorem coreVmExec_callSpec (workLen : Nat) :
    QbeCallSpec coreVmUnit "lqb0_exec" (coreVmExecAbi workLen)
      (coreVmExecDom workLen) (coreVmExecPost workLen) := by
  refine ⟨lqb0_exec_body,
    by simp [coreVmUnit, coreVm_module, coreVm_fns, lqb0_exec, nativeSig,
      coreVmExecAbi, NativeAbi.ofArgs],
    by simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed,
      coreVmExecAbi, NativeAbi.ofArgs],
    fun ins hdom => by
      simp only [coreVmExecDom, Bool.and_eq_true] at hdom
      exact hdom.1.1, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hmaxLt := maxArena_lt_pow64
  simp only [coreVmExecDom, Bool.and_eq_true, decide_eq_true_eq] at hdom
  obtain ⟨⟨harenaDom, hcfg24⟩, hworkCfg⟩ := hdom
  have hsum : (ins.toList.map List.length).sum + workLen ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom harenaDom)
    simpa [coreVmExecAbi, NativeAbi.ofArgs] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom harenaDom
  have hins3 : 3 ≤ ins.size := by
    simp [NativeAbi.wellFormed, coreVmExecAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hin3 : 3 ≤ inBufs.length := by omega
  have hscr1 : scrBufs.length = 1 := by
    simpa [coreVmExecAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩, inRest⟩⟩⟩
  · simp at hin3
  · simp at hin3
  · simp at hin3
  · rcases scrBufs with _ | ⟨⟨pw, ws0⟩, _ | _⟩
    · simp at hscr1
    · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
      have hb1 : b1 = ins[1] := hinEq 1 (by omega)
      have hb2 : b2 = ins[2] := hinEq 2 (by omega)
      have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
      have hi1 : ins[1]! = b1 := by rw [hb1, getElem!_pos ins 1 (by omega)]
      have hi2 : ins[2]! = b2 := by rw [hb2, getElem!_pos ins 2 (by omega)]
      have hws0 : ws0 = List.replicate workLen 0 :=
        hscrEq 0 (by simp [coreVmExecAbi, NativeAbi.ofArgs])
      have hws0Len : ws0.length = workLen := by rw [hws0, List.length_replicate]
      have htl : 3 ≤ ins.toList.length := by simpa using hins3
      have htrip := list_sum3_le (xs := ins.toList) htl
      have hlen0 : b0.length = (BitVec.ofNat 64 b0.length).toNat := by
        have hlt : b0.length < 2 ^ 64 := by
          rw [hb0]; change (ins.toList[0]'(by omega)).length < 2 ^ 64; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hlen1 : b1.length = (BitVec.ofNat 64 b1.length).toNat := by
        have hlt : b1.length < 2 ^ 64 := by
          rw [hb1]; change (ins.toList[1]'(by omega)).length < 2 ^ 64; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hb2Len : b2.length = 24 := by rwa [hi2] at hcfg24
      have hworkEq : ws0.length = decodeU64LE (b2.drop 16) := by
        rw [hws0Len, ← hi2, hworkCfg]
      have hworkLt : ws0.length < 2 ^ 64 := by rw [hws0Len]; omega
      have hm' : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (ws0.At pw) ⋆ Eq (b2.At p2) ⋆
          arenaMem inRest) m := by
        dsimp only [arenaMem] at hm; rw [sep_emp] at hm; exact sep_ac hm
      simp only [coreVmUnit, nativeArgs, evalNativeArg, coreVmExecAbi, NativeAbi.ofArgs,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine lqb0_exec_wp coreVmEnv coreVmEnv_has_validate_mod coreVmEnv_has_load_le
        coreVmEnv_has_store_le coreVmEnv_has_copy_bytes coreVmEnv_has_zero_bytes
        coreVmEnv_has_zero_u64s coreVmEnv_has_run _ m _ _
        ⟨b0, b1, ws0, b2, arenaMem inRest, hlen0, hlen1, hb2Len, hworkEq, hworkLt, hm', ?_⟩
      intro st workBs' m' hrel hmOut
      have hwl' : workBs'.length = workLen := by
        rw [hrel.1, ← hi2, hworkCfg]
      have hmWorkFirst : (Eq (workBs'.At pw) ⋆
          (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest)) m' :=
        sep_ac hmOut
      have hload : m'.loadBytes pw workLen = some workBs' := by
        rw [← hwl']
        exact loadBytes_sep_At (by rw [hwl']; omega : workBs'.length ≤ 2 ^ 64) hmWorkFirst
      have hro : ArenaReadsOuts m' [(pw, ws0)] #[(0, workLen)] #[workBs'] :=
        ArenaReadsOuts.singleton (by simpa [List.getD] using hload)
      refine ⟨#[workBs'], hro, ?_⟩
      dsimp only [coreVmExecPost]
      rw [hi0, hi1, hi2]
      refine ⟨rfl, ?_⟩
      have hworkCfg' : decodeU64LE (b2.drop 16) = workLen := by rwa [hi2] at hworkCfg
      rwa [hworkCfg'] at hrel
    · simp at hscr1

/-- Arch-free verified `NativeProc` for `lqb0_exec` at workspace capacity `workLen`. -/
@[expose] public def coreVmExecProc (workLen : Nat) : NativeProc where
  unit := coreVmUnit
  fn := "lqb0_exec"
  abi := coreVmExecAbi workLen
  dom := coreVmExecDom workLen
  post := coreVmExecPost workLen
  spec := coreVmExec_callSpec workLen

public instance (workLen : Nat) : ModuleNoStackAlloc (coreVmExecProc workLen).unit.mod :=
  coreVmMod_noStackAlloc

public theorem coreVmExecDom_of_cfg {progBs inBs : List UInt8} {scrLen fuel workLen : Nat}
    (hwork64 : workLen < u64Mod)
    (hfit : progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes) :
    coreVmExecDom workLen #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] = true := by
  simp only [coreVmExecDom, nativeArenaDom, NativeAbi.guardDom,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, coreVmExecAbi, NativeAbi.ofArgs]
  · simp only [coreVmExecAbi, NativeAbi.ofArgs, List.toList_toArray,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, encodeCoreVmCfg_length]
    omega
  · exact encodeCoreVmCfg_length scrLen fuel workLen
  · exact decodeU64LE_cfg_work hwork64

/-! ## 4. Exact Refinement Between `CoreVmExecRel`, `runSafeLqb0`, & `evalFuelFree` -/

/-- Unconditional soundness of a `status = 0` (`OK`) `CoreVM` run: the decoded `(rc, outBuf)` from
the workspace matches `InterpSpec.runSafeLqb0` identically! -/
public theorem coreVmExecRel_ok_runSafe {progBs inBs workBs' : List UInt8}
    {scrLen fuel workLen : Nat}
    (hrel : CoreVmExecRel progBs inBs scrLen fuel workLen lqb0StatusOk workBs') :
    runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen fuel =
      .ok (decodeU64LE (workBs'.take 8),
        encodeBytesU8 ((workBs'.drop (vmResultHdrBytes + inBs.length)).take
          (decodeU64LE ((workBs'.drop 8).take 8)))) := by
  have hbody := hrel.2
  cases hdec : decodeMod0 (encodeBytesU8 progBs) with
  | none =>
    rw [hdec] at hbody; dsimp only at hbody; exact absurd hbody (by decide)
  | some m0 =>
    rw [hdec] at hbody; dsimp only at hbody
    by_cases hlen : progBs.length < maxArenaLen
    · rw [ite_true_of hlen] at hbody
      cases hinit : initState m0 (encodeBytesU8 inBs) scrLen with
      | none => rw [hinit] at hbody; dsimp only at hbody; exact absurd hbody (by decide)
      | some p =>
        rw [hinit] at hbody; dsimp only at hbody
        by_cases hlt : workLen < requiredWorkLen (inBs.length + m0.outLen + scrLen) m0.maxDepth
        · rw [ite_true_of hlt] at hbody; exact absurd hbody (by decide)
        · rw [ite_false_of hlt] at hbody
          cases hrun : runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen fuel with
          | ok res =>
            rcases res with ⟨rc, outBuf⟩
            rw [hrun] at hbody; dsimp only at hbody
            obtain ⟨_, hrc, houtL, houtB⟩ := hbody
            rw [hrc, houtL, houtB]
          | stuck =>
            rw [hrun] at hbody; dsimp only at hbody; exact absurd hbody (by decide)
          | outOfFuel =>
            rw [hrun] at hbody; dsimp only at hbody; exact absurd hbody (by decide)
    · rw [ite_false_of hlen] at hbody; exact absurd hbody (by decide)

/-- Completeness of `CoreVM` whenever `runSafeLqb0` succeeds and `workLen` meets `requiredWorkLen`.
-/
public theorem coreVmExecRel_of_runSafe_ok {progBs inBs workBs' : List UInt8}
    {m0 : FlatMod0} {scrLen fuel workLen : Nat} {st : BitVec 64} {out : Nat × Nat}
    (hlen : progBs.length < maxArenaLen)
    (hdec : decodeMod0 (encodeBytesU8 progBs) = some m0)
    (hwork : requiredWorkLen (inBs.length + m0.outLen + scrLen) m0.maxDepth ≤ workLen)
    (hrun : runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen fuel = .ok out)
    (hrel : CoreVmExecRel progBs inBs scrLen fuel workLen st workBs') :
    st = lqb0StatusOk ∧
    (decodeU64LE (workBs'.take 8),
      encodeBytesU8 ((workBs'.drop (vmResultHdrBytes + inBs.length)).take
        (decodeU64LE ((workBs'.drop 8).take 8)))) = out := by
  have hbody := hrel.2
  rw [hdec] at hbody; dsimp only at hbody
  rw [ite_true_of hlen] at hbody
  have hinitSome : (initState m0 (encodeBytesU8 inBs) scrLen).isSome = true := by
    unfold runSafeLqb0 runSafeMod0 at hrun
    rw [hdec] at hrun; dsimp only at hrun
    cases hi : initState m0 (encodeBytesU8 inBs) scrLen with
    | none => rw [hi] at hrun; cases hrun
    | some _ => rfl
  cases hi : initState m0 (encodeBytesU8 inBs) scrLen with
  | none => rw [hi] at hinitSome; cases hinitSome
  | some p =>
    rw [hi] at hbody; dsimp only at hbody
    have hnotLt : ¬ workLen < requiredWorkLen (inBs.length + m0.outLen + scrLen) m0.maxDepth := by
      omega
    rw [ite_false_of hnotLt, hrun] at hbody
    rcases out with ⟨rc, outBuf⟩
    obtain ⟨hst, hrc, houtL, houtB⟩ := hbody
    exact ⟨hst, by rw [hrc, houtL, houtB]⟩

/-- Every `status = 0` (`OK`) `CoreVM` observation satisfies every `CallSpec` postcondition `Q`. -/
public theorem coreVmExecRel_ok_callSpec {progBs inBs workBs' : List UInt8}
    {scrLen fuel workLen : Nat} {Q : Nat × Nat → Prop}
    (hrel : CoreVmExecRel progBs inBs scrLen fuel workLen lqb0StatusOk workBs')
    (hspec : CallSpec (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen Q) :
    Q (decodeU64LE (workBs'.take 8),
      encodeBytesU8 ((workBs'.drop (vmResultHdrBytes + inBs.length)).take
        (decodeU64LE ((workBs'.drop 8).take 8)))) :=
  runSafeLqb0_sound hspec (coreVmExecRel_ok_runSafe hrel)

/-- Every `status = 0` (`OK`) `CoreVM` observation equals `evalFuelFree` (via
`Det.evalFuelFree_eq_soundOutcome`). -/
public theorem coreVmExecRel_ok_eq_evalFuelFree {progBs inBs workBs' : List UInt8}
    {scrLen fuel workLen : Nat}
    (hrel : CoreVmExecRel progBs inBs scrLen fuel workLen lqb0StatusOk workBs')
    (h : ∃ e, (runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk) :
    (decodeU64LE (workBs'.take 8),
      encodeBytesU8 ((workBs'.drop (vmResultHdrBytes + inBs.length)).take
        (decodeU64LE ((workBs'.drop 8).take 8)))) =
      evalFuelFree (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen h :=
  evalFuelFree_eq_soundOutcome h (fun _ hQ => coreVmExecRel_ok_callSpec hrel hQ)

/-! ## 5. Arch-Parametric `Realization sem coreVmUnit` Lifting Theorems (`<= std3`) -/

/-- For ANY machine byte-semantics `sem : NativeSem` (both x86-64 and AArch64), `lqb0_exec`
refines `CoreVmExecRel` (and hence `InterpSpec.runSafeLqb0`) on every admitted input. -/
public theorem coreVm_realized_sound {sem : NativeSem} (R : Realization sem coreVmUnit)
    (hexp : "lqb0_exec" ∈ R.exports) {progBs inBs : List UInt8}
    {scrLen fuel workLen : Nat} {obs : NativeObs}
    (hscr64 : scrLen < u64Mod) (hfuel64 : fuel < u64Mod) (hwork64 : workLen < u64Mod)
    (hfit : progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes)
    (hret : R.image.Returns sem "lqb0_exec" (coreVmExecAbi workLen)
      #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs) :
    obs.outs.size = 1 ∧
    CoreVmExecRel progBs inBs scrLen fuel workLen obs.rc obs.outs[0]! := by
  have hdom := coreVmExecDom_of_cfg (progBs := progBs) (inBs := inBs)
    (scrLen := scrLen) (fuel := fuel) hwork64 hfit
  have hp := CodeImage.post_of_returns (R.lift hexp (coreVmExec_callSpec workLen)) hdom hret
  have h0 : (#[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] : NativeInputs)[0]! =
      progBs := rfl
  have h1 : (#[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] : NativeInputs)[1]! =
      inBs := rfl
  have h2 : (#[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] : NativeInputs)[2]! =
      encodeCoreVmCfg scrLen fuel workLen := rfl
  dsimp only [coreVmExecPost] at hp
  rw [h0, h1, h2, decodeU64LE_cfg_scr hscr64, decodeU64LE_cfg_fuel hfuel64] at hp
  exact hp

/-- Direct `evalFuelFree` refinement for ANY native `Realization sem coreVmUnit`: whenever a native
run returns `status = 0` (`OK`), `decodeCoreVmOk` produces `some (evalFuelFree ...)`. -/
public theorem coreVm_realized_ok_eq_evalFuelFree {sem : NativeSem}
    (R : Realization sem coreVmUnit) (hexp : "lqb0_exec" ∈ R.exports)
    {progBs inBs : List UInt8} {scrLen fuel workLen : Nat} {obs : NativeObs}
    (hscr64 : scrLen < u64Mod) (hfuel64 : fuel < u64Mod) (hwork64 : workLen < u64Mod)
    (hfit : progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes)
    (hret : R.image.Returns sem "lqb0_exec" (coreVmExecAbi workLen)
      #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs)
    (hok : obs.rc = lqb0StatusOk)
    (h : ∃ e, (runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk) :
    decodeCoreVmOk inBs.length obs =
      some (evalFuelFree (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen h) := by
  obtain ⟨hsz, hrel⟩ := coreVm_realized_sound R hexp hscr64 hfuel64 hwork64 hfit hret
  rw [hok] at hrel
  have heq := coreVmExecRel_ok_eq_evalFuelFree hrel h
  unfold decodeCoreVmOk
  simp only [hok, hsz, beq_self_eq_true, Bool.and_self, ↓reduceIte, heq]

/-- Totality on any admitted `(progBs, inBs, scrLen, fuel, workLen)` under any
`Realization sem coreVmUnit`. -/
public theorem coreVm_realized_exists_returns {sem : NativeSem}
    (R : Realization sem coreVmUnit) (hexp : "lqb0_exec" ∈ R.exports)
    {progBs inBs : List UInt8} {scrLen fuel workLen : Nat}
    (hwork64 : workLen < u64Mod)
    (hfit : progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes) :
    ∃ obs,
      R.image.Returns sem "lqb0_exec" (coreVmExecAbi workLen)
        #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs ∧
      (coreVmExecProc workLen).Returns #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs ∧
      coreVmExecPost workLen #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs :=
  R.exists_returns (P := coreVmExecProc workLen) hexp (coreVmExecDom_of_cfg hwork64 hfit)

/-- Non-vacuity / consistency on any admitted input under any `Realization sem coreVmUnit`. -/
public theorem coreVm_realized_consistent {sem : NativeSem}
    (R : Realization sem coreVmUnit) (hexp : "lqb0_exec" ∈ R.exports)
    {progBs inBs : List UInt8} {scrLen fuel workLen : Nat}
    (hwork64 : workLen < u64Mod)
    (hfit : progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec coreVmUnit "lqb0_exec" (coreVmExecAbi workLen)
        (coreVmExecDom workLen) (fun _ _ => False) := by
  intro hfalse
  obtain ⟨obs, hret, _⟩ := coreVm_realized_exists_returns R hexp (progBs := progBs) (inBs := inBs)
    (scrLen := scrLen) (fuel := fuel) hwork64 hfit
  exact CodeImage.post_of_returns (R.lift hexp hfalse)
    (coreVmExecDom_of_cfg (progBs := progBs) (inBs := inBs) (scrLen := scrLen) (fuel := fuel)
      hwork64 hfit) hret

/-! ## 6. `LK-S0` `SoundInterp` Plug-Ins (`coreVmRealizedInterp`, `coreVmQbeInterp`) -/

/-- Supported domain of `CoreVM` as an `LK-S0` `SoundInterp`: every `LQB0` call terminating within
64-bit fuel (`fuel < 2^64`). -/
@[expose] public def CoreVmDom (prog inBuf scrLen : Nat) : Prop :=
  ∃ fuel, fuel < u64Mod ∧ (runSafeLqb0 prog inBuf scrLen fuel).isOk = true

public theorem coreVm_call_params_of_ok {prog inBuf scrLen fuel : Nat} {out : Nat × Nat}
    (hrun : runSafeLqb0 prog inBuf scrLen fuel = .ok out) :
    ∃ (m0 : FlatMod0),
      let progBs := LeanQbe.T.Native.decodeBytes prog
      let inBs := LeanQbe.T.Native.decodeBytes inBuf
      let workLen := requiredWorkLen (inBs.length + m0.outLen + scrLen) m0.maxDepth
      encodeBytesU8 progBs = prog ∧
      encodeBytesU8 inBs = inBuf ∧
      progBs.length < maxArenaLen ∧
      decodeMod0 prog = some m0 ∧
      scrLen < u64Mod ∧
      workLen < u64Mod ∧
      progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes := by
  unfold runSafeLqb0 at hrun
  cases hdec : decodeMod0 prog with
  | none => rw [hdec] at hrun; cases hrun
  | some m0 =>
    rw [hdec] at hrun; dsimp only at hrun
    have hprogSz : ∃ pL, sizedBytesLen? prog = some pL := by
      unfold decodeMod0 at hdec
      cases hs : sizedBytesLen? prog with
      | none => rw [hs] at hdec; cases hdec
      | some pL => exact ⟨pL, rfl⟩
    obtain ⟨pL, hpSz⟩ := hprogSz
    obtain ⟨hpLt, hpEnc, hpLen⟩ := sizedBytesLen?_iff_native.mp hpSz
    unfold runSafeMod0 at hrun
    cases hinit : initState m0 inBuf scrLen with
    | none => rw [hinit] at hrun; cases hrun
    | some p =>
      rcases p with ⟨st0, inLen⟩
      have hhok : headerOk m0 = true := by
        unfold initState at hinit
        cases hh : headerOk m0 with
        | false => rw [hh] at hinit; cases hinit
        | true => rfl
      have hinInfo : sizedBytesLen? inBuf = some inLen ∧
          inLen ≤ maxBufLen ∧ inLen + m0.outLen + scrLen ≤ maxArenaLen := by
        unfold initState at hinit
        rw [hhok] at hinit; dsimp only at hinit
        cases hfl : m0.fns with
        | nil => rw [hfl] at hinit; cases hinit
        | cons fn0 rest =>
          rw [hfl] at hinit
          cases hs : sizedBytesLen? inBuf with
          | none => rw [hs] at hinit; cases hinit
          | some iL =>
            rw [hs] at hinit; dsimp only at hinit
            cases hc : (Nat.ble iL maxBufLen && Nat.ble (iL + m0.outLen + scrLen) maxArenaLen) with
            | false => rw [hc] at hinit; cases hinit
            | true =>
              rw [hc] at hinit; cases hinit
              simp only [Bool.and_eq_true, Nat.ble_eq] at hc
              exact ⟨rfl, hc.1, hc.2⟩
      obtain ⟨hiSz, hiLe, harenaLe⟩ := hinInfo
      obtain ⟨_, hiEnc, hiLen⟩ := sizedBytesLen?_iff_native.mp hiSz
      have hmdLe : m0.maxDepth ≤ maxAllowedDepth := by
        unfold headerOk at hhok
        cases hfl : m0.fns with
        | nil => rw [hfl] at hhok; cases hhok
        | cons fn0 rest =>
          rw [hfl] at hhok
          simp only [Bool.and_eq_true, Nat.ble_eq] at hhok
          exact hhok.1.1.1.2
      refine ⟨m0, encodeBytesU8_decodeBytes hpEnc, encodeBytesU8_decodeBytes hiEnc, ?_, rfl, ?_,
        ?_, ?_⟩
      · rw [LeanQbe.T.Native.decodeBytes_length, hpLen]; exact hpLt
      · dsimp only [maxArenaLen, u64Mod] at harenaLe ⊢; omega
      · rw [LeanQbe.T.Native.decodeBytes_length, hiLen]
        dsimp only [requiredWorkLen, vmResultHdrBytes, vmHeaderWords, vmFrameBytes,
          maxArenaLen, maxAllowedDepth, u64Mod] at harenaLe hmdLe ⊢
        omega
      · rw [LeanQbe.T.Native.decodeBytes_length, LeanQbe.T.Native.decodeBytes_length, hpLen, hiLen]
        dsimp only [requiredWorkLen, vmResultHdrBytes, vmHeaderWords, vmFrameBytes,
          maxArenaLen, maxBufLen, maxAllowedDepth, maxNativeArenaBytes]
          at hpLt hiLe harenaLe hmdLe ⊢
        omega

/-- Package ANY native `Realization sem coreVmUnit` (x86-64 or AArch64) directly as an `LK-S0`
`SoundInterp`, automatically plugging into `Det.refInterp_eq_soundInterp`! -/
@[expose] public noncomputable def coreVmRealizedInterp {sem : NativeSem}
    (R : Realization sem coreVmUnit) (hexp : "lqb0_exec" ∈ R.exports) : SoundInterp where
  Dom := CoreVmDom
  run prog inBuf scrLen _ hdom :=
    let fuel := Classical.choose hdom
    let hf := Classical.choose_spec hdom
    let hrun := Res.eq_ok_getOk _ hf.2
    let hex := coreVm_call_params_of_ok hrun
    let m0 := Classical.choose hex
    let hparams := Classical.choose_spec hex
    let progBs := LeanQbe.T.Native.decodeBytes prog
    let inBs := LeanQbe.T.Native.decodeBytes inBuf
    let workLen := requiredWorkLen (inBs.length + m0.outLen + scrLen) m0.maxDepth
    let hret := coreVm_realized_exists_returns R hexp (progBs := progBs) (inBs := inBs)
      (scrLen := scrLen) (fuel := fuel) hparams.2.2.2.2.2.1 hparams.2.2.2.2.2.2
    let obs := Classical.choose hret
    let workBs' := obs.outs[0]!
    (decodeU64LE (workBs'.take 8),
      encodeBytesU8 ((workBs'.drop (vmResultHdrBytes + inBs.length)).take
        (decodeU64LE ((workBs'.drop 8).take 8))))
  sound prog inBuf scrLen _ hdom Q hspec := by
    dsimp only
    let fuel := Classical.choose hdom
    have hf := Classical.choose_spec hdom
    have hrun := Res.eq_ok_getOk _ hf.2
    let hex := coreVm_call_params_of_ok hrun
    let m0 := Classical.choose hex
    have hparams := Classical.choose_spec hex
    let progBs := LeanQbe.T.Native.decodeBytes prog
    let inBs := LeanQbe.T.Native.decodeBytes inBuf
    let workLen := requiredWorkLen (inBs.length + m0.outLen + scrLen) m0.maxDepth
    let hret := coreVm_realized_exists_returns R hexp (progBs := progBs) (inBs := inBs)
      (scrLen := scrLen) (fuel := fuel) hparams.2.2.2.2.2.1 hparams.2.2.2.2.2.2
    let obs := Classical.choose hret
    have hobs := Classical.choose_spec hret
    have ⟨_, hrel⟩ := coreVm_realized_sound R hexp hparams.2.2.2.2.1 hf.1
      hparams.2.2.2.2.2.1 hparams.2.2.2.2.2.2 hobs.1
    have hrun' : runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen fuel =
        .ok ((runSafeLqb0 prog inBuf scrLen fuel).getOk hf.2) := by
      rw [hparams.1, hparams.2.1]; exact hrun
    have hdec' : decodeMod0 (encodeBytesU8 progBs) = some m0 := by
      rw [hparams.1]; exact hparams.2.2.2.1
    have ⟨_, houtEq⟩ := coreVmExecRel_of_runSafe_ok hparams.2.2.1 hdec' (Nat.le_refl _) hrun' hrel
    change Q (decodeU64LE (obs.outs[0]!.take 8),
      encodeBytesU8 ((obs.outs[0]!.drop (vmResultHdrBytes + inBs.length)).take
        (decodeU64LE ((obs.outs[0]!.drop 8).take 8))))
    rw [houtEq]
    exact runSafeLqb0_sound hspec hrun

/-- Any native `Realization sem coreVmUnit` plugged into `coreVmRealizedInterp` agrees identically
with `LK-S0`'s `evalFuelFree` on every safe call in `CoreVmDom`. -/
public theorem coreVmRealizedInterp_eq_evalFuelFree {sem : NativeSem}
    (R : Realization sem coreVmUnit) (hexp : "lqb0_exec" ∈ R.exports)
    (prog inBuf scrLen : Nat) (hsafe : CallSafe prog inBuf scrLen)
    (hdom : CoreVmDom prog inBuf scrLen) :
    evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
      (coreVmRealizedInterp R hexp).run prog inBuf scrLen hsafe hdom :=
  refInterp_eq_soundInterp (coreVmRealizedInterp R hexp) prog inBuf scrLen hsafe hdom

/-! ## 7. Computable Machine-Free QBE Execution (`runCoreVmQbe`, `runCoreVmQbeBA`) -/

/-- Spec-level machine-free execution of the verified C0/QBE `lqb0_exec` module. -/
@[expose] public def runCoreVmQbe (progBs inBs : List UInt8)
    (scrLen fuel workLen qbeFuel : Nat) : InterpCallResult :=
  interpFlatCall coreVmFlatMod "lqb0_exec" (coreVmExecAbi workLen)
    #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] qbeFuel

/-- Fast `ByteArray`-backed machine-free execution of the verified C0/QBE `lqb0_exec` module. -/
@[expose] public def runCoreVmQbeBA (progBs inBs : List UInt8)
    (scrLen fuel workLen qbeFuel : Nat) : InterpCallResult :=
  (interpFlatCallBA coreVmFlatMod "lqb0_exec" (coreVmExecAbi workLen)
    (inputsToByteArrays #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen]) qbeFuel).toCallResult

public theorem runCoreVmQbe_sound {progBs inBs : List UInt8}
    {scrLen fuel workLen qbeFuel : Nat} {obs : NativeObs}
    (hscr64 : scrLen < u64Mod) (hfuel64 : fuel < u64Mod) (hwork64 : workLen < u64Mod)
    (hfit : progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes)
    (hrun : runCoreVmQbe progBs inBs scrLen fuel workLen qbeFuel = .ok obs) :
    obs.outs.size = 1 ∧
    CoreVmExecRel progBs inBs scrLen fuel workLen obs.rc obs.outs[0]! := by
  have hdom := coreVmExecDom_of_cfg (progBs := progBs) (inBs := inBs)
    (scrLen := scrLen) (fuel := fuel) hwork64 hfit
  have hret := interpFlatCall_returns (P := coreVmExecProc workLen) coreVmMod_externs hdom hrun
    (FlatModule.ofModule_refines coreVmUnit.mod)
  have hp := NativeProc.post_of_returns hret
  have h0 : (#[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] : NativeInputs)[0]! =
      progBs := rfl
  have h1 : (#[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] : NativeInputs)[1]! =
      inBs := rfl
  have h2 : (#[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] : NativeInputs)[2]! =
      encodeCoreVmCfg scrLen fuel workLen := rfl
  dsimp only [coreVmExecProc, coreVmExecPost] at hp
  rw [h0, h1, h2, decodeU64LE_cfg_scr hscr64, decodeU64LE_cfg_fuel hfuel64] at hp
  exact hp

public theorem runCoreVmQbeBA_sound {progBs inBs : List UInt8}
    {scrLen fuel workLen qbeFuel : Nat} {obs : NativeObs}
    (hscr64 : scrLen < u64Mod) (hfuel64 : fuel < u64Mod) (hwork64 : workLen < u64Mod)
    (hfit : progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes)
    (hrun : runCoreVmQbeBA progBs inBs scrLen fuel workLen qbeFuel = .ok obs) :
    obs.outs.size = 1 ∧
    CoreVmExecRel progBs inBs scrLen fuel workLen obs.rc obs.outs[0]! := by
  unfold runCoreVmQbeBA at hrun
  rw [interpFlatCallBA_eq_interpFlatCall] at hrun
  exact runCoreVmQbe_sound hscr64 hfuel64 hwork64 hfit hrun

/-- Machine-free QBE interpreter `SoundInterp` backed by `interpModule_exists_returns` on
`coreVmUnit` (`0` ISA imports, `<= std3`). -/
@[expose] public noncomputable def coreVmQbeInterp : SoundInterp where
  Dom := CoreVmDom
  run prog inBuf scrLen _ hdom :=
    let fuel := Classical.choose hdom
    let hf := Classical.choose_spec hdom
    let hrun := Res.eq_ok_getOk _ hf.2
    let hex := coreVm_call_params_of_ok hrun
    let m0 := Classical.choose hex
    let hparams := Classical.choose_spec hex
    let progBs := LeanQbe.T.Native.decodeBytes prog
    let inBs := LeanQbe.T.Native.decodeBytes inBuf
    let workLen := requiredWorkLen (inBs.length + m0.outLen + scrLen) m0.maxDepth
    let hret := interpModule_exists_returns (P := coreVmExecProc workLen) coreVmMod_externs
      (coreVmExecDom_of_cfg (progBs := progBs) (inBs := inBs) (scrLen := scrLen) (fuel := fuel)
        hparams.2.2.2.2.2.1 hparams.2.2.2.2.2.2)
    let obs := Classical.choose hret
    let workBs' := obs.outs[0]!
    (decodeU64LE (workBs'.take 8),
      encodeBytesU8 ((workBs'.drop (vmResultHdrBytes + inBs.length)).take
        (decodeU64LE ((workBs'.drop 8).take 8))))
  sound prog inBuf scrLen _ hdom Q hspec := by
    dsimp only
    let fuel := Classical.choose hdom
    have hf := Classical.choose_spec hdom
    have hrun := Res.eq_ok_getOk _ hf.2
    let hex := coreVm_call_params_of_ok hrun
    let m0 := Classical.choose hex
    have hparams := Classical.choose_spec hex
    let progBs := LeanQbe.T.Native.decodeBytes prog
    let inBs := LeanQbe.T.Native.decodeBytes inBuf
    let workLen := requiredWorkLen (inBs.length + m0.outLen + scrLen) m0.maxDepth
    let hret := interpModule_exists_returns (P := coreVmExecProc workLen) coreVmMod_externs
      (coreVmExecDom_of_cfg (progBs := progBs) (inBs := inBs) (scrLen := scrLen) (fuel := fuel)
        hparams.2.2.2.2.2.1 hparams.2.2.2.2.2.2)
    let obs := Classical.choose hret
    have hp : obs.outs.size = 1 ∧
        CoreVmExecRel progBs inBs
          (decodeU64LE ((encodeCoreVmCfg scrLen fuel workLen).take 8))
          (decodeU64LE (((encodeCoreVmCfg scrLen fuel workLen).drop 8).take 8))
          workLen obs.rc obs.outs[0]! := (Classical.choose_spec hret).2
    rw [decodeU64LE_cfg_scr hparams.2.2.2.2.1, decodeU64LE_cfg_fuel hf.1] at hp
    have hrun' : runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen fuel =
        .ok ((runSafeLqb0 prog inBuf scrLen fuel).getOk hf.2) := by
      rw [hparams.1, hparams.2.1]; exact hrun
    have hdec' : decodeMod0 (encodeBytesU8 progBs) = some m0 := by
      rw [hparams.1]; exact hparams.2.2.2.1
    have ⟨_, houtEq⟩ := coreVmExecRel_of_runSafe_ok hparams.2.2.1 hdec' (Nat.le_refl _) hrun' hp.2
    change Q (decodeU64LE (obs.outs[0]!.take 8),
      encodeBytesU8 ((obs.outs[0]!.drop (vmResultHdrBytes + inBs.length)).take
        (decodeU64LE ((obs.outs[0]!.drop 8).take 8))))
    rw [houtEq]
    exact runSafeLqb0_sound hspec hrun

public theorem coreVmQbeInterp_eq_evalFuelFree
    (prog inBuf scrLen : Nat) (hsafe : CallSafe prog inBuf scrLen)
    (hdom : CoreVmDom prog inBuf scrLen) :
    evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
      coreVmQbeInterp.run prog inBuf scrLen hsafe hdom :=
  refInterp_eq_soundInterp coreVmQbeInterp prog inBuf scrLen hsafe hdom

/-! ## 8. Closed `CoreVmCert` Bundle, Witness, & `<= std3` Axiom Audit -/

/-- Closed certificate bundle for LeanKernel JIT Milestone 1 (`CoreVM`):
15-function C0 `LQB0` 30-opcode interpreter, `QbeUnit` soundness, parameterized `QbeCallSpec`,
arch-parametric `Realization` lifting, `evalFuelFree` agreement, and `SoundInterp` plug-ins. -/
public structure CoreVmCert : Prop where
  mod_ok : LeanQbe.T.ModuleOk coreVmEnv coreVm_module
  no_stack_alloc : ModuleNoStackAlloc coreVmUnit.mod
  call_spec : ∀ workLen,
    QbeCallSpec coreVmUnit "lqb0_exec" (coreVmExecAbi workLen)
      (coreVmExecDom workLen) (coreVmExecPost workLen)
  realized_sound : ∀ {sem : NativeSem} (R : Realization sem coreVmUnit),
    "lqb0_exec" ∈ R.exports →
    ∀ {progBs inBs : List UInt8} {scrLen fuel workLen : Nat} {obs : NativeObs},
      scrLen < u64Mod → fuel < u64Mod → workLen < u64Mod →
      progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes →
      R.image.Returns sem "lqb0_exec" (coreVmExecAbi workLen)
        #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs →
      obs.outs.size = 1 ∧
      CoreVmExecRel progBs inBs scrLen fuel workLen obs.rc obs.outs[0]!
  realized_ok_eq_evalFuelFree : ∀ {sem : NativeSem} (R : Realization sem coreVmUnit),
    "lqb0_exec" ∈ R.exports →
    ∀ {progBs inBs : List UInt8} {scrLen fuel workLen : Nat} {obs : NativeObs},
      scrLen < u64Mod → fuel < u64Mod → workLen < u64Mod →
      progBs.length + inBs.length + 24 + workLen ≤ maxNativeArenaBytes →
      R.image.Returns sem "lqb0_exec" (coreVmExecAbi workLen)
        #[progBs, inBs, encodeCoreVmCfg scrLen fuel workLen] obs →
      obs.rc = lqb0StatusOk →
      ∀ (h : ∃ e, (runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk),
        decodeCoreVmOk inBs.length obs =
          some (evalFuelFree (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen h)
  realized_interp_eq_evalFuelFree : ∀ {sem : NativeSem} (R : Realization sem coreVmUnit)
    (hexp : "lqb0_exec" ∈ R.exports) (prog inBuf scrLen : Nat)
    (hsafe : CallSafe prog inBuf scrLen) (hdom : CoreVmDom prog inBuf scrLen),
      evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
        (coreVmRealizedInterp R hexp).run prog inBuf scrLen hsafe hdom
  qbe_interp_eq_evalFuelFree : ∀ (prog inBuf scrLen : Nat)
    (hsafe : CallSafe prog inBuf scrLen) (hdom : CoreVmDom prog inBuf scrLen),
      evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
        coreVmQbeInterp.run prog inBuf scrLen hsafe hdom

public theorem coreVmCert : CoreVmCert where
  mod_ok := coreVmMod_ok
  no_stack_alloc := coreVmMod_noStackAlloc
  call_spec := coreVmExec_callSpec
  realized_sound := fun R hexp => coreVm_realized_sound R hexp
  realized_ok_eq_evalFuelFree := fun R hexp => coreVm_realized_ok_eq_evalFuelFree R hexp
  realized_interp_eq_evalFuelFree := fun R hexp => coreVmRealizedInterp_eq_evalFuelFree R hexp
  qbe_interp_eq_evalFuelFree := coreVmQbeInterp_eq_evalFuelFree

#assert_std3 coreVmUnit
#assert_std3 coreVmMod_noStackAlloc
#assert_std3 coreVmExec_callSpec
#assert_std3 coreVmExecProc
#assert_std3 coreVmExecRel_ok_runSafe
#assert_std3 coreVmExecRel_of_runSafe_ok
#assert_std3 coreVmExecRel_ok_eq_evalFuelFree
#assert_std3 coreVm_realized_sound
#assert_std3 coreVm_realized_ok_eq_evalFuelFree
#assert_std3 coreVm_realized_exists_returns
#assert_std3 coreVm_realized_consistent
#assert_std3 coreVmRealizedInterp
#assert_std3 coreVmRealizedInterp_eq_evalFuelFree
#assert_std3 runCoreVmQbe_sound
#assert_std3 runCoreVmQbeBA_sound
#assert_std3 coreVmQbeInterp
#assert_std3 coreVmQbeInterp_eq_evalFuelFree
#assert_std3 coreVmCert

end LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
