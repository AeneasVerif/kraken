/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileModeVWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Universal Arena Total Safety Capstone & `hPrePol`/`hPreNoPol` Elimination
(`SingleFile/UnivArenaTotalSafetyWpAll`)

100% architecture-free (`0` ISA imports `#eval` guard, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E (`SF-E2b`) capstone
proving **UNIVERSAL total safety (`∀ bs mv` within arena bounds)** across EVERY stage of
`lkSfPlainArenaSpec` and `lkSfModeVArenaSpec`, completely discharging `SF-D2`'s `hPrePol` and
`hPreNoPol` hypotheses parameterized ONLY by the per-declaration step obligation
`SfDeclStepTotalSafe`:

1. **Universal Stage 1–3 + Teardown Total Safety (`∀ bs`, `∀ bs mv`):**
   - `lkSfPlainArenaSpec_univ_total_safe` & `lkSfPlainArenaSpec_univ_total_safe_dom`:
     discharges `lkSfPlainArenaSpec lkTcStateDestroyExtSpec S_decl` universally for ANY `bs`
     (including `sfUnivPlainArenaDom`), ANY `slabPtr`, ANY `slabLen`, ANY `outHits` (`0` or
     non-null), handling ALL OOM / decode-error / loop-error / normal-completion exits!
   - `lkSfModeVArenaSpec_univ_total_safe`, `lkSfModeVArenaSpec_univ_total_safe_dom`, &
     `lkSfModeVArenaSpec_univ_total_safe_domSafe`: discharges
     `lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec S_decl` universally for ANY `(bs, mv)`
     (including `sfUnivModeVArenaDomSafe`), BOTH `mvPtr = 0#64` (Plain fallback) AND
     `mvPtr ≠ 0#64` (full Mode-V decode + `LkTcState`/`HookCfg`/`WpTrigger`/`ModeVCtx`/
     `AccelHooks` + decl loop + `outHits` write + full teardown), preserving
     `(cell64 hitsPtr hits ⋆ Rh) m'` on EVERY exit path!
2. **Null-File Safety & Zero-`hPrePol` / Zero-`hPreNoPol` Top-Level `hbody_castB` Bridges:**
   - `lk_sf_check_arena_native_nullFile_wp`: closes the `filePtr = 0#64` boundary directly in
     `sfCanonΓ` via `FullWpBadHdr.sfCanonΓL1_has_decode_file_short`, returning `rc64 ≠ 0#64`
     while preserving `cell64 outHits 0#64 ⋆ F_init`.
   - `lk_sf_check_arena_native_plain_hbody_castB_total`,
     `lk_sf_check_arena_native_modeV_hbody_castB_total`, &
     `lk_sf_check_arena_native_modeV_hbody_castB_total_domSafe`: eliminate `hPrePol`,
     `hPreNoPol`, AND `filePtr ≠ 0#64` completely from `SF-D2`'s `hbody_castB_bridge`s!
3. **Concrete Positive Non-Vacuity Witnesses (ZERO `False` Bypass on Positive Streams):**
   - `nvPosDeclStepSpec` + `sfDeclStepTotalSafe_nvPos`: genuine positive per-decl step witness.
   - `nv_defP0_plain_arena_total_safe_concrete_mem` on `#[FullWpPlain.sfStreamDefP0]`.
   - `nv_kissat_modeV_arena_total_safe_concrete_mem` on `#[bs_kissat, mv_kissat]`.
   - `nv_bad_hdr_modeV_arena_total_safe_concrete_mem` on `#[bs_kissat_bad_hdr, mv_kissat]`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpAll

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Env.Spec Env.ProofsEnv Env.DeclCicBridge
open LeanKernel.Spec Spec.Model Spec.Consistency Spec.CallSafeAdequacy Spec.TcEnvMetaCastCore
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.Spec
open TypeChecker.Proofs TypeChecker.AccelHook TypeChecker.EngineWpState
open Decode Kernel Wp Wp2 ByteSemBridge KissatWitness
open FullWpBadHdr FullWpPlain
open FullWpCanon hiding sfCanonΓ_of_L1
open FullWpL1Check FullWpL1Env2 FullWpL2Api FullWpL3Plain FullWpDecode
open UnivDecodeSpec hiding sfIsBadLksfHeader sfStreamDefP0
open UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp6
open UnivDecodeHelpersWp7 UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWp
open UnivAddDeclIndWpBase UnivAddDeclIndWp UnivSingleFileDeclLoop UnivSingleFileTopWp
open UnivSingleFileModeVWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaTotalSafetyWpAll leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain

private theorem ab_off_ne_all {ab : BitVec 64} {abCap k : Nat}
    (hge : 88 ≤ abCap) (hnw : ab.toNat + abCap < 2 ^ 64) (hk1 : 1 ≤ k) (hk2 : k ≤ 16) :
    ab + BitVec.ofNat 64 k ≠ 0#64 := fun hz => by
  have h := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

private theorem optRawArray64_mem_base_all {st : DecodeSt} {declsPtr : BitVec 64}
    {dPtrs : List (BitVec 64)} {tokD : Option Nat} {m : Mem 64}
    (hdpNe : declsPtr ≠ 0#64) (hOpt : optRawArray64 lkDecodeModel st declsPtr dPtrs tokD m) :
    declsPtr ∈ m := by
  unfold optRawArray64 at hOpt
  by_cases h0 : dPtrs.length = 0
  · rw [ite_eq_left h0] at hOpt; exact absurd hOpt.1 hdpNe
  · rw [ite_eq_right h0] at hOpt
    cases htk : tokD with
    | none => rw [htk] at hOpt; exact False.elim hOpt
    | some _ =>
      rw [htk] at hOpt
      exact sep_mem_of_left hOpt.2.2 fun _ ha => array64_mem_base (by omega) ha

private theorem cell64_mem_base_all {a v : BitVec 64} {m : Mem 64} (hc : cell64 a v m) :
    a ∈ m :=
  region_mem_base (by decide) (cell_to_region (b := 8) hc)

private theorem univPinArrayMem_mem_base_all {pins : BitVec 64} {pes : List PinEntryTuple}
    {m : Mem 64} (hpos : 1 ≤ pes.length) (hP : univPinArrayMem pins pes m) :
    pins ∈ m := by
  cases hpes : pes with
  | nil => rw [hpes] at hpos; simp at hpos
  | cons e0 rest =>
    rw [hpes] at hP; unfold univPinArrayMem univPinEntryMem at hP
    exact sep_mem_of_left hP fun _ h0 =>
      sep_mem_of_left h0 fun _ h1 =>
        sep_mem_of_left h1 fun _ h2 =>
          sep_mem_of_left h2 fun _ h3 =>
            sep_mem_of_left h3 fun _ hc => cell64_mem_base_all hc

private theorem freeAb_rtDestroy_all {slabPtr ab : BitVec 64} {abCap : Nat}
    {rc : BitVec 32} {d0 d1 m0v m1v m2v m3v m4v m5v m6v m7v : BitVec 64} {m8v m9v : BitVec 32}
    {stX : DecodeSt} {rtsX : Bag} {F_keep R_drop : Mem 64 → Prop} {mX : Mem 64}
    {Q : Post [i64]}
    (habLive : lkDecodeModel.rawLive stX ab 88 abCap)
    (hmX : (lkDecodeModel.inv slabPtr stX rtsX ⋆ cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
      lkSfModeVSpecMem (ab + 16#64) m0v m1v m2v m3v m4v m5v m6v m7v m8v m9v ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep ⋆ R_drop) mX)
    (hQ : ∀ (leaked : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop),
      (F_keep ⋆ Rh) m' →
      Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc.setWidth 64, ()) m') :
    lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mF =>
      ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mF ∧
        lkCps lkRtDestroySpec (slabPtr, ()) (fun () mG =>
          Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc.setWidth 64, ())
            mG) mF) mX := by
  have hreg := sep_mono (P' := region ab 88) (fun _ h => lkSfArenaBuf_to_region88 h)
    (by fperm hmX : ((cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
      lkSfModeVSpecMem (ab + 16#64) m0v m1v m2v m3v m4v m5v m6v m7v m8v m9v) ⋆
      (lkDecodeModel.inv slabPtr stX rtsX ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
       F_keep ⋆ R_drop)) mX)
  refine lkDecodeInv_mheap_free ⟨stX, rtsX, 88, abCap, F_keep ⋆ R_drop, habLive, by fperm hreg,
    fun stF mF _ hmF => ?_⟩
  obtain ⟨leaked, Rl, hmL, hDest⟩ := lkDecodeInv_rt_destroy_frame (F := F_keep ⋆ R_drop) hmF
  exact ⟨leaked, Rl, hmL, lkRtDestroySpec_mono_d2 _ _ _ _ _ _ hDest fun () mG ⟨R5, hmG⟩ =>
    hQ leaked mG (R_drop ⋆ R5) (by fperm hmG)⟩

/-- Shared Stage 1 (`sfWriteOptU64` → `lk_rt_init` → `lk_rt_add_region` → `malloc(88)`) and
Stage 2 (`univDecodeFileSpec lkDecodeModel`) discharge for ANY `slabPtr`, `slabLen`, `filePtr ≠ 0`,
`mvPtr`, `outHits`, and `bs : List UInt8` (`bs.length < 2^64`). -/
private theorem lkSfArena_stage12_all
    {S_modeV S_plain : Spec [i64, i64, i64, i64, i64] [i32]}
    {slabPtr slabLen filePtr mvPtr outHits : BitVec 64} {bs : List UInt8}
    {F_init R_mv : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hFileNe : filePtr ≠ 0#64) (hBsFit : bs.length < 2 ^ 64)
    (hm0 : (bytes filePtr bs ⋆ R_mv ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hQ : ∀ (rc64 : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop),
      ((if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init ⋆ Rh) m' →
      Q (rc64, ()) m')
    (hCont : ∀ (ab : BitVec 64) (abCap : Nat) (st5 : DecodeSt) (ex5 : Bag)
        (declsPtr : BitVec 64) (dPtrs : List (BitVec 64)) (tokD : Option Nat)
        (declsM : List LkDecl) (m5 : Mem 64),
      slabPtr ≠ 0#64 → ab ≠ 0#64 → 88 ≤ abCap → ab.toNat + abCap < 2 ^ 64 →
      sfDecodeFilePure bs = some declsM →
      (hdLen : dPtrs.length = declsM.length) → declsM.length ≤ 65536 →
      (∀ (i : Nat) (hi : i < declsM.length),
        lkDecodeModel.denDecl st5 (dPtrs[i]'(hdLen ▸ hi)) (declsM[i]'hi)) →
      lkDecodeModel.rawLive st5 ab 88 abCap →
      (lkDecodeModel.inv slabPtr st5 (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)) ⋆
        optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
        cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
        FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          0#32 0#32 ⋆
        lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆
        (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init) m5 →
      let Ktail : BitVec 32 → Mem 64 → Prop := fun rc mA =>
        lkCps (univFreeModeVSpecSpec lkDecodeModel) (slabPtr, ab + 16#64, ()) (fun () mB =>
          ∃ d5 n5 Rd5, (cell64 ab d5 ⋆ cell64 (ab + 8#64) n5 ⋆ Rd5) mB ∧
            lkCps (univFreeObjArraySpec lkDecodeModel) (slabPtr, d5, n5, ()) (fun () mC =>
              lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mD =>
                ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mD ∧
                  lkCps lkRtDestroySpec (slabPtr, ()) (fun () mE =>
                    Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64
                       then 13#64 else rc.setWidth 64, ()) mE) mD) mC) mB) mA
      if mvPtr ≠ 0#64 then
        lkCps (univDecodeModeVBlobSpec lkDecodeModel) (slabPtr, mvPtr, ab + 16#64, ())
          (fun (mrc, ()) m3b =>
            ∃ decls nDecls Rd, (cell64 ab decls ⋆ cell64 (ab + 8#64) nDecls ⋆ Rd) m3b ∧
              if mrc ≠ 0#32 then
                lkCps (univFreeObjArraySpec lkDecodeModel) (slabPtr, decls, nDecls, ())
                  (fun () m4 =>
                    lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () m5 =>
                      ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m5 ∧
                        lkCps lkRtDestroySpec (slabPtr, ()) (fun () m6 =>
                          Q (if mrc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64
                             then 13#64 else mrc.setWidth 64, ()) m6) m5) m4) m3b
              else
                lkCps S_modeV (slabPtr, decls, nDecls, ab + 16#64, outHits, ())
                  (fun (rc, ()) m4 => Ktail rc m4) m3b) m5
      else
        ∃ decls nDecls Rd, (cell64 ab decls ⋆ cell64 (ab + 8#64) nDecls ⋆ Rd) m5 ∧
          lkCps S_plain (slabPtr, 0#64, decls, nDecls, 0#64, ())
            (fun (rc, ()) m4 => Ktail rc m4) m5) :
    lkSfCheckArenaNativeSpec lkRtInitSpec lkRtAddRegionSpec
      (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
        (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel)
        S_modeV S_plain
        (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel))
      lkRtDestroySpec
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0 Q
      (fun _ _ _ _ => False) := by
  dsimp only [lkSfCheckArenaNativeSpec, lkCps]
  have hAfterWrite : ∀ m0b,
      (bytes filePtr bs ⋆ R_mv ⋆ region slabPtr slabLen.toNat ⋆
        (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init) m0b →
      if slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true then Q (15#64, ()) m0b
      else
        lkCps lkRtInitSpec (slabPtr, ()) (fun () m1 =>
          lkCps lkRtAddRegionSpec (slabPtr, slabPtr + 1600#64, slabLen - 1600#64, ())
            (fun (ok, ()) m2 =>
              if ok = 0#64 then
                lkCps lkRtDestroySpec (slabPtr, ()) (fun () m3 => Q (15#64, ()) m3) m2
              else
                lkCps (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
                  (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel)
                  S_modeV S_plain
                  (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel))
                  (slabPtr, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ())
                  (fun (rc64, ()) m4 =>
                    ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m4 ∧
                      lkCps lkRtDestroySpec (slabPtr, ()) (fun () m5 =>
                        Q (if rc64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc64, ()) m5) m4)
                  m2) m1) m0b := by
    intro m0b hm0b
    by_cases hBadSlab : slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true
    · rw [ite_eq_left hBadSlab]
      exact hQ 15#64 m0b (bytes filePtr bs ⋆ R_mv ⋆ region slabPtr slabLen.toNat)
        (by fperm hm0b)
    rw [ite_eq_right hBadSlab]
    have ⟨hslabNe, hultF⟩ := not_or.mp hBadSlab
    have hge4096 : 4096 ≤ slabLen.toNat := by
      have hf : slabLen.ult 4096#64 = false := Bool.eq_false_iff.mpr hultF
      simp only [BitVec.ult, decide_eq_false_iff_not,
        show (4096#64 : BitVec 64).toNat = 4096 from rfl] at hf
      omega
    have hlt64 : slabLen.toNat < 2 ^ 64 := slabLen.isLt
    have hsubLen : (slabLen - 1600#64).toNat = slabLen.toNat - 1600 := by
      rw [BitVec.toNat_sub_of_le (by change 1600 ≤ slabLen.toNat; omega)]; rfl
    let F_keep0 := (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init
    let Rbufs := bytes filePtr bs ⋆ R_mv ⋆ F_keep0
    have hSp0 : region slabPtr slabLen.toNat =
        (region slabPtr 1600 ⋆ region (slabPtr + 1600#64) (slabLen.toNat - 1600)) :=
      (region_merge_eq (by omega) (by omega)).symm
    have hmInit : (lkRtSlot slabPtr ⋆
        (region (slabPtr + 1600#64) (slabLen.toNat - 1600) ⋆ Rbufs)) m0b := by
      rw [hSp0] at hm0b
      exact sep_mono (fun _ hr => region_to_lkRtSlot hr)
        (by dsimp only [Rbufs, F_keep0]; fperm hm0b)
    refine ⟨_, hmInit, fun m1 hm1 => ?_⟩
    let rm0 : LkRtMeta := ⟨0#64, 0, 0, 0, 0, 0⟩
    refine ⟨[], AllocMap.empty, lkRtMetaMem slabPtr rm0 ⋆ Rbufs,
      by rw [hsubLen]; fperm hm1, fun ok m2 hres => ?_⟩
    rcases hres with ⟨rfl, _, hm2⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
    · dsimp only; rw [ite_eq_left rfl]
      refine ⟨[], AllocMap.empty, rm0,
        region (slabPtr + 1600#64) (slabLen.toNat - 1600) ⋆ Rbufs, ?_⟩
      rw [ite_eq_left rfl]
      exact ⟨by rw [hsubLen] at hm2; fperm hm2, fun m3 hm3 =>
        hQ 15#64 m3 (MultiHeapInv slabPtr [] AllocMap.empty ⋆ lkRtMetaMem slabPtr rm0 ⋆
          region (slabPtr + 1600#64) (slabLen.toNat - 1600) ⋆ bytes filePtr bs ⋆ R_mv)
          (by dsimp only [Rbufs, F_keep0] at hm3; fperm hm3)⟩
    · dsimp only; rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
      dsimp only [lkSfRunArenaDecodedSpec, lkCps]
      refine ⟨_, AllocMap.empty, _, by fperm hm2, fun ab m3 hmal => ?_⟩
      dsimp only at hmal ⊢
      rcases hmal with ⟨rfl, _, hm3⟩ |
        ⟨regs3, abCap, _, habNe, _, hge88, _, hge16, _, hnwAb, _, hm3⟩
      · rw [ite_eq_left rfl]
        refine ⟨0#64, _, by unfold lkRtMetaMem at hm3; fperm hm3,
          [{ h := slabPtr + 1600#64 + BitVec.ofNat 64 (initPad (slabPtr + 1600#64)),
             base := slabPtr + 1600#64, cap := (slabLen - 1600#64).toNat,
             live := AllocMap.empty }],
          AllocMap.empty, rm0, Rbufs, ?_⟩
        rw [ite_eq_left rfl]
        exact ⟨by simp only [List.nil_append] at hm3; fperm hm3, fun m4 hm4 =>
          hQ _ m4 (MultiHeapInv slabPtr _ AllocMap.empty ⋆ lkRtMetaMem slabPtr rm0 ⋆
            bytes filePtr bs ⋆ R_mv) (by dsimp only [Rbufs, F_keep0] at hm4; fperm hm4)⟩
      · rw [ite_eq_right habNe]
        have hge88' : 88 ≤ abCap := hge88
        have hSpAb := sf_region_split (a := ab) (n₁ := 88) (n₂ := abCap - 88) (by omega) (m := m3)
          (by rw [show 88 + (abCap - 88) = abCap by omega]; framecalc using hm3)
        obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, hm3Ab⟩ :=
          region_to_sfArenaBuf (ab := ab) (m := m3) (by framecalc using hSpAb)
        refine ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1,
          region (ab + 88#64) (abCap - 88) ⋆ MultiHeapInv slabPtr regs3
            (AllocMap.empty.insert ab abCap) ⋆ lkRtMetaMem slabPtr rm0 ⋆ Rbufs,
          by unfold sfArenaBufMem FullWpDecode.sfModeVSpecMem at hm3Ab; unfold lkSfModeVSpecMem
             fperm hm3Ab,
          fun m4 hm4 => ?_⟩
        let st0 : DecodeSt := (LkHeapMap.empty, AllocMap.empty.insert ab abCap)
        have habLive0 : lkDecodeModel.rawLive st0 ab 88 abCap :=
          ⟨AllocMap.insert_self _ _ _, habNe, hge88, hge16, hnwAb⟩
        let mvZero := FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64
          0#64 0#64 0#32 0#32
        have hInv4 : (lkDecodeModel.inv slabPtr st0 bagEmpty ⋆ bytes filePtr bs ⋆
            cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
            (mvZero ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0)) m4 := by
          have t' : (lkDecodeModel.inv slabPtr st0 bagEmpty ⋆
              (Rbufs ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
               lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
               lkDecodeModel.rawSlack ab 88 abCap)) m4 :=
            sep_mono (fun _ h => lkDecodeInv_of_single_raw h)
              (by fperm hm4 : ((MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆
                lkRtMetaMem slabPtr rm0) ⋆
                (Rbufs ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
                 lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
                 region (ab + 88#64) (abCap - 88))) m4)
          dsimp only [Rbufs, mvZero] at t' ⊢
          unfold FullWpDecode.sfModeVSpecMem; unfold lkSfModeVSpecMem at t'; fperm t'
        refine ⟨hslabNe, hFileNe, habNe,
          ab_off_ne_all hge88' hnwAb (by decide) (by decide), bs, st0, bagEmpty, 0#64, 0#64,
          mvZero ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0, hBsFit, rfl, hInv4,
          fun rcE stE exE m5 hrcNe hpE hm5 => ?_,
          fun st5 ex5 declsPtr dPtrs tokD declsM m5 hp5 hdec5 hdLen hmax hden5 hm5 => ?_⟩
        · dsimp only; rw [ite_eq_left hrcNe]
          exact freeAb_rtDestroy_all (rc := rcE) (F_keep := F_keep0)
            (R_drop := bytes filePtr bs ⋆ R_mv) (hpE.2 ab 88 abCap habLive0)
            (by dsimp only [mvZero] at hm5; unfold FullWpDecode.sfModeVSpecMem at hm5
                unfold lkSfModeVSpecMem; fperm hm5)
            (fun _ m' Rh hm' => hQ _ m' Rh (by dsimp only [F_keep0] at hm'; fperm hm'))
        · dsimp only; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
          have hPure : sfDecodeFilePure bs = some declsM :=
            (univDecodeFilePure_eq_sfDecodeFilePure bs).symm.trans hdec5
          exact hCont ab abCap st5 ex5 declsPtr dPtrs tokD declsM m5 hslabNe habNe hge88' hnwAb
            hPure hdLen hmax hden5 (hp5.2 ab 88 abCap habLive0)
            (by dsimp only [mvZero, F_keep0] at hm5; fperm hm5)
  dsimp only [sfWriteOptU64]
  by_cases hoh : outHits = 0#64
  · rw [ite_eq_left hoh] at hm0 ⊢
    exact hAfterWrite m0 (by rw [ite_eq_left hoh]; exact hm0)
  · rw [ite_eq_right hoh] at hm0 ⊢
    obtain ⟨old, hm0'⟩ := sep_ex_l.mp (by fperm hm0 :
      ((fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
        (bytes filePtr bs ⋆ R_mv ⋆ region slabPtr slabLen.toNat ⋆ F_init)) m0)
    refine ⟨old, bytes filePtr bs ⋆ R_mv ⋆ region slabPtr slabLen.toNat ⋆ F_init, hm0',
      fun m0b hm0b => hAfterWrite m0b (by rw [ite_eq_right hoh]; fperm hm0b)⟩

/-- Shared Plain (`mvPtr = 0#64`) post-decode continuation:
`lkSfCheckFileFromEmptySpec_univ_total_safe` → `univFreeModeVSpecSpec` (zeroed) →
`univFreeObjArraySpec` → `c0_mheap_free(ab)` → `lkRtDestroySpec`. -/
private theorem lkSfArena_plain_cont_all
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} {DeclPre : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {slabPtr ab filePtr outHits : BitVec 64} {abCap : Nat}
    {bs : List UInt8} {st5 : DecodeSt} {ex5 : Bag}
    {declsPtr : BitVec 64} {dPtrs : List (BitVec 64)} {tokD : Option Nat}
    {declsM : List LkDecl} {F_init R_mv : Mem 64 → Prop} {m5 : Mem 64} {Q : Post [i64]}
    (hDeclM : SpecMono S_decl) (hslabNe : slabPtr ≠ 0#64) (habNe : ab ≠ 0#64)
    (hge88 : 88 ≤ abCap) (hnwAb : ab.toNat + abCap < 2 ^ 64)
    (hPure : sfDecodeFilePure bs = some declsM)
    (hBsPre : ∀ ds, sfDecodeFilePure bs = some ds → ∀ d ∈ ds, DeclPre d)
    (hdLen : dPtrs.length = declsM.length) (hmax : declsM.length ≤ 65536)
    (hden5 : ∀ (i : Nat) (hi : i < declsM.length),
      lkDecodeModel.denDecl st5 (dPtrs[i]'(hdLen ▸ hi)) (declsM[i]'hi))
    (habLive5 : lkDecodeModel.rawLive st5 ab 88 abCap)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hStep : SfDeclStepTotalSafe S_decl DeclPre EnvInv TcInv bagEmpty slabPtr 0#64
      sfPlainHookInv (fun _ => False))
    (hm5 : (lkDecodeModel.inv slabPtr st5 (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)) ⋆
      optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
      cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
      FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#32 0#32 ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆
      (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init) m5)
    (hQ : ∀ (rc64 : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop),
      ((if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init ⋆ Rh) m' →
      Q (rc64, ()) m') :
    ∃ decls nDecls Rd, (cell64 ab decls ⋆ cell64 (ab + 8#64) nDecls ⋆ Rd) m5 ∧
      lkCps (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
          lkTcStateInitExtSpec lkTcStateDestroyExtSpec S_decl))
        (slabPtr, 0#64, decls, nDecls, 0#64, ())
        (fun (rc, ()) mA =>
          lkCps (univFreeModeVSpecSpec lkDecodeModel) (slabPtr, ab + 16#64, ()) (fun () mB =>
            ∃ d5 n5 Rd5, (cell64 ab d5 ⋆ cell64 (ab + 8#64) n5 ⋆ Rd5) mB ∧
              lkCps (univFreeObjArraySpec lkDecodeModel) (slabPtr, d5, n5, ()) (fun () mC =>
                lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mD =>
                  ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mD ∧
                    lkCps lkRtDestroySpec (slabPtr, ()) (fun () mE =>
                      Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64
                         then 13#64 else rc.setWidth 64, ()) mE) mD) mC) mB) mA) m5 := by
  let rts5 := bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)
  let F_keep0 := (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init
  let mvZero := FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
    0#32 0#32
  let F_outer5 := cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
    mvZero ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ bytes filePtr bs ⋆ R_mv ⋆ F_keep0
  have habInF5 : ∀ mO, F_outer5 mO → ab ∈ mO := fun mO hmO =>
    sep_mem_of_left (by dsimp only [F_outer5] at hmO; fperm hmO :
      (cell64 ab declsPtr ⋆ (cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
        mvZero ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ bytes filePtr bs ⋆ R_mv ⋆ F_keep0)) mO)
      (fun _ hc => cell64_mem_base_all hc)
  have hSup := (sfDecodeFilePure_supported hPure).2
  have hPre := hBsPre declsM hPure
  refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm5, ?_⟩
  refine lkSfCheckFileFromEmptySpec_univ_total_safe (EnvInv := EnvInv) (TcInv := TcInv)
    (needRoots := bagEmpty) (HookInv := sfPlainHookInv) (KeepRawHook := fun _ => False)
    hDeclM (sfPlainHookInv_local rts5) (fun _ _ _ _ _ h => False.elim h) hslabNe
    hEnvInit hTcInit (fun _ h => by cases h) hStep hdLen hmax
    (fun d hd => ⟨hSup d hd, hPre d hd⟩)
    (fun i hi => ⟨hden5 i hi, bagAdd_pos_right (bagAdd_pos_left
      (bagOfNzList_pos_of_getElem (hdLen ▸ hi)
        (lkDecodeModel.den_ne_zero st5 _ _ (hden5 i hi))))⟩)
    (hBag := bagEmpty) (restRoots := rts5) (F_outer := F_outer5)
    (by
      have hmPlain : (sfPlainHookInv st5 bagEmpty ⋆
          (lkDecodeModel.inv slabPtr st5 (bagAdd bagEmpty rts5) ⋆
           optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ F_outer5)) m5 := by
        rw [bagAdd_empty_left]
        refine sep_mono (P := emp) (fun _ he => ⟨rfl, he⟩) ?_
        rw [emp_sep]; dsimp only [rts5, F_outer5, mvZero, F_keep0]; fperm hm5
      fperm hmPlain)
    fun rc st6 ex6 hBag6 m6 hp6 hm6 => ?_
  obtain ⟨hBagEq, hm6NoH⟩ : hBag6 = bagEmpty ∧
      (lkDecodeModel.inv slabPtr st6 (bagAdd ex6 rts5) ⋆
        optRawArray64 lkDecodeModel st6 declsPtr dPtrs tokD ⋆ F_outer5) m6 := by
    obtain ⟨mH, mR, hu, hd, ⟨rfl, hEmp⟩, hR⟩ := sep_iff.mp (by fperm hm6 :
      (sfPlainHookInv st6 hBag6 ⋆
        (lkDecodeModel.inv slabPtr st6 (bagAdd ex6 (bagAdd hBag6 rts5)) ⋆
         optRawArray64 lkDecodeModel st6 declsPtr dPtrs tokD ⋆ F_outer5)) m6)
    have hEq : mR = m6 := by have h := sep_iff.mpr ⟨mH, mR, hu, hd, hEmp, rfl⟩; rwa [emp_sep] at h
    rw [bagAdd_empty_left] at hR; exact ⟨rfl, hEq ▸ hR⟩
  have habLive6 : lkDecodeModel.rawLive st6 ab 88 abCap :=
    hp6.2 ab 88 abCap (Or.inr (Or.inr habInF5)) habLive5
  dsimp only [lkCps, univFreeModeVSpecSpec]
  rw [ite_eq_right (not_or.mpr ⟨hslabNe, ab_off_ne_all hge88 hnwAb (by decide) (by decide)⟩)]
  refine ⟨st6, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32, 0#32, [], none,
    bagAdd ex6 rts5,
    optRawArray64 lkDecodeModel st6 declsPtr dPtrs tokD ⋆ cell64 ab declsPtr ⋆
      cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
      bytes filePtr bs ⋆ R_mv ⋆ F_keep0,
    by simp,
    by
      have hb : bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64)
          (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64)
            (bagAdd (bagOfPins []) (bagAdd ex6 rts5))))))) = bagAdd ex6 rts5 := by
        simp [bagOfOpt, bagOfPins, bagAdd_empty_left]
      dsimp only [List.map, Option.elim]; rw [hb]; dsimp only [F_outer5, mvZero] at hm6NoH
      unfold univPinArrayMem; fperm hm6NoH,
    fun st7 ex7 m7 hp7 hm7 => ?_⟩
  rw [ite_eq_left rfl] at hp7
  have hm7Opt := optRawArray64_preserve (fun t hl => hp7.2 _ _ t hl)
    (by fperm hm7 : (optRawArray64 lkDecodeModel st6 declsPtr dPtrs tokD ⋆ _) m7)
  have habLive7 : lkDecodeModel.rawLive st7 ab 88 abCap := hp7.2 ab 88 abCap habLive6
  refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm7Opt, ?_⟩
  have hLenTn : (BitVec.ofNat 64 declsM.length).toNat = declsM.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAbNeDecl : ab ≠ declsPtr := by
    by_cases hdp0 : declsPtr = 0#64
    · rw [hdp0]; exact habNe
    · exact sep_disjoint_mem_ne (by fperm hm7Opt :
        (cell64 ab declsPtr ⋆ (optRawArray64 lkDecodeModel st7 declsPtr dPtrs tokD ⋆
          (lkDecodeModel.inv slabPtr st7 (bagAdd ex7 (bagAdd ex6 rts5)) ⋆
           cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ mvZero ⋆
           lkDecodeModel.rawSlack ab 88 abCap ⋆ bytes filePtr bs ⋆ R_mv ⋆ F_keep0))) m7)
        (fun _ hc => cell64_mem_base_all hc)
        (fun _ hR => sep_mem_of_left hR fun _ hOpt => optRawArray64_mem_base_all hdp0 hOpt)
  refine ⟨hslabNe, by rw [hLenTn]; omega, st7, dPtrs, tokD,
    bagAdd ex7 (bagAdd ex6 ex5),
    cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ mvZero ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ bytes filePtr bs ⋆ R_mv ⋆ F_keep0,
    by rw [hLenTn]; exact hdLen,
    by
      have hbag : bagAdd (bagOfNzList dPtrs) (bagAdd ex7 (bagAdd ex6 ex5)) =
          bagAdd ex7 (bagAdd ex6 rts5) := by
        funext q; dsimp only [rts5, bagAdd, bagEmpty]; omega
      rw [hbag]; dsimp only [mvZero]; fperm hm7Opt,
    fun st8 ex8 m8 hp8 _ hm8 => ?_⟩
  exact freeAb_rtDestroy_all (rc := rc) (F_keep := F_keep0) (R_drop := bytes filePtr bs ⋆ R_mv)
    (hp8.2 ab 88 abCap hAbNeDecl habLive7)
    (by dsimp only [mvZero] at hm8; unfold FullWpDecode.sfModeVSpecMem at hm8
        unfold lkSfModeVSpecMem; fperm hm8)
    (fun _ m' Rh hm' => hQ _ m' Rh (by dsimp only [F_keep0] at hm'; fperm hm'))

public section

/-! ## 1. Universal Stage 1–3 + Teardown Total Safety (`Plain` & `ModeV`) -/

/-- **Master Universal Plain Arena Total Safety (`∀ bs`, `∀ slabPtr slabLen filePtr outHits`):**
discharges `lkSfPlainArenaSpec lkTcStateDestroyExtSpec S_decl` end-to-end across ALL stages
(Stage 1 `rt_init`/`add_region`/`malloc(88)`, Stage 2 `univDecodeFileSpec`, Stage 3
`env_init`/`tc_state_init`/`declLoop`/`tc_state_destroy`/`env_destroy`, and full teardown)
parameterized ONLY by per-declaration `SfDeclStepTotalSafe`! -/
theorem lkSfPlainArenaSpec_univ_total_safe
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} {DeclPre : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {slabPtr slabLen filePtr outHits : BitVec 64} {bs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hDeclM : SpecMono S_decl) (hFileNe : filePtr ≠ 0#64) (hBsFit : bs.length < 2 ^ 64)
    (hBsPre : ∀ ds, sfDecodeFilePure bs = some ds → ∀ d ∈ ds, DeclPre d)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hStep : SfDeclStepTotalSafe S_decl DeclPre EnvInv TcInv bagEmpty slabPtr 0#64
      sfPlainHookInv (fun _ => False))
    (hm0 : (bytes filePtr bs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hQ : ∀ (rc64 : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop),
      ((if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init ⋆ Rh) m' →
      Q (rc64, ()) m') :
    lkSfPlainArenaSpec lkTcStateDestroyExtSpec S_decl
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, 0#64, outHits, ()) m0 Q
      (fun _ _ _ _ => False) := by
  refine lkSfArena_stage12_all (R_mv := emp) hFileNe hBsFit
    (by fperm hm0) hQ
    fun ab abCap st5 ex5 declsPtr dPtrs tokD declsM m5 hslabNe habNe hge88 hnwAb
      hPure hdLen hmax hden5 habLive5 hm5 => ?_
  dsimp only; rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  exact lkSfArena_plain_cont_all hDeclM hslabNe habNe hge88 hnwAb hPure hBsPre hdLen hmax hden5
    habLive5 hEnvInit hTcInit hStep hm5 hQ

/-- **Arena-ABI Adapter (`lkSfArenaAbi slabLen`) for `lkSfPlainArenaSpec_univ_total_safe`:**
directly discharges `hPrePol` / `hPreNoPol` of `lk_sf_check_arena_native_plain_hbody_castB_bridge`
for ANY `ins` of size `1` with non-null `filePtr`! -/
theorem lkSfPlainArenaSpec_univ_total_safe_dom
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} {DeclPre : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hDeclM : SpecMono S_decl) (hsz : ins.size = 1)
    (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hFileNe : (inBufs[0]!).1 ≠ 0#64)
    (hBsPre : ∀ ds, sfDecodeFilePure ins[0]! = some ds → ∀ d ∈ ds, DeclPre d)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hStep : SfDeclStepTotalSafe S_decl DeclPre EnvInv TcInv bagEmpty (scrBufs[0]!).1 0#64
      sfPlainHookInv (fun _ => False)) :
    lkSfPlainArenaSpec lkTcStateDestroyExtSpec S_decl
      (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
      (fun _ _ => True) (fun _ _ _ _ => False) := by
  rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
  have hli1 : inBufs.length = 1 := hli.trans hsz
  rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | _⟩ <;> try (cases hli1)
  rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | _⟩ <;> try (cases hls)
  have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
  have hsb : sb = List.replicate slabLen 0 := by
    simpa [lkSfArenaAbi, NativeAbi.ofArgs] using hgs 0 (by simp [lkSfArenaAbi, NativeAbi.ofArgs])
  subst hfb; subst hsb
  have hBsFit : ins[0]!.length < 2 ^ 64 := by
    have h := hnwi (filePtr, ins[0]!) (by simp); dsimp only at h; omega
  have hArgs : nativeArgs [(filePtr, ins[0]!)] [(slabPtr, List.replicate slabLen 0)]
      (lkSfArenaAbi slabLen).args.toList =
      (slabPtr, BitVec.ofNat 64 slabLen, filePtr, BitVec.ofNat 64 ins[0]!.length,
        0#64, 0#64, ()) := by
    simp [nativeArgs, evalNativeArg, lkSfArenaAbi, NativeAbi.ofArgs, List.length_replicate]; rfl
  rw [hArgs]
  have hm0 : (bytes filePtr ins[0]! ⋆ region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
      (if (0#64 : BitVec 64) = 0#64 then emp
       else fun m => ∃ old : BitVec 64, cell64 0#64 old m) ⋆ emp) m0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit, ite_eq_left rfl, sep_emp, sep_emp]
    dsimp only [arenaMem] at hm; rw [sep_emp, sep_emp] at hm
    exact sep_mono_r (fun _ hr => ⟨List.replicate slabLen 0, List.length_replicate, hr.symm⟩) hm
  exact lkSfPlainArenaSpec_univ_total_safe hDeclM (by simpa using hFileNe) hBsFit hBsPre
    hEnvInit hTcInit (by simpa using hStep) hm0 (fun _ _ _ _ => trivial)

/-- **Master Universal Mode-V Arena Total Safety (`∀ bs mv`, `∀ slabPtr slabLen filePtr mvPtr
outHits`):** discharges `lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec S_decl` end-to-end across
EVERY stage — handling BOTH `mvPtr = 0#64` (Plain fallback) AND `mvPtr ≠ 0#64` (full Mode-V
`univDecodeModeVBlobSpec` → `lkSfCheckFileModeVSpec_univ_total_safe` → `univFreeModeVSpecSpec` →
`univFreeObjArraySpec` → `c0_mheap_free(ab)` → `lkRtDestroySpec`), preserving
`((if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_init ⋆ Rh) m'` on EVERY exit path! -/
theorem lkSfModeVArenaSpec_univ_total_safe {ro : RoState}
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} {DeclPre : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {slabPtr slabLen filePtr mvPtr outHits pCb pExec : BitVec 64} {bs mvBs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hDeclM : SpecMono S_decl) (hFileNe : filePtr ≠ 0#64)
    (hBsFit : bs.length < 2 ^ 64) (hMvFit : mvBs.length < 2 ^ 64)
    (hMvSafe : mvPtr ≠ 0#64 → sfModeVBlobHeaderSafe mvBs = true)
    (hCb : mvPtr ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : mvPtr ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hBsPre : ∀ ds, sfDecodeFilePure bs = some ds → ∀ d ∈ ds, DeclPre d)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hMvTcInit : mvPtr ≠ 0#64 → ∀ (st : DecodeSt) (blk nm : BitVec 64),
      blk ≠ 0#64 → lkDecodeModel.denName st nm lkKernelFreshName →
      MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))
    (hMvTcLoc : mvPtr ≠ 0#64 → ∀ blk : BitVec 64, blk ≠ 0#64 →
      SfMvTcInvLocal slabPtr blk MvTcInv)
    (hStepPlain : mvPtr = 0#64 →
      SfDeclStepTotalSafe S_decl DeclPre EnvInv TcInv bagEmpty slabPtr 0#64
        sfPlainHookInv (fun _ => False))
    (hStepMv : mvPtr ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure mvBs = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_decl DeclPre EnvInv TcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) slabPtr (blk + 400#64)
          (lkDecodeModeVBlkInv MvTcInv slabPtr blk rsl ev roH pm cw cs pins np pCb pExec pes mvM)
          (fun q => q = blk ∨ q = pins))
    (hm0 : (bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hQ : ∀ (rc64 hits : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop),
      ((if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_init ⋆ Rh) m' →
      Q (rc64, ()) m') :
    lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec S_decl
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0 Q
      (fun _ _ _ _ => False) := by
  refine lkSfArena_stage12_all (R_mv := bytes mvPtr mvBs) hFileNe hBsFit
    (by fperm hm0) (fun rc64 m' Rh hm' => hQ rc64 0#64 m' Rh hm')
    fun ab abCap st5 ex5 declsPtr dPtrs tokD declsM m5 hslabNe habNe hge88 hnwAb
      hPure hdLen hmax hden5 habLive5 hm5 => ?_
  dsimp only
  by_cases hmv0 : mvPtr = 0#64
  · rw [ite_eq_right (Classical.not_not.mpr hmv0)]
    exact lkSfArena_plain_cont_all hDeclM hslabNe habNe hge88 hnwAb hPure hBsPre hdLen hmax hden5
      habLive5 hEnvInit hTcInit (hStepPlain hmv0) hm5 (fun rc64 m' Rh hm' => hQ rc64 0#64 m' Rh hm')
  rw [ite_eq_left hmv0]
  have ⟨hMv8, hMvTl⟩ := sfModeVBlobHeaderSafe_sound (hMvSafe hmv0)
  have hLenTn : (BitVec.ofNat 64 declsM.length).toNat = declsM.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let rts5 := bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)
  let F_keep0 := (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init
  let mvZero := FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
    0#32 0#32
  have hFreeArrAb : ∀ (rc : BitVec 32) (hitsOut : BitVec 64) (stX : DecodeSt) (exX : Bag)
      (mX : Mem 64),
      lkDecodeModel.rawLive stX ab 88 abCap →
      (lkDecodeModel.inv slabPtr stX (bagAdd exX rts5) ⋆
        optRawArray64 lkDecodeModel stX declsPtr dPtrs tokD ⋆
        cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ mvZero ⋆
        lkDecodeModel.rawSlack ab 88 abCap ⋆ bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆
        (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ F_init) mX →
      lkCps (univFreeObjArraySpec lkDecodeModel)
        (slabPtr, declsPtr, BitVec.ofNat 64 declsM.length, ()) (fun () mC =>
        lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mD =>
          ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mD ∧
            lkCps lkRtDestroySpec (slabPtr, ()) (fun () mE =>
              Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64
                 then 13#64 else rc.setWidth 64, ()) mE) mD) mC) mX := by
    intro rc hitsOut stX exX mX habX hmX
    have hAbNeDecl : ab ≠ declsPtr := by
      by_cases hdp0 : declsPtr = 0#64
      · rw [hdp0]; exact habNe
      · exact sep_disjoint_mem_ne (by fperm hmX :
          (cell64 ab declsPtr ⋆ (optRawArray64 lkDecodeModel stX declsPtr dPtrs tokD ⋆
            (lkDecodeModel.inv slabPtr stX (bagAdd exX rts5) ⋆
             cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ mvZero ⋆
             lkDecodeModel.rawSlack ab 88 abCap ⋆ bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆
             (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ F_init))) mX)
          (fun _ hc => cell64_mem_base_all hc)
          (fun _ hR => sep_mem_of_left hR fun _ hOpt => optRawArray64_mem_base_all hdp0 hOpt)
    refine ⟨hslabNe, by rw [hLenTn]; omega, stX, dPtrs, tokD, bagAdd exX ex5,
      cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ mvZero ⋆
        lkDecodeModel.rawSlack ab 88 abCap ⋆ bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆
        (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ F_init,
      by rw [hLenTn]; exact hdLen,
      by
        have hbag : bagAdd (bagOfNzList dPtrs) (bagAdd exX ex5) = bagAdd exX rts5 := by
          funext q; dsimp only [rts5, bagAdd, bagEmpty]; omega
        rw [hbag]; dsimp only [mvZero]; fperm hmX,
      fun stY exY mY hpY _ hmY => ?_⟩
    exact freeAb_rtDestroy_all (rc := rc)
      (F_keep := (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ F_init)
      (R_drop := bytes filePtr bs ⋆ bytes mvPtr mvBs)
      (hpY.2 ab 88 abCap hAbNeDecl habX)
      (by dsimp only [mvZero] at hmY; unfold FullWpDecode.sfModeVSpecMem at hmY
          unfold lkSfModeVSpecMem; fperm hmY)
      (fun _ m' Rh hm' => hQ _ hitsOut m' Rh (by fperm hm'))
  refine ⟨hslabNe, hmv0, ab_off_ne_all hge88 hnwAb (by decide) (by decide), mvBs, st5, rts5,
    0#32, optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
      cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0,
    hMv8, hMvFit, hMvTl, by dsimp only [rts5, F_keep0]; fperm hm5,
    fun rcE stE exE m6 hrcNe hpE hm6 => ?_,
    fun st6 ex6 rsl ev roH pm cw cs pins np pes tokP mvM m6 hp6 hmvPure hMvProps hm6 => ?_⟩
  · dsimp only
    have hm6Opt := optRawArray64_preserve (fun t hl => hpE.2 _ _ t hl)
      (by fperm hm6 : (optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ _) m6)
    refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm6Opt, ?_⟩
    rw [ite_eq_left hrcNe]
    exact hFreeArrAb rcE 0#64 stE exE m6 (hpE.2 ab 88 abCap habLive5)
      (by dsimp only [mvZero, F_keep0] at hm6Opt ⊢; fperm hm6Opt)
  · dsimp only
    obtain ⟨hnp1, hnpLe, hpinsNe, hpesLen, hpinsLive, hMvDen⟩ := hMvProps
    have hm6Opt := optRawArray64_preserve (fun t hl => hp6.2 _ _ t hl)
      (by fperm hm6 : (optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ _) m6)
    refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm6Opt, ?_⟩
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    let mvRoots := bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt roH)
      (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
        (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1))) rts5))))))
    let rts6 := bagAdd ex6 mvRoots
    let F_outer6 := lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆
      bytes mvPtr mvBs ⋆ bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
      cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
      F_init
    have habInF6 : ∀ mO, F_outer6 mO → ab ∈ mO := fun mO hmO =>
      sep_mem_of_left (by dsimp only [F_outer6] at hmO; fperm hmO :
        (cell64 ab declsPtr ⋆ (lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆
          bytes mvPtr mvBs ⋆ bytes filePtr bs ⋆
          cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
          F_init)) mO)
        (fun _ hc => cell64_mem_base_all hc)
    have hMvRoots6 : SfModeVRootsIn rsl ev roH pm cw cs pes rts6 := fun q hq => by
      dsimp only [rts6, mvRoots, sfModeVRootsBag, bagAdd] at hq ⊢; omega
    have hSup := (sfDecodeFilePure_supported hPure).2
    have hPre := hBsPre declsM hPure
    have habLive6 : lkDecodeModel.rawLive st6 ab 88 abCap := hp6.2 ab 88 abCap habLive5
    refine lkSfCheckFileModeVSpec_univ_total_safe (EnvInv := EnvInv) (TcInv := TcInv)
      (MvTcInv := MvTcInv) (pes := pes) (mvM := mvM)
      hDeclM hslabNe (ab_off_ne_all hge88 hnwAb (by decide) (by decide)) (hCb hmv0) (hEx hmv0)
      hEnvInit hTcInit (hMvTcInit hmv0) (hMvTcLoc hmv0)
      hnp1 hnpLe hpinsNe hpesLen hMvDen hMvRoots6
      (fun blk hblk => hStepMv hmv0 blk rsl ev roH pm cw cs pins np pes mvM hblk hmvPure
        hnp1 hnpLe hpinsNe hpesLen)
      hdLen hmax (fun d hd => ⟨hSup d hd, hPre d hd⟩)
      (fun i hi => by
        have hr5 : 0 < rts5 (dPtrs[i]'(hdLen ▸ hi)) :=
          bagAdd_pos_right (bagAdd_pos_left
            (bagOfNzList_pos_of_getElem (hdLen ▸ hi)
              (lkDecodeModel.den_ne_zero st5 _ _ (hden5 i hi))))
        have hr6 : 0 < rts6 (dPtrs[i]'(hdLen ▸ hi)) :=
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
            (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hr5)))))))
        exact ⟨hp6.1 _ _ hr5 (hden5 i hi), hr6⟩)
      (restRoots := rts6) (F_outer := F_outer6)
      (by dsimp only [rts6, mvRoots, F_outer6, F_keep0] at hm6Opt ⊢; fperm hm6Opt)
      fun rc hitsOut st7 ex7 m7 hp7 hm7 => ?_
    have habLive7 : lkDecodeModel.rawLive st7 ab 88 abCap :=
      hp7.2 ab 88 abCap (Or.inr (Or.inr habInF6)) habLive6
    have hpinsLive7 : lkDecodeModel.rawLive st7 pins (np.toNat * 32) tokP :=
      hp7.2 pins (np.toNat * 32) tokP (Or.inl rfl) hpinsLive
    have hAbNePins : ab ≠ pins :=
      sep_disjoint_mem_ne (by dsimp only [F_outer6] at hm7; fperm hm7 :
        (cell64 ab declsPtr ⋆ (univPinArrayMem pins pes ⋆
          (lkDecodeModel.inv slabPtr st7 (bagAdd ex7 rts6) ⋆
           FullWpDecode.sfModeVSpecMem (ab + 16#64) rsl ev roH pm cw cs pins np 1#32 0#32 ⋆
           optRawArray64 lkDecodeModel st7 declsPtr dPtrs tokD ⋆
           (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆
           lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ bytes mvPtr mvBs ⋆ bytes filePtr bs ⋆
           cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
           F_init))) m7)
        (fun _ hc => cell64_mem_base_all hc)
        (fun _ hR => sep_mem_of_left hR fun _ hP => univPinArrayMem_mem_base_all (by omega) hP)
    have hDeclNePins : declsPtr ≠ 0#64 → declsPtr ≠ pins := fun hdpNe =>
      sep_disjoint_mem_ne (by dsimp only [F_outer6] at hm7; fperm hm7 :
        (optRawArray64 lkDecodeModel st7 declsPtr dPtrs tokD ⋆ (univPinArrayMem pins pes ⋆
          (lkDecodeModel.inv slabPtr st7 (bagAdd ex7 rts6) ⋆
           FullWpDecode.sfModeVSpecMem (ab + 16#64) rsl ev roH pm cw cs pins np 1#32 0#32 ⋆
           (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆
           lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ bytes mvPtr mvBs ⋆ bytes filePtr bs ⋆
           cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
           lkDecodeModel.rawSlack ab 88 abCap ⋆ F_init))) m7)
        (fun _ hOpt => optRawArray64_mem_base_all hdpNe hOpt)
        (fun _ hR => sep_mem_of_left hR fun _ hP => univPinArrayMem_mem_base_all (by omega) hP)
    dsimp only [lkCps, univFreeModeVSpecSpec]
    rw [ite_eq_right (not_or.mpr ⟨hslabNe, ab_off_ne_all hge88 hnwAb (by decide) (by decide)⟩)]
    refine ⟨st7, rsl, ev, roH, pm, cw, cs, pins, np, 1#32, 0#32, pes, some tokP,
      bagAdd ex7 (bagAdd ex6 rts5),
      optRawArray64 lkDecodeModel st7 declsPtr dPtrs tokD ⋆
        (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆
        bytes mvPtr mvBs ⋆ bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
        cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
        F_init,
      by rw [ite_eq_right hpinsNe]; exact ⟨hpesLen, by omega, tokP, rfl, hpinsLive7⟩,
      by
        have hbagEq : bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt roH)
            (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
              (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
                (bagAdd ex7 (bagAdd ex6 rts5)))))))) = bagAdd ex7 rts6 := by
          funext q; dsimp only [rts6, mvRoots, bagAdd]; omega
        rw [hbagEq]; dsimp only [F_outer6, Option.elim] at hm7 ⊢; fperm hm7,
      fun st8 ex8 m8 hp8 hm8 => ?_⟩
    rw [ite_eq_right hpinsNe] at hp8
    have hm8Opt := optRawArray64_preserve
      (fun t hl => hp8.2 declsPtr (dPtrs.length * 8) t (hDeclNePins hl.2.1) hl)
      (by fperm hm8 : (optRawArray64 lkDecodeModel st7 declsPtr dPtrs tokD ⋆ _) m8)
    refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm8Opt, ?_⟩
    exact hFreeArrAb rc hitsOut st8 (bagAdd ex8 (bagAdd ex7 ex6)) m8
      (hp8.2 ab 88 abCap hAbNePins habLive7)
      (by
        have hbag : bagAdd (bagAdd ex8 (bagAdd ex7 ex6)) rts5 =
            bagAdd ex8 (bagAdd ex7 (bagAdd ex6 rts5)) := by
          funext q; dsimp only [bagAdd]; omega
        rw [hbag]; dsimp only [mvZero]; fperm hm8Opt)

/-- **Arena-ABI Adapter (`lkSfArenaAbiModeV slabLen`) for `lkSfModeVArenaSpec_univ_total_safe`:**
directly discharges BOTH `hPrePol` AND `hPreNoPol` of
`lk_sf_check_arena_native_modeV_hbody_castB_bridge` for ANY `(bs, mv)` with non-null `filePtr`
and header-safe `mv`! -/
theorem lkSfModeVArenaSpec_univ_total_safe_dom
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64) {ro : RoState}
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} {DeclPre : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {pCb pExec : BitVec 64}
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hDeclM : SpecMono S_decl) (hsz : ins.size = 2)
    (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hFileNe : (inBufs[0]!).1 ≠ 0#64)
    (hMvSafe : (inBufs[1]!).1 ≠ 0#64 → sfModeVBlobHeaderSafe ins[1]! = true)
    (hCb : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hBsPre : ∀ ds, sfDecodeFilePure ins[0]! = some ds → ∀ d ∈ ds, DeclPre d)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hMvTcInit : (inBufs[1]!).1 ≠ 0#64 → ∀ (st : DecodeSt) (blk nm : BitVec 64),
      blk ≠ 0#64 → lkDecodeModel.denName st nm lkKernelFreshName →
      MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))
    (hMvTcLoc : (inBufs[1]!).1 ≠ 0#64 → ∀ blk : BitVec 64, blk ≠ 0#64 →
      SfMvTcInvLocal (scrBufs[0]!).1 blk MvTcInv)
    (hStepPlain : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_decl DeclPre EnvInv TcInv bagEmpty (scrBufs[0]!).1 0#64
        sfPlainHookInv (fun _ => False))
    (hStepMv : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_decl DeclPre EnvInv TcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv MvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np pCb pExec
            pes mvM)
          (fun q => q = blk ∨ q = pins)) :
    lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec S_decl
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV slabLen).args.toList) m0
      (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
        (cell64 (scrBufs[1]!).1 hits ⋆ Rh) m')
      (fun _ _ _ _ => False) := by
  rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
  have hli2 : inBufs.length = 2 := hli.trans hsz
  rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | ⟨⟨mvPtr, mb⟩, _ | _⟩⟩ <;> try (cases hli2)
  rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | ⟨⟨hitsPtr, hb⟩, _ | _⟩⟩ <;> try (cases hls)
  have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
  have hmb : mb = ins[1]! := by rw [getElem!_pos ins 1 (by omega)]; exact hgi 1 (by omega)
  have hsb : sb = List.replicate slabLen 0 := by
    simpa [lkSfArenaAbiModeV, NativeAbi.ofArgs] using
      hgs 0 (by simp [lkSfArenaAbiModeV, NativeAbi.ofArgs])
  have hhb : hb = List.replicate 8 0 := by
    simpa [lkSfArenaAbiModeV, NativeAbi.ofArgs] using
      hgs 1 (by simp [lkSfArenaAbiModeV, NativeAbi.ofArgs])
  subst hfb; subst hmb; subst hsb; subst hhb
  have hBsFit : ins[0]!.length < 2 ^ 64 := by
    have h := hnwi (filePtr, ins[0]!) (by simp); dsimp only at h; omega
  have hMvFit : ins[1]!.length < 2 ^ 64 := by
    have h := hnwi (mvPtr, ins[1]!) (by simp); dsimp only at h; omega
  have hArgs : nativeArgs [(filePtr, ins[0]!), (mvPtr, ins[1]!)]
      [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
      (lkSfArenaAbiModeV slabLen).args.toList =
      (slabPtr, BitVec.ofNat 64 slabLen, filePtr, BitVec.ofNat 64 ins[0]!.length,
        mvPtr, hitsPtr, ()) := by
    simp [nativeArgs, evalNativeArg, lkSfArenaAbiModeV, NativeAbi.ofArgs, List.length_replicate]
    rfl
  rw [hArgs]
  have hCell0 : Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) = cell64 hitsPtr 0#64 := by
    change Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) =
      Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At hitsPtr)
    rw [show List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt by decide]
  have hBufs0 : (bytes filePtr ins[0]! ⋆ bytes mvPtr ins[1]! ⋆
      region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
      (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
      (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit]; dsimp only [arenaMem] at hm
    rw [sep_emp, sep_emp, hCell0] at hm
    rcases sep_iff.mp hm with ⟨mA, mB, hu1, hd1, hmA, hmB⟩
    rcases sep_iff.mp hmB with ⟨mB1, mB2, hu2, hd2, hmB1, hmB2⟩
    have hReg : ((bytes filePtr ins[0]! ⋆ bytes mvPtr ins[1]!) ⋆
        (region slabPtr slabLen ⋆ cell64 hitsPtr 0#64)) m0 :=
      sep_iff.mpr ⟨mA, mB, hu1, hd1, hmA, sep_iff.mpr ⟨mB1, mB2, hu2, hd2,
        ⟨List.replicate slabLen 0, List.length_replicate, hmB1.symm⟩, hmB2⟩⟩
    by_cases hh : hitsPtr = 0#64
    · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
    · rw [ite_eq_right hh, ite_eq_right hh]
      fperm (sep_mono (P := cell64 hitsPtr 0#64)
        (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
        (by fperm hReg : (cell64 hitsPtr 0#64 ⋆ (bytes filePtr ins[0]! ⋆ bytes mvPtr ins[1]! ⋆
          region slabPtr slabLen ⋆ emp)) m0))
  refine lkSfModeVArenaSpec_univ_total_safe hDeclM (by simpa using hFileNe) hBsFit hMvFit
    (by simpa using hMvSafe) (by simpa using hCb) (by simpa using hEx) hBsPre
    hEnvInit hTcInit (by simpa using hMvTcInit) (by simpa using hMvTcLoc)
    (by simpa using hStepPlain) (by simpa using hStepMv) hBufs0
    fun _ hits m' Rh hm' => ?_
  by_cases hh : hitsPtr = 0#64
  · rw [ite_eq_left hh, ite_eq_left hh, emp_sep] at hm'
    exact ⟨0#64, Rh, by simpa using hm'⟩
  · rw [ite_eq_right hh, ite_eq_right hh, sep_emp] at hm'
    exact ⟨hits, Rh, by simpa using hm'⟩

/-- **Decidable-Domain (`sfUnivModeVArenaDomSafe`) Specialization of
`lkSfModeVArenaSpec_univ_total_safe_dom`:** takes `hDom : sfUnivModeVArenaDomSafe ins = true`
directly (zero manual `hsz` / `hMvSafe` unpacking!). -/
theorem lkSfModeVArenaSpec_univ_total_safe_domSafe {ro : RoState}
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} {DeclPre : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {pCb pExec : BitVec 64}
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hDeclM : SpecMono S_decl) (hDom : sfUnivModeVArenaDomSafe ins = true)
    (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hFileNe : (inBufs[0]!).1 ≠ 0#64)
    (hCb : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hBsPre : ∀ ds, sfDecodeFilePure ins[0]! = some ds → ∀ d ∈ ds, DeclPre d)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hMvTcInit : (inBufs[1]!).1 ≠ 0#64 → ∀ (st : DecodeSt) (blk nm : BitVec 64),
      blk ≠ 0#64 → lkDecodeModel.denName st nm lkKernelFreshName →
      MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))
    (hMvTcLoc : (inBufs[1]!).1 ≠ 0#64 → ∀ blk : BitVec 64, blk ≠ 0#64 →
      SfMvTcInvLocal (scrBufs[0]!).1 blk MvTcInv)
    (hStepPlain : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_decl DeclPre EnvInv TcInv bagEmpty (scrBufs[0]!).1 0#64
        sfPlainHookInv (fun _ => False))
    (hStepMv : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_decl DeclPre EnvInv TcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv MvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np pCb pExec
            pes mvM)
          (fun q => q = blk ∨ q = pins)) :
    lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec S_decl
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
        (cell64 (scrBufs[1]!).1 hits ⋆ Rh) m')
      (fun _ _ _ _ => False) := by
  exact lkSfModeVArenaSpec_univ_total_safe_dom (by decide) hDeclM
    (sfUnivModeVArenaDomSafe_mv_safe hDom).1 hin hscr hnwi hm hFileNe
    (fun _ => (sfUnivModeVArenaDomSafe_mv_safe hDom).2) hCb hEx hBsPre
    hEnvInit hTcInit hMvTcInit hMvTcLoc hStepPlain hStepMv

/-! ## 2. Null-File Safety & Zero-`hPrePol` / Zero-`hPreNoPol` `hbody_castB` Bridges -/

/-- **Universal Null-File (`filePtr = 0#64`) Safety WP in `sfCanonΓ`:**
handles `filePtr = 0#64` directly via `FullWpBadHdr.sfCanonΓL1_has_decode_file_short` for ANY
`slabPtr`, `slabLen`, `inLen`, `mvPtr`, `outHits`, returning `rc64 ≠ 0#64` (never `0#64`!) while
preserving `((if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init ⋆ Rh) m'`! -/
theorem lk_sf_check_arena_native_nullFile_wp
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {slabPtr slabLen inLen mvPtr outHits : BitVec 64}
    {F_init : Mem 64 → Prop} {m0 : Mem 64}
    (hm0 : (region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (slabPtr, slabLen, 0#64, inLen, mvPtr, outHits, ()) m0
      (fun (rc64, ()) m' => rc64 ≠ 0#64 ∧
        ∃ Rh, ((if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init ⋆ Rh) m')
      (fun _ _ _ _ => False) := by
  refine wpRoInd_sf3bAdCode_to_sfAdCodeSpec deps modeV ro ?_
  let S_bot5 : Spec [i64, i64, i64, i64, i64] [i32] := fun _ _ _ _ => False
  let S_bot3 : Spec [i64, i64, i64] [i32] := fun _ _ _ _ => False
  let S_bot2 : Spec [i64, i64] [] := fun _ _ _ _ => False
  let S_bot3v : Spec [i64, i64, i64] [] := fun _ _ _ _ => False
  let S_runNull := lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
    sfDecodeFileShortSpec S_bot3 S_bot5 S_bot5 S_bot2 S_bot3v
  have hShortM : SpecMono sfDecodeFileShortSpec := fun _ _ _ _ _ _ h imp =>
    sfDecodeFileShortSpec_mono _ _ _ _ _ _ h imp
  have hRunM : SpecMono S_runNull := by
    rintro ⟨rt, fp, fl, mp, hp, ⟨⟩⟩ m Q1 Q2 _ _ h imp
    dsimp only [S_runNull, lkSfRunArenaDecodedSpec, lkCps] at h ⊢
    refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ h fun ⟨ab, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases hab : ab = 0#64
    · rw [ite_eq_left hab] at h1 ⊢; exact imp _ _ h1
    rw [ite_eq_right hab] at h1 ⊢
    rcases h1 with ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm1, hk2⟩
    refine ⟨d0, d1, m0v, m1v, m2v, m3v, m4v, m5v, m6v, m7v, m8v, m9v, Rab, hm1, fun m2 hm2 => ?_⟩
    refine hShortM _ _ _ _ _ _ (hk2 m2 hm2) fun ⟨drc, ⟨⟩⟩ m3 h3 => ?_
    dsimp only at h3 ⊢
    by_cases hdrc : drc ≠ 0#32
    · rw [ite_eq_left hdrc] at h3 ⊢
      exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h3 fun () _ => imp _ _
    · rw [ite_eq_right hdrc] at h3 ⊢
      by_cases hmv : mp ≠ 0#64
      · rw [ite_eq_left hmv] at h3; exact False.elim h3
      · rw [ite_eq_right hmv] at h3
        rcases h3 with ⟨_, _, _, _, hF⟩; exact False.elim hF
  have hRun : (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_run_arena_decoded" S_runNull := by
    have hxb : EnvXFree (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
      unfold sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _
    have pL1 : ∀ {g : Sym} {a b : List Ty} {S : Spec a b}, (sfCanonΓL1 lkSfRtLiveMod ro).Has g S →
        g ∉ lkSfIndHelperSrc_fns.map Fn.name → g ∉ sf3aPostFns.map Fn.name →
        g ∉ lkSfAdCbSrc_fns.map Fn.name → g ∉ sf3bPreRunArena.map Fn.name →
        (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreRunArena).Has g S :=
      fun h h1 h2 h3 h4 => sf3b_prefix_of_L1 deps modeV ro hL1Le h h1 h2 h3 h4
    unfold sfCanonΓ; rw [sf3bPostFns_eq_preRun]
    exact foldFnEnv_has_of_wpRoInd_split (pre := sf3bPreRunArena)
      (f := lk_sf_run_arena_decoded) (post := [lk_sf_check_arena_native]) hxb (by decide)
      (fun xs m Q hs =>
      lk_sf_run_arena_decoded_wp ro _ _ c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
        hShortM (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
        (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
        (fun _ _ _ _ _ _ h _ => False.elim h)
        (pL1 (sfCanonΓL1_has_mheap_malloc ro hndRt) (by decide) (by decide) (by decide) (by decide))
        (pL1 (sfCanonΓL1_has_mheap_free ro hndRt) (by decide) (by decide) (by decide) (by decide))
        (pL1 (sfCanonΓL1_has_decode_file_short ro hndRt)
          (by decide) (by decide) (by decide) (by decide))
        (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  refine lk_sf_check_arena_native_wp ro _ _
    lkRtInitSpec_mono_d2 lkRtAddRegionSpec_mono_d2 hRunM lkRtDestroySpec_mono_d2
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_init ro hndRt)
      (by decide) (by decide) (by decide) (by decide))
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_add_region ro hndRt)
      (by decide) (by decide) (by decide) (by decide))
    hRun
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_destroy ro hndRt)
      (by decide) (by decide) (by decide) (by decide)) _ m0 _ _ ?_
  dsimp only [lkSfCheckArenaNativeSpec, lkCps]
  have hAfterWrite : ∀ m0b,
      (region slabPtr slabLen.toNat ⋆
        (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init) m0b →
      if slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true then
        (15#64 : BitVec 64) ≠ 0#64 ∧
          ∃ Rh, ((if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init ⋆ Rh) m0b
      else
        lkCps lkRtInitSpec (slabPtr, ()) (fun () m1 =>
          lkCps lkRtAddRegionSpec (slabPtr, slabPtr + 1600#64, slabLen - 1600#64, ())
            (fun (ok, ()) m2 =>
              if ok = 0#64 then
                lkCps lkRtDestroySpec (slabPtr, ()) (fun () m3 =>
                  (15#64 : BitVec 64) ≠ 0#64 ∧
                  ∃ Rh, ((if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init ⋆ Rh) m3)
                  m2
              else
                lkCps S_runNull (slabPtr, 0#64, inLen, mvPtr, outHits, ()) (fun (rc64, ()) m4 =>
                  ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m4 ∧
                    lkCps lkRtDestroySpec (slabPtr, ()) (fun () m5 =>
                      (if rc64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc64) ≠ 0#64 ∧
                      ∃ Rh, ((if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆
                        F_init ⋆ Rh) m5) m4) m2) m1) m0b := by
    intro m0b hm0b
    by_cases hBadSlab : slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true
    · rw [ite_eq_left hBadSlab]
      exact ⟨by decide, region slabPtr slabLen.toNat, by fperm hm0b⟩
    rw [ite_eq_right hBadSlab]
    have ⟨_, hultF⟩ := not_or.mp hBadSlab
    have hge4096 : 4096 ≤ slabLen.toNat := by
      have hf : slabLen.ult 4096#64 = false := Bool.eq_false_iff.mpr hultF
      simp only [BitVec.ult, decide_eq_false_iff_not,
        show (4096#64 : BitVec 64).toNat = 4096 from rfl] at hf
      omega
    have hlt64 : slabLen.toNat < 2 ^ 64 := slabLen.isLt
    have hsubLen : (slabLen - 1600#64).toNat = slabLen.toNat - 1600 := by
      rw [BitVec.toNat_sub_of_le (by change 1600 ≤ slabLen.toNat; omega)]; rfl
    let F_keep0 := (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init
    have hSp0 : region slabPtr slabLen.toNat =
        (region slabPtr 1600 ⋆ region (slabPtr + 1600#64) (slabLen.toNat - 1600)) :=
      (region_merge_eq (by omega) (by omega)).symm
    have hmInit : (lkRtSlot slabPtr ⋆
        (region (slabPtr + 1600#64) (slabLen.toNat - 1600) ⋆ F_keep0)) m0b := by
      rw [hSp0] at hm0b
      exact sep_mono (fun _ hr => region_to_lkRtSlot hr) (by dsimp only [F_keep0]; fperm hm0b)
    refine ⟨_, hmInit, fun m1 hm1 => ?_⟩
    let rm0 : LkRtMeta := ⟨0#64, 0, 0, 0, 0, 0⟩
    refine ⟨[], AllocMap.empty, lkRtMetaMem slabPtr rm0 ⋆ F_keep0,
      by rw [hsubLen]; fperm hm1, fun ok m2 hres => ?_⟩
    rcases hres with ⟨rfl, _, hm2⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
    · dsimp only; rw [ite_eq_left rfl]
      refine ⟨[], AllocMap.empty, rm0,
        region (slabPtr + 1600#64) (slabLen.toNat - 1600) ⋆ F_keep0, ?_⟩
      rw [ite_eq_left rfl]
      exact ⟨by rw [hsubLen] at hm2; fperm hm2, fun m3 hm3 =>
        ⟨by decide, MultiHeapInv slabPtr [] AllocMap.empty ⋆ lkRtMetaMem slabPtr rm0 ⋆
          region (slabPtr + 1600#64) (slabLen.toNat - 1600),
          by dsimp only [F_keep0] at hm3; fperm hm3⟩⟩
    · dsimp only; rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
      dsimp only [S_runNull, lkSfRunArenaDecodedSpec, lkCps]
      refine ⟨_, AllocMap.empty, _, by fperm hm2, fun ab m3 hmal => ?_⟩
      dsimp only at hmal ⊢
      rcases hmal with ⟨rfl, _, hm3⟩ |
        ⟨regs3, abCap, _, habNe, _, hge88, _, hge16, _, hnwAb, _, hm3⟩
      · rw [ite_eq_left rfl]
        refine ⟨0#64, _, by unfold lkRtMetaMem at hm3; fperm hm3,
          [{ h := slabPtr + 1600#64 + BitVec.ofNat 64 (initPad (slabPtr + 1600#64)),
             base := slabPtr + 1600#64, cap := (slabLen - 1600#64).toNat,
             live := AllocMap.empty }],
          AllocMap.empty, rm0, F_keep0, ?_⟩
        rw [ite_eq_left rfl]
        exact ⟨by simp only [List.nil_append] at hm3; fperm hm3, fun m4 hm4 =>
          ⟨by decide, MultiHeapInv slabPtr _ AllocMap.empty ⋆ lkRtMetaMem slabPtr rm0,
            by dsimp only [F_keep0] at hm4; fperm hm4⟩⟩
      · rw [ite_eq_right habNe]
        have hge88' : 88 ≤ abCap := hge88
        have hSpAb := sf_region_split (a := ab) (n₁ := 88) (n₂ := abCap - 88) (by omega) (m := m3)
          (by rw [show 88 + (abCap - 88) = abCap by omega]; framecalc using hm3)
        obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, hm3Ab⟩ :=
          region_to_sfArenaBuf (ab := ab) (m := m3) (by framecalc using hSpAb)
        refine ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1,
          region (ab + 88#64) (abCap - 88) ⋆ MultiHeapInv slabPtr regs3
            (AllocMap.empty.insert ab abCap) ⋆ lkRtMetaMem slabPtr rm0 ⋆ F_keep0,
          by unfold sfArenaBufMem FullWpDecode.sfModeVSpecMem at hm3Ab; unfold lkSfModeVSpecMem
             fperm hm3Ab,
          fun m4 hm4 => ?_⟩
        refine ⟨habNe, ab_off_ne_all hge88' hnwAb (by decide) (by decide), Or.inl rfl, 0#64, 0#64,
          lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
            region (ab + 88#64) (abCap - 88) ⋆ MultiHeapInv slabPtr regs3
              (AllocMap.empty.insert ab abCap) ⋆ lkRtMetaMem slabPtr rm0 ⋆ F_keep0,
          by fperm hm4, fun m5 hm5 => ?_⟩
        dsimp only; rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)]
        let st0 : DecodeSt := (LkHeapMap.empty, AllocMap.empty.insert ab abCap)
        have habLive0 : lkDecodeModel.rawLive st0 ab 88 abCap :=
          ⟨AllocMap.insert_self _ _ _, habNe, hge88, hge16, hnwAb⟩
        have hm5Inv : (lkDecodeModel.inv slabPtr st0 bagEmpty ⋆ cell64 ab 0#64 ⋆
            cell64 (ab + 8#64) 0#64 ⋆
            lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
            lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0 ⋆ emp) m5 := by
          have t := sep_mono (fun _ h => lkDecodeInv_of_single_raw h)
            (by fperm hm5 : ((MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆
              lkRtMetaMem slabPtr rm0) ⋆
              (cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
               lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
               region (ab + 88#64) (abCap - 88) ⋆ F_keep0)) m5)
          rw [sep_emp]; dsimp only [lkDecodeModel, lkDecodeRawSlack] at t ⊢; fperm t
        refine freeAb_rtDestroy_all (rc := 13#32) (F_keep := F_keep0) (R_drop := emp)
          (Q := fun (rc64, ()) m' => rc64 ≠ 0#64 ∧
            ∃ Rh, ((if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init ⋆ Rh) m')
          habLive0 hm5Inv fun leaked m' Rh hm' =>
          ⟨by split <;> decide, Rh, by dsimp only [F_keep0] at hm'; fperm hm'⟩
  dsimp only [sfWriteOptU64]
  by_cases hoh : outHits = 0#64
  · rw [ite_eq_left hoh] at hm0 ⊢
    exact hAfterWrite m0 (by rw [ite_eq_left hoh]; exact hm0)
  · rw [ite_eq_right hoh] at hm0 ⊢
    obtain ⟨old, hm0'⟩ := sep_ex_l.mp (by fperm hm0 :
      ((fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
        (region slabPtr slabLen.toNat ⋆ F_init)) m0)
    refine ⟨old, region slabPtr slabLen.toNat ⋆ F_init, hm0',
      fun m0b hm0b => hAfterWrite m0b (by rw [ite_eq_right hoh]; fperm hm0b)⟩

/-- **Zero-`hPrePol` / Zero-`hPreNoPol` Master Plain `hbody_castB` Bridge:**
eliminates `hPrePol`, `hPreNoPol`, `S_stDest`, AND `filePtr ≠ 0#64` completely from
`SF-D2`'s `lk_sf_check_arena_native_plain_hbody_castB_bridge` — parameterized ONLY by
per-declaration `SfLoopStepSoundCastB` and `SfDeclStepTotalSafe`! -/
theorem lk_sf_check_arena_native_plain_hbody_castB_total
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 1) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hSafeIn : ∀ slabPtr,
      SfDeclStepTotalSafe S_declIn
        (fun d => ∀ env1 lkenv1, SfDeclPolicyOn CanonAxOk env1 lkenv1 d)
        EnvInv TcInv bagEmpty slabPtr 0#64 sfPlainHookInv (fun _ => False))
    (hSafeOut : ∀ slabPtr,
      SfDeclStepTotalSafe S_declOut (fun _ => True) EnvInv TcInv bagEmpty slabPtr 0#64
        sfPlainHookInv (fun _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbi slabLen).outs outs ∧
          sfDriverNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
  by_cases hfp0 : (inBufs[0]!).1 = 0#64
  · rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
    have hli1 : inBufs.length = 1 := hli.trans hsz
    rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | _⟩ <;> try (cases hli1)
    rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | _⟩ <;> try (cases hls)
    have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
    have hsb : sb = List.replicate slabLen 0 := by
      simpa [lkSfArenaAbi, NativeAbi.ofArgs] using hgs 0 (by simp [lkSfArenaAbi, NativeAbi.ofArgs])
    have hfp0' : filePtr = 0#64 := by simpa using hfp0
    subst hfb; subst hsb; subst hfp0'
    have hArgs : nativeArgs [(0#64, ins[0]!)] [(slabPtr, List.replicate slabLen 0)]
        (lkSfArenaAbi slabLen).args.toList =
        (slabPtr, BitVec.ofNat 64 slabLen, 0#64, BitVec.ofNat 64 ins[0]!.length,
          0#64, 0#64, ()) := by
      simp [nativeArgs, evalNativeArg, lkSfArenaAbi, NativeAbi.ofArgs, List.length_replicate]; rfl
    rw [hArgs]
    have hmNull : (region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
        (if (0#64 : BitVec 64) = 0#64 then emp
         else fun m => ∃ old : BitVec 64, cell64 0#64 old m) ⋆ bytes 0#64 ins[0]!) m0 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit, ite_eq_left rfl, sep_emp]
      dsimp only [arenaMem] at hm; rw [sep_emp, sep_emp] at hm
      exact sep_mono (P := Eq ((List.replicate slabLen 0).At slabPtr))
        (fun _ hr => ⟨List.replicate slabLen 0, List.length_replicate, hr.symm⟩)
        (by unfold bytes; fperm hm)
    have hWp := lk_sf_check_arena_native_nullFile_wp deps modeV ro hL1Le hndRt
      (inLen := BitVec.ofNat 64 ins[0]!.length) (mvPtr := 0#64) hmNull
    refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hWp
    rintro ⟨rc64, ⟨⟩⟩ m' ⟨hrcNe, _⟩
    refine ⟨#[], ArenaReadsOuts.empty, ?_⟩
    unfold sfDriverNativePostCastB
    rw [Array.getElem?_eq_getElem (by omega)]
    exact fun _ h0 => absurd h0 hrcNe
  · exact lk_sf_check_arena_native_plain_hbody_castB_bridge deps api hL2Sub modeV ro hL1Le hndRt
      hfl hsc hSlabFit lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
      (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
        hfl hsc (Nat.le_refl _))
      hOutM hDeclOut hsz hin hscr hnwi hm hStep
      (fun hPol => lkSfPlainArenaSpec_univ_total_safe_dom hSlabFit hInM hsz hin hscr hnwi hm hfp0
        hPol hEnvInit hTcInit (hSafeIn _))
      (fun _ => lkSfPlainArenaSpec_univ_total_safe_dom hSlabFit hOutM hsz hin hscr hnwi hm hfp0
        (fun _ _ _ _ => trivial) hEnvInit hTcInit (hSafeOut _))

/-- **Zero-`hPrePol` / Zero-`hPreNoPol` Master Mode-V `hbody_castB` Bridge:**
eliminates `hPrePol`, `hPreNoPol`, `S_stDest`, AND `filePtr ≠ 0#64` completely from
`SF-D2`'s `lk_sf_check_arena_native_modeV_hbody_castB_bridge` — handling BOTH `mvPtr = 0#64`
(Plain fallback) AND `mvPtr ≠ 0#64` (full Mode-V), parameterized ONLY by per-declaration
`SfLoopStepSoundCastB` and `SfDeclStepTotalSafe`! -/
theorem lk_sf_check_arena_native_modeV_hbody_castB_total
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64) {pCb pExec : BitVec 64}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 2) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hMvSafe : (inBufs[1]!).1 ≠ 0#64 → sfModeVBlobHeaderSafe ins[1]! = true)
    (hCb : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hMvTcInit : (inBufs[1]!).1 ≠ 0#64 → ∀ (st : DecodeSt) (blk nm : BitVec 64),
      blk ≠ 0#64 → lkDecodeModel.denName st nm lkKernelFreshName →
      MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))
    (hMvTcLoc : (inBufs[1]!).1 ≠ 0#64 → ∀ blk : BitVec 64, blk ≠ 0#64 →
      SfMvTcInvLocal (scrBufs[0]!).1 blk MvTcInv)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declIn
        (fun d => ∀ env1 lkenv1, SfDeclPolicyOn CanonAxOk env1 lkenv1 d)
        EnvInv TcInv bagEmpty (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafePlainOut : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declOut (fun _ => True) EnvInv TcInv bagEmpty
        (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declIn
          (fun d => ∀ env1 lkenv1, SfDeclPolicyOn CanonAxOk env1 lkenv1 d)
          EnvInv TcInv (sfModeVRootsBag rsl ev roH pm cw cs pes)
          (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv MvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np pCb pExec
            pes mvM)
          (fun q => q = blk ∨ q = pins))
    (hSafeMvOut : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declOut (fun _ => True)
          EnvInv TcInv (sfModeVRootsBag rsl ev roH pm cw cs pes)
          (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv MvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np pCb pExec
            pes mvM)
          (fun q => q = blk ∨ q = pins)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV slabLen).outs outs ∧
          sfDriverNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
  by_cases hfp0 : (inBufs[0]!).1 = 0#64
  · rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
    have hli2 : inBufs.length = 2 := hli.trans hsz
    rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | ⟨⟨mvPtr, mb⟩, _ | _⟩⟩ <;> try (cases hli2)
    rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | ⟨⟨hitsPtr, hb⟩, _ | _⟩⟩ <;> try (cases hls)
    have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
    have hmb : mb = ins[1]! := by rw [getElem!_pos ins 1 (by omega)]; exact hgi 1 (by omega)
    have hsb : sb = List.replicate slabLen 0 := by
      simpa [lkSfArenaAbiModeV, NativeAbi.ofArgs] using
        hgs 0 (by simp [lkSfArenaAbiModeV, NativeAbi.ofArgs])
    have hhb : hb = List.replicate 8 0 := by
      simpa [lkSfArenaAbiModeV, NativeAbi.ofArgs] using
        hgs 1 (by simp [lkSfArenaAbiModeV, NativeAbi.ofArgs])
    have hfp0' : filePtr = 0#64 := by simpa using hfp0
    subst hfb; subst hmb; subst hsb; subst hhb; subst hfp0'
    have hArgs : nativeArgs [(0#64, ins[0]!), (mvPtr, ins[1]!)]
        [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
        (lkSfArenaAbiModeV slabLen).args.toList =
        (slabPtr, BitVec.ofNat 64 slabLen, 0#64, BitVec.ofNat 64 ins[0]!.length,
          mvPtr, hitsPtr, ()) := by
      simp [nativeArgs, evalNativeArg, lkSfArenaAbiModeV, NativeAbi.ofArgs, List.length_replicate]
      rfl
    rw [hArgs]
    have hCell0 : Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) = cell64 hitsPtr 0#64 := by
      change Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) =
        Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At hitsPtr)
      rw [show List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt by decide]
    have hmNull : (region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
        (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
        (bytes 0#64 ins[0]! ⋆ bytes mvPtr ins[1]! ⋆
          if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit]; dsimp only [arenaMem] at hm
      rw [sep_emp, sep_emp, hCell0] at hm
      rcases sep_iff.mp hm with ⟨mA, mB, hu1, hd1, hmA, hmB⟩
      rcases sep_iff.mp hmB with ⟨mB1, mB2, hu2, hd2, hmB1, hmB2⟩
      have hReg : ((bytes 0#64 ins[0]! ⋆ bytes mvPtr ins[1]!) ⋆
          (region slabPtr slabLen ⋆ cell64 hitsPtr 0#64)) m0 :=
        sep_iff.mpr ⟨mA, mB, hu1, hd1, hmA, sep_iff.mpr ⟨mB1, mB2, hu2, hd2,
          ⟨List.replicate slabLen 0, List.length_replicate, hmB1.symm⟩, hmB2⟩⟩
      by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
      · rw [ite_eq_right hh, ite_eq_right hh]
        fperm (sep_mono (P := cell64 hitsPtr 0#64)
          (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
          (by fperm hReg : (cell64 hitsPtr 0#64 ⋆ (bytes 0#64 ins[0]! ⋆ bytes mvPtr ins[1]! ⋆
            region slabPtr slabLen ⋆ emp)) m0))
    have hWp := lk_sf_check_arena_native_nullFile_wp deps modeV ro hL1Le hndRt
      (inLen := BitVec.ofNat 64 ins[0]!.length) (mvPtr := mvPtr) hmNull
    refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hWp
    rintro ⟨rc64, ⟨⟩⟩ m' ⟨hrcNe, Rh, hm'⟩
    have hmHits : ∃ Rh', (cell64 hitsPtr 0#64 ⋆ Rh') m' := by
      by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh] at hm'; exact ⟨_, by fperm hm'⟩
      · rw [ite_eq_right hh, ite_eq_right hh] at hm'; exact ⟨_, by fperm hm'⟩
    obtain ⟨Rh', hmH⟩ := hmHits
    have hmH' : (Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At hitsPtr) ⋆ Rh') m' := hmH
    have hld : m'.loadBytes hitsPtr 8 = some (Int.toBytes 8 (0#64 : BitVec 64).toInt) := by
      have h0 := loadBytes_sep_At (a := hitsPtr) (bs := Int.toBytes 8 (0#64 : BitVec 64).toInt)
        (by rw [Int.toBytes_length]; decide) hmH'
      rwa [Int.toBytes_length] at h0
    refine ⟨#[Int.toBytes 8 (0#64 : BitVec 64).toInt],
      ArenaReadsOuts.singleton (j := 1) (len := 8) (bs := Int.toBytes 8 (0#64 : BitVec 64).toInt)
        (by simpa using hld), ?_⟩
    unfold sfDriverNativePostCastB
    rw [Array.getElem?_eq_getElem (by omega)]
    exact fun _ h0 => absurd h0 hrcNe
  · exact lk_sf_check_arena_native_modeV_hbody_castB_bridge deps api hL2Sub modeV ro hL1Le hndRt
      hfl hsc hSlabFit lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h)
      (sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
        hfl hsc (Nat.le_refl _))
      hOutM hDeclOut hsz hin hscr hnwi
      (fun hmv => (sfModeVBlobHeaderSafe_sound (hMvSafe hmv)).1)
      (fun hmv => (sfModeVBlobHeaderSafe_sound (hMvSafe hmv)).2)
      hm hStep
      (fun hPol => lkSfModeVArenaSpec_univ_total_safe_dom hSlabFit hInM hsz hin hscr hnwi hm hfp0
        hMvSafe hCb hEx hPol hEnvInit hTcInit hMvTcInit hMvTcLoc hSafePlainIn hSafeMvIn)
      (fun _ => lkSfModeVArenaSpec_univ_total_safe_dom hSlabFit hOutM hsz hin hscr hnwi hm hfp0
        hMvSafe hCb hEx (fun _ _ _ _ => trivial) hEnvInit hTcInit hMvTcInit hMvTcLoc
        hSafePlainOut hSafeMvOut)

/-- **Decidable-Domain (`sfUnivModeVArenaDomSafe`) Specialization of
`lk_sf_check_arena_native_modeV_hbody_castB_total`:** directly consumes
`hDom : sfUnivModeVArenaDomSafe ins = true` with ZERO `hPrePol`, ZERO `hPreNoPol`, and ZERO
`filePtr ≠ 0#64` side-conditions! -/
theorem lk_sf_check_arena_native_modeV_hbody_castB_total_domSafe
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) {pCb pExec : BitVec 64}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hDom : sfUnivModeVArenaDomSafe ins = true) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hCb : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hMvTcInit : (inBufs[1]!).1 ≠ 0#64 → ∀ (st : DecodeSt) (blk nm : BitVec 64),
      blk ≠ 0#64 → lkDecodeModel.denName st nm lkKernelFreshName →
      MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))
    (hMvTcLoc : (inBufs[1]!).1 ≠ 0#64 → ∀ blk : BitVec 64, blk ≠ 0#64 →
      SfMvTcInvLocal (scrBufs[0]!).1 blk MvTcInv)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declIn
        (fun d => ∀ env1 lkenv1, SfDeclPolicyOn CanonAxOk env1 lkenv1 d)
        EnvInv TcInv bagEmpty (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafePlainOut : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declOut (fun _ => True) EnvInv TcInv bagEmpty
        (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declIn
          (fun d => ∀ env1 lkenv1, SfDeclPolicyOn CanonAxOk env1 lkenv1 d)
          EnvInv TcInv (sfModeVRootsBag rsl ev roH pm cw cs pes)
          (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv MvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np pCb pExec
            pes mvM)
          (fun q => q = blk ∨ q = pins))
    (hSafeMvOut : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declOut (fun _ => True)
          EnvInv TcInv (sfModeVRootsBag rsl ev roH pm cw cs pes)
          (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv MvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np pCb pExec
            pes mvM)
          (fun q => q = blk ∨ q = pins)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfDriverNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
  exact lk_sf_check_arena_native_modeV_hbody_castB_total deps api hL2Sub modeV ro hL1Le hndRt
    hfl hsc (by decide) hInM hOutM hDeclOut (sfUnivModeVArenaDomSafe_mv_safe hDom).1 hin hscr hnwi
    (fun _ => (sfUnivModeVArenaDomSafe_mv_safe hDom).2) hCb hEx hm hStep
    hEnvInit hTcInit hMvTcInit hMvTcLoc hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut

/-! ## 3. Concrete Positive Non-Vacuity Witnesses (`sfStreamDefP0` & `bs_kissat`/`mv_kissat`) -/

/-- Non-trivial loop-carried `LkEnv` well-formedness invariant (`[P0-1, P2-1]`):
forbids malformed null-table/non-zero-cap descriptors (`es = 0#64, cap = 16#64`) and requires
exact slot-array length parity `slots.length = cap.toNat` whenever `es ≠ 0#64`! -/
@[expose] def nvWfEnvInv (_st : DecodeSt) (_envRaw : BitVec 64) (d : LkDecodeEnvData) : Prop :=
  (d.es = 0#64 → d.cap = 0#64 ∧ d.len = 0#64 ∧ d.tombs = 0#64 ∧ d.slots = []) ∧
  (d.es ≠ 0#64 → 0 < d.cap.toNat ∧ d.slots.length = d.cap.toNat)

theorem nvWfEnvInv_empty (st : DecodeSt) (envRaw : BitVec 64) :
    nvWfEnvInv st envRaw LkDecodeEnvData.empty :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩

/-- Non-trivial loop-carried `LkTcState` / Mode-V `LkTcState` well-formedness invariant
(`[P0-1, P0-2, P2-1]`): forbids null `ngPfx = 0#64` and requires `d.ngPfx` to denote a live
`LkName` in `st` (initialized to `lkKernelFreshName` via `lkTcStateInitExt_decode_witness_rich`)!
-/
@[expose] def nvWfTcInv (st : DecodeSt) (_stRaw _envRaw : BitVec 64)
    (d : LkDecodeTcStateData) : Prop :=
  d.ngPfx ≠ 0#64 ∧ ∃ nmVal : LkName, lkDecodeModel.denName st d.ngPfx nmVal

theorem nvWfTcInv_init (st : DecodeSt) (stRaw envRaw nm ver : BitVec 64)
    (hNm : lkDecodeModel.denName st nm lkKernelFreshName) :
    nvWfTcInv st stRaw envRaw (LkDecodeTcStateData.init nm ver) :=
  ⟨lkDecodeModel.den_ne_zero st _ _ hNm, lkKernelFreshName, hNm⟩

theorem nvWfTcInv_mvLocal (rt blk : BitVec 64) : SfMvTcInvLocal rt blk nvWfTcInv := by
  intro stA stB mvEnv d _ _ ⟨hne, nmVal, hden⟩ hp
  have hroot : 0 < d.bag d.ngPfx := by
    unfold LkDecodeTcStateData.bag
    exact bagAdd_pos_left (bagSingle_pos d.ngPfx)
  exact ⟨hne, nmVal, hp.1 d.ngPfx (.name nmVal) hroot hden⟩

/-- Genuine positive non-trivial per-declaration step witness (checks non-null `rt`/`stRaw`/
`declPtr`, reads live `stRaw->env` and `env->upEnv = 0#64`, and returns `rcOut`, with ZERO
`False` bypass!). -/
@[expose] def nvPosDeclStepSpec (rcOut : BitVec 32) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (rt, _pool, stRaw, declPtr, _check, _hooks, ()) m Q _ =>
    rt ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ declPtr ≠ 0#64 ∧
    ∃ (envRaw : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (envRaw + 48#64) 0#64 ⋆ R) m ∧
      Q (rcOut, ()) m

theorem nvPosDeclStepSpec_mono (rcOut : BitVec 32) : SpecMono (nvPosDeclStepSpec rcOut) :=
  fun _ _ _ _ _ _ ⟨h1, h2, h3, envRaw, R, hm, hq⟩ imp =>
    ⟨h1, h2, h3, envRaw, R, hm, imp _ _ hq⟩

/-- `nvPosDeclStepSpec rcOut` satisfies `SfDeclStepTotalSafe` universally for ANY `rcOut`
(both `0#32` success and non-zero error!), ANY `DeclPre`, `EnvInv`, `TcInv`, `needRoots`,
`rt`/`hooks`/`HookInv`! -/
theorem sfDeclStepTotalSafe_nvPos (rcOut : BitVec 32) {DeclPre : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {needRoots : Bag} {rt hooks : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop} :
    SfDeclStepTotalSafe (nvPosDeclStepSpec rcOut) DeclPre EnvInv TcInv needRoots
      rt hooks HookInv KeepRawHook := by
  intro envRaw stRaw declPtr d st restRoots hBag envData tcData F_frame m
    hrtNe _ hstNe _ _ hEnv hTc _ hden _ hm
  obtain ⟨mE, mT, hu, hd, hE, hT⟩ := sep_iff.mp (by fperm hm :
    (envData.mem st envRaw ⋆ (tcData.mem st stRaw rt 0#64 envRaw ⋆
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
       HookInv st hBag ⋆ F_frame))) m)
  obtain ⟨R1, hUp⟩ := envData.upEnv_zero (R := emp) (by rw [sep_emp]; exact hE)
  obtain ⟨R2, hHdr⟩ := tcData.header hT
  have hmCells : (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ R1 ⋆ R2)) m := by
    have h0 := sep_iff.mpr ⟨mE, mT, hu, hd, hUp, hHdr⟩
    fperm h0
  refine ⟨hrtNe, hstNe, lkDecodeModel.den_ne_zero st _ _ hden, envRaw, _, hmCells,
    st, bagEmpty, hBag, envData, tcData, LkDecodePreservesOn.refl st restRoots _, hEnv, hTc, ?_⟩
  rw [bagAdd_empty_left]; exact hm

/-- Genuine Mode-V positive per-declaration step witness (`[P0-2, P0-3, P2-1]`):
reads `stRaw->env` (`envRaw ≠ 0#64`) and `envRaw->upEnv = 0#64`, verifies quiescent
`hooks->inHook = 0#32 ∧ hooks->wpMode = 1#32`, traverses `hooks->ctx → (blk, cfg) → (pins, np)`
and reads `pins[0].name ≠ 0#64` from `univPinArrayMem pins pes`, and **mutates `blk + 16#64` to
`envRaw ≠ 0#64`** (directly mirroring real `lk_sf_sync_ctx_env`!) before returning `rcOut`! -/
@[expose] def nvPosModeVDeclStepSpec (rcOut : BitVec 32) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (rt, _pool, stRaw, declPtr, _check, hooks, ()) m Q _ =>
    rt ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ declPtr ≠ 0#64 ∧
    ∃ (envRaw ctx blk cfg pins np pin0Nm oldMvEnv : BitVec 64) (R : Mem 64 → Prop),
      envRaw ≠ 0#64 ∧ pins ≠ 0#64 ∧ 1 ≤ np.toNat ∧ pin0Nm ≠ 0#64 ∧
      (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
       cell64 (hooks + 8#64) ctx ⋆ cell (t := i32) (hooks + 16#64) 0#32 ⋆
       cell (t := i32) (hooks + 20#64) 1#32 ⋆
       cell64 ctx blk ⋆ cell64 (ctx + 8#64) cfg ⋆
       cell64 (cfg + 16#64) pins ⋆ cell64 (cfg + 24#64) np ⋆
       cell64 pins pin0Nm ⋆ cell64 (blk + 16#64) oldMvEnv ⋆ R) m ∧
      ∀ m',
        (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
         cell64 (hooks + 8#64) ctx ⋆ cell (t := i32) (hooks + 16#64) 0#32 ⋆
         cell (t := i32) (hooks + 20#64) 1#32 ⋆
         cell64 ctx blk ⋆ cell64 (ctx + 8#64) cfg ⋆
         cell64 (cfg + 16#64) pins ⋆ cell64 (cfg + 24#64) np ⋆
         cell64 pins pin0Nm ⋆ cell64 (blk + 16#64) envRaw ⋆ R) m' →
        Q (rcOut, ()) m'

theorem nvPosModeVDeclStepSpec_mono (rcOut : BitVec 32) : SpecMono (nvPosModeVDeclStepSpec rcOut) :=
  fun _ _ _ _ _ _ ⟨h1, h2, h3, e, c, b, g, p, n, p0, ov, R, h4, h5, h6, h7, hm, hk⟩ imp =>
    ⟨h1, h2, h3, e, c, b, g, p, n, p0, ov, R, h4, h5, h6, h7, hm,
      fun m' hm' => imp _ _ (hk m' hm')⟩

/-- `nvPosModeVDeclStepSpec rcOut` satisfies `SfDeclStepTotalSafe` over non-trivial `nvWfEnvInv`,
`nvWfTcInv`, and Mode-V `lkDecodeModeVBlkInv nvWfTcInv`, actively syncing `mvEnv := envRaw ≠ 0#64`
into `blk + 16#64`! -/
theorem sfDeclStepTotalSafe_nvPosModeV (rcOut : BitVec 32) {DeclPre : LkDecl → Prop}
    {rt blk rsl ev roH pm cw cs pins np pCb pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} :
    SfDeclStepTotalSafe (nvPosModeVDeclStepSpec rcOut) DeclPre nvWfEnvInv nvWfTcInv
      (sfModeVRootsBag rsl ev roH pm cw cs pes) rt (blk + 400#64)
      (lkDecodeModeVBlkInv nvWfTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM)
      (fun q => q = blk ∨ q = pins) := by
  intro envRaw stRaw declPtr d st restRoots hBag envData tcData F_frame m
    hrtNe henvNe hstNe _ _ hEnv hTc _ hden _ hm
  obtain ⟨mE, mRest1, hu1, hd1, hE, hRest1⟩ := sep_iff.mp (by fperm hm :
    (envData.mem st envRaw ⋆ (tcData.mem st stRaw rt 0#64 envRaw ⋆
      (lkDecodeModeVBlkInv nvWfTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM st hBag ⋆
       (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
        F_frame)))) m)
  obtain ⟨mT, mRest2, hu2, hd2, hT, hRest2⟩ := sep_iff.mp hRest1
  obtain ⟨mH, mRest3, hu3, hd3, hH, hRest3⟩ := sep_iff.mp hRest2
  obtain ⟨R1, hUp⟩ := envData.upEnv_zero (R := emp) (by rw [sep_emp]; exact hE)
  obtain ⟨R2, hHdr⟩ := tcData.header (R := emp) (by rw [sep_emp]; exact hT)
  rcases hH with ⟨hnp1, hnpLe, hpinsNe, hpesLen, hMvDen, mvTc, oldMvEnv, hits, hBagEq, hMvInv, hmH⟩
  subst hBagEq
  cases hpes : pes with
  | nil => rw [hpes] at hpesLen; simp at hpesLen; omega
  | cons e0 restPes =>
    have hPin0Ne : e0.1 ≠ 0#64 := by
      have hp0 := hMvDen.2.2.2.2.2.2
      rw [hpes] at hp0
      have hlenMv : 0 < mvM.pins.length := by have := hp0.1; simp at this; omega
      exact (hp0.2 0 (by simp) hlenMv).1
    rw [hpes] at hmH
    obtain ⟨mMvTc, mMidPins, huTc, hdTc, hMvTcMem, hMidPins⟩ := sep_iff.mp (by fperm hmH :
      (mvTc.mem st blk rt 0#64 oldMvEnv ⋆
        (lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits ⋆
         univPinArrayMem pins (e0 :: restPes))) mH)
    obtain ⟨mMid, mPins, huMP, hdMP, hMid, hPins⟩ := sep_iff.mp hMidPins
    rcases hMid with ⟨t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12, ms, rj, hMidMem⟩
    -- Separate `cell64 (blk + 16#64) oldMvEnv` out of `mvTc.mem` cleanly via `Eq` frame
    let mvTcRest : Mem 64 → Prop :=
      cell64 blk rt ⋆ cell64 (blk + 8#64) 0#64 ⋆
      lkNameGenMem (blk + 24#64) mvTc.ngPfx mvTc.ngIdx ⋆
      mvTc.c0.mem st (blk + 40#64) ⋆ mvTc.c1.mem st (blk + 64#64) ⋆
      mvTc.c2.mem st (blk + 88#64) ⋆ mvTc.c3.mem st (blk + 112#64) ⋆
      mvTc.c4.mem st (blk + 136#64) ⋆ mvTc.s0.mem st (blk + 160#64) ⋆
      mvTc.s1.mem st (blk + 184#64) ⋆ cell64 (blk + 208#64) mvTc.envVer
    have hMvTcSplit : (cell64 (blk + 16#64) oldMvEnv ⋆ mvTcRest) mMvTc := by
      unfold LkDecodeTcStateData.mem at hMvTcMem; dsimp only [mvTcRest]; fperm hMvTcMem
    obtain ⟨mCellMv, mMvRest, huMv, hdMv, hCellMv, hMvRest⟩ := sep_iff.mp hMvTcSplit
    -- Build exact frame `R_all` keeping `mE`, `mT`, `mMid`, `mPins`, `mRest3` untouched
    have hMidFlat : (cell64 ((blk + 400#64) + 8#64) (blk + 296#64) ⋆
        cell (t := i32) ((blk + 400#64) + 16#64) 0#32 ⋆
        cell (t := i32) ((blk + 400#64) + 20#64) 1#32 ⋆
        cell64 (blk + 296#64) blk ⋆ cell64 ((blk + 296#64) + 8#64) (blk + 216#64) ⋆
        cell64 ((blk + 216#64) + 16#64) pins ⋆ cell64 ((blk + 216#64) + 24#64) np ⋆
        (lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
         cell64 (blk + 216#64) rsl ⋆ cell64 ((blk + 216#64) + 8#64) ev ⋆
         cell64 ((blk + 296#64) + 16#64) (blk + 248#64) ⋆
         cell64 ((blk + 296#64) + 24#64) roH ⋆ cell64 ((blk + 296#64) + 32#64) pm ⋆
         cell64 ((blk + 296#64) + 40#64) cw ⋆ cell64 ((blk + 296#64) + 48#64) cs ⋆
         cell64 ((blk + 296#64) + 56#64) pExec ⋆ cell64 ((blk + 296#64) + 64#64) u8 ⋆
         cell64 ((blk + 296#64) + 72#64) u9 ⋆ cell64 ((blk + 296#64) + 80#64) u10 ⋆
         cell64 ((blk + 296#64) + 88#64) u11 ⋆ cell64 ((blk + 296#64) + 96#64) u12 ⋆
         cell64 (blk + 400#64) pCb ⋆ cell64 ((blk + 400#64) + 24#64) hits ⋆
         cell64 ((blk + 400#64) + 32#64) ms ⋆ cell64 ((blk + 400#64) + 40#64) rj)) mMid := by
      unfold lkSfHookCfgMem lkSfModeVCtxMem lkAccelHooksMem at hMidMem; fperm hMidMem
    have hPinsFlat : (cell64 pins e0.1 ⋆
        (cell64 (pins + 8#64) e0.2.1 ⋆ cell (t := i32) (pins + 16#64) e0.2.2.1 ⋆
         cell (t := i32) (pins + 20#64) e0.2.2.2.1 ⋆ cell64 (pins + 24#64) e0.2.2.2.2 ⋆
         univPinArrayMem (pins + 32#64) restPes)) mPins := by
      unfold univPinArrayMem univPinEntryMem at hPins; fperm hPins
    -- Recombine exact footprint with `Eq` frames for `mE, mT, mMid, mPins, mMvRest, mRest3`
    have hOuterSplit : (cell64 (blk + 16#64) oldMvEnv ⋆
        (Eq mE ⋆ Eq mT ⋆ Eq mMid ⋆ Eq mPins ⋆ Eq mMvRest ⋆ Eq mRest3)) m := by
      have hH0 : (cell64 (blk + 16#64) oldMvEnv ⋆ (Eq mMvRest ⋆ (Eq mMid ⋆ Eq mPins))) mH :=
        sep_iff.mpr ⟨mMvTc, mMidPins, huTc, hdTc,
          sep_iff.mpr ⟨mCellMv, mMvRest, huMv, hdMv, hCellMv, rfl⟩,
          sep_iff.mpr ⟨mMid, mPins, huMP, hdMP, rfl, rfl⟩⟩ |> fun hx => by fperm hx
      have hAll0 : (Eq mE ⋆ (Eq mT ⋆ ((cell64 (blk + 16#64) oldMvEnv ⋆
          (Eq mMvRest ⋆ (Eq mMid ⋆ Eq mPins))) ⋆ Eq mRest3))) m :=
        sep_iff.mpr ⟨mE, mRest1, hu1, hd1, rfl,
          sep_iff.mpr ⟨mT, mRest2, hu2, hd2, rfl,
            sep_iff.mpr ⟨mH, mRest3, hu3, hd3, hH0, rfl⟩⟩⟩
      fperm hAll0
    obtain ⟨mCell0, mO, huO, hdO, hC0, hO⟩ := sep_iff.mp hOuterSplit
    let C10 : Mem 64 → Prop :=
      cell64 (stRaw + 16#64) envRaw ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
      cell64 ((blk + 400#64) + 8#64) (blk + 296#64) ⋆
      cell (t := i32) ((blk + 400#64) + 16#64) 0#32 ⋆
      cell (t := i32) ((blk + 400#64) + 20#64) 1#32 ⋆
      cell64 (blk + 296#64) blk ⋆ cell64 ((blk + 296#64) + 8#64) (blk + 216#64) ⋆
      cell64 ((blk + 216#64) + 16#64) pins ⋆ cell64 ((blk + 216#64) + 24#64) np ⋆
      cell64 pins e0.1
    have hPreMO : (C10 ⋆
        (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ R1 ⋆ R2 ⋆
         lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
         cell64 (blk + 216#64) rsl ⋆ cell64 ((blk + 216#64) + 8#64) ev ⋆
         cell64 ((blk + 296#64) + 16#64) (blk + 248#64) ⋆
         cell64 ((blk + 296#64) + 24#64) roH ⋆ cell64 ((blk + 296#64) + 32#64) pm ⋆
         cell64 ((blk + 296#64) + 40#64) cw ⋆ cell64 ((blk + 296#64) + 48#64) cs ⋆
         cell64 ((blk + 296#64) + 56#64) pExec ⋆ cell64 ((blk + 296#64) + 64#64) u8 ⋆
         cell64 ((blk + 296#64) + 72#64) u9 ⋆ cell64 ((blk + 296#64) + 80#64) u10 ⋆
         cell64 ((blk + 296#64) + 88#64) u11 ⋆ cell64 ((blk + 296#64) + 96#64) u12 ⋆
         cell64 (blk + 400#64) pCb ⋆ cell64 ((blk + 400#64) + 24#64) hits ⋆
         cell64 ((blk + 400#64) + 32#64) ms ⋆ cell64 ((blk + 400#64) + 40#64) rj ⋆
         cell64 (pins + 8#64) e0.2.1 ⋆ cell (t := i32) (pins + 16#64) e0.2.2.1 ⋆
         cell (t := i32) (pins + 20#64) e0.2.2.2.1 ⋆ cell64 (pins + 24#64) e0.2.2.2.2 ⋆
         univPinArrayMem (pins + 32#64) restPes ⋆ Eq mMvRest ⋆ Eq mRest3)) mO := by
      have t1 := sep_mono (P := Eq mE) (fun _ h => h ▸ hUp) (by fperm hO)
      have t2 := sep_mono (P := Eq mT) (fun _ h => h ▸ hHdr) (by fperm t1)
      have t3 := sep_mono (P := Eq mMid) (fun _ h => h ▸ hMidFlat) (by fperm t2)
      have t4 := sep_mono (P := Eq mPins) (fun _ h => h ▸ hPinsFlat) (by fperm t3)
      dsimp only [C10]; fperm t4
    obtain ⟨mC10, mR10, hu10, hd10, hC10, _⟩ := sep_iff.mp hPreMO
    have hPreMem : (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
        cell64 ((blk + 400#64) + 8#64) (blk + 296#64) ⋆
        cell (t := i32) ((blk + 400#64) + 16#64) 0#32 ⋆
        cell (t := i32) ((blk + 400#64) + 20#64) 1#32 ⋆
        cell64 (blk + 296#64) blk ⋆ cell64 ((blk + 296#64) + 8#64) (blk + 216#64) ⋆
        cell64 ((blk + 216#64) + 16#64) pins ⋆ cell64 ((blk + 216#64) + 24#64) np ⋆
        cell64 pins e0.1 ⋆ cell64 (blk + 16#64) oldMvEnv ⋆ Eq mR10) m := by
      have h0 : (cell64 (blk + 16#64) oldMvEnv ⋆ (C10 ⋆ Eq mR10)) m :=
        sep_iff.mpr ⟨mCell0, mO, huO, hdO, hC0,
          sep_iff.mpr ⟨mC10, mR10, hu10, hd10, hC10, rfl⟩⟩
      dsimp only [C10] at h0; fperm h0
    refine ⟨hrtNe, hstNe, lkDecodeModel.den_ne_zero st _ _ hden,
      envRaw, blk + 296#64, blk, blk + 216#64, pins, np, e0.1, oldMvEnv, Eq mR10,
      henvNe, hpinsNe, hnp1, hPin0Ne, hPreMem, fun m' hm' => ?_⟩
    have hSubSep : ∀ {P Q : Mem 64 → Prop},
        (∀ x y, P x → P y → x = y) → (∀ x y, Q x → Q y → x = y) →
        ∀ x y, (P ⋆ Q) x → (P ⋆ Q) y → x = y := fun hP hQ x y hx hy => by
      obtain ⟨x1, x2, rfl, _, hx1, hx2⟩ := sep_iff.mp hx
      obtain ⟨y1, y2, rfl, _, hy1, hy2⟩ := sep_iff.mp hy
      rw [hP x1 y1 hx1 hy1, hQ x2 y2 hx2 hy2]
    have hSubEq : ∀ {m1 : Mem 64} x y, Eq m1 x → Eq m1 y → x = y :=
      fun _ _ h1 h2 => h1.symm.trans h2
    have hSubC10 : ∀ x y, (C10 ⋆ Eq mR10) x → (C10 ⋆ Eq mR10) y → x = y := by
      dsimp only [C10]
      refine hSubSep (hSubSep (hSubSep (hSubSep (hSubSep (hSubSep (hSubSep (hSubSep
        (hSubSep (hSubSep hSubEq hSubEq) hSubEq) hSubEq) hSubEq) hSubEq) hSubEq) hSubEq)
        hSubEq) hSubEq) hSubEq
    -- Since `(C10 ⋆ Eq mR10)` uniquely determines `mO`, replacing `oldMvEnv` yields `m'` over `mO`!
    obtain ⟨mCell', mO', hu', hd', hC', hO'⟩ := sep_iff.mp (by dsimp only [C10]; fperm hm' :
      (cell64 (blk + 16#64) envRaw ⋆ (C10 ⋆ Eq mR10)) m')
    have hmOEq : mO' = mO := hSubC10 mO' mO hO'
      (sep_iff.mpr ⟨mC10, mR10, hu10, hd10, hC10, rfl⟩)
    subst hmOEq
    have hPostOuter : (cell64 (blk + 16#64) envRaw ⋆
        (Eq mE ⋆ Eq mT ⋆ Eq mMid ⋆ Eq mPins ⋆ Eq mMvRest ⋆ Eq mRest3)) m' :=
      sep_iff.mpr ⟨mCell', mO', hu', hd', hC', hO⟩
    -- Reassemble `mvTc.mem st blk rt 0#64 envRaw` (with synced `mvEnv := envRaw ≠ 0#64`!)
    have hRebuilt : (lkDecodeModel.inv rt st
          (bagAdd bagEmpty (bagAdd envData.bag (bagAdd tcData.bag (bagAdd mvTc.bag restRoots)))) ⋆
        envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
        lkDecodeModeVBlkInv nvWfTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec
          (e0 :: restPes) mvM st mvTc.bag ⋆ F_frame) m' := by
      rw [bagAdd_empty_left]
      have s1 := sep_mono (P := Eq mE) (fun _ h => h ▸ hE) (by fperm hPostOuter)
      have s2 := sep_mono (P := Eq mT) (fun _ h => h ▸ hT) (by fperm s1)
      have s3 := sep_mono (P := Eq mRest3) (fun _ h => h ▸ hRest3) (by fperm s2)
      have s4 := sep_mono (P := Eq mMvRest) (fun _ h => h ▸ hMvRest) (by fperm s3)
      have s5 := sep_mono (P := Eq mMid)
        (P' := lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits)
        (fun _ h => h ▸ ⟨t0, t1, t2, t3, t4, t5, t6, u8, u9,
          u10, u11, u12, ms, rj, hMidMem⟩) (by fperm s4)
      have s6 := sep_mono (P := Eq mPins) (fun _ h => h ▸ hPins) (by fperm s5)
      have s7 := sep_mono (P := cell64 (blk + 16#64) envRaw ⋆ mvTcRest)
        (P' := mvTc.mem st blk rt 0#64 envRaw)
        (fun _ hx => by unfold LkDecodeTcStateData.mem; dsimp only [mvTcRest] at hx; fperm hx)
        (by fperm s6)
      have s8 := sep_mono
        (P := mvTc.mem st blk rt 0#64 envRaw ⋆
          lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits ⋆
          univPinArrayMem pins (e0 :: restPes))
        (P' := lkDecodeModeVBlkInv nvWfTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec
          (e0 :: restPes) mvM st mvTc.bag)
        (fun _ hx => ⟨hnp1, hnpLe, hpinsNe, hpes ▸ hpesLen, hpes ▸ hMvDen, mvTc, envRaw, hits, rfl,
          hMvInv, hx⟩) (by fperm s7)
      fperm s8
    exact ⟨st, bagEmpty, mvTc.bag, envData, tcData, LkDecodePreservesOn.refl st restRoots _,
      hEnv, hTc, hRebuilt⟩

private theorem arenaMatchesInputs_one_all (p0 : BitVec 64) (b0 : List UInt8) :
    ArenaMatchesInputs [(p0, b0)] #[b0] :=
  ⟨rfl, fun i hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl⟩

private theorem arenaMatchesInputs_two_all (p0 p1 : BitVec 64) (b0 b1 : List UInt8) :
    ArenaMatchesInputs [(p0, b0), (p1, b1)] #[b0, b1] :=
  ⟨rfl, fun i hi => by
    rcases i with _ | _ | n
    · rfl
    · rfl
    · simp at hi; omega⟩

private theorem arenaMatchesScratch_plain_all (slabPtr : BitVec 64) (sl : Nat) :
    ArenaMatchesScratch [(slabPtr, List.replicate sl 0)] (lkSfArenaAbi sl).scratch :=
  ⟨rfl, fun j hj => by
    have hj0 : j = 0 := by simp [lkSfArenaAbi, NativeAbi.ofArgs] at hj; omega
    subst hj0; rfl⟩

private theorem arenaMatchesScratch_modeV_all (slabPtr hitsPtr : BitVec 64) (sl : Nat) :
    ArenaMatchesScratch [(slabPtr, List.replicate sl 0), (hitsPtr, List.replicate 8 0)]
      (lkSfArenaAbiModeV sl).scratch :=
  ⟨rfl, fun j hj => by
    rcases j with _ | _ | n
    · rfl
    · rfl
    · simp [lkSfArenaAbiModeV, NativeAbi.ofArgs] at hj; omega⟩

private theorem nativeArgs_plain_eq_all (filePtr slabPtr : BitVec 64) (bs : List UInt8)
    (sl : Nat) :
    nativeArgs [(filePtr, bs)] [(slabPtr, List.replicate sl 0)]
      (lkSfArenaAbi sl).args.toList =
      (slabPtr, BitVec.ofNat 64 sl, filePtr, BitVec.ofNat 64 bs.length, 0#64, 0#64, ()) := by
  simp [nativeArgs, evalNativeArg, lkSfArenaAbi, NativeAbi.ofArgs, List.length_replicate]; rfl

/-- **Concrete Positive Non-Vacuity Witness #1 (Plain Mode on `#[FullWpPlain.sfStreamDefP0]`):**
directly instantiates `lkSfPlainArenaSpec_univ_total_safe` on the concrete finite `Mem 64`
`nvPlainArenaMem FullWpPlain.sfStreamDefP0` (1 non-empty `defnDecl`, `sfUnivPlainArenaDom = true`)
with genuine positive `nvPosDeclStepSpec 0#32`! -/
theorem nv_defP0_plain_arena_total_safe_concrete_mem :
    let ins : NativeInputs := #[FullWpPlain.sfStreamDefP0]
    let inBufs : List (BitVec 64 × List UInt8) := [(0x140000#64, FullWpPlain.sfStreamDefP0)]
    let scrBufs : List (BitVec 64 × List UInt8) := [(0x100000#64, List.replicate sfSlabLen 0)]
    let m0 := nvPlainArenaMem FullWpPlain.sfStreamDefP0
    sfUnivPlainArenaDom ins = true ∧
    sfDecodeFilePure FullWpPlain.sfStreamDefP0 = some [defP0Decl] ∧
    (arenaMem inBufs ⋆ arenaMem scrBufs) m0 ∧
    lkSfPlainArenaSpec lkTcStateDestroyExtSpec (nvPosDeclStepSpec 0#32)
      (nativeArgs inBufs scrBufs (lkSfArenaAbi sfSlabLen).args.toList) m0
      (fun _ _ => True) (fun _ _ _ _ => False) := by
  have hDom : sfUnivPlainArenaDom #[FullWpPlain.sfStreamDefP0] = true :=
    sfUnivPlainArenaDom_of_len (by decide)
  have hDec : sfDecodeFilePure FullWpPlain.sfStreamDefP0 = some [defP0Decl] :=
    sfDecodeFilePure_defP0
  have hDefLen : FullWpPlain.sfStreamDefP0.length = 71 := by decide
  have hmArena : (arenaMem [(0x140000#64, FullWpPlain.sfStreamDefP0)] ⋆
      arenaMem [(0x100000#64, List.replicate sfSlabLen 0)])
      (nvPlainArenaMem FullWpPlain.sfStreamDefP0) := by
    have hsp := Mem.At_append_sep (List.replicate sfSlabLen (0 : UInt8))
      FullWpPlain.sfStreamDefP0 0x100000#64 (by rw [List.length_replicate, hDefLen]; decide)
    rw [List.length_replicate,
      show (0x100000#64 : BitVec 64) + BitVec.ofNat 64 sfSlabLen = 0x140000#64 by decide] at hsp
    have h0 : (Eq ((List.replicate sfSlabLen 0).At 0x100000#64) ⋆
        Eq (FullWpPlain.sfStreamDefP0.At 0x140000#64))
        (nvPlainArenaMem FullWpPlain.sfStreamDefP0) := by
      unfold nvPlainArenaMem; exact hsp ▸ rfl
    dsimp only [arenaMem]; rw [sep_emp, sep_emp]; fperm h0
  refine ⟨hDom, hDec, hmArena, ?_⟩
  rw [nativeArgs_plain_eq_all]
  have hSplit := nvPlainArenaMem_split (bs := FullWpPlain.sfStreamDefP0) (by rw [hDefLen]; decide)
  have hm0 : (bytes 0x140000#64 FullWpPlain.sfStreamDefP0 ⋆
      region 0x100000#64 (BitVec.ofNat 64 sfSlabLen).toNat ⋆
      (if (0#64 : BitVec 64) = 0#64 then emp
       else fun m => ∃ old : BitVec 64, cell64 0#64 old m) ⋆ emp)
      (nvPlainArenaMem FullWpPlain.sfStreamDefP0) := by
    rw [show (BitVec.ofNat 64 sfSlabLen).toNat = sfSlabLen by decide, ite_eq_left rfl,
      sep_emp, sep_emp]
    fperm hSplit
  exact lkSfPlainArenaSpec_univ_total_safe (DeclPre := fun _ => True)
    (EnvInv := nvWfEnvInv) (TcInv := nvWfTcInv)
    (nvPosDeclStepSpec_mono 0#32) (by decide) (by rw [hDefLen]; decide)
    (fun _ _ _ _ => trivial) (fun st envRaw _ => nvWfEnvInv_empty st envRaw)
    (fun st stRaw envRaw nm _ _ hNm => nvWfTcInv_init st stRaw envRaw nm _ hNm)
    (sfDeclStepTotalSafe_nvPos 0#32) hm0 (fun _ _ _ _ => trivial)

private theorem bs_kissat_length_ge_20 : 20 ≤ bs_kissat.length := by
  have h := sfDecodeFilePure_bs_kissat.1
  unfold sfDecodeFilePure at h
  by_cases hlt : bs_kissat.length < sfHdrSize
  · rw [ite_eq_left hlt] at h; cases h
  · unfold sfHdrSize at hlt; omega

private theorem bs_kissat_bad_hdr_length_eq : bs_kissat_bad_hdr.length = bs_kissat.length := by
  have hge := bs_kissat_length_ge_20
  unfold bs_kissat_bad_hdr
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop]
  omega

/-- **Concrete Positive Non-Vacuity Witness #2 (Mode-V on `#[bs_kissat, mv_kissat]`):**
directly instantiates `lkSfModeVArenaSpec_univ_total_safe_domSafe` on the real 10-declaration
Kissat witness `#[bs_kissat, mv_kissat]` (`sfUnivModeVArenaDomSafe = true`) with non-trivial
`nvWfEnvInv`, `nvWfTcInv`, and genuine Mode-V syncing `nvPosModeVDeclStepSpec 0#32` (actively
writing `mvEnv := envRaw ≠ 0#64` into `blk + 16#64` and reading `pins[0].name ≠ 0#64`)! -/
theorem nv_kissat_modeV_arena_total_safe_concrete_mem (ro : RoState) {pCb pExec : BitVec 64}
    (hCb : ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec) :
    let ins : NativeInputs := #[bs_kissat, mv_kissat]
    let mvAddr : BitVec 64 := 0x140008#64 + BitVec.ofNat 64 bs_kissat.length
    let inBufs : List (BitVec 64 × List UInt8) := [(0x140008#64, bs_kissat), (mvAddr, mv_kissat)]
    let scrBufs : List (BitVec 64 × List UInt8) :=
      [(0x100000#64, List.replicate sfSlabLen 0), (0x140000#64, List.replicate 8 0)]
    let m0 := nvModeVArenaMem bs_kissat mv_kissat
    sfUnivModeVArenaDomSafe ins = true ∧
    sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧
    bs_kissat_decls.length = 10 ∧
    (arenaMem inBufs ⋆ arenaMem scrBufs) m0 ∧
    lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec (nvPosModeVDeclStepSpec 0#32)
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
        (cell64 0x140000#64 hits ⋆ Rh) m')
      (fun _ _ _ _ => False) := by
  have hFits := bs_kissat_mv_kissat_arena_fits
  have hSumLt : sfSlabLen + 8 + bs_kissat.length + mv_kissat.length ≤ 2 ^ 64 := by
    generalize bs_kissat.length = n1 at hFits ⊢
    generalize mv_kissat.length = n2 at hFits ⊢
    unfold sfSlabLen maxNativeArenaBytes at hFits; unfold sfSlabLen; omega
  have hBsLt : bs_kissat.length < 2 ^ 40 := by
    generalize bs_kissat.length = n1 at hFits ⊢
    generalize mv_kissat.length = n2 at hFits
    unfold sfSlabLen maxNativeArenaBytes at hFits; omega
  have hMvLt : mv_kissat.length < 2 ^ 40 := by
    generalize bs_kissat.length = n1 at hFits
    generalize mv_kissat.length = n2 at hFits ⊢
    unfold sfSlabLen maxNativeArenaBytes at hFits; omega
  let mvAddr : BitVec 64 := 0x140008#64 + BitVec.ofNat 64 bs_kissat.length
  have hMvAddrTn : mvAddr.toNat = 0x140008 + bs_kissat.length := by
    dsimp only [mvAddr]
    generalize bs_kissat.length = n1 at hBsLt ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hMvAddrNe : mvAddr ≠ 0#64 := fun hz => by
    have h := congrArg BitVec.toNat hz; rw [hMvAddrTn] at h
    exact absurd h (by simp only [BitVec.toNat_zero]; omega)
  have hmArena : (arenaMem [(0x140008#64, bs_kissat), (mvAddr, mv_kissat)] ⋆
      arenaMem [(0x100000#64, List.replicate sfSlabLen 0), (0x140000#64, List.replicate 8 0)])
      (nvModeVArenaMem bs_kissat mv_kissat) := by
    have h1 := Mem.At_append_sep (List.replicate sfSlabLen (0 : UInt8) ++ List.replicate 8 0 ++
        bs_kissat) mv_kissat 0x100000#64
      (by simp only [List.length_append, List.length_replicate]; omega)
    have h2 := Mem.At_append_sep (List.replicate sfSlabLen (0 : UInt8) ++ List.replicate 8 0)
      bs_kissat 0x100000#64 (by simp only [List.length_append, List.length_replicate]; omega)
    have h3 := Mem.At_append_sep (List.replicate sfSlabLen (0 : UInt8)) (List.replicate 8 0)
      0x100000#64 (by simp only [List.length_replicate]; omega)
    simp only [List.length_append, List.length_replicate] at h1 h2 h3
    have ha1 : (0x100000#64 : BitVec 64) + BitVec.ofNat 64 sfSlabLen = 0x140000#64 := by decide
    have ha2 : (0x100000#64 : BitVec 64) + BitVec.ofNat 64 (sfSlabLen + 8) = 0x140008#64 := by
      decide
    have ha3 : (0x100000#64 : BitVec 64) + BitVec.ofNat 64 (sfSlabLen + 8 + bs_kissat.length) =
        mvAddr := by dsimp only [mvAddr]; rw [BitVec.ofNat_add, ← BitVec.add_assoc, ha2]
    rw [ha1] at h3; rw [ha2] at h2; rw [ha3] at h1
    have h0 : (((Eq ((List.replicate sfSlabLen 0).At 0x100000#64) ⋆
        Eq ((List.replicate 8 0).At 0x140000#64)) ⋆ Eq (bs_kissat.At 0x140008#64)) ⋆
        Eq (mv_kissat.At mvAddr)) (nvModeVArenaMem bs_kissat mv_kissat) := by
      unfold nvModeVArenaMem; rw [← h3, ← h2, ← h1]
    dsimp only [arenaMem]; rw [sep_emp, sep_emp]; fperm h0
  have hDom : sfUnivModeVArenaDomSafe #[bs_kissat, mv_kissat] = true :=
    sfUnivModeVArenaDomSafe_bs_mv_kissat
  refine ⟨hDom, sfDecodeFilePure_bs_kissat.1, sfDecodeFilePure_bs_kissat.2.2, hmArena,
    lkSfModeVArenaSpec_univ_total_safe_domSafe (EnvInv := nvWfEnvInv) (TcInv := nvWfTcInv)
      (MvTcInv := nvWfTcInv) (nvPosModeVDeclStepSpec_mono 0#32) hDom
      (arenaMatchesInputs_two_all 0x140008#64 mvAddr bs_kissat mv_kissat)
      (arenaMatchesScratch_modeV_all 0x100000#64 0x140000#64 sfSlabLen)
      (fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb2
        · dsimp only; rw [show (0x140008#64 : BitVec 64).toNat = 0x140008 from rfl]; omega
        · rcases List.mem_singleton.mp hb2 with rfl
          dsimp only; rw [hMvAddrTn]; omega)
      hmArena (by simp only [List.getElem!_cons_zero]; decide)
      (fun _ => hCb) (fun _ => hEx) (fun _ _ _ _ => trivial)
      (fun st envRaw _ => nvWfEnvInv_empty st envRaw)
      (fun st stRaw envRaw nm _ _ hNm => nvWfTcInv_init st stRaw envRaw nm _ hNm)
      (fun _ st blk nm _ hNm => nvWfTcInv_init st blk 0#64 nm 0#64 hNm)
      (fun _ blk _ => nvWfTcInv_mvLocal _ blk)
      (fun h0 => absurd (by simpa using h0) hMvAddrNe)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sfDeclStepTotalSafe_nvPosModeV 0#32)⟩

/-- **Concrete Adversarial Witness #3 (Mode-V on Malformed `#[bs_kissat_bad_hdr, mv_kissat]`):**
proves `sfUnivModeVArenaDomSafe #[bs_kissat_bad_hdr, mv_kissat] = true` and directly discharges
`lkSfModeVArenaSpec` even with `S_decl := fun _ _ _ _ => False` (showing malformed streams safely
fail closed in Stage 2 decode and tear down cleanly without EVER entering the decl loop!). -/
theorem nv_bad_hdr_modeV_arena_total_safe_concrete_mem (ro : RoState) {pCb pExec : BitVec 64}
    (hCb : ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec) :
    let ins : NativeInputs := #[bs_kissat_bad_hdr, mv_kissat]
    let mvAddr : BitVec 64 := 0x140008#64 + BitVec.ofNat 64 bs_kissat_bad_hdr.length
    let inBufs : List (BitVec 64 × List UInt8) :=
      [(0x140008#64, bs_kissat_bad_hdr), (mvAddr, mv_kissat)]
    let scrBufs : List (BitVec 64 × List UInt8) :=
      [(0x100000#64, List.replicate sfSlabLen 0), (0x140000#64, List.replicate 8 0)]
    let m0 := nvModeVArenaMem bs_kissat_bad_hdr mv_kissat
    sfUnivModeVArenaDomSafe ins = true ∧
    sfDecodeFilePure bs_kissat_bad_hdr = none ∧
    (arenaMem inBufs ⋆ arenaMem scrBufs) m0 ∧
    lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec (fun _ _ _ _ => False)
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun _ m' => ∃ (hits : BitVec 64) (Rh : Mem 64 → Prop),
        (cell64 0x140000#64 hits ⋆ Rh) m')
      (fun _ _ _ _ => False) := by
  have hFits : bs_kissat_bad_hdr.length + mv_kissat.length + sfSlabLen + 8 ≤
      maxNativeArenaBytes := by
    rw [bs_kissat_bad_hdr_length_eq]; exact bs_kissat_mv_kissat_arena_fits
  have hDom : sfUnivModeVArenaDomSafe #[bs_kissat_bad_hdr, mv_kissat] = true :=
    sfUnivModeVArenaDomSafe_of_lens_and_safe hFits sfModeVBlobHeaderSafe_mv_kissat
  have hSumLt : sfSlabLen + 8 + bs_kissat_bad_hdr.length + mv_kissat.length ≤ 2 ^ 64 := by
    generalize bs_kissat_bad_hdr.length = n1 at hFits ⊢
    generalize mv_kissat.length = n2 at hFits ⊢
    unfold sfSlabLen maxNativeArenaBytes at hFits; unfold sfSlabLen; omega
  have hBsLt : bs_kissat_bad_hdr.length < 2 ^ 40 := by
    generalize bs_kissat_bad_hdr.length = n1 at hFits ⊢
    generalize mv_kissat.length = n2 at hFits
    unfold sfSlabLen maxNativeArenaBytes at hFits; omega
  have hMvLt : mv_kissat.length < 2 ^ 40 := by
    generalize bs_kissat_bad_hdr.length = n1 at hFits
    generalize mv_kissat.length = n2 at hFits ⊢
    unfold sfSlabLen maxNativeArenaBytes at hFits; omega
  let mvAddr : BitVec 64 := 0x140008#64 + BitVec.ofNat 64 bs_kissat_bad_hdr.length
  have hMvAddrTn : mvAddr.toNat = 0x140008 + bs_kissat_bad_hdr.length := by
    dsimp only [mvAddr]
    generalize bs_kissat_bad_hdr.length = n1 at hBsLt ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hmArena : (arenaMem [(0x140008#64, bs_kissat_bad_hdr), (mvAddr, mv_kissat)] ⋆
      arenaMem [(0x100000#64, List.replicate sfSlabLen 0), (0x140000#64, List.replicate 8 0)])
      (nvModeVArenaMem bs_kissat_bad_hdr mv_kissat) := by
    have h1 := Mem.At_append_sep (List.replicate sfSlabLen (0 : UInt8) ++ List.replicate 8 0 ++
        bs_kissat_bad_hdr) mv_kissat 0x100000#64
      (by simp only [List.length_append, List.length_replicate]; omega)
    have h2 := Mem.At_append_sep (List.replicate sfSlabLen (0 : UInt8) ++ List.replicate 8 0)
      bs_kissat_bad_hdr 0x100000#64
      (by simp only [List.length_append, List.length_replicate]; omega)
    have h3 := Mem.At_append_sep (List.replicate sfSlabLen (0 : UInt8)) (List.replicate 8 0)
      0x100000#64 (by simp only [List.length_replicate]; omega)
    simp only [List.length_append, List.length_replicate] at h1 h2 h3
    have ha1 : (0x100000#64 : BitVec 64) + BitVec.ofNat 64 sfSlabLen = 0x140000#64 := by decide
    have ha2 : (0x100000#64 : BitVec 64) + BitVec.ofNat 64 (sfSlabLen + 8) = 0x140008#64 := by
      decide
    have ha3 : (0x100000#64 : BitVec 64) +
        BitVec.ofNat 64 (sfSlabLen + 8 + bs_kissat_bad_hdr.length) = mvAddr := by
      dsimp only [mvAddr]; rw [BitVec.ofNat_add, ← BitVec.add_assoc, ha2]
    rw [ha1] at h3; rw [ha2] at h2; rw [ha3] at h1
    have h0 : (((Eq ((List.replicate sfSlabLen 0).At 0x100000#64) ⋆
        Eq ((List.replicate 8 0).At 0x140000#64)) ⋆ Eq (bs_kissat_bad_hdr.At 0x140008#64)) ⋆
        Eq (mv_kissat.At mvAddr)) (nvModeVArenaMem bs_kissat_bad_hdr mv_kissat) := by
      unfold nvModeVArenaMem; rw [← h3, ← h2, ← h1]
    dsimp only [arenaMem]; rw [sep_emp, sep_emp]; fperm h0
  refine ⟨hDom, sfDecodeFilePure_bs_kissat_bad_hdr, hmArena,
    lkSfModeVArenaSpec_univ_total_safe_domSafe (DeclPre := fun _ => False)
      (EnvInv := nvWfEnvInv) (TcInv := nvWfTcInv) (MvTcInv := nvWfTcInv)
      (fun _ _ _ _ _ _ h _ => False.elim h) hDom
      (arenaMatchesInputs_two_all 0x140008#64 mvAddr bs_kissat_bad_hdr mv_kissat)
      (arenaMatchesScratch_modeV_all 0x100000#64 0x140000#64 sfSlabLen)
      (fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb2
        · dsimp only; rw [show (0x140008#64 : BitVec 64).toNat = 0x140008 from rfl]; omega
        · rcases List.mem_singleton.mp hb2 with rfl
          dsimp only; rw [hMvAddrTn]; omega)
      hmArena (by simp only [List.getElem!_cons_zero]; decide) (fun _ => hCb) (fun _ => hEx)
      (fun ds hd => by
        have hd' : sfDecodeFilePure bs_kissat_bad_hdr = some ds := by
          simpa using hd
        rw [sfDecodeFilePure_bs_kissat_bad_hdr] at hd'; cases hd')
      (fun st envRaw _ => nvWfEnvInv_empty st envRaw)
      (fun st stRaw envRaw nm _ _ hNm => nvWfTcInv_init st stRaw envRaw nm _ hNm)
      (fun _ st blk nm _ hNm => nvWfTcInv_init st blk 0#64 nm 0#64 hNm)
      (fun _ blk _ => nvWfTcInv_mvLocal _ blk)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF => False.elim hF)
      (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF
          exact False.elim hF)⟩

end

/-! ## 4. Direct `#assert_std3` Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkSfPlainArenaSpec_univ_total_safe
#assert_std3 lkSfPlainArenaSpec_univ_total_safe_dom
#assert_std3 lkSfModeVArenaSpec_univ_total_safe
#assert_std3 lkSfModeVArenaSpec_univ_total_safe_dom
#assert_std3 lkSfModeVArenaSpec_univ_total_safe_domSafe
#assert_std3 lk_sf_check_arena_native_nullFile_wp
#assert_std3 lk_sf_check_arena_native_plain_hbody_castB_total
#assert_std3 lk_sf_check_arena_native_modeV_hbody_castB_total
#assert_std3 lk_sf_check_arena_native_modeV_hbody_castB_total_domSafe
#assert_std3 nvWfEnvInv
#assert_std3 nvWfEnvInv_empty
#assert_std3 nvWfTcInv
#assert_std3 nvWfTcInv_init
#assert_std3 nvWfTcInv_mvLocal
#assert_std3 nvPosDeclStepSpec
#assert_std3 nvPosDeclStepSpec_mono
#assert_std3 sfDeclStepTotalSafe_nvPos
#assert_std3 nvPosModeVDeclStepSpec
#assert_std3 nvPosModeVDeclStepSpec_mono
#assert_std3 sfDeclStepTotalSafe_nvPosModeV
#assert_std3 nv_defP0_plain_arena_total_safe_concrete_mem
#assert_std3 nv_kissat_modeV_arena_total_safe_concrete_mem
#assert_std3 nv_bad_hdr_modeV_arena_total_safe_concrete_mem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpAll
