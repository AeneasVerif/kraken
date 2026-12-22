/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpTopBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
public import LeanQbe.T.Native.ByteSemRoCommon
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.StepSimp
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Single-File Driver — Top-Level Total Safety, Universal Soundness & `ArenaSpecLiftNoWrap`
(`SingleFile/UnivV2DriverWpTop`)

`0` ISA imports, `framecalc.check true`, `autoImplicit false`, `XPost := False`, `#assert_std3`,
`0` `sorry`/`axiom`/`unsafe`/`maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev`:
1. Framed-RO disjointness specs (`lkSfV2RoDisjSpec`) + `T.FnSpec` → `T.FnSpecRo` lifters.
2. Compiled QBE WPs (`Func.wpRoInd`) for `lk_sf_v2_run_arena_decoded`,
   `lk_sf_v2_check_arena_native`, and `lk_sf_v2_check_single_file_std3`.
3. Full-freeing (`ZERO SfTcStateFrameOk`, policy-free) total memory safety + universal `CastB`
   soundness for `lk_sf_v2_check_file_from_empty`, `lk_sf_v2_check_file_mode_v_with_jit` (keeping
   explicit `jit_exec_fn` slot), `lk_sf_v2_check_arena_native`, and TRUE 1-input
   `lk_sf_v2_check_single_file_std3` reading baked-in `.rodata` `mv_kissat`.
4. Exact 5-arg 1-input `NativeAbi` (`lkSfV2SingleFileStd3Abi`) and `ArenaSpecLiftNoWrap` matching
   `byteSemRoRel8M`'s `x64_spec_byteSemRoRel8M_of_roBuild` (`[i64, i64, i64, i64, i64] → [i64]`,
   writing `hits` to `out_hits_ptr`).
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpTop

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.StepSimp
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.DeclCicBridge Env.AddDeclProofs Env.QuotProofs
open TypeChecker.Spec
open TypeChecker.EngineWpState hiding SpecMono lkCps lkCps_mono wp_call_m
open Spec Spec.Model Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 Wp Wp2 FullWpBadHdr FullWpPlain FullWpDecode FullWpL1Check
open KissatWitness NativeBinCb NativeBinSpec NativeBinWpCore NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp6
open UnivDecodeHelpersWp7 UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivAddIndTotalSafeBase UnivAddDeclIndWpBase UnivAddDeclIndWp UnivAddDeclOwned
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivSingleFileTcBase UnivSingleFileDeclLoop
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop UnivV2DriverWpModeV
open UnivV2DriverWpTopBase
open scoped LeanQbe.T.FC

set_option framecalc.check true
set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2DriverWpTop leaked arch imports: {arch.toList}"


/-! ## 0. Compact Private Helpers -/

private theorem v2t_ab_off_ne {ab : BitVec 64} {abCap off : Nat}
    (hge : 88 ≤ abCap) (hnw : ab.toNat + abCap < 2 ^ 64) (hpos : 0 < off) (hlt : off < 88) :
    ab + BitVec.ofNat 64 off ≠ 0#64 := fun h0 => by
  have h1 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h1; change ab.toNat + off = 0 at h1; omega


private theorem v2t_bagOfNzList_pos {xs : List (BitVec 64)} {q : BitVec 64}
    (hm : q ∈ xs) (hne : q ≠ 0#64) : 0 < bagOfNzList xs q := by
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with rfl | htl
    · simp only [bagOfNzList, bagAdd, ite_eq_right hne, bagSingle, ite_true]; omega
    · by_cases hx : x = 0#64
      · simp only [bagOfNzList, hx, ite_true]; exact ih htl
      · simp only [bagOfNzList, hx, ite_false, bagAdd]; have := ih htl; omega

private theorem v2t_decodeInv_to_declsArr {rt declsPtr : BitVec 64} {st : DecodeSt}
    {roots : Bag} {dPtrs : List (BitVec 64)} {ds : List LkDecl} {tokD : Option Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdLen : dPtrs.length = ds.length) (hmax : ds.length ≤ 65536)
    (hDen : ∀ (i : Nat) (hi : i < ds.length),
      lkDecodeModel.denDecl st (dPtrs[i]'(hdLen ▸ hi)) (ds[i]'hi))
    (hm : (lkDecodeModel.inv rt st roots ⋆ optRawArray64 lkDecodeModel st declsPtr dPtrs tokD ⋆
      R) m) :
    SfDeclsLiveIn dPtrs ds st.1 ∧
    ∃ F : Mem 64 → Prop, (LkLiveHeapInvCore rt st.1 ⋆ SfDeclsArrayMem declsPtr 0 dPtrs ⋆ F) m := by
  refine ⟨⟨hdLen, fun j p d hpj hdj => by
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hdj
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hpj; exact (hDen j hj).2⟩, ?_⟩
  obtain ⟨mA, mB, hu, hd, hinv, hmB⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModel.inv rt st roots ⋆ (optRawArray64 lkDecodeModel st declsPtr dPtrs tokD ⋆ R)) m)
  obtain ⟨Fds, hcore⟩ := lkDecodeInv_to_liveHeapInvCore hinv
  obtain ⟨Popt, hmArr, _⟩ := optRawArray64_to_array64 (by
    have h1 := sep_iff.mpr ⟨mA, mB, hu, hd, hcore, hmB⟩
    fperm h1 : (optRawArray64 lkDecodeModel st declsPtr dPtrs tokD ⋆
      (LkLiveHeapInvCore rt st.1 ⋆ Fds ⋆ R)) m)
  have t := sep_mono (P := array64 declsPtr dPtrs) (P' := SfDeclsArrayMem declsPtr 0 dPtrs)
    (fun _ ha => ⟨by omega, by simpa using ha⟩) (by fperm hmArr)
  exact ⟨Popt ⋆ Fds ⋆ R, by fperm t⟩


private theorem v2t_tblPtr_mono (ro : RoState) : SpecMono (lkSfV2NativeBinTablePtrRoSpec ro) := by
  rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, hp, hq⟩ hQ; exact ⟨p, hp, hQ _ _ hq⟩

private theorem v2t_tblCnt_mono (ro : RoState) : SpecMono (lkSfV2NativeBinTableCountRoSpec ro) := by
  rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, n, hp, hld, hq⟩ hQ; exact ⟨p, n, hp, hld, hQ _ _ hq⟩


public section

private theorem v2t_arena_plain_cont
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]} {DeclPre : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {slabPtr filePtr ab declsPtr outHits : BitVec 64} {abCap : Nat}
    {bs : List UInt8} {declsM : List LkDecl} {dPtrs : List (BitVec 64)} {tokD : Option Nat}
    {st5 : DecodeSt} {ex5 : Bag} {R_mv F_init : Mem 64 → Prop} {m5 : Mem 64} {Q : Post [i64]}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hslabNe : slabPtr ≠ 0#64) (habNe : ab ≠ 0#64) (hge88 : 88 ≤ abCap)
    (hnwAb : ab.toNat + abCap < 2 ^ 64) (hPure : sfDecodeFilePure bs = some declsM)
    (hdLen : dPtrs.length = declsM.length) (hmax : declsM.length ≤ 65536)
    (hden5 : ∀ (i : Nat) (hi : i < declsM.length),
      lkDecodeModel.denDecl st5 (dPtrs[i]'(hdLen ▸ hi)) (declsM[i]'hi))
    (habLive5 : lkDecodeModel.rawLive st5 ab 88 abCap)
    (hBsPre : ∀ d ∈ declsM, DeclPre d)
    (hEnvI : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcI : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64), stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hStepSafe : SfDeclStepTotalSafe S_declIn DeclPre EnvInv TcInv bagEmpty slabPtr 0#64
      sfPlainHookInv (fun _ => False))
    (hStepSound : ∀ envRaw stRaw : BitVec 64,
      lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hm5 : (lkDecodeModel.inv slabPtr st5 (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)) ⋆
      optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
      cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
      FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆
      (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init) m5)
    (hQ : ∀ (rc64 hits : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop),
      ((if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_init ⋆ Rh) m' → Q (rc64, ()) m') :
    lkCps (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
      lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
        lkTcStateInitExtSpec lkTcStateDestroyExtSpec S_declOut))
      (slabPtr, 0#64, declsPtr, BitVec.ofNat 64 declsM.length, 0#64, ())
      (fun (rc, ()) mA =>
        lkCps (univFreeModeVSpecSpec lkDecodeModel) (slabPtr, ab + 16#64, ()) (fun () mB =>
          ∃ d5 n5 Rd5, (cell64 ab d5 ⋆ cell64 (ab + 8#64) n5 ⋆ Rd5) mB ∧
            lkCps (univFreeObjArraySpec lkDecodeModel) (slabPtr, d5, n5, ()) (fun () mC =>
              lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mD =>
                ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mD ∧
                  lkCps lkRtDestroySpec (slabPtr, ()) (fun () mE =>
                    (Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc.setWidth 64, ())
                      mE) ∧
                    ((if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc.setWidth 64) =
                      0#64 → ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧
                        SfStreamSoundCastB8)) mD) mC) mB) mA) m5 := by
  let rts5 := bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)
  let F_keep0 := (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init
  let mvZero := FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
    0#32 0#32
  obtain ⟨hLive5, _, hArr5⟩ := v2t_decodeInv_to_declsArr hdLen hmax hden5 (by fperm hm5)
  have hSafeP := lkSfCheckFileFromEmptySpec_univ_total_safe (EnvInv := EnvInv) (TcInv := TcInv)
    (needRoots := bagEmpty) (hBag := bagEmpty) (HookInv := sfPlainHookInv)
    (KeepRawHook := fun _ => False)
    (F_outer := bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
      cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ mvZero ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0)
    hInM (sfPlainHookInv_local rts5) (fun _ _ _ _ _ h => False.elim h) hslabNe hEnvI hTcI
    (fun _ h => by simp [bagEmpty] at h) hStepSafe hdLen hmax
    (fun d hd => ⟨(sfDecodeFilePure_supported hPure).2 d hd, hBsPre d hd⟩)
    (fun i hi => ⟨hden5 i hi, by
      dsimp only [rts5, bagAdd]
      have h1 := v2t_bagOfNzList_pos (List.getElem_mem (hdLen ▸ hi)) (hden5 i hi).1; omega⟩)
    (by have hb : bagAdd bagEmpty rts5 = rts5 := bagAdd_empty_left rts5
        rw [hb]
        have hm5' : (emp ⋆ (lkDecodeModel.inv slabPtr st5 rts5 ⋆
            optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
            (bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
              cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ mvZero ⋆
              lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0))) m5 := by
          dsimp only [rts5, mvZero, F_keep0] at hm5 ⊢; fperm hm5
        have hm5'' := sep_mono (P' := sfPlainHookInv st5 bagEmpty) (fun _ he => ⟨rfl, he⟩) hm5'
        fperm hm5'')
    (Q := fun (_, ()) mF => ∃ (stF : DecodeSt) (exF : Bag), lkDecodeModel.rawLive stF ab 88 abCap ∧
      (lkDecodeModel.inv slabPtr stF (bagAdd exF rts5) ⋆
        optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
        cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ mvZero ⋆
        lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0) mF)
    (fun _ stF exF hBagF mF hpF hmF => by
      have hmF1 : (sfPlainHookInv stF hBagF ⋆
        (lkDecodeModel.inv slabPtr stF (bagAdd exF (bagAdd hBagF rts5)) ⋆
          optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
          cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ mvZero ⋆
          lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0)) mF := by fperm hmF
      obtain ⟨hHbEq, hmF2⟩ := sep_pure_l.mp hmF1
      have hRestF : (lkDecodeModel.inv slabPtr stF (bagAdd exF (bagAdd hBagF rts5)) ⋆
          optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
          cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ mvZero ⋆
          lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0) mF := by rwa [emp_sep] at hmF2
      subst hHbEq
      have habInF : ∀ mO, (bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
          cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ mvZero ⋆
          lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0) mO → ab ∈ mO :=
        fun _ hmO => sep_mem_of_left (by fperm hmO : (cell64 ab declsPtr ⋆
          (bytes filePtr bs ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ mvZero ⋆
           lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0)) _)
          (fun _ hc => cell64_mem_base hc)
      have hb : bagAdd bagEmpty rts5 = rts5 := by funext q; simp [bagAdd, bagEmpty]
      rw [hb] at hRestF
      exact ⟨stF, exF, hpF.2 ab 88 abCap (Or.inr (Or.inr habInF)) habLive5, by fperm hRestF⟩)
  have hSndP := lkSfV2CheckFileFromEmptySpec_castB_sound_ext (by omega)
    lkTcStateDestroyExtSpec_mono hOutM hStepSound hLive5 hArr5 hSafeP
  refine lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono (lkSfCheckDeclsHooksSpec_mono
      c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 lkTcStateInitExtSpec_mono
      lkTcStateDestroyExtSpec_mono hOutM) _ _ _ _ _ _ hSndP
    fun ⟨rc, ⟨⟩⟩ mF ⟨⟨stF, exF, habF, hmF⟩, hSndRc⟩ => ?_
  dsimp only [lkCps, univFreeModeVSpecSpec]
  rw [ite_eq_right (not_or.mpr ⟨hslabNe, v2t_ab_off_ne hge88 hnwAb (by decide) (by decide)⟩)]
  refine ⟨stF, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32, 0#32, [], none,
    bagAdd exF rts5, optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
      cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0,
    by rw [ite_eq_left rfl]; exact ⟨rfl, rfl⟩, ?_, fun stG exG mG hpG hmG => ?_⟩
  · have hb0 : bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64)
        (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64)
          (bagAdd (bagOfPins ([] : List (BitVec 64 × BitVec 64))) (bagAdd exF rts5))))))) =
        bagAdd exF rts5 := by
      funext q; simp [bagAdd, bagOfOpt, bagOfPins, bagEmpty]
    simp only [List.map_nil]
    rw [hb0]; dsimp only [mvZero, univPinArrayMem, Option.elim] at hmF ⊢; fperm hmF
  · rw [ite_eq_left rfl] at hpG
    have hmGOpt := optRawArray64_preserve (fun t hl => hpG.2 _ _ t hl)
      (by fperm hmG : (optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆
        (lkDecodeModel.inv slabPtr stG (bagAdd exG (bagAdd exF rts5)) ⋆
         FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
           0#32 0#32 ⋆
         bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
         cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
         lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0)) mG)
    refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hmGOpt, ?_⟩
    have hbG : bagAdd exG (bagAdd exF rts5) = bagAdd (bagAdd exG exF) rts5 := by
      funext q; simp [bagAdd]; omega
    rw [hbG] at hmGOpt
    exact lkSfV2FreeArrAb (tokD := tokD) (R_mv := R_mv) hslabNe habNe hPure hdLen hmax hSndRc
      (hpG.2 ab 88 abCap habF)
      (by dsimp only [rts5, mvZero, F_keep0] at hmGOpt ⊢; fperm hmGOpt) hQ

private theorem v2t_arena_modeV_cont {ro : RoState}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]} {DeclPre : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {slabPtr filePtr ab declsPtr outHits pCb pExec nbTbl pCnt tblCnt : BitVec 64}
    {abCap : Nat} {bs : List UInt8} {declsM : List LkDecl} {dPtrs : List (BitVec 64)}
    {tokD : Option Nat} {st5 st6 : DecodeSt} {ex5 ex6 : Bag}
    {rsl ev roH pm cw cs pins np : BitVec 64} {pes : List PinEntryTuple}
    {tokP : lkDecodeModel.RawTok} {mvM : UnivModeVBlob} {R_mv F_init : Mem 64 → Prop}
    {m6 : Mem 64} {Q : Post [i64]}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hslabNe : slabPtr ≠ 0#64) (habNe : ab ≠ 0#64) (hge88 : 88 ≤ abCap)
    (hnwAb : ab.toNat + abCap < 2 ^ 64) (hPure : sfDecodeFilePure bs = some declsM)
    (hdLen : dPtrs.length = declsM.length) (hmax : declsM.length ≤ 65536)
    (hden5 : ∀ (i : Nat) (hi : i < declsM.length),
      lkDecodeModel.denDecl st5 (dPtrs[i]'(hdLen ▸ hi)) (declsM[i]'hi))
    (habLive5 : lkDecodeModel.rawLive st5 ab 88 abCap)
    (hCb : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hEx : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hTblAddr : ro.addr "lk_sf_native_bin_table" = some nbTbl)
    (hCntRo : ro.addr "lk_sf_native_bin_count" = some pCnt ∧
      loadVal (roLoadMem ro.mem m6) i64 pCnt = some tblCnt)
    (hCntLe : tblCnt.toNat ≤ 1024) (hBsPre : ∀ d ∈ declsM, DeclPre d)
    (hEnvI : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcI : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64), stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hMvTcI : ∀ (st : DecodeSt) (blk nm : BitVec 64), blk ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))
    (hMvTcLoc : ∀ blk : BitVec 64, blk ≠ 0#64 → SfMvTcInvLocal slabPtr blk MvTcInv)
    (hp6 : lkDecodeModel.PreservesRoots st5 st6 (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)))
    (hProps : 1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pins ≠ 0#64 ∧ pes.length = np.toNat ∧
      lkDecodeModel.rawLive st6 pins (np.toNat * 32) tokP ∧
      ModeVBlobDen lkDecodeModel st6 rsl ev roH pm cw cs pes mvM)
    (hStepSafe : ∀ blk : BitVec 64, blk ≠ 0#64 →
      SfDeclStepTotalSafe S_declIn DeclPre EnvInv TcInv (sfModeVRootsBag rsl ev roH pm cw cs pes)
        slabPtr (blk + 400#64) (lkSfV2ModeVBlkInv MvTcInv slabPtr blk rsl ev roH pm cw cs pins np
          nbTbl tblCnt pCb pExec pes mvM) (fun q => q = blk))
    (hStepSound : ∀ (blk envRaw stRaw : BitVec 64),
      lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr (blk + 400#64))
    (hm6 : (lkDecodeModel.inv slabPtr st6 (bagAdd ex6 (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
      (bagAdd (bagOfOpt roH) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
        (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
          (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)))))))))) ⋆
      FullWpDecode.sfModeVSpecMem (ab + 16#64) rsl ev roH pm cw cs pins np 1#32 0#32 ⋆
      univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆
      optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
      cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
      R_mv ⋆ (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init) m6)
    (hQ : ∀ (rc64 hits : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop),
      ((if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_init ⋆ Rh) m' → Q (rc64, ()) m') :
    ∃ decls nDecls Rd, (cell64 ab decls ⋆ cell64 (ab + 8#64) nDecls ⋆ Rd) m6 ∧
      ∃ pEx : BitVec 64, ro.codeAddr "lk_sf_corevm_exec_cb" = some pEx ∧
        lkCps (lkSfV2CheckFileModeVWithJitSpec ro
          (lkSfV2NativeBinTablePtrRoSpec ro) (lkSfV2NativeBinTableCountRoSpec ro)
          c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec lkTcStateDestroyExtSpec
          lkCpp0AccelHooksInitSpec (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec
            sfEnvInitSpec lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec
              c0MheapFreeSpec lkTcStateInitExtSpec lkTcStateDestroyExtSpec S_declOut)))
          (slabPtr, decls, nDecls, ab + 16#64, pEx, outHits, ())
          (fun (rc, ()) m7 => lkCps (univFreeModeVSpecSpec lkDecodeModel) (slabPtr, ab + 16#64, ())
            (fun () m8 => ∃ d5 n5 Rd5, (cell64 ab d5 ⋆ cell64 (ab + 8#64) n5 ⋆ Rd5) m8 ∧
              lkCps (univFreeObjArraySpec lkDecodeModel) (slabPtr, d5, n5, ()) (fun () m9 =>
                lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mA =>
                  ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mA ∧
                    lkCps lkRtDestroySpec (slabPtr, ()) (fun () mB =>
                      (Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc.setWidth 64,
                        ()) mB) ∧
                      ((if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc.setWidth 64) =
                        0#64 → ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧
                          SfStreamSoundCastB8)) mA) m9) m8) m7) m6 := by
  obtain ⟨hnp1, hnpLe, hpinsNe, hpesLen, hpinsLive, hMvDen⟩ := hProps
  let rts5 := bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)
  let mvRoots := bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt roH)
    (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
      (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1))) rts5))))))
  let rts6 := bagAdd ex6 mvRoots
  let F_outer6 := lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ R_mv ⋆ bytes filePtr bs ⋆
    cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
    lkDecodeModel.rawSlack ab 88 abCap ⋆ F_init
  have hm6Opt := optRawArray64_preserve (fun t hl => hp6.2 _ _ t hl)
    (by dsimp only [rts6, mvRoots, rts5] at hm6 ⊢; fperm hm6 :
      (optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
        (lkDecodeModel.inv slabPtr st6 rts6 ⋆
         FullWpDecode.sfModeVSpecMem (ab + 16#64) rsl ev roH pm cw cs pins np 1#32 0#32 ⋆
         univPinArrayMem pins pes ⋆ F_outer6 ⋆
         (if outHits = 0#64 then emp else cell64 outHits 0#64))) m6)
  refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm6Opt, pExec, hEx, ?_⟩
  have habInF6 : ∀ mO, F_outer6 mO → ab ∈ mO := fun _ hmO =>
    sep_mem_of_left (by dsimp only [F_outer6] at hmO; fperm hmO : (cell64 ab declsPtr ⋆
      (lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ R_mv ⋆ bytes filePtr bs ⋆
       cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
       lkDecodeModel.rawSlack ab 88 abCap ⋆ F_init)) _)
      (fun _ hc => cell64_mem_base hc)
  have hMvRoots6 : SfModeVRootsIn rsl ev roH pm cw cs pes rts6 := fun q hq => by
    dsimp only [rts6, mvRoots, sfModeVRootsBag, bagAdd] at hq ⊢; omega
  have hDen6 : ∀ (i : Nat) (hi : i < declsM.length),
      lkDecodeModel.denDecl st6 (dPtrs[i]'(hdLen ▸ hi)) (declsM[i]'hi) ∧
      0 < rts6 (dPtrs[i]'(hdLen ▸ hi)) := fun i hi => by
    have hpos5 : 0 < rts5 (dPtrs[i]'(hdLen ▸ hi)) := by
      dsimp only [rts5, bagAdd]
      have h1 := v2t_bagOfNzList_pos (List.getElem_mem (hdLen ▸ hi)) (hden5 i hi).1; omega
    exact ⟨hp6.1 _ _ hpos5 (hden5 i hi), by dsimp only [rts6, mvRoots, bagAdd]; omega⟩
  have hSafeMv := lkSfV2CheckFileModeVWithJitSpec_total_safe (EnvInv := EnvInv) (TcInv := TcInv)
    (MvTcInv := MvTcInv) (pes := pes) (mvM := mvM) (F_outer := F_outer6) hInM hslabNe
    (v2t_ab_off_ne hge88 hnwAb (by decide) (by decide)) hCb hTblAddr ⟨pCnt, hCntRo.1, hCntRo.2⟩
    hCntLe hEnvI hTcI hMvTcI hMvTcLoc hnp1 hnpLe hpesLen hMvDen hMvRoots6 hStepSafe
    (sfDecodeFilePure_supported hPure).2 hBsPre hmax hdLen hDen6
    (by dsimp only [rts6, mvRoots, rts5, F_outer6] at hm6Opt ⊢; fperm hm6Opt)
    (Q := fun (_, ()) m7 => ∃ (hits : BitVec 64) (stF : DecodeSt) (exF : Bag),
      lkDecodeModel.rawLive stF ab 88 abCap ∧ lkDecodeModel.rawLive stF pins (np.toNat * 32) tokP ∧
      (lkDecodeModel.inv slabPtr stF (bagAdd exF rts6) ⋆
        FullWpDecode.sfModeVSpecMem (ab + 16#64) rsl ev roH pm cw cs pins np 1#32 0#32 ⋆
        univPinArrayMem pins pes ⋆ optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆
        (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_outer6) m7)
    (fun _ hits stF exF _ hpF hmF =>
      ⟨hits, stF, exF, hpF.2 ab 88 abCap (Or.inr (Or.inr habInF6)) (hp6.2 ab 88 abCap habLive5),
       hpF.2 pins (np.toNat * 32) tokP (Or.inl rfl) hpinsLive, hmF⟩)
  obtain ⟨hLive6, _, hArr6⟩ := v2t_decodeInv_to_declsArr hdLen hmax (fun i hi => (hDen6 i hi).1)
    (by dsimp only [rts6, mvRoots, rts5] at hm6Opt ⊢; fperm hm6Opt)
  have hSndMv := lkSfV2CheckFileModeVWithJitSpec_castB_sound_ext (by omega)
    lkTcStateDestroyExtSpec_mono hOutM hStepSound hLive6 hArr6 hSafeMv
  refine @lkSfV2CheckFileModeVWithJitSpec_mono ro _ _ _ _ _ _ _ _ (v2t_tblPtr_mono ro)
    (v2t_tblCnt_mono ro) c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono lkCpp0AccelHooksInitSpec_mono_m
    (lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono (lkSfCheckDeclsHooksSpec_mono
        c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 lkTcStateInitExtSpec_mono
        lkTcStateDestroyExtSpec_mono hOutM))
    _ _ _ _ _ _ hSndMv fun ⟨rc, ⟨⟩⟩ m7 ⟨⟨hits, stF, exF, habF, hpinsF, hm7⟩, hSndRc⟩ => ?_
  dsimp only [lkCps, univFreeModeVSpecSpec]
  rw [ite_eq_right (not_or.mpr ⟨hslabNe, v2t_ab_off_ne hge88 hnwAb (by decide) (by decide)⟩)]
  refine ⟨stF, rsl, ev, roH, pm, cw, cs, pins, np, 1#32, 0#32, pes, some tokP,
    bagAdd (bagAdd exF ex6) rts5,
    optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
      cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
      R_mv ⋆ (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_init,
    by rw [ite_eq_right hpinsNe]; exact ⟨hpesLen, by omega, tokP, rfl, hpinsF⟩, ?_, ?_⟩
  · have hbEq : bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt roH)
        (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
          (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1))) (bagAdd (bagAdd exF ex6) rts5))))))) =
        bagAdd exF rts6 := by funext q; dsimp only [rts6, mvRoots, bagAdd]; omega
    rw [hbEq]; dsimp only [F_outer6, Option.elim] at hm7 ⊢; fperm hm7
  · intro stG exG mG hpG hmG
    rw [ite_eq_right hpinsNe] at hpG
    have hPinBase : ∀ m, univPinArrayMem pins pes m → pins ∈ m := fun _ hp =>
      region_mem_base (n := pes.length * 32) (by omega)
        (by
          have hr := univPinArrayMem_to_region (base := pins) (xs := pes) (R := emp)
            (by omega) (by rw [sep_emp]; exact hp)
          simpa [sep_emp] using hr)
    have habNePins : ab ≠ pins := sep_disjoint_mem_ne
      (by
        dsimp only [F_outer6] at hm7
        fperm hm7 : (cell64 ab declsPtr ⋆ (univPinArrayMem pins pes ⋆
        (lkDecodeModel.inv slabPtr stF (bagAdd exF rts6) ⋆
         FullWpDecode.sfModeVSpecMem (ab + 16#64) rsl ev roH pm cw cs pins np 1#32 0#32 ⋆
         optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆
         lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ R_mv ⋆ bytes filePtr bs ⋆
         cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
         lkDecodeModel.rawSlack ab 88 abCap ⋆
         (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_init))) m7)
      (fun _ hc => cell64_mem_base hc)
      (fun _ hR => sep_mem_of_left hR hPinBase)
    have hDeclsNePins : declsPtr ≠ pins := by
      by_cases hdp0 : declsPtr = 0#64; · rw [hdp0]; exact hpinsNe.symm
      exact sep_disjoint_mem_ne
        (by dsimp only [F_outer6] at hm7; fperm hm7 :
          (optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆ (univPinArrayMem pins pes ⋆
            (lkDecodeModel.inv slabPtr stF (bagAdd exF rts6) ⋆
             FullWpDecode.sfModeVSpecMem (ab + 16#64) rsl ev roH pm cw cs pins np 1#32 0#32 ⋆
             lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ R_mv ⋆ bytes filePtr bs ⋆
             cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
             lkDecodeModel.rawSlack ab 88 abCap ⋆
             (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_init))) m7)
        (fun _ hO => lkSfV2OptRawArray64MemBase hdp0 hO)
        (fun _ hR => sep_mem_of_left hR hPinBase)
    have hmGOpt := optRawArray64_preserve (fun t hl => hpG.2 _ _ t hDeclsNePins hl)
      (by fperm hmG : (optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆
        (lkDecodeModel.inv slabPtr stG (bagAdd exG (bagAdd (bagAdd exF ex6) rts5)) ⋆
         FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
           0#32 0#32 ⋆
         R_mv ⋆ bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
         cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
         lkDecodeModel.rawSlack ab 88 abCap ⋆
         (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_init)) mG)
    refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hmGOpt, ?_⟩
    have hbG : bagAdd exG (bagAdd (bagAdd exF ex6) rts5) =
        bagAdd (bagAdd exG (bagAdd exF ex6)) rts5 := by
      funext q; simp [bagAdd]; omega
    rw [hbG] at hmGOpt
    exact lkSfV2FreeArrAb (tokD := tokD) (R_mv := R_mv) hslabNe habNe hPure hdLen hmax hSndRc
      (hpG.2 ab 88 abCap habNePins habF)
      (by dsimp only [rts5] at hmGOpt ⊢; fperm hmGOpt) hQ

/-- Unified single-pass total safety (`XPost := False`, `0` leaks, writing `hits` to `outHits`)
+ policy-free universal `∀ bs : List UInt8` `CastB` soundness for `lk_sf_v2_check_arena_native`
(covering plain `mvPtr = 0`, caller-supplied mutable `mvBs`, AND baked-in `.rodata` `mvBs`!). -/

theorem lkSfV2CheckArenaNative_total_safe_and_sound {ro : RoState}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]} {DeclPre : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {slabPtr slabLen filePtr mvPtr outHits pCb pExec nbTbl pCnt tblCnt : BitVec 64}
    {bs mvBs : List UInt8} {R_mv F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hFileNe : filePtr ≠ 0#64) (hBsFit : bs.length < 2 ^ 64) (hdisj0 : m0.inter ro.mem = ∅)
    (hMvFit : mvPtr ≠ 0#64 → mvBs.length < 2 ^ 64)
    (hMvSafe : mvPtr ≠ 0#64 → sfModeVBlobHeaderSafe mvBs = true)
    (hMvLoc : mvPtr ≠ 0#64 →
      (∃ R1, R_mv = (bytes mvPtr mvBs ⋆ R1)) ∨ (∃ Rro, (bytes mvPtr mvBs ⋆ Rro) ro.mem))
    (hCb : mvPtr ≠ 0#64 → ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hEx : mvPtr ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hTblAddr : mvPtr ≠ 0#64 → ro.addr "lk_sf_native_bin_table" = some nbTbl)
    (hCntAddr : mvPtr ≠ 0#64 → ro.addr "lk_sf_native_bin_count" = some pCnt ∧
      ∀ m : Mem 64, m.inter ro.mem = ∅ → loadVal (roLoadMem ro.mem m) i64 pCnt = some tblCnt)
    (hCntLe : mvPtr ≠ 0#64 → tblCnt.toNat ≤ 1024)
    (hBsPre : ∀ ds, sfDecodeFilePure bs = some ds → ∀ d ∈ ds, DeclPre d)
    (hEnvI : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcI : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64), stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hMvTcI : mvPtr ≠ 0#64 → ∀ (st : DecodeSt) (blk nm : BitVec 64), blk ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))
    (hMvTcLoc : mvPtr ≠ 0#64 → ∀ blk : BitVec 64, blk ≠ 0#64 → SfMvTcInvLocal slabPtr blk MvTcInv)
    (hStepPlainSafe : mvPtr = 0#64 →
      SfDeclStepTotalSafe S_declIn DeclPre EnvInv TcInv bagEmpty slabPtr 0#64
        sfPlainHookInv (fun _ => False))
    (hStepPlainSound : mvPtr = 0#64 → ∀ envRaw stRaw declsPtr : BitVec 64,
      lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hStepMvSafe : mvPtr ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure mvBs = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declIn DeclPre EnvInv TcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) slabPtr (blk + 400#64)
          (lkSfV2ModeVBlkInv MvTcInv slabPtr blk rsl ev roH pm cw cs pins np nbTbl tblCnt
            pCb pExec pes mvM) (fun q => q = blk))
    (hStepMvSound : mvPtr ≠ 0#64 → ∀ (blk envRaw stRaw declsPtr : BitVec 64),
      lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr (blk + 400#64))
    (hm0 : (bytes filePtr bs ⋆ R_mv ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hQ : ∀ (rc64 hits : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop),
      ((if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_init ⋆ Rh) m' → Q (rc64, ()) m') :
    lkSfCheckArenaNativeSpec
      (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec)
      (lkSfV2RunArenaDecodedSpec ro (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec
        (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel))
        (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel))
        (lkSfV2CheckFileModeVWithJitSpec ro
          (lkSfV2NativeBinTablePtrRoSpec ro) (lkSfV2NativeBinTableCountRoSpec ro)
          c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec lkTcStateDestroyExtSpec
          lkCpp0AccelHooksInitSpec (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec
            sfEnvInitSpec lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec
              c0MheapFreeSpec lkTcStateInitExtSpec lkTcStateDestroyExtSpec S_declOut)))
        (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
          lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
            lkTcStateInitExtSpec lkTcStateDestroyExtSpec S_declOut))
        (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel))
      lkRtDestroySpec (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧
        (rc64 = 0#64 → ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧ SfStreamSoundCastB8))
      (fun _ _ _ _ => False) := by
  refine lkSfV2ArenaStage1RoDisj (R_buf := bytes filePtr bs ⋆ R_mv) hdisj0 (by fperm hm0)
    (fun rc64 m' Rh hne hm' => ⟨hQ rc64 0#64 m' Rh hm', fun h => absurd h hne⟩)
    fun ab abCap st0 m4 hslabNe habNe hge88 hnwAb hdisj4 habLive0 hm4 => ?_
  let F_keep0 := (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init
  let mvZero := FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
    0#32 0#32
  refine ⟨hdisj4, hslabNe, hFileNe, habNe, v2t_ab_off_ne hge88 hnwAb (by decide) (by decide),
    bs, st0, bagEmpty, 0#64, 0#64, mvZero ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0,
    hBsFit, rfl, by dsimp only [mvZero, F_keep0]; fperm hm4,
    fun rcE stE exE m5 hrcNe hpE hm5 _ => ?_,
    fun st5 ex5 declsPtr dPtrs tokD declsM m5 hp5 hdec5 hdLen hmax hden5 hm5 hdisj5 => ?_⟩
  · dsimp only; rw [ite_eq_left hrcNe]
    exact lkSfV2FreeAbRtDestroy (rc := rcE)
      (Q := fun (rc64, ()) mE => Q (rc64, ()) mE ∧
        (rc64 = 0#64 → ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧ SfStreamSoundCastB8))
      (F_keep := F_keep0) (R_drop := bytes filePtr bs ⋆ R_mv)
      (hpE.2 ab 88 abCap habLive0)
      (by dsimp only [mvZero] at hm5; unfold FullWpDecode.sfModeVSpecMem at hm5
          unfold lkSfModeVSpecMem; fperm hm5)
      (fun lk m' Rh hm' => ⟨hQ _ 0#64 m' Rh (by dsimp only [F_keep0] at hm'; fperm hm'),
        fun h0 => by
        by_cases h1 : rcE.setWidth 64 = 0#64 ∧ lk ≠ 0#64
        · rw [ite_eq_left h1] at h0; exact absurd h0 (by decide)
        · rw [ite_eq_right h1] at h0
          exact absurd ((UnivAddDeclIndWp.bv32_setWidth64_eq_zero_iff rcE).mp h0) hrcNe⟩)
  · dsimp only; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    have hPure : sfDecodeFilePure bs = some declsM :=
      (univDecodeFilePure_eq_sfDecodeFilePure bs).symm.trans hdec5
    have habLive5 : lkDecodeModel.rawLive st5 ab 88 abCap := hp5.2 ab 88 abCap habLive0
    by_cases hmv0 : mvPtr = 0#64
    · rw [ite_eq_right (Classical.not_not.mpr hmv0)]
      exact ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm5,
        v2t_arena_plain_cont (tokD := tokD) (R_mv := R_mv)
          hInM hOutM hslabNe habNe hge88 hnwAb hPure hdLen hmax hden5 habLive5
          (hBsPre declsM hPure) hEnvI hTcI (hStepPlainSafe hmv0)
          (fun eR sR => hStepPlainSound hmv0 eR sR declsPtr)
          (by dsimp only [mvZero, F_keep0] at hm5; fperm hm5) hQ⟩
    · rw [ite_eq_left hmv0]
      have ⟨hMv8, hMvTl⟩ := sfModeVBlobHeaderSafe_sound (hMvSafe hmv0)
      let rts5 := bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)
      have hErrMv : ∀ (rcE : BitVec 32) (stE : DecodeSt) (exE : Bag) (m6 : Mem 64),
          rcE ≠ 0#32 → lkDecodeModel.PreservesRoots st5 stE rts5 →
          (lkDecodeModel.inv slabPtr stE (bagAdd exE rts5) ⋆ mvZero ⋆
            optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
            cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
            lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0) m6 →
          ∃ decls nDecls Rd, (cell64 ab decls ⋆ cell64 (ab + 8#64) nDecls ⋆ Rd) m6 ∧
            lkCps (univFreeObjArraySpec lkDecodeModel) (slabPtr, decls, nDecls, ()) (fun () m7 =>
              lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () m8 =>
                ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m8 ∧
                  lkCps lkRtDestroySpec (slabPtr, ()) (fun () m9 =>
                    Q (if rcE.setWidth 64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rcE.setWidth 64,
                      ()) m9 ∧
                    ((if rcE.setWidth 64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rcE.setWidth 64) =
                      0#64 → ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧
                        SfStreamSoundCastB8)) m8) m7) m6 := fun rcE stE exE m6 hrcNe hpE hm6 => by
        have hm6Opt := optRawArray64_preserve (fun t hl => hpE.2 _ _ t hl)
          (by fperm hm6 : (optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
            (lkDecodeModel.inv slabPtr stE (bagAdd exE rts5) ⋆ mvZero ⋆ bytes filePtr bs ⋆
             cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
             lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0)) m6)
        exact ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm6Opt,
          lkSfV2FreeArrAb (tokD := tokD) (R_mv := R_mv)
            hslabNe habNe hPure hdLen hmax (fun h => absurd h hrcNe)
            (hpE.2 ab 88 abCap habLive5)
            (by dsimp only [rts5, mvZero, F_keep0] at hm6Opt ⊢; fperm hm6Opt) hQ⟩
      rcases hMvLoc hmv0 with ⟨R1, hR1⟩ | ⟨Rro, hRro⟩
      · subst hR1
        refine ⟨hdisj5, Or.inl ⟨hslabNe, hmv0, v2t_ab_off_ne hge88 hnwAb (by decide) (by decide),
          mvBs, st5, rts5, 0#32, optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
            bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
            cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
            lkDecodeModel.rawSlack ab 88 abCap ⋆ R1 ⋆ F_keep0,
          hMv8, hMvFit hmv0, hMvTl, by dsimp only [rts5, mvZero, F_keep0] at hm5 ⊢; fperm hm5,
          fun rcE stE exE m6 hrcNe hpE hm6 _ => by
            obtain ⟨d, nd, Rd, hm, hk⟩ := hErrMv rcE stE exE m6 hrcNe hpE (by fperm hm6)
            exact ⟨d, nd, Rd, hm, by rw [ite_eq_left hrcNe]; exact hk⟩,
          fun st6 ex6 rsl ev roH pm cw cs pins np pes tokP mvM m6 hp6 hmvP hPr hm6 hd6 => by
            obtain ⟨d, nd, Rd, hm, hk⟩ := v2t_arena_modeV_cont
              (tokD := tokD) (R_mv := bytes mvPtr mvBs ⋆ R1)
              hInM hOutM hslabNe habNe hge88 hnwAb hPure hdLen hmax hden5 habLive5 (hCb hmv0)
              (hEx hmv0) (hTblAddr hmv0) ⟨(hCntAddr hmv0).1, (hCntAddr hmv0).2 m6 hd6⟩
              (hCntLe hmv0) (hBsPre declsM hPure) hEnvI hTcI (hMvTcI hmv0) (hMvTcLoc hmv0) hp6 hPr
              (fun blk hblk => hStepMvSafe hmv0 blk rsl ev roH pm cw cs pins np pes mvM hblk hmvP
                hPr.1 hPr.2.1 hPr.2.2.1 hPr.2.2.2.1)
              (fun blk eR sR => hStepMvSound hmv0 blk eR sR declsPtr)
              (by dsimp only [rts5, F_keep0] at hm6; fperm hm6) hQ
            exact ⟨d, nd, Rd, hm,
              by rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]; exact hk⟩⟩⟩
      · refine ⟨hdisj5, Or.inr ⟨hslabNe, hmv0, v2t_ab_off_ne hge88 hnwAb (by decide) (by decide),
          hdisj5, mvBs, st5, rts5, 0#32, optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
            bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
            cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
            lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0,
          Rro, hMv8, hMvFit hmv0, hMvTl, hRro,
          by dsimp only [rts5, mvZero, F_keep0] at hm5 ⊢; fperm hm5,
          fun rcE stE exE m6 hrcNe hpE hm6 _ => by
            obtain ⟨d, nd, Rd, hm, hk⟩ := hErrMv rcE stE exE m6 hrcNe hpE (by fperm hm6)
            exact ⟨d, nd, Rd, hm, by rw [ite_eq_left hrcNe]; exact hk⟩,
          fun st6 ex6 rsl ev roH pm cw cs pins np pes tokP mvM m6 hp6 hmvP hPr hm6 hd6 => by
            obtain ⟨d, nd, Rd, hm, hk⟩ := v2t_arena_modeV_cont
              (tokD := tokD) (R_mv := R_mv)
              hInM hOutM hslabNe habNe hge88 hnwAb hPure hdLen hmax hden5 habLive5 (hCb hmv0)
              (hEx hmv0) (hTblAddr hmv0) ⟨(hCntAddr hmv0).1, (hCntAddr hmv0).2 m6 hd6⟩
              (hCntLe hmv0) (hBsPre declsM hPure) hEnvI hTcI (hMvTcI hmv0) (hMvTcLoc hmv0) hp6 hPr
              (fun blk hblk => hStepMvSafe hmv0 blk rsl ev roH pm cw cs pins np pes mvM hblk hmvP
                hPr.1 hPr.2.1 hPr.2.2.1 hPr.2.2.2.1)
              (fun blk eR sR => hStepMvSound hmv0 blk eR sR declsPtr)
              (by dsimp only [rts5, F_keep0] at hm6; fperm hm6) hQ
            exact ⟨d, nd, Rd, hm,
              by rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]; exact hk⟩⟩⟩

section V2ArenaTop

variable (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
variable {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]} {DeclPre : LkDecl → Prop}
variable {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
variable {TcInv MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
variable (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
variable (hMal : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
variable (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
variable (hEnvInit : Γ.Has "lk_env_init" sfEnvInitSpec)
variable (hEnvDest : Γ.Has "lk_env_destroy" lkEnvDestroyExtSpec)
variable (hEnvI : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
variable (hTcI : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64), stRaw ≠ 0#64 → envRaw ≠ 0#64 →
  lkDecodeModel.denName st nm lkKernelFreshName →
  TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))

include hInM hOutM hMal hFree hEnvInit hEnvDest hEnvI hTcI in
/-- Direct compiled `Func.wpRoInd` total safety (`XPost := False`, `0` leaks) + universal
policy-free `CastB` soundness for `lk_sf_v2_check_file_from_empty.body`! -/
theorem lk_sf_v2_check_file_from_empty_total_safe_and_sound
    {needRoots restRoots hBag : Bag} {rt declsPtr hooks : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {dPtrs : List (BitVec 64)} {ds : List LkDecl} {tokD : Option Nat}
    {st0 : DecodeSt} {F_outer : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDeclsH : Γ.Has "lk_sf_v2_check_decls_hooks" (lkSfCheckDeclsHooksSpec c0MheapMallocSpec
      c0MheapFreeSpec lkTcStateInitExtSpec lkTcStateDestroyExtSpec S_declOut))
    (hHookLoc : SfHookInvLocal restRoots HookInv)
    (hHookMem : ∀ st hb mH q, HookInv st hb mH → KeepRawHook q → q ∈ mH) (hrtNe : rt ≠ 0#64)
    (hNeed : ∀ q, 0 < needRoots q → 0 < restRoots q)
    (hStepSafe : SfDeclStepTotalSafe S_declIn DeclPre EnvInv TcInv needRoots rt hooks
      HookInv KeepRawHook)
    (hStepSound : ∀ envRaw stRaw : BitVec 64,
      lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]) S_declIn S_declOut
        rt 0#64 stRaw envRaw declsPtr hooks)
    (hdLen : dPtrs.length = ds.length) (hmax : ds.length ≤ 65536)
    (hAll : ∀ d ∈ ds, SfSupportedDecl d ∧ DeclPre d)
    (hDen : ∀ (i : Nat) (hi : i < ds.length),
      lkDecodeModel.denDecl st0 (dPtrs[i]'(hdLen ▸ hi)) (ds[i]'hi) ∧
      0 < restRoots (dPtrs[i]'(hdLen ▸ hi)))
    (hm0 : (lkDecodeModel.inv rt st0 (bagAdd hBag restRoots) ⋆ HookInv st0 hBag ⋆
      optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ F_outer) m0)
    (hQ : ∀ (rc : BitVec 32) (stF : DecodeSt) (exF hBagF : Bag) (mF : Mem 64),
      LkDecodePreservesOn st0 stF restRoots (fun q => KeepRawHook q ∨
        (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) →
      (lkDecodeModel.inv rt stF (bagAdd exF (bagAdd hBagF restRoots)) ⋆ HookInv stF hBagF ⋆
        optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆ F_outer) mF → Q (rc, ()) mF) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_check_file_from_empty.body
      (rt, 0#64, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundCastB8))
      (fun _ _ _ _ => False) := by
  have hSafe := lkSfCheckFileFromEmptySpec_univ_total_safe hInM hHookLoc hHookMem hrtNe hEnvI hTcI
    hNeed hStepSafe hdLen hmax hAll hDen hm0 hQ
  obtain ⟨hLive0, _, hArr0⟩ := v2t_decodeInv_to_declsArr hdLen hmax (fun i hi => (hDen i hi).1)
    (by fperm hm0)
  exact lk_sf_v2_check_file_from_empty_wp ro Γ Ψ c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono (lkSfCheckDeclsHooksSpec_mono
      c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 lkTcStateInitExtSpec_mono
      lkTcStateDestroyExtSpec_mono hOutM) hMal hFree hEnvInit hEnvDest hDeclsH _ m0 _ _
    (lkSfV2CheckFileFromEmptySpec_castB_sound_ext (by omega) lkTcStateDestroyExtSpec_mono hOutM
      hStepSound hLive0 hArr0 hSafe)

variable (hStInit : Γ.Has "lk_tc_state_init" lkTcStateInitExtSpec)
variable (hStDest : Γ.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
variable (hHkInit : Γ.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
variable (hTblPtr : Γ.Has "lk_sf_v2_native_bin_table_ptr" (lkSfV2NativeBinTablePtrRoSpec ro))
variable (hTblCnt : Γ.Has "lk_sf_v2_native_bin_table_count" (lkSfV2NativeBinTableCountRoSpec ro))

include hInM hOutM hMal hFree hEnvI hTcI hStInit hStDest hHkInit hTblPtr hTblCnt in
/-- Direct compiled `Func.wpRoInd` total safety (`XPost := False`, `0` leaks, writing `hits` to
`outHits`) + policy-free `CastB` soundness for `lk_sf_v2_check_file_mode_v_with_jit.body`
(keeping explicit `jitExecFn` slot!). -/
theorem lk_sf_v2_check_file_mode_v_with_jit_total_safe_and_sound
    {rt declsPtr mvPtr jitExecFn outHits pCb nbTbl tblCnt rsl ev roH pm cw cs pins np : BitVec 64}
    {padMv : BitVec 32} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {dPtrs : List (BitVec 64)} {ds : List LkDecl} {tokD : Option Nat}
    {st0 : DecodeSt} {restRoots : Bag} {F_outer : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hFile : Γ.Has "lk_sf_v2_check_file_from_empty" (lkSfCheckFileFromEmptySpec c0MheapMallocSpec
      c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec
        c0MheapFreeSpec lkTcStateInitExtSpec lkTcStateDestroyExtSpec S_declOut)))
    (hrtNe : rt ≠ 0#64) (hmvNe : mvPtr ≠ 0#64) (hCb : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hTblAddr : ro.addr "lk_sf_native_bin_table" = some nbTbl)
    (hCntRo : ∃ pCnt : BitVec 64, ro.addr "lk_sf_native_bin_count" = some pCnt ∧
      loadVal (roLoadMem ro.mem m0) i64 pCnt = some tblCnt) (hCntLe : tblCnt.toNat ≤ 1024)
    (hMvTcI : ∀ (st : DecodeSt) (blk nm : BitVec 64), blk ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))
    (hMvTcLoc : ∀ blk : BitVec 64, blk ≠ 0#64 → SfMvTcInvLocal rt blk MvTcInv)
    (hnp1 : 1 ≤ np.toNat) (hnpLe : np.toNat ≤ 256) (hpesLen : pes.length = np.toNat)
    (hMvDen : ModeVBlobDen lkDecodeModel st0 rsl ev roH pm cw cs pes mvM)
    (hMvRoots : SfModeVRootsIn rsl ev roH pm cw cs pes restRoots)
    (hStepSafe : ∀ blk : BitVec 64, blk ≠ 0#64 →
      SfDeclStepTotalSafe S_declIn DeclPre EnvInv TcInv (sfModeVRootsBag rsl ev roH pm cw cs pes)
        rt (blk + 400#64) (lkSfV2ModeVBlkInv MvTcInv rt blk rsl ev roH pm cw cs pins np nbTbl
          tblCnt pCb jitExecFn pes mvM) (fun q => q = blk))
    (hStepSound : ∀ (blk envRaw stRaw : BitVec 64),
      lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]) S_declIn S_declOut
        rt 0#64 stRaw envRaw declsPtr (blk + 400#64))
    (hSupAll : ∀ d ∈ ds, SfSupportedDecl d) (hPreAll : ∀ d ∈ ds, DeclPre d)
    (hmax : ds.length ≤ 65536) (hdLen : dPtrs.length = ds.length)
    (hdAll : ∀ (i : Nat) (hi : i < ds.length),
      lkDecodeModel.denDecl st0 (dPtrs[i]'(hdLen ▸ hi)) (ds[i]'hi) ∧
      0 < restRoots (dPtrs[i]'(hdLen ▸ hi)))
    (hm0 : (lkDecodeModel.inv rt st0 restRoots ⋆
      FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
      univPinArrayMem pins pes ⋆ optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆
      (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_outer) m0)
    (hQ : ∀ (rc : BitVec 32) (hits : BitVec 64) (stF : DecodeSt) (exF : Bag) (mF : Mem 64),
      LkDecodePreservesOn st0 stF restRoots
        (fun q => q = pins ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) →
      (lkDecodeModel.inv rt stF (bagAdd exF restRoots) ⋆
        FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
        univPinArrayMem pins pes ⋆ optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆
        (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_outer) mF → Q (rc, ()) mF) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_check_file_mode_v_with_jit.body
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mvPtr, jitExecFn, outHits, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundCastB8))
      (fun _ _ _ _ => False) := by
  have hSafe := lkSfV2CheckFileModeVWithJitSpec_total_safe hInM hrtNe hmvNe hCb hTblAddr hCntRo
    hCntLe hEnvI hTcI hMvTcI hMvTcLoc hnp1 hnpLe hpesLen hMvDen hMvRoots hStepSafe hSupAll hPreAll
    hmax hdLen hdAll hm0 hQ
  obtain ⟨hLive0, _, hArr0⟩ := v2t_decodeInv_to_declsArr hdLen hmax (fun i hi => (hdAll i hi).1)
    (by fperm hm0)
  exact lk_sf_v2_check_file_mode_v_with_jit_wp ro Γ Ψ (v2t_tblPtr_mono ro) (v2t_tblCnt_mono ro)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 lkTcStateInitExtSpec_mono
    lkTcStateDestroyExtSpec_mono lkCpp0AccelHooksInitSpec_mono_m
    (lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono (lkSfCheckDeclsHooksSpec_mono
        c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 lkTcStateInitExtSpec_mono
        lkTcStateDestroyExtSpec_mono hOutM))
    hTblPtr hTblCnt hMal hFree hStInit hStDest hHkInit hFile _ m0 _ _
    (lkSfV2CheckFileModeVWithJitSpec_castB_sound_ext (by omega) lkTcStateDestroyExtSpec_mono hOutM
      hStepSound hLive0 hArr0 hSafe)

variable (hRtInit : Γ.Has "lk_rt_init" (lkSfV2RoDisjSpec ro.mem lkRtInitSpec))
variable (hAddReg : Γ.Has "lk_rt_add_region" (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec))
variable (hRtDest : Γ.Has "lk_rt_destroy" lkRtDestroySpec)
variable (hMalRo : Γ.Has "c0_mheap_malloc" (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec))
variable (hRunFn : ∀ xs m Q X, Func.wpRoInd ro Γ Ψ lk_sf_v2_run_arena_decoded.body xs m Q X →
  Γ "lk_sf_v2_run_arena_decoded" [i64, i64, i64, i64, i64] [i64] xs m Q X)

include hFree hRtInit hAddReg hRtDest hMalRo hRunFn in
/-- Null-file (`filePtr = 0#64`) total safety for `lk_sf_v2_check_arena_native.body`: returns
`rc64 ≠ 0#64` with `0` leaks and writes `0#64` to `outHits`. -/
theorem lk_sf_v2_check_arena_native_nullFile_wp
    {slabPtr slabLen inLen mvPtr outHits : BitVec 64} {F_init : Mem 64 → Prop} {m0 : Mem 64}
    (hDecShort : Γ.Has "lk_sf_decode_file" sfDecodeFileShortSpec) (hdisj0 : m0.inter ro.mem = ∅)
    (hm0 : (region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_check_arena_native.body
      (slabPtr, slabLen, 0#64, inLen, mvPtr, outHits, ()) m0
      (fun (rc64, ()) m' => rc64 ≠ 0#64 ∧
        ∃ Rh, ((if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init ⋆ Rh) m')
      (fun _ _ _ _ => False) := by
  let S_b3 : Spec [i64, i64, i64] [i32] := fun _ _ _ _ => False
  let S_b6 : Spec [i64, i64, i64, i64, i64, i64] [i32] := fun _ _ _ _ => False
  let S_b5 : Spec [i64, i64, i64, i64, i64] [i32] := fun _ _ _ _ => False
  let S_b2 : Spec [i64, i64] [] := fun _ _ _ _ => False
  let S_b3v : Spec [i64, i64, i64] [] := fun _ _ _ _ => False
  have hShM : SpecMono sfDecodeFileShortSpec :=
    fun _ _ _ _ _ _ h hQ => sfDecodeFileShortSpec_mono _ _ _ _ _ _ h hQ
  have hRunHas : Γ.Has "lk_sf_v2_run_arena_decoded" (lkSfV2RunArenaDecodedSpec ro
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec sfDecodeFileShortSpec
      S_b3 S_b6 S_b5 S_b2 S_b3v) := fun xs m Q X hs =>
    hRunFn xs m Q X (lk_sf_v2_run_arena_decoded_wp ro Γ Ψ
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2) c0MheapFreeSpec_mono_d2 hShM
      (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
      (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
      (fun _ _ _ _ _ _ h _ => False.elim h) hMalRo hFree hDecShort
      (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
      (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
      (fun _ _ _ _ h => False.elim h) xs m Q X hs)
  refine lk_sf_v2_check_arena_native_wp ro Γ Ψ
    (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
    (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2)
    (lkSfV2RunArenaDecodedSpec_mono (ro := ro)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2) c0MheapFreeSpec_mono_d2 hShM
      (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
      (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
      (fun _ _ _ _ _ _ h _ => False.elim h))
    lkRtDestroySpec_mono_d2 hRtInit hAddReg hRunHas hRtDest _ m0 _ _ ?_
  refine lkSfV2ArenaStage1RoDisj (R_buf := emp) hdisj0 (by rw [emp_sep]; exact hm0)
    (fun _ _ Rh hne hm' => ⟨hne, Rh, hm'⟩)
    fun ab abCap st0 m4 _ habNe hge88 hnwAb _ habLive0 hm4 => ?_
  refine ⟨habNe, v2t_ab_off_ne hge88 hnwAb (by decide) (by decide), Or.inl rfl, 0#64, 0#64,
    lkDecodeModel.inv slabPtr st0 bagEmpty ⋆ FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
      (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init,
    by rw [sep_emp] at hm4; fperm hm4, fun m5 hm5 => ?_⟩
  dsimp only; rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)]
  exact lkSfV2FreeAbRtDestroy (rc := 13#32)
    (Q := fun (rc64, ()) m' => rc64 ≠ 0#64 ∧
      ∃ Rh, ((if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init ⋆ Rh) m')
    (F_keep := (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init)
    (R_drop := emp) habLive0
    (by unfold FullWpDecode.sfModeVSpecMem at hm5; unfold lkSfModeVSpecMem; rw [sep_emp]; fperm hm5)
    (fun lk m' Rh hm' => ⟨by by_cases h1 : (13#32 : BitVec 32).setWidth 64 = 0#64 ∧ lk ≠ 0#64
                             · rw [ite_eq_left h1]; decide
                             · rw [ite_eq_right h1]; decide, Rh, by fperm hm'⟩)

variable (hDecFile : Γ.Has "lk_sf_decode_file"
  (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel)))
variable (hDecMv : Γ.Has "lk_sf_decode_mode_v_blob"
  (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)))
variable (hFreeMv : Γ.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec lkDecodeModel))
variable (hFreeArr : Γ.Has "lk_sf_free_obj_array" (univFreeObjArraySpec lkDecodeModel))
variable (hDeclOut : Γ.Has "lk_sf_v2_check_decl_hooks" S_declOut)
variable (hDeclsH : ∀ xs m Q X, Func.wpRoInd ro Γ Ψ lk_sf_v2_check_decls_hooks.body xs m Q X →
  Γ "lk_sf_v2_check_decls_hooks" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X)
variable (hFileFn : ∀ xs m Q X, Func.wpRoInd ro Γ Ψ lk_sf_v2_check_file_from_empty.body xs m Q X →
  Γ "lk_sf_v2_check_file_from_empty" [i64, i64, i64, i64, i64] [i32] xs m Q X)
variable (hModeVFn : ∀ xs m Q X,
  Func.wpRoInd ro Γ Ψ lk_sf_v2_check_file_mode_v_with_jit.body xs m Q X →
  Γ "lk_sf_v2_check_file_mode_v_with_jit" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X)

include hInM hOutM hMal hFree hEnvInit hEnvDest hEnvI hTcI hStInit hStDest hHkInit hTblPtr
  hTblCnt hRtInit hAddReg hRtDest hMalRo hRunFn hDecFile hDecMv hFreeMv hFreeArr hDeclOut
  hDeclsH hFileFn hModeVFn in
/-- Direct compiled `Func.wpRoInd` total safety (`XPost := False`, `0` leaks, writing `hits` to
`outHits`) + policy-free universal `∀ bs : List UInt8` `CastB` soundness for
`lk_sf_v2_check_arena_native.body`! -/
theorem lk_sf_v2_check_arena_native_total_safe_and_sound
    {slabPtr slabLen filePtr mvPtr outHits pCb pExec nbTbl pCnt tblCnt : BitVec 64}
    {bs mvBs : List UInt8} {R_mv F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hFileNe : filePtr ≠ 0#64) (hBsFit : bs.length < 2 ^ 64) (hdisj0 : m0.inter ro.mem = ∅)
    (hMvFit : mvPtr ≠ 0#64 → mvBs.length < 2 ^ 64)
    (hMvSafe : mvPtr ≠ 0#64 → sfModeVBlobHeaderSafe mvBs = true)
    (hMvLoc : mvPtr ≠ 0#64 →
      (∃ R1, R_mv = (bytes mvPtr mvBs ⋆ R1)) ∨ (∃ Rro, (bytes mvPtr mvBs ⋆ Rro) ro.mem))
    (hCb : mvPtr ≠ 0#64 → ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hEx : mvPtr ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hTblAddr : mvPtr ≠ 0#64 → ro.addr "lk_sf_native_bin_table" = some nbTbl)
    (hCntAddr : mvPtr ≠ 0#64 → ro.addr "lk_sf_native_bin_count" = some pCnt ∧
      ∀ m : Mem 64, m.inter ro.mem = ∅ → loadVal (roLoadMem ro.mem m) i64 pCnt = some tblCnt)
    (hCntLe : mvPtr ≠ 0#64 → tblCnt.toNat ≤ 1024)
    (hBsPre : ∀ ds, sfDecodeFilePure bs = some ds → ∀ d ∈ ds, DeclPre d)
    (hMvTcI : mvPtr ≠ 0#64 → ∀ (st : DecodeSt) (blk nm : BitVec 64), blk ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))
    (hMvTcLoc : mvPtr ≠ 0#64 → ∀ blk : BitVec 64, blk ≠ 0#64 → SfMvTcInvLocal slabPtr blk MvTcInv)
    (hStepPlainSafe : mvPtr = 0#64 →
      SfDeclStepTotalSafe S_declIn DeclPre EnvInv TcInv bagEmpty slabPtr 0#64
        sfPlainHookInv (fun _ => False))
    (hStepPlainSound : mvPtr = 0#64 → ∀ envRaw stRaw declsPtr : BitVec 64,
      lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hStepMvSafe : mvPtr ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure mvBs = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declIn DeclPre EnvInv TcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) slabPtr (blk + 400#64)
          (lkSfV2ModeVBlkInv MvTcInv slabPtr blk rsl ev roH pm cw cs pins np nbTbl tblCnt
            pCb pExec pes mvM) (fun q => q = blk))
    (hStepMvSound : mvPtr ≠ 0#64 → ∀ (blk envRaw stRaw declsPtr : BitVec 64),
      lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr (blk + 400#64))
    (hm0 : (bytes filePtr bs ⋆ R_mv ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hQ : ∀ (rc64 hits : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop),
      ((if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_init ⋆ Rh) m' → Q (rc64, ()) m') :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_check_arena_native.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧
        (rc64 = 0#64 → ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧ SfStreamSoundCastB8))
      (fun _ _ _ _ => False) := by
  have hDeclsM := lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono hOutM
  have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono hDeclsM
  have hMvM := @lkSfV2CheckFileModeVWithJitSpec_mono ro _ _ _ _ _ _ _ _ (v2t_tblPtr_mono ro)
    (v2t_tblCnt_mono ro) c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono lkCpp0AccelHooksInitSpec_mono_m hFileM
  have hDecFM : SpecMono (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel)) :=
    lkSfV2RoDisjSpec_mono ro.mem fun _ _ _ _ _ _ h hQ => univDecodeFileSpec_mono _ _ _ _ _ _ _ h hQ
  have hDecMvM : SpecMono (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)) :=
    lkSfV2RoDisjSpec_mono ro.mem fun _ _ _ _ _ _ h hQ =>
      univDecodeModeVBlobRoSpec_mono _ _ _ _ _ _ _ _ h hQ
  have hFmM : SpecMono (univFreeModeVSpecSpec lkDecodeModel) :=
    fun _ _ _ _ _ _ h hQ => univFreeModeVSpecSpec_mono _ _ _ _ _ _ _ h hQ
  have hFaM : SpecMono (univFreeObjArraySpec lkDecodeModel) :=
    fun _ _ _ _ _ _ h hQ => univFreeObjArraySpec_mono _ _ _ _ _ _ _ h hQ
  have hDeclsHas : Γ.Has "lk_sf_v2_check_decls_hooks" _ := fun xs m Q X hs =>
    hDeclsH xs m Q X (lk_sf_v2_check_decls_hooks_wp ro Γ Ψ c0MheapMallocSpec_mono_d2
      c0MheapFreeSpec_mono_d2 lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono hOutM
      hMal hFree hStInit hStDest hDeclOut xs m Q X hs)
  have hFileHas : Γ.Has "lk_sf_v2_check_file_from_empty" _ := fun xs m Q X hs =>
    hFileFn xs m Q X (lk_sf_v2_check_file_from_empty_wp ro Γ Ψ c0MheapMallocSpec_mono_d2
      c0MheapFreeSpec_mono_d2 sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono hDeclsM
      hMal hFree hEnvInit hEnvDest hDeclsHas xs m Q X hs)
  have hMvHas : Γ.Has "lk_sf_v2_check_file_mode_v_with_jit" _ := fun xs m Q X hs =>
    hModeVFn xs m Q X (lk_sf_v2_check_file_mode_v_with_jit_wp ro Γ Ψ (v2t_tblPtr_mono ro)
      (v2t_tblCnt_mono ro) c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono lkCpp0AccelHooksInitSpec_mono_m
      hFileM hTblPtr hTblCnt hMal hFree hStInit hStDest hHkInit hFileHas xs m Q X hs)
  have hRunHas : Γ.Has "lk_sf_v2_run_arena_decoded" _ := fun xs m Q X hs =>
    hRunFn xs m Q X (lk_sf_v2_run_arena_decoded_wp ro Γ Ψ
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2) c0MheapFreeSpec_mono_d2
      hDecFM hDecMvM hMvM hFileM hFmM hFaM
      hMalRo hFree hDecFile hDecMv hMvHas hFileHas hFreeMv hFreeArr xs m Q X hs)
  exact lk_sf_v2_check_arena_native_wp ro Γ Ψ
    (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
    (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2)
    (lkSfV2RunArenaDecodedSpec_mono (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
      c0MheapFreeSpec_mono_d2 hDecFM hDecMvM hMvM hFileM hFmM hFaM)
    lkRtDestroySpec_mono_d2 hRtInit hAddReg hRunHas hRtDest _ m0 _ _
    (lkSfV2CheckArenaNative_total_safe_and_sound hInM hOutM hFileNe hBsFit hdisj0 hMvFit hMvSafe
      hMvLoc hCb hEx hTblAddr hCntAddr hCntLe hBsPre hEnvI hTcI hMvTcI hMvTcLoc
      hStepPlainSafe hStepPlainSound hStepMvSafe hStepMvSound hm0 hQ)

variable {entries : List NativeBinTableEntry} {pCb pExec : BitVec 64}
variable (hconf : RoConformsAt (lkSfV2FullModWithRodata "lk_sf_native_bin_table" entries) ro)
variable (hEntLe : entries.length ≤ 1024)
variable (hMvPtrNe : ∀ p, ro.addr "lk_sf_v2_builtin_mv_bytes" = some p → p ≠ 0#64)
variable (hMvLen : Γ.Has "lk_sf_v2_builtin_mv_len" (lkSfV2BuiltinMvLenRoSpec ro))
variable (hMvPtr : Γ.Has "lk_sf_v2_builtin_mv_ptr" (lkSfV2BuiltinMvPtrRoSpec ro))
variable (hArenaFn : ∀ xs m Q X,
  Func.wpRoInd ro Γ Ψ lk_sf_v2_check_arena_native.body xs m Q (fun _ _ _ _ => False) →
  Γ "lk_sf_v2_check_arena_native" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
variable (hCb : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
variable (hEx : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
variable (hMvTcI : ∀ (st : DecodeSt) (blk nm : BitVec 64), blk ≠ 0#64 →
  lkDecodeModel.denName st nm lkKernelFreshName →
  MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))

include hInM hOutM hMal hFree hEnvInit hEnvDest hEnvI hTcI hStInit hStDest hHkInit hTblPtr
  hTblCnt hRtInit hAddReg hRtDest hMalRo hRunFn hDecFile hDecMv hFreeMv hFreeArr hDeclOut
  hDeclsH hFileFn hModeVFn hconf hEntLe hMvPtrNe hMvLen hMvPtr hArenaFn hCb hEx hMvTcI in
/-- **Flagship TRUE 1-Input `lk_sf_v2_check_single_file_std3` Total Safety & Policy-Free
Universal `∀ bs : List UInt8` Soundness**: reads baked-in `.rodata` `mv_kissat` directly from
`RoConformsAt (lkSfV2FullModWithRodata "lk_sf_native_bin_table" entries) ro` (`ZERO` `mv` input!),
enforces `XPost := False`, `0` leaks, writes `hits` to `outHits`, and concludes
`rc = 0#64 → ∃ ds, sfDecodeFilePure bs = some ds ∧ WFStd3CastB ∧ ¬ ∃ t, HasTypeCastB ... False`! -/
theorem lk_sf_v2_check_single_file_std3_total_safe_and_sound
    {slabPtr slabLen filePtr outHits : BitVec 64} {bs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hFileNe : filePtr ≠ 0#64) (hBsFit : bs.length < 2 ^ 64) (hdisj0 : m0.inter ro.mem = ∅)
    (hBsPre : ∀ ds, sfDecodeFilePure bs = some ds → ∀ d ∈ ds, DeclPre d)
    (hMvTcLoc : ∀ blk : BitVec 64, blk ≠ 0#64 → SfMvTcInvLocal slabPtr blk MvTcInv)
    (hStepMvSafe : ∀ (nbTbl blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        ro.addr "lk_sf_native_bin_table" = some nbTbl →
        blk ≠ 0#64 → univDecodeModeVBlobPure mv_kissat = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declIn DeclPre EnvInv TcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) slabPtr (blk + 400#64)
          (lkSfV2ModeVBlkInv MvTcInv slabPtr blk rsl ev roH pm cw cs pins np nbTbl
            (BitVec.ofNat 64 entries.length) pCb pExec pes mvM) (fun q => q = blk))
    (hStepMvSound : ∀ (blk envRaw stRaw declsPtr : BitVec 64),
      lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr (blk + 400#64))
    (hm0 : (bytes filePtr bs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hQ : ∀ (rc64 hits : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop),
      ((if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_init ⋆ Rh) m' → Q (rc64, ()) m') :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_check_single_file_std3.body
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧
        (rc64 = 0#64 → ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧ SfStreamSoundCastB8))
      (fun _ _ _ _ => False) := by
  obtain ⟨pTbl, pCnt, pMv, pLen, _, Rmv, _, haTbl, haCnt, haMv, haLen, _, hmMv, _, hld⟩ :=
    rodataMemAt_extract_v2_count hconf
  have hpMvNe : pMv ≠ 0#64 := hMvPtrNe pMv haMv
  have hLenNe : BitVec.ofNat 64 mv_kissat.length ≠ 0#64 := by rw [mv_kissat_length_eq]; decide
  have hLenM : SpecMono (lkSfV2BuiltinMvLenRoSpec ro) := by
    rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, n, hp, hl, hq⟩ hQ'; exact ⟨p, n, hp, hl, hQ' _ _ hq⟩
  have hPtrM : SpecMono (lkSfV2BuiltinMvPtrRoSpec ro) := by
    rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, hp, hq⟩ hQ'; exact ⟨p, hp, hQ' _ _ hq⟩
  let S_ar : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
    fun xs m Q _ =>
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_arena_native.body xs m Q (fun _ _ _ _ => False)
  have hArM : SpecMono S_ar := fun xs m Q1 Q2 _ _ h hQ' =>
    wpRoInd_mono hQ' (fun _ _ _ _ x => x) _ m h
  refine lk_sf_v2_check_single_file_std3_wp ro Γ Ψ hLenM hPtrM hArM hMvLen hMvPtr hArenaFn
    _ m0 _ _ ?_
  refine ⟨pLen, BitVec.ofNat 64 mv_kissat.length, haLen, (hld m0 hdisj0).2, ?_⟩
  dsimp only; rw [ite_eq_left hLenNe]; refine ⟨pMv, haMv, ?_⟩
  exact lk_sf_v2_check_arena_native_total_safe_and_sound ro Γ Ψ hInM hOutM hMal hFree hEnvInit
    hEnvDest hEnvI hTcI hStInit hStDest hHkInit hTblPtr hTblCnt hRtInit hAddReg hRtDest hMalRo
    hRunFn hDecFile hDecMv hFreeMv hFreeArr hDeclOut hDeclsH hFileFn hModeVFn (R_mv := emp)
    (mvBs := mv_kissat) hFileNe hBsFit hdisj0 (fun _ => by rw [mv_kissat_length_eq]; decide)
    (fun _ => sfModeVBlobHeaderSafe_mv_kissat) (fun _ => Or.inr ⟨Rmv, hmMv⟩)
    (fun _ => hCb) (fun _ => hEx) (fun _ => haTbl)
    (fun _ => ⟨haCnt, fun m hd => (hld m hd).1⟩)
    (fun _ => by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hEntLe)
    hBsPre (fun _ => hMvTcI) (fun _ => hMvTcLoc)
    (fun h0 => absurd h0 hpMvNe) (fun h0 => absurd h0 hpMvNe)
    (fun _ blk rsl ev roH pm cw cs pins np pes mvM =>
      hStepMvSafe pTbl blk rsl ev roH pm cw cs pins np pes mvM haTbl)
    (fun _ => hStepMvSound) (by rw [sep_emp]; fperm hm0) hQ

/-! ## 5. 5-Arg 1-Input `NativeAbi` & Exact `ArenaSpecLiftNoWrap` (`byteSemRoRel8M`) -/

/-- Canonical exported symbol name for the 1-input V2 `<= std3` native entrypoint. -/
@[expose] def lkSfV2SingleFileStd3EntrySym : String := "lk_sf_v2_check_single_file_std3"

/-- Canonical 5-arg 1-input `NativeAbi` for `lk_sf_v2_check_single_file_std3`
(`[i64, i64, i64, i64, i64] → [i64]`, writing `hits` to `out_hits_ptr`). -/
@[expose] def lkSfV2SingleFileStd3Abi (slabLen : Nat) : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .scratchLen 0, .ptr 0, .len 0, .scratchPtr 1]
    #[slabLen, 8] #[(1, 8)]

theorem lkSfV2SingleFileStd3Abi_scratchWellFormed (slabLen : Nat) :
    (lkSfV2SingleFileStd3Abi slabLen).scratchWellFormed = true := rfl

theorem lkSfV2SingleFileStd3Abi_wellFormed_one (slabLen : Nat) :
    (lkSfV2SingleFileStd3Abi slabLen).wellFormed 1 = true := rfl

/-- Decidable 1-input domain guard for `lk_sf_v2_check_single_file_std3` parameterized by
`slabLen` and `maxArena` (e.g. `maxNativeArenaBytes` or `8 * 1024 * 1024` for `byteSemRoRel8M`). -/
@[expose] def lkSfV2SingleFileStd3Dom (slabLen maxArena : Nat) : NativeDom :=
  fun ins => nativeArenaDom (lkSfV2SingleFileStd3Abi slabLen) maxArena ins &&
    decide (4096 ≤ slabLen) && decide (ins.size = 1)

theorem lkSfV2SingleFileStd3Dom_of_len {slabLen maxArena : Nat} {bs : List UInt8}
    (h4096 : 4096 ≤ slabLen) (hlen : bs.length + (slabLen + 8) ≤ maxArena) :
    lkSfV2SingleFileStd3Dom slabLen maxArena #[bs] = true := by
  unfold lkSfV2SingleFileStd3Dom nativeArenaDom NativeAbi.guardDom
    lkSfV2SingleFileStd3Abi NativeAbi.ofArgs
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨rfl, ?_⟩, h4096⟩, rfl⟩
  simpa [Array.foldl, Nat.add_assoc] using hlen

theorem lkSfV2SingleFileStd3Dom_implies_arenaDom {slabLen maxArena : Nat} {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3Dom slabLen maxArena ins = true) :
    nativeArenaDom (lkSfV2SingleFileStd3Abi slabLen) maxArena ins = true ∧
    4096 ≤ slabLen ∧ ins.size = 1 := by
  unfold lkSfV2SingleFileStd3Dom at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩

/-- Policy-free universal 1-input `std3` native postcondition: `obs.rc = 0#64` implies exact pure
decode `sfDecodeFilePure bs = some ds`, `WFStd3CastB (fun k => k ≤ 8)`, `TrEnvCastB`,
`EnvFreshAligned`, `VEnv.empty.LE env'`, `¬ ∃ t, HasTypeCastB ... False`, and 8-byte `hits`. -/
@[expose] def lkSfV2SingleFileStd3Post : NativePost :=
  fun ins obs => obs.outs.size = 1 ∧ obs.outs[0]!.length = 8 ∧
    match ins[0]? with
    | none => True
    | some bs =>
      obs.rc = 0#64 → ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧ SfStreamSoundCastB8

variable {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
variable (hDecShort : Γ.Has "lk_sf_decode_file" sfDecodeFileShortSpec)
variable (hBsPreAll : ∀ bs ds, sfDecodeFilePure bs = some ds → ∀ d ∈ ds, DeclPre d)
variable (hMvTcLocAll : ∀ slabPtr blk : BitVec 64, blk ≠ 0#64 → SfMvTcInvLocal slabPtr blk MvTcInv)
variable (hStepMvSafeAll : ∀ (slabPtr nbTbl blk rsl ev roH pm cw cs pins np : BitVec 64)
  (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
  ro.addr "lk_sf_native_bin_table" = some nbTbl →
  blk ≠ 0#64 → univDecodeModeVBlobPure mv_kissat = some mvM →
  1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
  SfDeclStepTotalSafe S_declIn DeclPre EnvInv TcInv
    (sfModeVRootsBag rsl ev roH pm cw cs pes) slabPtr (blk + 400#64)
    (lkSfV2ModeVBlkInv MvTcInv slabPtr blk rsl ev roH pm cw cs pins np nbTbl
      (BitVec.ofNat 64 entries.length) pCb pExec pes mvM) (fun q => q = blk))
variable (hStepMvSoundAll : ∀ (slabPtr blk envRaw stRaw declsPtr : BitVec 64),
  lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
    (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
    slabPtr 0#64 stRaw envRaw declsPtr (blk + 400#64))

include hInM hOutM hMal hFree hEnvInit hEnvDest hEnvI hTcI hStInit hStDest hHkInit hTblPtr
  hTblCnt hRtInit hAddReg hRtDest hMalRo hRunFn hDecFile hDecMv hFreeMv hFreeArr hDeclOut
  hDeclsH hFileFn hModeVFn hconf hEntLe hMvPtrNe hMvLen hMvPtr hArenaFn hCb hEx hMvTcI
  hSlabFit hDecShort hBsPreAll hMvTcLocAll hStepMvSafeAll hStepMvSoundAll in
/-- **Exact `ArenaSpecLiftNoWrap` for `lk_sf_v2_check_single_file_std3`** matching
`byteSemRoRel8M`'s `x64_spec_byteSemRoRel8M_of_roBuild` (`[i64, i64, i64, i64, i64] → [i64]`,
writing `hits` to `out_hits_ptr`, `XPost := False`, `0` leaks)! -/
theorem lk_sf_v2_check_single_file_std3_arenaSpecLiftNoWrap {domOk : NativeDom}
    (hDomOk : ∀ ins, domOk ins = true → ins.size = 1 ∧ ins[0]!.length < 2 ^ 64) :
    ArenaSpecLiftNoWrap ro.mem (lkSfV2SingleFileStd3Abi slabLen) domOk lkSfV2SingleFileStd3Post
      (Func.wpRoInd ro Γ Ψ lk_sf_v2_check_single_file_std3.body) := by
  intro ins hdom inBufs scrBufs hin hscr _ _ m0 hm hdisjRo
  obtain ⟨hsz, hBsFit⟩ := hDomOk ins hdom
  rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
  have hli1 : inBufs.length = 1 := hli.trans hsz
  rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | _⟩ <;> try (cases hli1)
  rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | ⟨⟨hitsPtr, hb⟩, _ | _⟩⟩ <;> try (cases hls)
  have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
  have hsb : sb = List.replicate slabLen 0 := by
    simpa [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs] using
      hgs 0 (by simp [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs])
  have hhb : hb = List.replicate 8 0 := by
    simpa [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs] using
      hgs 1 (by simp [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs])
  subst hfb; subst hsb; subst hhb
  have hArgs : nativeArgs [(filePtr, ins[0]!)]
      [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
      (lkSfV2SingleFileStd3Abi slabLen).args.toList =
      (slabPtr, BitVec.ofNat 64 slabLen, filePtr, BitVec.ofNat 64 ins[0]!.length, hitsPtr, ()) := by
    simp [nativeArgs, evalNativeArg, lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs,
      List.length_replicate]; rfl
  rw [hArgs]
  have hdisj0 : m0.inter ro.mem = ∅ := by
    apply ext_getElem?; intro k
    have hk : (ro.mem.inter m0)[k]? = none := by rw [hdisjRo]; exact getElem?_empty
    rw [inter_eq, getElem?_inter] at hk; rw [inter_eq, getElem?_inter, getElem?_empty]
    by_cases hr : k ∈ ro.mem
    · rw [ite_eq_left hr]; cases hm0k : m0[k]? with
      | none => rfl
      | some _ =>
        rw [ite_eq_left (mem_iff_isSome_getElem?.mpr (by simp [hm0k]))] at hk
        obtain ⟨_, hb⟩ := Option.isSome_iff_exists.mp (mem_iff_isSome_getElem?.mp hr)
        rw [hb] at hk; cases hk
    · rw [ite_eq_right hr]
  have hCell0 : Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) = cell64 hitsPtr 0#64 := by
    change Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) =
      Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At hitsPtr)
    rw [show List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt by decide]
  have hReg : (bytes filePtr ins[0]! ⋆ region slabPtr slabLen ⋆ cell64 hitsPtr 0#64) m0 := by
    dsimp only [arenaMem] at hm; rw [sep_emp, sep_emp, hCell0] at hm
    rcases sep_iff.mp hm with ⟨mA, mB, hu1, hd1, hmA, hmB⟩
    rcases sep_iff.mp hmB with ⟨mB1, mB2, hu2, hd2, hmB1, hmB2⟩
    have h1 : (bytes filePtr ins[0]! ⋆ (region slabPtr slabLen ⋆ cell64 hitsPtr 0#64)) m0 :=
      sep_iff.mpr ⟨mA, mB, hu1, hd1, hmA, sep_iff.mpr ⟨mB1, mB2, hu2, hd2,
        ⟨List.replicate slabLen 0, List.length_replicate, hmB1.symm⟩, hmB2⟩⟩
    fperm h1
  have hMkOut : ∀ (m' : Mem 64) (hits : BitVec 64) (Rh : Mem 64 → Prop),
      ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hits) ⋆
       (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp) ⋆ Rh) m' →
      ∃ outs : NativeOutputs,
        ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
          (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧ outs.size = 1 ∧ outs[0]!.length = 8 := by
    intro m' hits Rh hm'
    have hCell : ∃ v Rh', (cell64 hitsPtr v ⋆ Rh') m' := by
      by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh] at hm'; exact ⟨0#64, _, by fperm hm'⟩
      · rw [ite_eq_right hh, ite_eq_right hh] at hm'; exact ⟨hits, _, by fperm hm'⟩
    obtain ⟨v, Rh', hmV⟩ := hCell
    have hld : m'.loadBytes hitsPtr 8 = some (Int.toBytes 8 v.toInt) := by
      have h0 := loadBytes_sep_At (a := hitsPtr) (bs := Int.toBytes 8 v.toInt)
        (by rw [Int.toBytes_length]; decide) hmV
      rwa [Int.toBytes_length] at h0
    exact ⟨#[Int.toBytes 8 v.toInt], ArenaReadsOuts.singleton (j := 1) (len := 8)
      (bs := Int.toBytes 8 v.toInt) (by simpa using hld), rfl, by simp [Int.toBytes_length]⟩
  have hSlabTn : (BitVec.ofNat 64 slabLen).toNat = slabLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit]
  by_cases hfp0 : filePtr = 0#64
  · subst hfp0
    obtain ⟨_, _, pMv, pLen, _, _, _, _, _, haMv, haLen, _, _, _, hld⟩ :=
      rodataMemAt_extract_v2_count hconf
    have hLenNe : BitVec.ofNat 64 mv_kissat.length ≠ 0#64 := by rw [mv_kissat_length_eq]; decide
    have hLenM : SpecMono (lkSfV2BuiltinMvLenRoSpec ro) := by
      rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, n, hp, hl, hq⟩ hQ'; exact ⟨p, n, hp, hl, hQ' _ _ hq⟩
    have hPtrM : SpecMono (lkSfV2BuiltinMvPtrRoSpec ro) := by
      rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, hp, hq⟩ hQ'; exact ⟨p, hp, hQ' _ _ hq⟩
    let S_ar : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
      fun xs m Q _ =>
        Func.wpRoInd ro Γ Ψ lk_sf_v2_check_arena_native.body xs m Q (fun _ _ _ _ => False)
    have hArM : SpecMono S_ar := fun xs m Q1 Q2 _ _ h hQ' =>
      wpRoInd_mono hQ' (fun _ _ _ _ x => x) _ m h
    have hmNull : (region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
        (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
        (bytes 0#64 ins[0]! ⋆ if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by
      rw [hSlabTn]; by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
      · rw [ite_eq_right hh, ite_eq_right hh]
        have h1 := sep_mono (P := cell64 hitsPtr 0#64)
          (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
          (by fperm hReg)
        fperm h1
    refine lk_sf_v2_check_single_file_std3_wp ro Γ Ψ hLenM hPtrM hArM hMvLen hMvPtr hArenaFn
      _ m0 _ _ ?_
    refine ⟨pLen, BitVec.ofNat 64 mv_kissat.length, haLen, (hld m0 hdisj0).2, ?_⟩
    dsimp only; rw [ite_eq_left hLenNe]; refine ⟨pMv, haMv, ?_⟩
    refine wpRoInd_mono ?_ (fun _ _ _ _ x => x) _ m0
      (lk_sf_v2_check_arena_native_nullFile_wp ro Γ Ψ hFree hRtInit hAddReg hRtDest hMalRo hRunFn
        hDecShort hdisj0 hmNull)
    rintro ⟨rc64, ⟨⟩⟩ m' ⟨hrcNe, Rh, hm'⟩
    obtain ⟨outs, hRO, hSzO, hLenO⟩ := hMkOut m' 0#64 (bytes 0#64 ins[0]! ⋆ Rh) (by fperm hm')
    refine ⟨outs, hRO, hSzO, hLenO, ?_⟩
    rw [Array.getElem?_eq_getElem (by omega)]; exact fun h0 => absurd h0 hrcNe
  · have hmFull : (bytes filePtr ins[0]! ⋆ region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
        (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
        (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by
      rw [hSlabTn]; by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
      · rw [ite_eq_right hh, ite_eq_right hh]
        have h1 := sep_mono (P := cell64 hitsPtr 0#64)
          (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
          (by fperm hReg)
        fperm h1
    have hWp := lk_sf_v2_check_single_file_std3_total_safe_and_sound ro Γ Ψ hInM hOutM hMal hFree
      hEnvInit hEnvDest hEnvI hTcI hStInit hStDest hHkInit hTblPtr hTblCnt hRtInit hAddReg hRtDest
      hMalRo hRunFn hDecFile hDecMv hFreeMv hFreeArr hDeclOut hDeclsH hFileFn hModeVFn hconf hEntLe
      hMvPtrNe hMvLen hMvPtr hArenaFn hCb hEx hMvTcI hfp0 hBsFit hdisj0 (hBsPreAll ins[0]!)
      (hMvTcLocAll slabPtr) (hStepMvSafeAll slabPtr) (hStepMvSoundAll slabPtr) hmFull
      (Q := fun (_, ()) m' => ∃ outs : NativeOutputs,
        ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
          (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧ outs.size = 1 ∧ outs[0]!.length = 8)
      (fun _ hits m' Rh hm' => hMkOut m' hits Rh hm')
    refine wpRoInd_mono ?_ (fun _ _ _ _ x => x) _ m0 hWp
    rintro ⟨rc64, ⟨⟩⟩ m' ⟨⟨outs, hRO, hSzO, hLenO⟩, hSnd⟩
    refine ⟨outs, hRO, hSzO, hLenO, ?_⟩
    rw [Array.getElem?_eq_getElem (by omega)]
    rw [getElem!_pos ins 0 (by omega)] at hSnd; exact hSnd

include hInM hOutM hMal hFree hEnvInit hEnvDest hEnvI hTcI hStInit hStDest hHkInit hTblPtr
  hTblCnt hRtInit hAddReg hRtDest hMalRo hRunFn hDecFile hDecMv hFreeMv hFreeArr hDeclOut
  hDeclsH hFileFn hModeVFn hconf hEntLe hMvPtrNe hMvLen hMvPtr hArenaFn hCb hEx hMvTcI
  hSlabFit hDecShort hBsPreAll hMvTcLocAll hStepMvSafeAll hStepMvSoundAll in
/-- Direct `lkSfV2SingleFileStd3Dom slabLen maxArena` corollary of
`lk_sf_v2_check_single_file_std3_arenaSpecLiftNoWrap` (for `maxArena = 8 * 1024 * 1024` in
`byteSemRoRel8M` or `maxNativeArenaBytes`)! -/
theorem lk_sf_v2_check_single_file_std3_arenaSpecLiftNoWrap_dom {maxArena : Nat}
    (hArenaFit : maxArena < 2 ^ 64) :
    ArenaSpecLiftNoWrap ro.mem (lkSfV2SingleFileStd3Abi slabLen)
      (lkSfV2SingleFileStd3Dom slabLen maxArena) lkSfV2SingleFileStd3Post
      (Func.wpRoInd ro Γ Ψ lk_sf_v2_check_single_file_std3.body) :=
  lk_sf_v2_check_single_file_std3_arenaSpecLiftNoWrap ro Γ Ψ hInM hOutM hMal hFree hEnvInit
    hEnvDest hEnvI hTcI hStInit hStDest hHkInit hTblPtr hTblCnt hRtInit hAddReg hRtDest hMalRo
    hRunFn hDecFile hDecMv hFreeMv hFreeArr hDeclOut hDeclsH hFileFn hModeVFn hconf hEntLe hMvPtrNe
    hMvLen hMvPtr hArenaFn hCb hEx hMvTcI hSlabFit hDecShort hBsPreAll hMvTcLocAll hStepMvSafeAll
    hStepMvSoundAll fun ins hd => by
      obtain ⟨hA, _, hsz⟩ := lkSfV2SingleFileStd3Dom_implies_arenaDom hd
      refine ⟨hsz, ?_⟩
      unfold nativeArenaDom NativeAbi.guardDom lkSfV2SingleFileStd3Abi NativeAbi.ofArgs at hA
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
      have hTot := hA.2
      cases ins with
      | mk l =>
        rcases l with _ | ⟨bs, _ | _⟩ <;> try (cases hsz)
        simp only [List.map, List.sum_cons, List.sum_nil] at hTot
        change bs.length < 2 ^ 64; omega

end V2ArenaTop

end

#assert_std3 lkSfV2CheckArenaNative_total_safe_and_sound
#assert_std3 lk_sf_v2_check_file_from_empty_total_safe_and_sound
#assert_std3 lk_sf_v2_check_file_mode_v_with_jit_total_safe_and_sound
#assert_std3 lk_sf_v2_check_arena_native_nullFile_wp
#assert_std3 lk_sf_v2_check_arena_native_total_safe_and_sound
#assert_std3 lk_sf_v2_check_single_file_std3_total_safe_and_sound
#assert_std3 lkSfV2SingleFileStd3EntrySym
#assert_std3 lkSfV2SingleFileStd3Abi
#assert_std3 lkSfV2SingleFileStd3Abi_scratchWellFormed
#assert_std3 lkSfV2SingleFileStd3Abi_wellFormed_one
#assert_std3 lkSfV2SingleFileStd3Dom
#assert_std3 lkSfV2SingleFileStd3Dom_of_len
#assert_std3 lkSfV2SingleFileStd3Dom_implies_arenaDom
#assert_std3 lkSfV2SingleFileStd3Post
#assert_std3 lk_sf_v2_check_single_file_std3_arenaSpecLiftNoWrap
#assert_std3 lk_sf_v2_check_single_file_std3_arenaSpecLiftNoWrap_dom

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpTop
