/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeaves
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndLast2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Concrete Plain-Mode Aligned `sfEnvAddDecl0Spec` (`ax`/`defn`/`thm`/`quot`)
(`SingleFile/UnivV2QuotAndNonIndSoundPlainAddDecl`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Constructively discharges `lkCheckNameSpec`, `sfEnvAddConst0Spec`, `sfExprCheckStructuralGenSpec`,
`sfEnvUpdateCleanSingleGenSpec`, `sfDecRealSpec`, idempotent `sfEnvAddQuot0Spec`, and
`sfEnvAddDecl0Spec` (`axDecl`, `defnDecl`, `thmDecl`) directly from the concrete aligned Plain-mode
two-zone state (`v2AdPlainAlignRunMem` + `v2AdPlain_4adapters_Γ1b_unsync`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainAddDecl

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsNameLevelCtors (lkStringMemAt)
open Env.Decl Env.Spec Env.Quot Env.ProofsEnv Env.ProofsEnvMut Env.ProofsUpstreamBase
open Env.AddDecl Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkExpVoidCps lkExpValCps)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpState (lkTcEnvVerTag lkExprMapMem lkExprPsetMem lkTcStateMem)
open Kernel KernelV2 Wp Wp2
open FullWpCanon FullWpDecode FullWpL1Env FullWpL1Check FullWpL2Api
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeAddDeclBase
open UnivAddDeclLeafTotalSafeBase (lkHeapObj_hdr_sep)
open UnivAddDeclCoreWpBase (sep_tighten_r)
open UnivArenaSnapWpBase UnivArenaSnapWpExprBase UnivArenaSnapWpCleanCore
open UnivArenaSnapWpZone UnivArenaSnapWpZoneOps
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp heapReach_mono_root)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches sfSafeTcInv_to_sfTcCaches)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_dec)
open UnivV2SimpleIndSafeSpecs (v2ExtFramedSplit v2EnvExtSplit v2EnvExtSplit_to_extFramed
  v2TcCacheBufs v2EnvContainsSpec v2EnvAddConstSpec)
open UnivV2CapstoneWireInd (v2_envContains_of_local)
open UnivV2CapstoneWireIndLast2 (v2_envAddConst_of_local)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignPostLeavesUnsync (v2AdPlainAlignRunMem v2AdPlain_4adapters_Γ1b_unsync)
open UnivV2Std3GateWpTop (LkDeclStd3GateOk)
open scoped LeanQbe.T.FC

attribute [local irreducible] sfL1WpEnv sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2QuotAndNonIndSoundPlainAddDecl leaked arch imports: {arch.toList}"

private theorem pz_tcCacheBufs_framed {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) :
    LkExtFramed (v2TcCacheBufs td) (td.mem (H, ext) stRaw rt pool envRaw) := by
  intro q c hq mT hmT
  obtain ⟨hCsWf, hBufEq, _, hmCs⟩ := sfSafeTcInv_to_sfTcCaches hTc hmT
  have hq' : (lkDecodeTcToSfCaches td).bufLive q = some c := by rw [hBufEq]; exact hq
  exact sep_mem_of_left (by fperm hmCs : ((lkDecodeTcToSfCaches td).mem stRaw ⋆ _) mT)
    fun _ hC => UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := stRaw) hCsWf q c hq' _ hC

private theorem pz_envData_mem_base {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {mE : Mem 64} (hm : ed.mem (H, ext) envRaw mE) : envRaw ∈ mE := by
  unfold LkDecodeEnvData.mem at hm; by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm
    exact region_mem_base (by decide) (lkEnvFullMem_to_region64_d2 hm.2.2)
  · rw [ite_eq_right hes] at hm
    cases htk : ed.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ =>
      rw [htk] at hm
      exact sep_mem_of_left (by fperm hm.2.2 :
        (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆ _)
        mE) fun _ hf => region_mem_base (by decide) (lkEnvFullMem_to_region64_d2 hf)

private theorem pz_envData_mem_es {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {mE : Mem 64} (hes : ed.es ≠ 0#64) (hm : ed.mem (H, ext) envRaw mE) :
    ed.es ∈ mE := by
  unfold LkDecodeEnvData.mem at hm; rw [ite_eq_right hes] at hm
  cases htk : ed.tokEs with
  | none => rw [htk] at hm; exact False.elim hm
  | some aSz =>
    rw [htk] at hm; rcases hm with ⟨hslen, hlv, hsp⟩
    have hS : ((lkEnvSlots ed.es ed.slots ⋆
        lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) aSz) ⋆
        lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen) mE := by
      fperm hsp
    refine sep_mem_of_left hS fun _ hA => ?_
    have hreg := sep_mono (P := lkEnvSlots ed.es ed.slots) (fun _ hs => by
      have hle := hlv.2.2.1; have hnw := hlv.2.2.2.2
      have hr := lkEnvSlots_to_region ed.es ed.slots (by omega) hs
      rwa [hslen] at hr) hA
    exact lkDecodeRawLive_region_mem_base hlv hreg

private theorem pz_extFramed_of_split {H : LkHeapMap} {ext : AllocMap}
    {rt stRaw envRaw : BitVec 64} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {F : Mem 64 → Prop} (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td F) :
    LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) := by
  intro q c hqc mAll hmAll
  rcases hSp q c hqc with ⟨h0, _⟩ | rfl | rfl | ⟨hes, rfl⟩ | hBuf | hInF
  · exact absurd rfl h0
  · exact sep_mem_of_left (by fperm hmAll :
      (td.mem (H, ext) q rt 0#64 envRaw ⋆ (ed.mem (H, ext) envRaw ⋆ F)) mAll)
      fun _ hT => td.mem_base hT
  · exact sep_mem_of_left (by fperm hmAll :
      (ed.mem (H, ext) q ⋆ (td.mem (H, ext) stRaw rt 0#64 q ⋆ F)) mAll)
      fun _ hE => pz_envData_mem_base hE
  · exact sep_mem_of_left (by fperm hmAll :
      (ed.mem (H, ext) envRaw ⋆ (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ F)) mAll)
      fun _ hE => pz_envData_mem_es hes hE
  · exact sep_mem_of_left (by fperm hmAll :
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ (ed.mem (H, ext) envRaw ⋆ F)) mAll)
      fun _ hT => pz_tcCacheBufs_framed hTc q c hBuf _ hT
  · exact sep_mem_of_left (by fperm hmAll :
      (F ⋆ (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw)) mAll) hInF


/-! ## 3. Constructive `sfEnvAddDecl0Spec` on Aligned Plain-Mode State (`ax`/`defn`/`thm`/`quot`) -/

private theorem pz_lkEnvSlots_det :
    ∀ {base : BitVec 64} {s1 s2 : List LkEnvSlot} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      s1.length = s2.length → (lkEnvSlots base s1 ⋆ R1) m → (lkEnvSlots base s2 ⋆ R2) m →
      s1 = s2
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, [], _ :: _, _, _, _, hl, _, _ => by cases hl
  | _, _ :: _, [], _, _, _, hl, _, _ => by cases hl
  | base, a :: as, b :: bs, R1, R2, m, hl, h1, h2 => by
    simp only [lkEnvSlots] at h1 h2
    rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
    unfold LkEnvSlot.atPtr at h1 h2
    have e0 : a0 = b0 := Option.some.inj
      ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
    have e1 : a1 = b1 := Option.some.inj
      ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
    have e2 : a2 = b2 := Option.some.inj
      ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
    have e3 : a3 = b3 := Option.some.inj
      ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
    subst e0 e1 e2 e3
    exact congrArg _ (pz_lkEnvSlots_det (Nat.succ.inj hl) (by fperm h1) (by fperm h2))

private theorem pz_lkEnvFullMem_det {env es1 cap1 len1 tm1 ver1 up1 ug1
    es2 cap2 len2 tm2 ver2 up2 ug2 : BitVec 64} {qi1 tl1 qi2 tl2 : BitVec 32}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (lkEnvFullMem env es1 cap1 len1 tm1 qi1 tl1 ver1 up1 ug1 ⋆ R1) m)
    (h2 : (lkEnvFullMem env es2 cap2 len2 tm2 qi2 tl2 ver2 up2 ug2 ⋆ R2) m) :
    es1 = es2 ∧ cap1 = cap2 ∧ len1 = len2 ∧ tm1 = tm2 ∧ qi1 = qi2 ∧ tl1 = tl2 ∧
    ver1 = ver2 ∧ up1 = up2 ∧ ug1 = ug2 := by
  unfold lkEnvFullMem lkEnvStructMem at h1 h2
  have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  have eq32 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ P1) m → (cell (t := i32) a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell (by decide) ha).symm.trans (loadVal_cell (by decide) hb))
  exact ⟨eq64 (by fperm h1) (by fperm h2), eq64 (by fperm h1) (by fperm h2),
    eq64 (by fperm h1) (by fperm h2), eq64 (by fperm h1) (by fperm h2),
    eq32 (by fperm h1) (by fperm h2), eq32 (by fperm h1) (by fperm h2),
    eq64 (by fperm h1) (by fperm h2), eq64 (by fperm h1) (by fperm h2),
    eq64 (by fperm h1) (by fperm h2)⟩

private theorem pz_liveCtor_objTag {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (htag : tag < 256) (hQ : Q (BitVec.ofNat 32 tag, ()) m) :
    lkObjTagSpec (p, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hdr, _, htg, _, _, hmC⟩ := liveCtor_sep hinv hc
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hc.2.1]; decide)]
  refine ⟨hdr, _, by fperm hmC, ?_⟩
  have hEq : hdr.tag.setWidth 32 = BitVec.ofNat 32 tag := by
    apply BitVec.eq_of_toNat_eq; wnf; omega
  rwa [hEq]

private theorem pz_liveCtor_fieldCell {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (i : Nat) (hi : i < objs.length) :
    ∃ R : Mem 64 → Prop, (cell64 (p + BitVec.ofNat 64 (8 + i * 8)) (objs[i]'hi) ⋆ R) m := by
  obtain ⟨hdr, R0, _, _, hfit, hmC⟩ := liveCtor_sep hinv hc
  have hcell := univ_array64_cell_at hi (by omega)
    (R := LeanObjHdr.bytesRep.atPtr p hdr ⋆ bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
      R0) (m := m) (by fperm hmC)
  have haddr : p + BitVec.ofNat 64 (8 + i * 8) = p + 8#64 + BitVec.ofNat 64 (i * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
  exact ⟨_, by rwa [haddr]⟩

private theorem pz_liveCtor_fieldGet {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i64]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (i : Nat) (hi : i < objs.length) (hQ : Q (objs[i]'hi, ()) m) :
    lkFieldGetSpec i (p, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨R, hcell⟩ := pz_liveCtor_fieldCell hinv hc i hi; exact ⟨objs[i]'hi, R, hcell, hQ⟩

private theorem pz_liveCtor_ctorGet0 {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {a : BitVec 64} {tl : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i64]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag (a :: tl) sc)
    (hQ : Q (a, ()) m) : lkCtorGetSpec (p, 0#32, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨R0, hm0⟩ := pz_liveCtor_fieldCell hinv hc 0 (by simp)
  have hEq : p + BitVec.ofNat 64 (8 + 0 * 8) =
      p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) := by rw [BitVec.add_assoc]; rfl
  exact ⟨a, R0, hEq ▸ hm0, hQ⟩

private theorem pz_liveCtor_scalarU8 {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {b0 : UInt8} {tl : List UInt8} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs (b0 :: tl))
    (hQ : Q (b0.toBitVec.setWidth 32, ()) m) :
    lkScalarU8GetSpec (objs.length * 8) (p, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨_, _, _, _, hfit, hmC⟩ := liveCtor_sep hinv hc
  have hB : bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) (b0 :: tl) =
      (cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8)) b0.toBitVec ⋆
        bytes (p + BitVec.ofNat 64 (8 + objs.length * 8) + 1#64) tl) := by
    have hsp := bytes_append_split (p + BitVec.ofNat 64 (8 + objs.length * 8)) [b0] tl 1 rfl
      (by simp only [List.cons_append, List.nil_append]; omega)
    rw [show ([b0] : List UInt8) ++ tl = b0 :: tl from rfl] at hsp; rw [hsp]; congr 1
    rw [TypeChecker.EngineWpState.cell_i8_eq_bytes]
    cases b0 with | ofBitVec v => simp
  rw [hB] at hmC; exact ⟨b0.toBitVec, _, by fperm hmC, hQ⟩

private theorem pz_liveExpr_hdr_data {rt e : BitVec 64} {H : LkHeapMap} {eV : LkExpr} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eV) :
    e ≠ 0#64 ∧ isTaggedScalar e = false ∧ ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop),
      hdr.tag.toNat ≤ 11 ∧ 16 + hdr.other.toNat * 8 ≤ hdr.csSz.toNat ∧
      (LeanObjHdr.bytesRep.atPtr e hdr ⋆
        cell64 (e + BitVec.ofNat 64 (8 + hdr.other.toNat * 8)) eV.data ⋆ F) m := by
  have hgo : ∀ {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty e tag objs sc → tag ≤ 11 →
      sc.take 8 = Int.toBytes 8 eV.data.toInt → 8 ≤ sc.length →
      e ≠ 0#64 ∧ isTaggedScalar e = false ∧ ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop),
        hdr.tag.toNat ≤ 11 ∧ 16 + hdr.other.toNat * 8 ≤ hdr.csSz.toNat ∧
        (LeanObjHdr.bytesRep.atPtr e hdr ⋆
          cell64 (e + BitVec.ofNat 64 (8 + hdr.other.toNat * 8)) eV.data ⋆ F) m := by
    intro tag objs sc hc htagLe htake hlen8
    obtain ⟨hdr, R0, htg, hoth, hfit, hmC⟩ := liveCtor_sep hinv hc
    have hsp := bytes_append_split (e + BitVec.ofNat 64 (8 + objs.length * 8))
      (sc.take 8) (sc.drop 8) 8 (by simp [hlen8]) (by rw [List.take_append_drop]; omega)
    rw [List.take_append_drop, htake] at hsp
    have hcell : bytes (e + BitVec.ofNat 64 (8 + objs.length * 8)) (Int.toBytes 8 eV.data.toInt) =
        cell64 (e + BitVec.ofNat 64 (8 + objs.length * 8)) eV.data := rfl
    rw [hcell] at hsp; rw [hsp] at hmC
    have hcsGe : 16 + hdr.other.toNat * 8 ≤ hdr.csSz.toNat := by
      rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
      · obtain ⟨_, hinvS⟩ := hinv
        obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hinvS
        have hcs := (hwf e o ho).2.2.2.2.2.2.1; dsimp only [LkObjCsSzWf] at hcs; rw [hpay] at hcs
        have hEqO : o.hdr = hdr := by
          obtain ⟨Fo, hFo⟩ := lkLiveHeapInv_obj_sep ⟨_, hinvS⟩ ho
          obtain ⟨Fh, hFh⟩ := lkHeapObj_hdr_sep hFo
          exact upHdrAt_det ⟨Fh, hFh⟩ ⟨_, by fperm hmC⟩
        rw [← hEqO]
        have hcsEq := (hcs objs sc rfl).1
        have hothE : o.hdr.other.toNat = objs.length := by rw [hEqO]; exact hoth
        omega
      · cases hp
    exact ⟨hc.1, hc.2.1, hdr, array64 (e + 8#64) objs ⋆
      bytes (e + BitVec.ofNat 64 (8 + objs.length * 8) + 8#64) (sc.drop 8) ⋆ R0,
      by omega, hcsGe, by rw [hoth]; fperm hmC⟩
  have hsb : ∀ d : BitVec 64, scalarToBytes i64 d = Int.toBytes 8 d.toInt := fun d => by
    change Int.toBytes 8 (BitVec.setWidth 64 d).toInt = Int.toBytes 8 d.toInt
    rw [BitVec.setWidth_eq]
  have htk : ∀ (d : BitVec 64) (tl : List UInt8),
      (scalarToBytes i64 d ++ tl).take 8 = Int.toBytes 8 d.toInt := fun d tl => by
    rw [hsb, List.take_append_of_le_length (by rw [Int.toBytes_length]; decide),
      List.take_of_length_le (by rw [Int.toBytes_length]; decide)]
  have hlenS : ∀ (d : BitVec 64) (tl : List UInt8), 8 ≤ (scalarToBytes i64 d ++ tl).length :=
    fun d tl => by rw [hsb, List.length_append, Int.toBytes_length]; omega
  cases eV with
  | bvar _ =>
    rcases he with ⟨_, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | sort _ =>
    rcases he with ⟨_, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | fvar _ =>
    rcases he with ⟨_, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | mvar _ =>
    rcases he with ⟨_, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | const _ _ =>
    rcases he with ⟨_, _, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | app _ _ =>
    rcases he with ⟨_, _, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | lam _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    exact hgo hc (by decide) (htk _ _) (hlenS _ _)
  | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    exact hgo hc (by decide) (htk _ _) (hlenS _ _)
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩
    exact hgo hc (by decide) (htk _ _) (hlenS _ _)
  | lit _ =>
    rcases he with ⟨_, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    exact hgo hc (by decide) (by simpa using htk _ []) (by simpa using hlenS _ [])

private theorem pz_checkNoMf {rt e : BitVec 64} {H : LkHeapMap} {eV : LkExpr} {m : Mem 64}
    {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eV)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    lkCheckNoMVarNoFVarSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨heNe, heNs, hdr, _, htagLe, hcs, hF⟩ := pz_liveExpr_hdr_data hinv he
  dsimp only [lkCheckNoMVarNoFVarSpec]
  rw [ite_eq_right (not_or.mpr ⟨heNe, by rw [heNs]; decide⟩)]
  refine ⟨hdr, _, by fperm hF, ?_⟩
  by_cases ht2 : hdr.tag.setWidth 32 = 2#32
  · rw [ite_eq_left ht2]; exact hQ _
  rw [ite_eq_right ht2]
  have hng : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_setWidth,
      show (11#32 : BitVec 32).toNat = 11 from rfl]
    have hlt8 : hdr.tag.toNat < 256 := hdr.tag.isLt; rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [hng]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right (by omega : ¬ (hdr.csSz.toNat < 16 + hdr.other.toNat * 8))]
  have hOff : e + BitVec.ofNat 64 (8 + hdr.other.toNat * 8) =
      e + 8#64 + (hdr.other.setWidth 64 <<< 3) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hlt := hdr.other.isLt; wnf; omega
  rw [hOff] at hF; exact ⟨eV.data, _, by fperm hF, hQ _⟩

private theorem pz_checkNoLb {rt e : BitVec 64} {H : LkHeapMap} {eV : LkExpr} {m : Mem 64}
    {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eV)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    lkCheckNoLooseBVarsSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨heNe, heNs, hdr, _, _, hcs, hF⟩ := pz_liveExpr_hdr_data hinv he
  dsimp only [lkCheckNoLooseBVarsSpec]
  rw [ite_eq_right (not_or.mpr ⟨heNe, by rw [heNs]; decide⟩)]
  refine ⟨hdr, _, by fperm hF, ?_⟩
  by_cases ht0 :
      hdr.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left ht0]; exact hQ _
  rw [ite_eq_right ht0, ite_eq_right (by omega : ¬ (hdr.csSz.toNat < 16 + hdr.other.toNat * 8))]
  have hOff : e + BitVec.ofNat 64 (8 + hdr.other.toNat * 8) =
      e + 8#64 + (hdr.other.setWidth 64 <<< 3) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hlt := hdr.other.isLt; wnf; omega
  rw [hOff] at hF; exact ⟨eV.data, _, by fperm hF, hQ _⟩

private theorem pz_liveName_to_upNameAt {rt p : BitVec 64} {H : LkHeapMap} {R_bag : Bag}
    {m : Mem 64} (hInv : v2HeapInv H R_bag) (hinv : LkLiveHeapInv rt H m) :
    ∀ {nm : LkName}, HeapReach H (rcSupp R_bag) p → LiveNameIn H p nm → UpNameAt m p nm := by
  intro nm; induction nm generalizing p with
  | anonymous =>
    intro _ h; rw [LiveNameIn, LkName.Realizes] at h; subst h; simp [UpNameAt]
  | str pre bs ih =>
    intro hpR h; rcases h with ⟨pp, sp, hc, hpre, hbs⟩
    have hppR : HeapReach H (rcSupp R_bag) pp :=
      TwoZoneReach.step hpR (Or.inl ⟨1, [pp, sp], _, hc, List.mem_cons_self⟩)
    obtain ⟨hdr, _, htg, _, _, hmC⟩ := liveCtor_sep hinv hc
    obtain ⟨R0, hR0⟩ := pz_liveCtor_fieldCell hinv hc 0 (by simp)
    obtain ⟨R1, hR1⟩ := pz_liveCtor_fieldCell hinv hc 1 (by simp)
    have hhash : UpCell64 m (p + 24#64) (LkName.str pre bs).hash := by
      have hsb : scalarToBytes i64 (LkName.str pre bs).hash =
          Int.toBytes 8 (LkName.str pre bs).hash.toInt := by
        change Int.toBytes 8 (BitVec.setWidth 64 (LkName.str pre bs).hash).toInt = _
        rw [BitVec.setWidth_eq]
      have hcell : bytes (p + BitVec.ofNat 64 (8 + 2 * 8))
          (scalarToBytes i64 (LkName.str pre bs).hash) =
          cell64 (p + 24#64) (LkName.str pre bs).hash := by rw [hsb]; rfl
      rw [show ([pp, sp] : List (BitVec 64)).length = 2 from rfl, hcell] at hmC
      exact ⟨_, by fperm hmC⟩
    have hstr : lkStringMemAt sp bs m := by
      rcases hbs with ⟨_, _, hszLt, ⟨o, sz, arrCap, ulen, ho, _, hpay, rfl⟩ | ⟨_, _, _, _, hp, _⟩⟩
      · obtain ⟨Fs, hFs⟩ := lkLiveHeapInv_obj_sep hinv ho
        dsimp only [LkHeapObj.atPtr] at hFs; rw [hpay] at hFs
        dsimp only [LkObjPayload.atPtr] at hFs
        have hspB := bytes_append_split (sp + 32#64) bs [0] bs.length rfl
          (by simp only [List.length_append, List.length_singleton]; omega)
        rw [hspB] at hFs; exact ⟨hszLt, _, by fperm hFs⟩
      · cases hp
    exact ⟨hc.1, hc.2.1, ⟨hdr, by apply BitVec.eq_of_toNat_eq; rw [htg]; rfl, _, by fperm hmC⟩,
      pp, sp, ⟨R0, by simpa using hR0⟩, ⟨R1, by simpa using hR1⟩, hhash, ih hppR hpre, hstr⟩
  | num pre k ih =>
    intro hpR h; rcases h with ⟨pp, kp, hc, hpre, hk⟩
    have hppR : HeapReach H (rcSupp R_bag) pp :=
      TwoZoneReach.step hpR (Or.inl ⟨2, [pp, kp], _, hc, List.mem_cons_self⟩)
    have hkpR : HeapReach H (rcSupp R_bag) kp :=
      TwoZoneReach.step hpR (Or.inl ⟨2, [pp, kp], _, hc, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    obtain ⟨hdr, _, htg, _, _, hmC⟩ := liveCtor_sep hinv hc
    obtain ⟨R0, hR0⟩ := pz_liveCtor_fieldCell hinv hc 0 (by simp)
    obtain ⟨R1, hR1⟩ := pz_liveCtor_fieldCell hinv hc 1 (by simp)
    have hhash : UpCell64 m (p + 24#64) (LkName.num pre k).hash := by
      have hsb : scalarToBytes i64 (LkName.num pre k).hash =
          Int.toBytes 8 (LkName.num pre k).hash.toInt := by
        change Int.toBytes 8 (BitVec.setWidth 64 (LkName.num pre k).hash).toInt = _
        rw [BitVec.setWidth_eq]
      have hcell : bytes (p + BitVec.ofNat 64 (8 + 2 * 8))
          (scalarToBytes i64 (LkName.num pre k).hash) =
          cell64 (p + 24#64) (LkName.num pre k).hash := by rw [hsb]; rfl
      rw [show ([pp, kp] : List (BitVec 64)).length = 2 from rfl, hcell] at hmC
      exact ⟨_, by fperm hmC⟩
    have hnat : UpNatAt m kp k := by
      unfold UpNatAt
      rcases hk with (⟨hle, rfl⟩ | ⟨hgt, eo, mpA, mpS, mpD, limbs, lcap, ho, _, hpay, hdNe,
          hszEq, hpos, htop, hval⟩) | ⟨_, _, _, _, hp, _⟩
      · rw [ite_eq_left hle]
      · rw [ite_eq_right (by omega)]
        have hwf := hInv.1.1 kp eo ho
        have hlt := hInv.2.2 kp eo mpA mpS mpD limbs lcap hkpR ho hpay
        obtain ⟨F, hF⟩ := lkLiveHeapInv_obj_sep hinv ho
        dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF
        dsimp only [LkObjPayload.atPtr] at hF; rw [ite_eq_right hdNe] at hF
        have hmpSEq : mpS = BitVec.ofNat 32 limbs.length := by
          apply BitVec.eq_of_toNat_eq
          rw [hszEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hmpSEq] at hF
        have hArr : ∀ (base : BitVec 64) (ls : List (BitVec 64)) (Fa : Mem 64 → Prop),
            (array64 base ls ⋆ Fa) m → ∀ i (hi : i < ls.length),
              UpCell64 m (base + BitVec.ofNat 64 (i * 8)) (ls[i]'hi) := by
          intro base ls; induction ls generalizing base with
          | nil => intro _ _ _ hi; exact absurd hi (Nat.not_lt_zero _)
          | cons x xs ihA =>
            intro Fa hma i hi; rw [array64_cons] at hma
            cases i with
            | zero => exact ⟨_, by simpa using (by fperm hma : (cell64 base x ⋆ _) m)⟩
            | succ i' =>
              have h1 := ihA (base + 8#64) (cell64 base x ⋆ Fa) (by fperm hma) i'
                (Nat.lt_of_succ_lt_succ hi)
              have hEq : base + BitVec.ofNat 64 ((i' + 1) * 8) =
                  base + 8#64 + BitVec.ofNat 64 (i' * 8) := by
                rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
              rwa [hEq]
        refine ⟨hwf.1, hwf.2, limbs, mpD, hpos, Nat.lt_trans hlt (by decide), htop, hval,
          ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩, hArr mpD limbs _ (by fperm hF)⟩
      · cases hp
    exact ⟨hc.1, hc.2.1, ⟨hdr, by apply BitVec.eq_of_toNat_eq; rw [htg]; rfl, _, by fperm hmC⟩,
      pp, kp, ⟨R0, by simpa using hR0⟩, ⟨R1, by simpa using hR1⟩, hhash, ih hppR hpre, hnat⟩

private theorem pz_checkDupUnivParams {rt lp : BitVec 64} {H : LkHeapMap} {R_bag : Bag}
    {m : Mem 64} {Q : Post [i32]} (hInv : v2HeapInv H R_bag) (hinv : LkLiveHeapInv rt H m)
    {lps : List LkName} (hlpR : HeapReach H (rcSupp R_bag) lp) (hlp : LiveLpsIn H lp lps)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    lkCheckDupUnivParamsSpec (0#64, lp, ()) m Q (fun _ _ _ _ => False) := by
  have hgo : ∀ (cur : BitVec 64) (xs : List LkName),
      HeapReach H (rcSupp R_bag) cur → LiveLpsIn H cur xs →
      cur ≠ 0#64 ∧ lkUpNameListAt m xs cur := by
    intro cur xs; induction xs generalizing cur with
    | nil =>
      intro _ h; rw [LiveLpsIn, LkListRealizes] at h; subst h
      exact ⟨by decide, by simp [lkUpNameListAt, isTaggedScalar]⟩
    | cons a as ih =>
      intro hcR h; rcases h with ⟨ap, tl, hc, ha, htl⟩
      have haR : HeapReach H (rcSupp R_bag) ap :=
        TwoZoneReach.step hcR (Or.inl ⟨1, [ap, tl], [], hc, List.mem_cons_self⟩)
      have htlR : HeapReach H (rcSupp R_bag) tl := TwoZoneReach.step hcR
        (Or.inl ⟨1, [ap, tl], [], hc, List.mem_cons_of_mem _ List.mem_cons_self⟩)
      obtain ⟨_, htlU⟩ := ih tl htlR htl
      obtain ⟨R0, hR0⟩ := pz_liveCtor_fieldCell hinv hc 0 (by simp)
      obtain ⟨R1, hR1⟩ := pz_liveCtor_fieldCell hinv hc 1 (by simp)
      exact ⟨hc.1, hc.2.1, ap, tl, R0, R1, by simpa using hR0, by simpa using hR1,
        pz_liveName_to_upNameAt hInv hinv haR ha, htlU⟩
  obtain ⟨hne, hUp⟩ := hgo lp lps hlpR hlp
  dsimp only [lkCheckDupUnivParamsSpec]; rw [ite_eq_right hne]
  exact ⟨lps, hUp, hQ _⟩

public section

/-- **Aligned Plain-Mode → `lkCheckNameSpec` (`sfV2Plain_lkCheckNameSpec_of_align`):**
constructively lifts `v2_envContains_of_local` into `lkCheckNameSpec` (with `upEnv = 0#64`)! -/
theorem sfV2Plain_lkCheckNameSpec_of_align {rt envPtr nmPtr : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R_bag : Bag} {nm : LkName} {ed : LkDecodeEnvData} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]}
    (hEnv : sfSafeEnvInv (H, ext) envPtr ed) (hnm : LiveNameIn H nmPtr nm)
    (hnmR : HeapReach H (rcSupp R_bag) nmPtr)
    (hInv : v2HeapInv H (bagAdd ed.bag R_bag))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envPtr ⋆ F) m)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    lkCheckNameSpec (0#64, envPtr, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  have hLoc := v2_envContains_of_local (xs := (0#64, envPtr, nmPtr, ()))
    (Q := fun (c, ()) m' => Q (if c ≠ 0#32 then 2#32 else 0#32, ()) m')
    (X := fun _ _ _ _ => False)
    ⟨rt, H, ext, R_bag, nm, ed, F, hEnv, hnm, hnmR, hInv, hm, fun _ => hQ _⟩
  dsimp only [lkCheckNameSpec, lkEnvContainsSpec, lkEnvFindRawSpec, lkCps]
  dsimp only [lkSfEnvContainsLocalSpec, lkSfEnvFindLocalSpec, lkCps,
    TypeChecker.EngineWpState.lkCps] at hLoc
  by_cases hb : envPtr = 0#64 ∨ nmPtr = 0#64
  · rw [ite_eq_left hb] at hLoc ⊢; exact hQ _
  rw [ite_eq_right hb] at hLoc
  simp only [hb, ↓reduceIte]
  rcases hLoc with ⟨es, cap, R1, hm1, hbr⟩
  have hup0 : ∃ Ru, (cell64 (envPtr + 48#64) 0#64 ⋆ Ru) m :=
    ed.upEnv_zero (by fperm hm : (ed.mem (H, ext) envPtr ⋆ _) m)
  obtain ⟨mE, mR, huE, hdE, hE, _⟩ := sep_iff.mp (by fperm hm : (ed.mem (H, ext) envPtr ⋆ _) m)
  have hmFull : ∃ RF, (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64
      ed.upGen ⋆ RF) m := by
    unfold LkDecodeEnvData.mem at hE; by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hE; rw [hes]; exact ⟨_, sep_iff.mpr ⟨mE, mR, huE, hdE, hE.2.2, rfl⟩⟩
    · rw [ite_eq_right hes] at hE; cases htk : ed.tokEs with
      | none => rw [htk] at hE; exact False.elim hE
      | some _ => rw [htk] at hE; have t := sep_iff.mpr ⟨mE, mR, huE, hdE, hE.2.2, rfl⟩
                  exact ⟨_, by fperm t⟩
  obtain ⟨RF, hRF⟩ := hmFull
  have hEsEq : ed.es = es := Option.some.inj ((loadVal_cell64 (by
    unfold lkEnvFullMem lkEnvStructMem at hRF; fperm hRF)).symm.trans
    (loadVal_cell64 (by fperm hm1)))
  have hCapEq : ed.cap = cap := Option.some.inj ((loadVal_cell64 (by
    unfold lkEnvFullMem lkEnvStructMem at hRF; fperm hRF)).symm.trans
    (loadVal_cell64 (by fperm hm1)))
  subst hEsEq hCapEq
  refine ⟨ed.es, ed.cap, 0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hRF; fperm hRF, ?_⟩
  by_cases hloc : ed.cap ≠ 0#64 ∧ ed.es ≠ 0#64
  · rw [ite_eq_left hloc] at hbr ⊢
    rcases hbr with ⟨sl, kns, qnm, Rs, hp, hlt, hl, hms, hQm, hM, hR⟩
    refine ⟨sl, kns, qnm, Rs, hp, hlt, hl, hms, hQm, hM, ?_⟩
    cases hpr : lkEnvFindSlot sl kns qnm.hash qnm (ed.cap - 1#64)
        (qnm.hash &&& (ed.cap - 1#64)) ed.cap.toNat with
    | some j => rw [hpr] at hR; exact hR
    | none => rw [hpr] at hR; rw [ite_eq_left rfl]; exact hR
  · rw [ite_eq_right hloc] at hbr ⊢; rw [ite_eq_left rfl]; exact hbr

/-- **Aligned Plain-Mode → `sfEnvAddConst0Spec` (`sfV2Plain_sfEnvAddConst0Spec_of_align`):**
constructively lifts `v2_envAddConst_of_local` into `sfEnvAddConst0Spec` (`upEnv = 0#64`,
`allowOw = 0#32`)! -/
theorem sfV2Plain_sfEnvAddConst0Spec_of_align {rt envPtr ciPtr : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R_bag : Bag} {ci : LkConstInfo} {ed : LkDecodeEnvData} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hEnv : v2AlignEnvInv (H, ext) envPtr ed)
    (hRecAr : ∀ rv, ci = .recInfo rv →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hci : LiveCInfoIn H ciPtr ci) (hciR : HeapReach H (rcSupp R_bag) ciPtr)
    (hInv : v2HeapInv H (bagAdd ed.bag R_bag))
    (hSp : v2EnvExtSplit ext envPtr ed F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envPtr ⋆ F) m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData)
        (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp R_bag)) H H' →
      (∀ q c, (∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) →
      (∀ q c, ext' q = some c → (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨
        ((ed.es ≠ 0#64 → q ≠ ed.es) ∧ ext q = some c)) →
      v2EnvExtSplit ext' envPtr ed' F →
      v2AlignEnvInv (H', ext') envPtr ed' →
      v2HeapInv H' (bagAdd ed'.bag R_bag) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ ed'.mem (H', ext') envPtr ⋆ F) m' →
      Q (rc, ()) m') :
    sfEnvAddConst0Spec (rt, 0#64, envPtr, ciPtr, ()) m Q (fun _ _ _ _ => False) := by
  have hup0 : ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m :=
    ed.upEnv_zero (by fperm hm : (ed.mem (H, ext) envPtr ⋆ _) m)
  refine ⟨hrtNe, hEnv.1.1, hup0, ?_⟩
  have hLoc := v2_envAddConst_of_local (xs := (rt, 0#64, envPtr, ciPtr, ())) (m := m) (Q := Q)
    (X := fun _ _ _ _ => False)
    ⟨H, ext, R_bag, ci, ed, F, hrtNe, hEnv.1, hEnv.2, hRecAr, hci, hciR, hInv, hSp, hm,
      fun rc H' ext' ed' m' hle hK hN hE' hAr' hI' _ hm' =>
        have hSp' : v2EnvExtSplit ext' envPtr ed' F := fun q c hqc => by
          rcases hN q c hqc with hEs' | ⟨hne, hq0⟩
          · exact Or.inr (Or.inl hEs')
          · rcases hSp q c hq0 with rfl | ⟨hes0, rfl⟩ | hF0
            · exact Or.inl rfl
            · exact absurd rfl (hne hes0)
            · exact Or.inr (Or.inr hF0)
        hQ rc H' ext' ed' m' hle.to_on (fun q c hq => hK q c (Or.inr hq)) hN hSp'
          ⟨hE', hAr'⟩ hI' hm'⟩
  dsimp only [lkSfEnvAddConstLocalSpec, lkSfEnvInsertCoreLocalSpec, lkCps,
    TypeChecker.EngineWpState.lkCps] at hLoc
  dsimp only [lkEnvInsertCoreSpec]
  by_cases hci0 : ciPtr = 0#64 ∨ isTaggedScalar ciPtr = true
  · rw [ite_eq_left hci0]; rw [ite_eq_left (Or.inr (Or.inr hci0))] at hLoc; exact hLoc
  rw [ite_eq_right hci0]
  rw [ite_eq_right (by rintro (rfl | rfl | hc); exact hrtNe rfl; exact hEnv.1.1 rfl; exact hci0 hc)]
    at hLoc
  have hns : ¬ isTaggedScalar ciPtr = true := fun h => hci0 (Or.inr h)
  dsimp only [lkCinfoKindSpec, lkObjTagSpec] at hLoc ⊢
  rw [ite_eq_right hns] at hLoc ⊢
  rcases hLoc with ⟨hdr, Rh, hmH, hbr0⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  by_cases hk7 : 7 < (hdr.tag.setWidth 32).toNat
  · rw [ite_eq_left hk7] at hbr0 ⊢; exact hbr0
  rw [ite_eq_right hk7] at hbr0 ⊢
  dsimp only [lkCinfoCValFieldSpec] at hbr0 ⊢
  rcases hbr0 with ⟨vp, cv, nm, R1, R2, R3, hm1, hm2, hm3, hbr1⟩
  refine ⟨vp, cv, nm, R1, R2, R3, hm1, hm2, hm3, ?_⟩
  by_cases hnm : nm = 0#64; · rw [ite_eq_left hnm] at hbr1 ⊢; exact hbr1
  rw [ite_eq_right hnm] at hbr1 ⊢
  rcases hbr1 with ⟨qnm, hUpNm, es, cap, len, tm, qi, tl, ver, upEnv, ug, slots, R, hmEnv, hBr⟩
  have hUp0 : upEnv = 0#64 := by
    have hmU : ∃ Ru, (cell64 (envPtr + 48#64) upEnv ⋆ Ru) m := by
      by_cases hc : cap ≠ 0#64 ∧ es ≠ 0#64
      · rw [ite_eq_left hc] at hmEnv; unfold lkEnvFullMem lkEnvStructMem at hmEnv
        exact ⟨_, by fperm hmEnv⟩
      · rw [ite_eq_right hc] at hmEnv; unfold lkEnvFullMem lkEnvStructMem at hmEnv
        exact ⟨_, by fperm hmEnv⟩
    obtain ⟨_, ha⟩ := hmU; obtain ⟨_, hb⟩ := hup0
    exact Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  subst hUp0
  have hAfter : ∀ (R_use : Mem 64 → Prop),
      (cap ≠ 0#64 ∧ es ≠ 0#64 → slots.length = cap.toNat) →
      (lkEnvFullMem envPtr es cap len tm qi tl ver 0#64 ug ⋆
        (if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆ R_use) m →
      lkSfEnvInsertAfterLocalSpec rt envPtr ciPtr nm qnm.hash 0#32 cap len tm m Q →
      (∃ R_out, (lkEnvFullMem envPtr es cap len tm qi tl ver 0#64 ug ⋆
          (if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆ R_out) m ∧
        lkEnvInsertAfterLocalSpec rt envPtr ciPtr nm qnm.hash 0#32
          es cap len tm qi tl ver 0#64 ug slots R_out m Q) := by
    intro R_use hslOpt hmU hA
    have hRehM : SpecMono lkEnvRehashSpec := by
      rintro ⟨mh, ev, nc, ⟨⟩⟩ mx Q1 Q2 _ _ ⟨oe, oc, l0, t0, q0, tl0, v0, u0, g0, R0, hbr⟩ hi
      refine ⟨oe, oc, l0, t0, q0, tl0, v0, u0, g0, R0, ?_⟩
      by_cases hbad : nc = 0#64 ∨ (nc &&& (nc - 1#64)) ≠ 0#64 ∨
          0x04000000 < nc.toNat ∨ nc.toNat ≤ l0.toNat
      · rw [ite_eq_left hbad] at hbr ⊢; exact ⟨hbr.1, hi _ _ hbr.2⟩
      · rw [ite_eq_right hbad] at hbr ⊢
        rcases hbr with ⟨rg, lv, os, oa, hok, hm', hoom, hp⟩
        exact ⟨rg, lv, os, oa, hok, hm', fun m1 a b => hi _ _ (hoom m1 a b),
          fun a b c d e f g h' i j k l => hi _ _ (hp a b c d e f g h' i j k l)⟩
    dsimp only [lkSfEnvInsertAfterLocalSpec, lkEnvInsertAfterLocalSpec,
      lkEnvInsertAfterUpSpec] at hA ⊢
    by_cases hc : cap = 0#64
    · rw [ite_eq_left hc] at hA
      refine ⟨R_use, hmU, ?_⟩
      rw [ite_eq_right (by simp : ¬ (0#32 = 0#32 ∧ (0#64 : BitVec 64) ≠ 0#64)), ite_eq_left hc]
      refine hRehM _ _ _ _ _ _ hA fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢; by_cases ho : ok = 0#64; · rw [ite_eq_left ho] at h2 ⊢; exact h2
      rw [ite_eq_right ho] at h2 ⊢
      dsimp only [lkSfEnvInsertSlotWrap] at h2; rw [ite_eq_left rfl] at h2
      rcases h2 with ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, hw⟩
      exact ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1,
        by dsimp only [lkEnvInsertSlotWrap]; rw [ite_eq_left rfl]; exact hw⟩
    · rw [ite_eq_right hc] at hA
      by_cases hg : (cap * 3#64).ult ((len + tm + 1#64) * 4#64) = true
      · rw [ite_eq_left hg] at hA
        refine ⟨R_use, hmU, ?_⟩
        rw [ite_eq_right (by simp : ¬ (0#32 = 0#32 ∧ (0#64 : BitVec 64) ≠ 0#64)),
          ite_eq_right hc, ite_eq_left hg]
        refine hRehM _ _ _ _ _ _ hA fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
        dsimp only at h2 ⊢; by_cases ho : ok = 0#64; · rw [ite_eq_left ho] at h2 ⊢; exact h2
        rw [ite_eq_right ho] at h2 ⊢
        dsimp only [lkSfEnvInsertSlotWrap] at h2; rw [ite_eq_left rfl] at h2
        rcases h2 with ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, hw⟩
        exact ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1,
          by dsimp only [lkEnvInsertSlotWrap]; rw [ite_eq_left rfl]; exact hw⟩
      · rw [ite_eq_right hg] at hA
        dsimp only [lkSfEnvInsertSlotWrap] at hA; rw [ite_eq_left rfl] at hA
        rcases hA with ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, hw⟩
        have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := pz_lkEnvFullMem_det
          (by fperm hmU : (lkEnvFullMem envPtr es cap len tm qi tl ver 0#64 ug ⋆
            ((if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆ R_use)) m)
          (by fperm hw.2.2.2.2.1 : (lkEnvFullMem envPtr es1 c1 l1 t1 q1 tl1 v1 u1 g1 ⋆
            (lkEnvSlots es1 s1 ⋆ R1)) m)
        subst h1 h2 h3 h4 h5 h6 h7 h8 h9
        by_cases hes : es = 0#64
        · exfalso
          have hEdFull : ∃ RF, (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs ed.qi ed.tl
              ed.ver 0#64 ed.upGen ⋆ RF) m := by
            obtain ⟨mE, mR, huE, hdE, hE, _⟩ := sep_iff.mp (by fperm hm :
              (ed.mem (H, ext) envPtr ⋆ _) m)
            unfold LkDecodeEnvData.mem at hE; by_cases he0 : ed.es = 0#64
            · rw [ite_eq_left he0] at hE; rw [he0]
              exact ⟨_, sep_iff.mpr ⟨mE, mR, huE, hdE, hE.2.2, rfl⟩⟩
            · rw [ite_eq_right he0] at hE; cases htk : ed.tokEs with
              | none => rw [htk] at hE; exact False.elim hE
              | some _ => rw [htk] at hE; have t := sep_iff.mpr ⟨mE, mR, huE, hdE, hE.2.2, rfl⟩
                          exact ⟨_, by fperm t⟩
          obtain ⟨RF, hRF⟩ := hEdFull
          have hDet := pz_lkEnvFullMem_det (by fperm hmU) hRF
          exact hc (hDet.2.1.trans (hEnv.1.2.1 (hDet.1.symm.trans hes)).1)
        · have hce : cap ≠ 0#64 ∧ es ≠ 0#64 := ⟨hc, hes⟩
          rw [ite_eq_left hce] at hmU ⊢
          have hsEq : slots = s1 := pz_lkEnvSlots_det ((hslOpt hce).trans hw.2.2.2.1.symm)
            (by fperm hmU) (by fperm hw.2.2.2.2.1)
          subst hsEq
          refine ⟨R1, hw.2.2.2.2.1, ?_⟩
          rw [ite_eq_right (by simp : ¬ (0#32 = 0#32 ∧ (0#64 : BitVec 64) ≠ 0#64)),
            ite_eq_right hc, ite_eq_right hg]
          dsimp only [lkEnvInsertSlotWrap]; rw [ite_eq_left rfl]; exact hw
  by_cases hc : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hc] at hmEnv hBr
    rcases hBr with ⟨kns, hpow, hlt, hsl, hms, hpr⟩
    cases hfs : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
        (qnm.hash &&& (cap - 1#64)) cap.toNat with
    | some j =>
      rw [hfs] at hpr
      refine ⟨qnm, es, cap, len, tm, qi, tl, ver, 0#64, ug, slots, R, hUpNm,
        by rw [ite_eq_left hc]; exact hmEnv, ?_⟩
      rw [ite_eq_left hc]; exact ⟨kns, hpow, hlt, hsl, hms, by rw [hfs]; exact hpr⟩
    | none =>
      rw [hfs] at hpr
      obtain ⟨R_out, hmOut, hOut⟩ := hAfter R (fun _ => hsl) (by rw [ite_eq_left hc]; exact hmEnv)
        hpr
      refine ⟨qnm, es, cap, len, tm, qi, tl, ver, 0#64, ug, slots, R_out, hUpNm, hmOut, ?_⟩
      rw [ite_eq_left hc]; exact ⟨kns, hpow, hlt, hsl, hms, by rw [hfs]; exact hOut⟩
  · rw [ite_eq_right hc] at hmEnv hBr
    obtain ⟨R_out, hmOut, hOut⟩ := hAfter R (fun h => absurd h hc)
      (by rw [ite_eq_right hc, sep_emp]; exact hmEnv) hBr
    refine ⟨qnm, es, cap, len, tm, qi, tl, ver, 0#64, ug, slots, R_out, hUpNm, hmOut, ?_⟩
    rw [ite_eq_right hc]; exact hOut

/-- **Aligned Plain-Mode → `sfExprCheckStructuralGenSpec`
(`sfV2Plain_sfExprCheckStructuralGenSpec_of_align`):**
directly discharges `sfExprCheckStructuralGenSpec` on `LkTwoZoneExtInv`, preserving
`LkTwoZoneExtInv` verbatim across `SameRegionsGeom`! -/
theorem sfV2Plain_sfExprCheckStructuralGenSpec_of_align {rt e : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {eV : LkExpr} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hCs : ∀ p o, H p = some o → LkObjCsSzWf o) (he : LiveExprIn H e eV)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ (rc : BitVec 32) (m' : Mem 64),
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' → Q (rc, ()) m') :
    sfExprCheckStructuralGenSpec (rt, e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hCs
  obtain ⟨mZ, mF, hu, hd, ⟨hdisj, hZ0⟩, hF⟩ := sep_iff.mp hm
  have hPersistEmp : LkPersistMem LkPersistMap.empty = emp := by
    funext mx; apply propext
    exact ⟨fun ⟨a, _, hdA, hE⟩ => by
        have ha : a = [] := by
          cases a with
          | nil => rfl
          | cons p _ => obtain ⟨_, h⟩ := (hdA p).mpr List.mem_cons_self; cases h
        subst ha; exact hE.2,
      fun h => ⟨[], List.nodup_nil, fun _ => ⟨(fun ⟨_, h⟩ => nomatch h), (fun h => nomatch h)⟩,
        ⟨(fun _ _ h => nomatch h), h⟩⟩⟩
  rw [hPersistEmp, sep_emp] at hZ0
  rcases hZ0 with ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hqnd, hdisjHQ, hdomH, hdomQ,
    hdelLen, hdelLe, hminC, hliveObjs, hcap0, hcapPos, hrawInLive, hobjWf, hliveDom, hmZone⟩
  obtain ⟨mMh, mRestZ, huZ, hdZ, hMh, hRestZ⟩ := sep_iff.mp (by fperm hmZone :
    (MultiHeapInv rt regs live ⋆ (lkRtMetaMem rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
      lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty [])) mZ)
  have hmSp : (MultiHeapInv rt regs live ⋆ (Eq mRestZ ⋆ Eq mF)) m := by
    have t1 : (MultiHeapInv rt regs live ⋆ Eq mRestZ) mZ :=
      sep_iff.mpr ⟨mMh, mRestZ, huZ, hdZ, hMh, rfl⟩
    have t2 : ((MultiHeapInv rt regs live ⋆ Eq mRestZ) ⋆ Eq mF) m :=
      sep_iff.mpr ⟨mZ, mF, hu, hd, t1, rfl⟩
    fperm t2
  obtain ⟨mRF, hmRF, hmRFDef⟩ := sep_tighten_r hmSp
  refine ⟨hrtNe, H, eV, regs, live, mRF, hinv, he, hmRF, fun rc regs' m' _ hm' => ?_⟩
  apply hQ rc m'
  have hm1 : ((MultiHeapInv rt regs' live ⋆ Eq mRestZ) ⋆ Eq mF) m' := by
    have t := sep_mono_r (fun _ h => h ▸ hmRFDef) hm'; fperm t
  obtain ⟨mZ', mF', hu', hd', hZ', rfl⟩ := sep_iff.mp hm1
  refine sep_iff.mpr ⟨mZ', mF, hu', hd', ⟨hdisj, ?_⟩, hF⟩
  rw [hPersistEmp, sep_emp]
  have hZ'' := sep_mono_r (fun _ h => h ▸ hRestZ) hZ'
  exact ⟨regs', live, rm, addrs, dsRest, dsCapBytes, hnd, hqnd, hdisjHQ, hdomH, hdomQ,
    hdelLen, hdelLe, hminC, hliveObjs, hcap0, hcapPos, hrawInLive, hobjWf, hliveDom, by fperm hZ''⟩

/-- **Aligned Plain-Mode → `sfEnvUpdateCleanSingleGenSpec` (`Q := True`)
(`sfV2Plain_sfEnvUpdateCleanSingleGenSpec_of_align`):**
directly discharges `sfEnvUpdateCleanSingleGenSpec` on `LkTwoZoneExtInv + v2AlignEnvInv`! -/
theorem sfV2Plain_sfEnvUpdateCleanSingleGenSpec_of_align {rt envPtr ciPtr : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {ci : LkConstInfo} {ed : LkDecodeEnvData}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hrtNe : rt ≠ 0#64) (hCs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hEnv : v2AlignEnvInv (H, ext) envPtr ed) (hci : LiveCInfoIn H ciPtr ci)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envPtr ⋆ F) m) :
    sfEnvUpdateCleanSingleGenSpec (rt, 0#64, envPtr, ciPtr, ()) m (fun _ _ => True)
      (fun _ _ _ _ => False) := by
  have hinv : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (ed.mem (H, ext) envPtr ⋆ F)) m) hCs
  obtain ⟨mZ, mRest, hu, hd, ⟨_, hZ0⟩, hRest⟩ := sep_iff.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (ed.mem (H, ext) envPtr ⋆ F)) m)
  have hPersistEmp : LkPersistMem LkPersistMap.empty = emp := by
    funext mx; apply propext
    exact ⟨fun ⟨a, _, hdA, hE⟩ => by
        have ha : a = [] := by
          cases a with
          | nil => rfl
          | cons p _ => obtain ⟨_, h⟩ := (hdA p).mpr List.mem_cons_self; cases h
        subst ha; exact hE.2,
      fun h => ⟨[], List.nodup_nil, fun _ => ⟨(fun ⟨_, h⟩ => nomatch h), (fun h => nomatch h)⟩,
        ⟨(fun _ _ h => nomatch h), h⟩⟩⟩
  rw [hPersistEmp, sep_emp] at hZ0
  rcases hZ0 with ⟨regs, live, rm, addrs, dsRest, dsCapBytes, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hmZone⟩
  have hMhZ : (MultiHeapInv rt regs live ⋆ (ed.mem (H, ext) envPtr ⋆
      (lkRtMetaMem rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
       lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F))) m := by
    have t := sep_iff.mpr ⟨mZ, mRest, hu, hd, hmZone, hRest⟩; fperm t
  have hEnvSplit : ∀ mE, ed.mem (H, ext) envPtr mE →
      ∃ Fsl, ((lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
        (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots)) ⋆ Fsl) mE := by
    intro mE hmE; unfold LkDecodeEnvData.mem at hmE
    by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hmE
      have hc0 : ed.cap = 0#64 := (hEnv.1.2.1 hes).1
      rw [ite_eq_left hc0, sep_emp, hes]; exact ⟨emp, by rw [sep_emp]; exact hmE.2.2⟩
    · rw [ite_eq_right hes] at hmE; cases htk : ed.tokEs with
      | none => rw [htk] at hmE; exact False.elim hmE
      | some aSz =>
        rw [htk] at hmE
        have hcne : ed.cap ≠ 0#64 := fun h0 => by
          have := (hEnv.1.2.2 hes).1; rw [h0] at this; exact Nat.lt_irrefl 0 this
        rw [ite_eq_right hcne]; exact ⟨_, by fperm hmE.2.2⟩
  obtain ⟨Fsl, hMhE⟩ := sep_ex_l.mp (sep_mono (P := ed.mem (H, ext) envPtr) hEnvSplit
    (by fperm hMhZ))
  obtain ⟨mR, hmR, _⟩ := sep_tighten_r (by fperm hMhE :
    ((MultiHeapInv rt regs live ⋆
      (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
       (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots))) ⋆ _) m)
  refine ⟨hrtNe, hEnv.1.1, H, ci, ed.es, ed.cap, ed.len, ed.tombs, ed.ver, ed.upGen, ed.qi, ed.tl,
    ed.slots, regs, live, mR, hinv, hci, ?_, ?_, ?_, by fperm hmR, fun _ _ _ _ _ _ _ => trivial⟩
  · by_cases hes : ed.es = 0#64
    · rw [(hEnv.1.2.1 hes).1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.1
  · intro hcne
    have hes : ed.es ≠ 0#64 := fun h0 => hcne (hEnv.1.2.1 h0).1
    exact ⟨hes, (hEnv.1.2.2 hes).2.1, (hEnv.1.2.2 hes).2.2.1⟩
  · intro ent hent hu
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.1.2.1 h0).2.2.2.1] at hent; cases hent
    obtain ⟨nm, _, hnm, _, _, _⟩ := (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 ent hent hu
    exact ⟨nm, hnm⟩

/-- **Aligned Plain-Mode → `sfDecRealSpec` (`sfV2Plain_sfDecRealSpec_of_align`):**
1-line constructive lift from `sfCanonΓL1_has_dec_extCore` + `v2HeapInv_dec`! -/
theorem sfV2Plain_sfDecRealSpec_of_align (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R_bag : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hInv : v2HeapInv H (rcAdd1 R_bag p)) (hExt : LkExtFramed ext F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp R_bag)) H H' → v2HeapInv H' R_bag →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (rc, ()) m') :
    sfDecRealSpec (rt, p, ()) m Q (fun _ _ _ _ => False) :=
  sfL1WpEnv_has_dec_ext_core hnd (rt, p, ()) m Q (fun _ _ _ _ => False)
    (v2HeapInv_dec hExt hInv hm fun rc H' m' hle _ hI' hm' => hQ rc H' m' hle hI' hm')

/-- **Aligned Plain-Mode → `sfEnvAddQuot0Spec` when `quotInit` is already set
(`sfV2Plain_align_to_envAddQuot0Spec_alreadyInit`):**
discharges idempotent `.quotDecl` in `sfEnvAddDecl0Spec` directly from `ed.mem`! -/
theorem sfV2Plain_align_to_envAddQuot0Spec_alreadyInit {rt envPtr : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64}
    (hrtNe : rt ≠ 0#64) (henvNe : envPtr ≠ 0#64) (hqi : (ed.qi &&& 1#32) ≠ 0#32)
    (hm : (ed.mem (H, ext) envPtr ⋆ F) m) :
    sfEnvAddQuot0Spec (rt, 0#64, envPtr, ()) m (fun _ _ => True) (fun _ _ _ _ => False) := by
  dsimp only [sfEnvAddQuot0Spec, sfLeanEnvAddQuotRealSpec, lkCps]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, henvNe⟩)]
  have hFull : ∃ RF, (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64
      ed.upGen ⋆ RF) m := by
    obtain ⟨mE, mF, hu, hd, hE, hF⟩ := sep_iff.mp hm
    unfold LkDecodeEnvData.mem at hE; by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hE; rw [hes]; exact ⟨_, sep_iff.mpr ⟨mE, mF, hu, hd, hE.2.2, hF⟩⟩
    · rw [ite_eq_right hes] at hE; cases htk : ed.tokEs with
      | none => rw [htk] at hE; exact False.elim hE
      | some _ => rw [htk] at hE; have t := sep_iff.mpr ⟨mE, mF, hu, hd, hE.2.2, hF⟩
                  exact ⟨_, by fperm t⟩
  obtain ⟨RF, hRF⟩ := hFull
  dsimp only [sfEnvIsQuotInit0Spec, lkEnvIsQuotInitSpec]
  refine ⟨henvNe, ⟨_, by unfold lkEnvFullMem lkEnvStructMem at hRF; fperm hRF⟩,
    ed.qi, 0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hRF; fperm hRF, ?_⟩
  rw [ite_eq_left hqi, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]; trivial

end

private theorem pz_extSplit_setErr {ext : AllocMap} {stRaw envRaw ctxRaw opsRaw pChk pES pIP pDE
    pAI : BitVec 64} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le e1 e2 : BitVec 32}
    {F_out : Mem 64 → Prop}
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw e1 0#32 ⋆ F_out)) :
    v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw e2 0#32 ⋆ F_out) := by
  intro q c hqc
  rcases hSp q c hqc with h0 | h1 | h2 | h3 | h4 | h5
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF => ?_))))
    have hCell : (cell (t := i32) (opsRaw + 48#64) e2 ⋆
        (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
         cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) mF := by
      unfold lkAddDeclTcOpsMem at hmF; fperm hmF
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hCell
    let bs1 := Int.toBytes 4 ((toBits i32 e1).setWidth 32).toInt
    have hdom : ∀ k, k ∈ bs1.At (opsRaw + 48#64) ↔ k ∈ m1 := fun k => by
      have hm1' : (Int.toBytes 4 ((toBits i32 e2).setWidth 32).toInt).At (opsRaw + 48#64) = m1 :=
        hm1
      rw [← hm1']; dsimp only [bs1]; simp only [mem_At_iff, Int.toBytes_length]
    have hdisj : (bs1.At (opsRaw + 48#64)).inter m2 = ∅ := by
      apply ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
      rw [inter_eq, mem_inter_iff, hdom k] at hk
      exact (ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k)
        (by rw [inter_eq, mem_inter_iff]; exact hk)
    have hF1 : (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw e1 0#32 ⋆ F_out)
        ((bs1.At (opsRaw + 48#64)).union m2) := by
      have h1 : (cell (t := i32) (opsRaw + 48#64) e1 ⋆
          (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
           cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
           cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
           cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out))
          ((bs1.At (opsRaw + 48#64)).union m2) :=
        sep_iff.mpr ⟨bs1.At (opsRaw + 48#64), m2, rfl, hdisj, rfl, hm2⟩
      unfold lkAddDeclTcOpsMem; fperm h1
    have hIn := h5 _ hF1
    rw [← hu, union_eq, mem_union_iff]
    rw [union_eq, mem_union_iff, hdom q] at hIn; exact hIn

private theorem pz_liveCtor_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hle : LkHeapLeOn S H H') {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} (hp : S p) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H' LkPersistMap.empty p tag objs sc := by
  rcases hc with ⟨h1, h2, ⟨o, ho, htg, hoth, hpay⟩ | ⟨_, hpe, _⟩⟩
  · obtain ⟨o', ho', hp', ht', ho2', _⟩ := hle p o hp ho
    exact ⟨h1, h2, Or.inl ⟨o', ho', ht' ▸ htg, ho2' ▸ hoth, hp' ▸ hpay⟩⟩
  · cases hpe

private theorem pz_run_mem {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {rest : Bag} {F_out : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le errSlot m) :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
      ed.mem (H, ext) envRaw ⋆ lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) m :=
  hRun.2.2.2.2.2.2.2

private theorem pz_tc_plain_extFramed {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI :
    BitVec 64} {rest : Bag} {F_out : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le errSlot m) :
    LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆
      (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) :=
  pz_extFramed_of_split (rt := rt) hRun.2.2.2.2.1.1 hRun.2.2.2.2.2.2.1

private theorem pad_spec_to_lkCps {as bs : List Ty} {S : Spec as bs} {xs : Tup Val as}
    {k : Post bs} {m : Mem 64} (h : S xs m k (fun _ _ _ _ => False)) : lkCps S xs k m := h

private theorem pad_expVoid_enter {as : List Ty} {S : Spec as [.bool, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, err, ()) m' => if ok = false then onErr err m' else k m')
      (fun _ _ _ _ => False)) : lkExpVoidCps S xs onErr k m := h

private theorem pad_expVal_enter {as : List Ty} {S : Spec as [.bool, i64, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, v, err, ()) m' => if ok = false then onErr err m' else k v m')
      (fun _ _ _ _ => False)) : lkExpValCps S xs onErr k m := h

private theorem pad_expBool_enter {as : List Ty} {S : Spec as [.bool, .bool, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Bool → Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, b, err, ()) m' => if ok = false then onErr err m' else k b m')
      (fun _ _ _ _ => False)) : lkExpBoolCps S xs onErr k m := h

private theorem pad_expectOk_enter {rt : BitVec 64} {rc : BitVec 32}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (hErr : rc ≠ 0#32 → onErr rc m) (hOk : rc = 0#32 → k m) :
    lkExpVoidCps lkExpectOkRcSpec (rt, rc, ()) onErr k m := by
  refine pad_expVoid_enter ?_
  dsimp only [lkExpectOkRcSpec]
  by_cases h : rc ≠ 0#32
  · rw [ite_eq_left h]; simp only [↓reduceIte]; exact hErr h
  · rw [ite_eq_right h]; simp only [Bool.true_eq_false, ↓reduceIte]
    exact hOk (Classical.not_not.mp h)

private theorem pz_run_dec_step (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI p : BitVec 64}
    {rest : Bag} {F_out : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    {Q : Post [i32]}
    (hRun : v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      (bagAdd (bagSingle p) rest) F_out H ext ex ed td le errSlot m)
    (hQ : ∀ (r : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
        H' ext ex ed td le errSlot m' → Q (r, ()) m') :
    lkCps sfDecRealSpec (rt, p, ()) Q m := by
  have hInv : v2HeapInv H (rcAdd1 (bagAdd ex (bagAdd ed.bag (bagAdd td.bag rest))) p) :=
    v2HeapInv_weaken (fun q => by
      dsimp only [rcAdd1, bagAdd, bagSingle]
      by_cases hqp : q = p
      · subst hqp; simp only [↓reduceIte]; omega
      · simp only [hqp, ↓reduceIte]; omega)
      hRun.2.2.2.2.2.1
  let Frest := lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out
  refine pad_spec_to_lkCps (S := sfDecRealSpec)
    (sfV2Plain_sfDecRealSpec_of_align (Q := Q) hnd hInv
      (pz_tc_plain_extFramed hRun) (by have hm := pz_run_mem hRun; fperm hm)
      fun rc H' m' hle hI' hm' => ?_)
  have hleE : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H' :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleT : LkHeapLeOn (HeapReach H (rcSupp td.bag)) H H' :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleR : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hpT : LkDecodePreservesOn (H, ext) (H', ext) td.bag (fun _ => True) :=
    ⟨fun q v hq hv => lkDecodeDenNz_mono_on hleT (heapClosed_reach _ _) (TwoZoneReach.root hq) hv,
     fun _ _ _ _ hl => hl⟩
  have hmT := sep_mono (P := td.mem (H, ext) stRaw rt 0#64 envRaw)
    (P' := td.mem (H', ext) stRaw rt 0#64 envRaw)
    (Q := LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆ Frest)
    (fun _ => UnivV2SimpleIndSafePos.v2_pos_tc_mem_mono) (by dsimp only [Frest]; fperm hm')
  have hmE := sep_mono (P := ed.mem (H, ext) envRaw) (P' := ed.mem (H', ext) envRaw)
    (Q := LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      td.mem (H', ext) stRaw rt 0#64 envRaw ⋆ Frest)
    (fun _ => UnivV2SimpleIndSafePos.v2_pos_env_mem_mono) (by fperm hmT)
  exact hQ rc H' m' hleR
    ⟨hRun.1, hRun.2.1, hRun.2.2.1,
     UnivV2LoopInvAlignState.v2AlignEnvInv_mono hRun.2.2.2.1 hI'.1.1 hleE,
     UnivV2LoopInvAlignState.v2AlignTcInv_preserve hRun.2.2.2.2.1 hpT,
     hI', hRun.2.2.2.2.2.2.1, by dsimp only [Frest] at hmE; fperm hmE⟩

private theorem pz_run_envExtSplit {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI :
    BitVec 64} {rest : Bag} {F_out : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le errSlot m) :
    v2EnvExtSplit ext envRaw ed (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
      lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) := by
  intro q c hqc
  rcases hRun.2.2.2.2.2.2.1 q c hqc with ⟨h0, _⟩ | rfl | rfl | hEs | hBuf | hInF
  · exact absurd rfl h0
  · exact Or.inr (Or.inr fun _ hmF => sep_mem_of_left (by fperm hmF :
      (td.mem (H, ext) q rt 0#64 envRaw ⋆
        (lkSfCtxMem ctxRaw q 0#64 64#64 128#64 le 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) _)
      fun _ hT => td.mem_base hT)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hEs)
  · exact Or.inr (Or.inr fun _ hmF => sep_mem_of_left (by fperm hmF :
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
        (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) _)
      fun _ hT => pz_tcCacheBufs_framed hRun.2.2.2.2.1.1 q c hBuf _ hT)
  · exact Or.inr (Or.inr fun _ hmF =>
      sep_mem_of_left (by fperm hmF :
        ((lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
          lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) ⋆
         td.mem (H, ext) stRaw rt 0#64 envRaw) _) hInF)

private theorem pz_checkConstantVal0_step
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvPtr : BitVec 64}
    {cv : LkConstantVal} {rest : Bag} {F_out : Mem 64 → Prop} {H : LkHeapMap}
    {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [.bool, i32]}
    (hΨAd :
      let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
      let ΓAd := sfV2AdTcEnv ro Ψ_tc semL2 Γ1b
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx →
        Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        xs mx Px Xx → Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx))
    (hopsNe : opsRaw ≠ 0#64) (hcv : cv.Realizes H LkPersistMap.empty cvPtr)
    (hcvR : HeapReach H (fun q => 0 < rest q) cvPtr)
    (hRun : v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le errSlot m)
    (hQ : ∀ (ok : Bool) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
        H' ext' ex ed td' le errOut m' → Q (ok, err, ()) m') :
    sfLeanCheckConstantValRealSpec Ψ_ad lkCheckNameSpec (rt, 0#64, envRaw, cvPtr, 1#32, opsRaw, ())
      m Q (fun _ _ _ _ => False) := by
  have hAd := v2AdPlain_4adapters_Γ1b_unsync (rt := rt) (envRaw := envRaw) (stRaw := stRaw)
    (ctxRaw := ctxRaw) (opsRaw := opsRaw) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE)
    (pAI := pAI) (F_out := F_out) api ro Ψ_tc Ψ1b hnd hB
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩
  have hinv0 := lkTwoZoneExt_to_liveHeapInv (by have hm := hRun.2.2.2.2.2.2.2; fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆
       lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) m)
    hRun.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hRnp : HeapReach H (fun q => 0 < rest q) np :=
    TwoZoneReach.step hcvR (Or.inl ⟨0, [np, lp, tp], [], hcvC, List.mem_cons_self⟩)
  have hRlp : HeapReach H (fun q => 0 < rest q) lp :=
    TwoZoneReach.step hcvR (Or.inl ⟨0, [np, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H (fun q => 0 < rest q) tp :=
    TwoZoneReach.step hcvR (Or.inl ⟨0, [np, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  dsimp only [sfLeanCheckConstantValRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.1.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  refine ⟨pChk, pES, _,
    by have hm := hRun.2.2.2.2.2.2.2; unfold lkAddDeclTcOpsMem at hm; fperm hm, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pES = 0#64
  · rw [ite_eq_left hfn0]; exact hQ false 13#32 H ext td errSlot m (LkHeapLeOn.refl _ H) hRun
  rw [ite_eq_right hfn0]
  refine pad_spec_to_lkCps (pz_liveCtor_fieldGet hinv0 hcvC 0 (by simp) ?_)
  refine pad_spec_to_lkCps (pz_liveCtor_fieldGet hinv0 hcvC 1 (by simp) ?_)
  refine pad_spec_to_lkCps (pz_liveCtor_fieldGet hinv0 hcvC 2 (by simp) ?_)
  let Rfull := bagAdd ex (bagAdd td.bag rest)
  have hInvE : v2HeapInv H (bagAdd ed.bag Rfull) :=
    v2HeapInv_weaken (fun q => by dsimp only [Rfull, bagAdd]; omega) hRun.2.2.2.2.2.1
  have hRnpF : HeapReach H (rcSupp Rfull) np :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, Rfull, bagAdd]; omega) hRnp
  have hRlpF : HeapReach H (rcSupp (bagAdd ed.bag Rfull)) lp :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, Rfull, bagAdd]; omega) hRlp
  refine pad_spec_to_lkCps (sfV2Plain_lkCheckNameSpec_of_align hRun.2.2.2.1.1 hnm hRnpF hInvE
    (by have hm := pz_run_mem hRun; fperm hm) fun e1 => ?_)
  refine pad_expectOk_enter
    (fun he1 => hQ false e1 H ext td errSlot m (LkHeapLeOn.refl _ H) hRun) fun _ => ?_
  refine pad_spec_to_lkCps (pz_checkDupUnivParams hInvE hinv0 hRlpF hlps fun e2 => ?_)
  refine pad_expectOk_enter
    (fun he2 => hQ false e2 H ext td errSlot m (LkHeapLeOn.refl _ H) hRun) fun _ => ?_
  refine pad_spec_to_lkCps (sfV2Plain_sfExprCheckStructuralGenSpec_of_align hRun.1
    hRun.2.2.2.2.2.1.1.2.2.2.2.2.1 hty
    (by have hm := pz_run_mem hRun; fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆
         lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) m)
    fun e3s m1 hm1 => ?_)
  have hRun1 : v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le errSlot m1 :=
    ⟨hRun.1, hRun.2.1, hRun.2.2.1, hRun.2.2.2.1, hRun.2.2.2.2.1, hRun.2.2.2.2.2.1,
     hRun.2.2.2.2.2.2.1, by fperm hm1⟩
  have hinv1 := lkTwoZoneExt_to_liveHeapInv hm1 hRun.2.2.2.2.2.1.1.2.2.2.2.2.1
  refine pad_expectOk_enter
    (fun he3s => hQ false e3s H ext td errSlot m1 (LkHeapLeOn.refl _ H) hRun1) fun _ => ?_
  refine pad_spec_to_lkCps (pz_checkNoMf hinv1 hty fun e3 => ?_)
  refine pad_expectOk_enter
    (fun he3 => hQ false e3 H ext td errSlot m1 (LkHeapLeOn.refl _ H) hRun1) fun _ => ?_
  refine pad_spec_to_lkCps (pz_checkNoLb hinv1 hty fun e4 => ?_)
  refine pad_expectOk_enter
    (fun he4 => hQ false e4 H ext td errSlot m1 (LkHeapLeOn.refl _ H) hRun1) fun _ => ?_
  -- Call `check(ty, lps)`:
  refine pad_expVal_enter ?_
  refine ⟨pChk, ctxRaw, errSlot, _,
    by unfold lkAddDeclTcOpsMem at hm1; rw [BitVec.add_zero]; fperm hm1, fun mw1 hmw1 => ?_⟩
  have hRun1w : v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le 0#32 mw1 :=
    ⟨hRun1.1, hRun1.2.1, hRun1.2.2.1, hRun1.2.2.2.1, hRun1.2.2.2.2.1, hRun1.2.2.2.2.2.1,
     pz_extSplit_setErr hRun1.2.2.2.2.2.2.1,
     by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1⟩
  refine hΨAd.1 _ _ _ _ (hAd.1 hty hRtp hlps hRlp hRun1w
    fun sortE H1 ext1 td1 err1 m2 hle1 hSortRes hRun2 => ?_)
  refine ⟨err1, _, by have hm2 := pz_run_mem hRun2; unfold lkAddDeclTcOpsMem at hm2; fperm hm2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ sortE = 0#64
  · rw [ite_eq_left hb1]
    by_cases hs1 : sortE ≠ 0#64
    · rw [ite_eq_left hs1]; rw [ite_eq_right hs1] at hRun2
      refine pz_run_dec_step hnd hRun2 fun _ H2 m3 hle2 hRun3 => ?_
      have hle12 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H2 :=
        LkHeapLeOn.trans hle1 (fun p o hp ho => hle2 p o
          (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1
            (fun _ hq => TwoZoneReach.root hq) p hp) ho)
      dsimp only; simp only [↓reduceIte]
      exact hQ false _ H2 ext1 td1 err1 m3 hle12 hRun3
    · rw [ite_eq_right hs1]
      have hs0 : sortE = 0#64 := Classical.not_not.mp hs1; subst hs0
      rw [ite_eq_left rfl] at hRun2
      dsimp only; simp only [↓reduceIte]
      exact hQ false _ H1 ext1 td1 err1 m2 hle1 hRun2
  rw [ite_eq_right hb1]; dsimp only; simp only [Bool.true_eq_false, ↓reduceIte]
  have hsNe : sortE ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right hsNe] at hRun2
  obtain ⟨sV, hsV⟩ := hSortRes hsNe
  have hty1 : LiveExprIn H1 tp ty := liveExprIn_mono_on (hle1.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega)
    (heapClosed_reach _ _) hRtp hty
  have hRtp1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle sortE) rest q) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [bagAdd]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _)
        (hle1.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, bagAdd]; omega) (fun _ hq => TwoZoneReach.root hq) tp hRtp)
  have hRsort1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle sortE) rest q) sortE :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  -- Call `ensure_sort(sortE, ty)`:
  refine pad_expVal_enter ?_
  refine ⟨pES, ctxRaw, err1, _,
    by have hm2 := pz_run_mem hRun2; unfold lkAddDeclTcOpsMem at hm2; fperm hm2,
    fun mw2 hmw2 => ?_⟩
  have hRun2w : v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      (bagAdd (bagSingle sortE) rest) F_out H1 ext1 ex ed td1 le 0#32 mw2 :=
    ⟨hRun2.1, hRun2.2.1, hRun2.2.2.1, hRun2.2.2.2.1, hRun2.2.2.2.2.1, hRun2.2.2.2.2.2.1,
     pz_extSplit_setErr hRun2.2.2.2.2.2.2.1, by unfold lkAddDeclTcOpsMem; fperm hmw2⟩
  refine hΨAd.2 _ _ _ _ (hAd.2.1 hsV hRsort1 (Or.inr ⟨⟨ty, hty1⟩, hRtp1⟩) hRun2w
    fun ens H2 ext2 td2 err2 m3 hle2 _ hRun3 => ?_)
  have hle02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H2 :=
    LkHeapLeOn.trans hle1 (fun p o hp ho => hle2 p o
      (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
        (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1
          (fun _ hq => TwoZoneReach.root hq) p hp)) ho)
  refine ⟨err2, _, by have hm3 := pz_run_mem hRun3; unfold lkAddDeclTcOpsMem at hm3; fperm hm3, ?_⟩
  -- Helper dropping `sortE` from `(bagAdd (bagSingle sortE) rest)`:
  have hDropSort : ∀ (okF : Bool) (errF : BitVec 32) {Hx : LkHeapMap} {mx : Mem 64},
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H Hx →
      v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        (bagAdd (bagSingle sortE) rest) F_out Hx ext2 ex ed td2 le err2 mx →
      lkCps sfDecRealSpec (rt, sortE, ()) (fun _ m' => Q (okF, errF, ()) m') mx := by
    intro okF errF Hx mx hlex hRx
    refine pz_run_dec_step hnd hRx fun _ Hy my hley hRy => ?_
    have hle0y : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H Hy :=
      LkHeapLeOn.trans hlex (fun p o hp ho => hley p o
        (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hlex
          (fun _ hq => TwoZoneReach.root hq) p hp) ho)
    exact hQ okF errF Hy ext2 td2 err2 my hle0y hRy
  by_cases hb2 : err2 ≠ 0#32 ∨ ens = 0#64
  · rw [ite_eq_left hb2]
    by_cases he2' : ens ≠ 0#64
    · rw [ite_eq_left he2']; rw [ite_eq_right he2'] at hRun3
      refine pz_run_dec_step hnd hRun3 fun _ H3 m4 hle3 hRun4 => ?_
      have hle03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H3 :=
        LkHeapLeOn.trans hle02 (fun p o hp ho => hle3 p o
          (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
            (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle02
              (fun _ hq => TwoZoneReach.root hq) p hp)) ho)
      dsimp only; simp only [↓reduceIte]
      exact hDropSort false _ hle03 hRun4
    · rw [ite_eq_right he2']
      have he0 : ens = 0#64 := Classical.not_not.mp he2'; subst he0
      rw [ite_eq_left rfl] at hRun3
      dsimp only; simp only [↓reduceIte]
      exact hDropSort false _ hle02 hRun3
  · rw [ite_eq_right hb2]
    have heNe : ens ≠ 0#64 := fun h => hb2 (Or.inr h)
    rw [ite_eq_right heNe] at hRun3
    dsimp only; simp only [Bool.true_eq_false, ↓reduceIte]
    refine pz_run_dec_step hnd hRun3 fun _ H3 m4 hle3 hRun4 => ?_
    have hle03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H3 :=
      LkHeapLeOn.trans hle02 (fun p o hp ho => hle3 p o
        (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
          (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle02
            (fun _ hq => TwoZoneReach.root hq) p hp)) ho)
    exact hDropSort true 0#32 hle03 hRun4

private theorem pz_checkValHasType0_step
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvPtr valPtr : BitVec 64}
    {cv : LkConstantVal} {val : LkExpr} {rest : Bag} {F_out : Mem 64 → Prop} {H : LkHeapMap}
    {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [.bool, i32]}
    (hΨAd :
      let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
      let ΓAd := sfV2AdTcEnv ro Ψ_tc semL2 Γ1b
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx →
        Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        xs mx Px Xx → Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs mx Px Xx))
    (hopsNe : opsRaw ≠ 0#64) (hcv : cv.Realizes H LkPersistMap.empty cvPtr)
    (hcvR : HeapReach H (fun q => 0 < rest q) cvPtr)
    (hval : LiveExprIn H valPtr val) (hvalR : HeapReach H (fun q => 0 < rest q) valPtr)
    (hRun : v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le errSlot m)
    (hQ : ∀ (ok : Bool) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
        H' ext' ex ed td' le errOut m' → Q (ok, err, ()) m') :
    sfLeanCheckValHasTypeRealSpec Ψ_ad (rt, envRaw, cvPtr, valPtr, 1#32, opsRaw, ())
      m Q (fun _ _ _ _ => False) := by
  have hAd := v2AdPlain_4adapters_Γ1b_unsync (rt := rt) (envRaw := envRaw) (stRaw := stRaw)
    (ctxRaw := ctxRaw) (opsRaw := opsRaw) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE)
    (pAI := pAI) (F_out := F_out) api ro Ψ_tc Ψ1b hnd hB
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np, lp, tp, hcvC, _, hlps, hty⟩
  have hRlp : HeapReach H (fun q => 0 < rest q) lp :=
    TwoZoneReach.step hcvR (Or.inl ⟨0, [np, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H (fun q => 0 < rest q) tp :=
    TwoZoneReach.step hcvR (Or.inl ⟨0, [np, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  dsimp only [sfLeanCheckValHasTypeRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.1.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  refine ⟨pChk, pDE, _,
    by have hm := hRun.2.2.2.2.2.2.2; unfold lkAddDeclTcOpsMem at hm; fperm hm, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pDE = 0#64
  · rw [ite_eq_left hfn0]; exact hQ false 13#32 H ext td errSlot m (LkHeapLeOn.refl _ H) hRun
  rw [ite_eq_right hfn0]
  refine pad_spec_to_lkCps (sfV2Plain_sfExprCheckStructuralGenSpec_of_align hRun.1
    hRun.2.2.2.2.2.1.1.2.2.2.2.2.1 hval
    (by have hm := pz_run_mem hRun; fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆
         lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) m)
    fun e0s m1 hm1 => ?_)
  have hRun1 : v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le errSlot m1 :=
    ⟨hRun.1, hRun.2.1, hRun.2.2.1, hRun.2.2.2.1, hRun.2.2.2.2.1, hRun.2.2.2.2.2.1,
     hRun.2.2.2.2.2.2.1, by fperm hm1⟩
  have hinv1 := lkTwoZoneExt_to_liveHeapInv hm1 hRun.2.2.2.2.2.1.1.2.2.2.2.2.1
  refine pad_expectOk_enter
    (fun he0s => hQ false e0s H ext td errSlot m1 (LkHeapLeOn.refl _ H) hRun1) fun _ => ?_
  refine pad_spec_to_lkCps (pz_checkNoMf hinv1 hval fun e0 => ?_)
  refine pad_expectOk_enter
    (fun he0 => hQ false e0 H ext td errSlot m1 (LkHeapLeOn.refl _ H) hRun1) fun _ => ?_
  refine pad_spec_to_lkCps (pz_checkNoLb hinv1 hval fun e1 => ?_)
  refine pad_expectOk_enter
    (fun he1 => hQ false e1 H ext td errSlot m1 (LkHeapLeOn.refl _ H) hRun1) fun _ => ?_
  refine pad_spec_to_lkCps (pz_liveCtor_fieldGet hinv1 hcvC 1 (by simp) ?_)
  refine pad_spec_to_lkCps (pz_liveCtor_fieldGet hinv1 hcvC 2 (by simp) ?_)
  -- Call `check(val, lps)`:
  refine pad_expVal_enter ?_
  refine ⟨pChk, ctxRaw, errSlot, _,
    by unfold lkAddDeclTcOpsMem at hm1; rw [BitVec.add_zero]; fperm hm1, fun mw1 hmw1 => ?_⟩
  have hRun1w : v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le 0#32 mw1 :=
    ⟨hRun1.1, hRun1.2.1, hRun1.2.2.1, hRun1.2.2.2.1, hRun1.2.2.2.2.1, hRun1.2.2.2.2.2.1,
     pz_extSplit_setErr hRun1.2.2.2.2.2.2.1,
     by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1⟩
  refine hΨAd.1 _ _ _ _ (hAd.1 hval hvalR hlps hRlp hRun1w
    fun valTy H1 ext1 td1 err1 m2 hle1 hValRes hRun2 => ?_)
  refine ⟨err1, _, by have hm2 := pz_run_mem hRun2; unfold lkAddDeclTcOpsMem at hm2; fperm hm2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ valTy = 0#64
  · rw [ite_eq_left hb1]
    by_cases hv1 : valTy ≠ 0#64
    · rw [ite_eq_left hv1]; rw [ite_eq_right hv1] at hRun2
      refine pz_run_dec_step hnd hRun2 fun _ H2 m3 hle2 hRun3 => ?_
      have hle12 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H2 :=
        LkHeapLeOn.trans hle1 (fun p o hp ho => hle2 p o
          (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1
            (fun _ hq => TwoZoneReach.root hq) p hp) ho)
      dsimp only; simp only [↓reduceIte]
      exact hQ false _ H2 ext1 td1 err1 m3 hle12 hRun3
    · rw [ite_eq_right hv1]
      have hv0 : valTy = 0#64 := Classical.not_not.mp hv1; subst hv0
      rw [ite_eq_left rfl] at hRun2
      dsimp only; simp only [↓reduceIte]
      exact hQ false _ H1 ext1 td1 err1 m2 hle1 hRun2
  rw [ite_eq_right hb1]; dsimp only; simp only [Bool.true_eq_false, ↓reduceIte]
  have hvNe : valTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right hvNe] at hRun2
  obtain ⟨vtV, hvtV⟩ := hValRes hvNe
  have hty1 : LiveExprIn H1 tp ty := liveExprIn_mono_on (hle1.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega)
    (heapClosed_reach _ _) hRtp hty
  have hRtp1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [bagAdd]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _)
        (hle1.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, bagAdd]; omega) (fun _ hq => TwoZoneReach.root hq) tp hRtp)
  have hRvt1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) valTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  -- Call `is_def_eq(valTy, ty)`:
  refine pad_expBool_enter ?_
  refine ⟨pDE, ctxRaw, err1, _,
    by have hm2 := pz_run_mem hRun2; unfold lkAddDeclTcOpsMem at hm2; fperm hm2,
    fun mw2 hmw2 => ?_⟩
  have hRun2w : v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      (bagAdd (bagSingle valTy) rest) F_out H1 ext1 ex ed td1 le 0#32 mw2 :=
    ⟨hRun2.1, hRun2.2.1, hRun2.2.2.1, hRun2.2.2.2.1, hRun2.2.2.2.2.1, hRun2.2.2.2.2.2.1,
     pz_extSplit_setErr hRun2.2.2.2.2.2.2.1, by unfold lkAddDeclTcOpsMem; fperm hmw2⟩
  refine hΨAd.2 _ _ _ _ (hAd.2.2.2 hvtV hRvt1 hty1 hRtp1 hRun2w
    fun res H2 ext2 td2 err2 m3 hle2 hRun3 => ?_)
  have hle02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H2 :=
    LkHeapLeOn.trans hle1 (fun p o hp ho => hle2 p o
      (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
        (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1
          (fun _ hq => TwoZoneReach.root hq) p hp)) ho)
  refine ⟨err2, _, by have hm3 := pz_run_mem hRun3; unfold lkAddDeclTcOpsMem at hm3; fperm hm3, ?_⟩
  have hDropVt : ∀ (okF : Bool) (errF : BitVec 32),
      lkCps sfDecRealSpec (rt, valTy, ()) (fun _ m' => Q (okF, errF, ()) m') m3 := by
    intro okF errF
    refine pz_run_dec_step hnd hRun3 fun _ H3 m4 hle3 hRun4 => ?_
    have hle03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H3 :=
      LkHeapLeOn.trans hle02 (fun p o hp ho => hle3 p o
        (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle02
          (fun _ hq => TwoZoneReach.root hq) p hp) ho)
    exact hQ okF errF H3 ext2 td2 err2 m4 hle03 hRun4
  by_cases he2 : err2 ≠ 0#32
  · rw [ite_eq_left he2]; dsimp only; simp only [↓reduceIte]; exact hDropVt false err2
  · rw [ite_eq_right he2]
    by_cases hr : res = 0#32
    · subst hr; dsimp only; simp only [ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false,
        ↓reduceIte]
      exact hDropVt false 3#32
    · dsimp only; simp only [ne_eq, hr, not_false_eq_true, decide_true, Bool.true_eq_false,
        ↓reduceIte]
      exact hDropVt true 0#32

private theorem pz_storeConst0_true
    {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI ciPtr : BitVec 64}
    {ci : LkConstInfo} {rest : Bag} {F_out : Mem 64 → Prop} {H : LkHeapMap}
    {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {le errSlot : BitVec 32} {m : Mem 64}
    (hRecAr : ∀ rv, ci = .recInfo rv →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hci : LiveCInfoIn H ciPtr ci) (hciR : HeapReach H (fun q => 0 < rest q) ciPtr)
    (hRun : v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le errSlot m) :
    sfEnvStoreConst0Spec (rt, 0#64, envRaw, ciPtr, 1#32, ()) m (fun _ _ => True)
      (fun _ _ _ _ => False) := by
  dsimp only [sfEnvStoreConst0Spec, lkEnvStoreConstSpec, lkCps]
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  let Rfull := bagAdd ex (bagAdd td.bag rest)
  have hInvE : v2HeapInv H (bagAdd ed.bag Rfull) :=
    v2HeapInv_weaken (fun q => by dsimp only [Rfull, bagAdd]; omega) hRun.2.2.2.2.2.1
  have hciRF : HeapReach H (rcSupp Rfull) ciPtr :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, Rfull, bagAdd]; omega) hciR
  refine sfV2Plain_sfEnvAddConst0Spec_of_align hRun.1 hRun.2.2.2.1 hRecAr hci hciRF hInvE
    (pz_run_envExtSplit hRun) (by have hm := hRun.2.2.2.2.2.2.2; fperm hm)
    fun rc H1 ext1 ed1 m1 hle1 _ _ _ hEnv1 hI1 hm1 => ?_
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]; trivial
  · rw [ite_eq_right hrc, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    have hci1 : LiveCInfoIn H1 ciPtr ci := liveCInfoIn_mono_on hle1 (heapClosed_reach _ _) hciRF hci
    exact sfV2Plain_sfEnvUpdateCleanSingleGenSpec_of_align hRun.1 hI1.1.2.2.2.2.2.1 hEnv1 hci1 hm1

public section

/-- **Constructive Plain-Mode Aligned `sfEnvAddDecl0Spec` (`axDecl`, `defnDecl`, `thmDecl`)
(`sfV2Plain_align_to_envAddDecl0Spec_axDefnThm`, ZERO Unproved Bridges!):**
constructively discharges `sfEnvAddDecl0Spec Ψ_ad (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
(fun _ _ => True) (fun _ _ _ _ => False)` for ALL `3` TC-checked non-inductive declaration kinds
(`axDecl`, `defnDecl`, `thmDecl`) directly from the concrete aligned Plain-mode two-zone state +
`v2AdPlain_4adapters_Γ1b_unsync`! -/
theorem sfV2Plain_align_to_envAddDecl0Spec_axDefnThm
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {decl : LkDecl} {rest : Bag} {F_out : Mem 64 → Prop} {H2 : LkHeapMap}
    {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (hΨAd :
      let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
      let ΓAd := sfV2AdTcEnv ro Ψ_tc semL2 Γ1b
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx →
        Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        xs mx Px Xx → Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs mx Px Xx →
        Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        xs mx Px Xx → Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs mx Px Xx))
    (hopsNe : opsRaw ≠ 0#64)
    (hKind : (∃ av, decl = .axDecl av) ∨ (∃ dv, decl = .defnDecl dv) ∨ (∃ tv, decl = .thmDecl tv))
    (hGate : LkDeclStd3GateOk H2 ed decl)
    (hDecl : LiveDeclIn H2 declPtr decl)
    (hDeclR : HeapReach H2 (fun q => 0 < rest q) declPtr)
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H2 ext ex ed td 0#32 0#32 m3) :
    sfEnvAddDecl0Spec Ψ_ad (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun _ _ => True) (fun _ _ _ _ => False) := by
  have hup0 : envPtr ≠ 0#64 → ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m3 := fun _ =>
    ed.upEnv_zero (by have hm := hRun.2.2.2.2.2.2.2; fperm hm :
      (ed.mem (H2, ext) envPtr ⋆
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
         lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out)) m3)
  refine ⟨hup0, ?_⟩
  have hinv0 := lkTwoZoneExt_to_liveHeapInv (by have hm := hRun.2.2.2.2.2.2.2; fperm hm :
    (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
      (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H2, ext) envPtr ⋆
       lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out)) m3)
    hRun.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hAd := v2AdPlain_4adapters_Γ1b_unsync (rt := rt) (envRaw := envPtr) (stRaw := stRaw)
    (ctxRaw := ctxRaw) (opsRaw := opsRaw) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE)
    (pAI := pAI) (F_out := F_out) api ro Ψ_tc Ψ1b hnd hB
  refine pad_spec_to_lkCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
  rcases hKind with ⟨av, rfl⟩ | ⟨dv, rfl⟩ | ⟨tv, rfl⟩
  · -- `axDecl`
    rcases hDecl with ⟨vp, hc0, cvp, hc1, hcv⟩
    rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.1.1.1, hc0.1⟩⟩)]
    refine pad_spec_to_lkCps (pz_liveCtor_objTag hinv0 hc0 (by decide) ?_)
    simp only [show (0#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true, ↓reduceIte]
    refine pad_spec_to_lkCps ?_; dsimp only [sfLeanAddAxiomGenRealSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.1.1.1,
      not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
    refine pad_spec_to_lkCps (pz_liveCtor_objTag hinv0 hc0 (by decide) ?_)
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    refine pad_spec_to_lkCps (pz_liveCtor_fieldGet hinv0 hc0 0 (by simp) ?_)
    rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    refine pad_spec_to_lkCps (pz_liveCtor_ctorGet0 hinv0 hc1 ?_)
    refine pad_spec_to_lkCps (pz_liveCtor_scalarU8 hinv0 hc1 ?_)
    rw [hGate.1.1]; simp only [Bool.false_eq_true, ↓reduceIte,
      show ((0 : UInt8).toBitVec.setWidth 32) = 0#32 by decide]
    have hRvp : HeapReach H2 (fun q => 0 < rest q) vp :=
      TwoZoneReach.step hDeclR (Or.inl ⟨0, [vp], [], hc0, List.mem_cons_self⟩)
    have hRcv : HeapReach H2 (fun q => 0 < rest q) cvp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp], _, hc1, List.mem_cons_self⟩)
    refine pad_expVoid_enter (pz_checkConstantVal0_step api ro Ψ_tc Ψ1b Ψ_ad hnd hB
      ⟨hΨAd.1, hΨAd.2.1⟩ hopsNe hcv hRcv hRun fun ok1 _ H1 ext1 td1 err1 m1 hle1 hRun1 => ?_)
    cases ok1
    · simp only [↓reduceIte]
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hleR : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H1 :=
        hle1.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
      have hci1 : LiveCInfoIn H1 declPtr (.axInfo av) :=
        ⟨vp, pz_liveCtor_mono_on hleR hDeclR hc0,
         cvp, pz_liveCtor_mono_on hleR hRvp hc1,
         liveCValIn_mono_on hleR (heapClosed_reach _ _) hRcv hcv⟩
      have hDeclR1 : HeapReach H1 (fun q => 0 < rest q) declPtr :=
        UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR
          (fun _ hq => TwoZoneReach.root hq) declPtr hDeclR
      exact pad_spec_to_lkCps (pz_storeConst0_true (fun _ h => by cases h) hci1 hDeclR1 hRun1)
  · -- `defnDecl`
    rcases hDecl with ⟨vp, hc0, cvp, valp, hp, ap, hc1, hcv, hval, hhi, hall⟩
    rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.1.1.1, hc0.1⟩⟩)]
    refine pad_spec_to_lkCps (pz_liveCtor_objTag hinv0 hc0 (by decide) ?_)
    simp only [show (1#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true,
      show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
    refine pad_spec_to_lkCps ?_; dsimp only [sfLeanAddDefnGenRealSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.1.1.1,
      not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
    refine pad_spec_to_lkCps (pz_liveCtor_objTag hinv0 hc0 (by decide) ?_)
    rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
    refine pad_spec_to_lkCps (pz_liveCtor_fieldGet hinv0 hc0 0 (by simp) ?_)
    refine pad_spec_to_lkCps (pz_liveCtor_ctorGet0 hinv0 hc1 ?_)
    refine pad_spec_to_lkCps (pz_liveCtor_fieldGet hinv0 hc1 1 (by simp) ?_)
    refine pad_spec_to_lkCps (pz_liveCtor_scalarU8 hinv0 hc1 ?_)
    rw [hGate.1]; simp only [LkDefSafety.toU8,
      show ((1#8 : BitVec 8).toNat.toUInt8.toBitVec.setWidth 32) = 1#32 by decide,
      ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32),
      ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    have hRvp : HeapReach H2 (fun q => 0 < rest q) vp :=
      TwoZoneReach.step hDeclR (Or.inl ⟨1, [vp], [], hc0, List.mem_cons_self⟩)
    have hRcv : HeapReach H2 (fun q => 0 < rest q) cvp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_self⟩)
    have hRval : HeapReach H2 (fun q => 0 < rest q) valp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1,
        List.mem_cons_of_mem _ List.mem_cons_self⟩)
    have hRhp : HeapReach H2 (fun q => 0 < rest q) hp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
    have hRap : HeapReach H2 (fun q => 0 < rest q) ap :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))⟩)
    refine pad_expVoid_enter (pz_checkConstantVal0_step api ro Ψ_tc Ψ1b Ψ_ad hnd hB
      ⟨hΨAd.1, hΨAd.2.1⟩ hopsNe hcv hRcv hRun fun ok1 _ H1 ext1 td1 err1 m1 hle1 hRun1 => ?_)
    cases ok1
    · simp only [↓reduceIte]
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hle1R : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H1 :=
        hle1.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
      have hcv1 := liveCValIn_mono_on hle1R (heapClosed_reach _ _) hRcv hcv
      have hval1 := liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRval hval
      have hRcv1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) cvp hRcv
      have hRval1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) valp hRval
      refine pad_expVoid_enter (pz_checkValHasType0_step api ro Ψ_tc Ψ1b Ψ_ad hnd hB
        ⟨hΨAd.1, hΨAd.2.2.2⟩ hopsNe hcv1 hRcv1 hval1 hRval1 hRun1
        fun ok2 _ H3 ext3 td3 err3 m2 hle2 hRun2 => ?_)
      cases ok2
      · simp only [↓reduceIte]
      · simp only [Bool.true_eq_false, ↓reduceIte]
        have hle02 : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H3 :=
          LkHeapLeOn.trans hle1R (fun p o hp ho => hle2 p o
            (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega)
              (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
                (fun _ hq => TwoZoneReach.root hq) p hp)) ho)
        have hhi2 : LkReducibilityHints.Realizes H3 LkPersistMap.empty dv.hints hp := by
          match hhv : dv.hints with
          | .regularHint _ =>
            rw [hhv] at hhi; exact pz_liveCtor_mono_on hle02 hRhp hhi
          | .abbrevHint => rw [hhv] at hhi; exact hhi
          | .opaqueHint => rw [hhv] at hhi; exact hhi
        have hall2 : LiveLpsIn H3 ap dv.all :=
          liveLpsIn_mono_on hle02 (heapClosed_reach _ _) hRap hall
        have hci2 : LiveCInfoIn H3 declPtr (.defnInfo dv) :=
          ⟨vp, pz_liveCtor_mono_on hle02 hDeclR hc0,
           cvp, valp, hp, ap, pz_liveCtor_mono_on hle02 hRvp hc1,
           liveCValIn_mono_on hle02 (heapClosed_reach _ _) hRcv hcv,
           liveExprIn_mono_on hle02 (heapClosed_reach _ _) hRval hval, hhi2, hall2⟩
        have hDeclR2 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle02
          (fun _ hq => TwoZoneReach.root hq) declPtr hDeclR
        exact pad_spec_to_lkCps (pz_storeConst0_true (fun _ h => by cases h) hci2 hDeclR2 hRun2)
  · -- `thmDecl`
    rcases hDecl with ⟨vp, hc0, cvp, valp, ap, hc1, hcv, hval, hall⟩
    rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.1.1.1, hc0.1⟩⟩)]
    refine pad_spec_to_lkCps (pz_liveCtor_objTag hinv0 hc0 (by decide) ?_)
    simp only [show (2#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true,
      show (2#32 : BitVec 32) ≠ 0#32 by decide,
      show (2#32 : BitVec 32) ≠ 1#32 by decide, ↓reduceIte]
    refine pad_spec_to_lkCps ?_; dsimp only [sfLeanAddThmGenRealSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.1.1.1,
      not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
    refine pad_spec_to_lkCps (pz_liveCtor_objTag hinv0 hc0 (by decide) ?_)
    rw [ite_eq_right (by decide : ¬ (2#32 : BitVec 32) ≠ 2#32)]
    refine pad_spec_to_lkCps (pz_liveCtor_fieldGet hinv0 hc0 0 (by simp) ?_)
    rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_right hopsNe]
    refine ⟨pIP, _, by have hm := pz_run_mem hRun; unfold lkAddDeclTcOpsMem at hm; fperm hm, ?_⟩
    by_cases hip0 : pIP = 0#64
    · rw [ite_eq_left hip0]; trivial
    rw [ite_eq_right hip0]
    refine pad_spec_to_lkCps (pz_liveCtor_ctorGet0 hinv0 hc1 ?_)
    rcases tv with ⟨⟨nm, lps, ty⟩, val, all⟩
    rcases hcv with ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩
    refine pad_spec_to_lkCps (pz_liveCtor_fieldGet hinv0 hcvC 2 (by simp) ?_)
    refine pad_spec_to_lkCps (pz_liveCtor_fieldGet hinv0 hc1 1 (by simp) ?_)
    have hRvp : HeapReach H2 (fun q => 0 < rest q) vp :=
      TwoZoneReach.step hDeclR (Or.inl ⟨2, [vp], [], hc0, List.mem_cons_self⟩)
    have hRcv : HeapReach H2 (fun q => 0 < rest q) cvp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], [], hc1, List.mem_cons_self⟩)
    have hRval : HeapReach H2 (fun q => 0 < rest q) valp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], [], hc1,
        List.mem_cons_of_mem _ List.mem_cons_self⟩)
    have hRap : HeapReach H2 (fun q => 0 < rest q) ap :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], [], hc1,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
    have hRtp : HeapReach H2 (fun q => 0 < rest q) tp :=
      TwoZoneReach.step hRcv (Or.inl ⟨0, [np, lp, tp], [], hcvC,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
    refine pad_expVoid_enter (pz_checkConstantVal0_step (cv := ⟨nm, lps, ty⟩) api ro Ψ_tc Ψ1b
      Ψ_ad hnd hB ⟨hΨAd.1, hΨAd.2.1⟩ hopsNe ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩ hRcv hRun
      fun ok1 _ H1 ext1 td1 err1 m1 hle1 hRun1 => ?_)
    cases ok1
    · simp only [↓reduceIte]
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hle1R : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H1 :=
        hle1.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
      have hty1 := liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRtp hty
      have hRtp1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) tp hRtp
      -- Call `is_prop(ty)`:
      refine pad_expBool_enter ?_
      refine ⟨pIP, ctxRaw, err1, _,
        by have hm1 := pz_run_mem hRun1; unfold lkAddDeclTcOpsMem at hm1; fperm hm1,
        fun mw1 hmw1 => ?_⟩
      have hRun1w : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          rest F_out H1 ext1 ex ed td1 0#32 0#32 mw1 :=
        ⟨hRun1.1, hRun1.2.1, hRun1.2.2.1, hRun1.2.2.2.1, hRun1.2.2.2.2.1, hRun1.2.2.2.2.2.1,
         pz_extSplit_setErr hRun1.2.2.2.2.2.2.1, by unfold lkAddDeclTcOpsMem; fperm hmw1⟩
      refine hΨAd.2.2.1 _ _ _ _ (hAd.2.2.1 hty1 hRtp1 hRun1w
        fun rP H3 ext3 td3 err3 m2 hle2 hRun2 => ?_)
      refine ⟨err3, _,
        by have hm2 := pz_run_mem hRun2; unfold lkAddDeclTcOpsMem at hm2; fperm hm2, ?_⟩
      by_cases he3 : err3 ≠ 0#32
      · rw [ite_eq_left he3]; dsimp only; simp only [↓reduceIte]
      rw [ite_eq_right he3]
      by_cases hrP : rP = 0#32
      · subst hrP; dsimp only; simp only [ne_eq, not_true_eq_false, decide_false,
          Bool.true_eq_false, ↓reduceIte]
      dsimp only; simp only [ne_eq, hrP, not_false_eq_true, decide_true, Bool.true_eq_false,
        ↓reduceIte]
      have hle02 : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H3 :=
        LkHeapLeOn.trans hle1R (fun p o hp ho => hle2 p o
          (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega)
            (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
              (fun _ hq => TwoZoneReach.root hq) p hp)) ho)
      have hcv2 : LkConstantVal.Realizes H3 LkPersistMap.empty ⟨nm, lps, ty⟩ cvp :=
        liveCValIn_mono_on hle02 (heapClosed_reach _ _) hRcv ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩
      have hval2 := liveExprIn_mono_on hle02 (heapClosed_reach _ _) hRval hval
      have hRcv2 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle02
        (fun _ hq => TwoZoneReach.root hq) cvp hRcv
      have hRval2 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle02
        (fun _ hq => TwoZoneReach.root hq) valp hRval
      refine pad_expVoid_enter (pz_checkValHasType0_step api ro Ψ_tc Ψ1b Ψ_ad hnd hB
        ⟨hΨAd.1, hΨAd.2.2.2⟩ hopsNe hcv2 hRcv2 hval2 hRval2 hRun2
        fun ok2 _ H4 ext4 td4 err4 m3' hle3 hRun3 => ?_)
      cases ok2
      · simp only [↓reduceIte]
      · simp only [Bool.true_eq_false, ↓reduceIte]
        have hle03 : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H4 :=
          LkHeapLeOn.trans hle02 (fun p o hp ho => hle3 p o
            (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega)
              (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle02
                (fun _ hq => TwoZoneReach.root hq) p hp)) ho)
        have hci3 : LiveCInfoIn H4 declPtr (.thmInfo ⟨⟨nm, lps, ty⟩, val, all⟩) :=
          ⟨vp, pz_liveCtor_mono_on hle03 hDeclR hc0,
           cvp, valp, ap, pz_liveCtor_mono_on hle03 hRvp hc1,
           liveCValIn_mono_on hle03 (heapClosed_reach _ _) hRcv ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩,
           liveExprIn_mono_on hle03 (heapClosed_reach _ _) hRval hval,
           liveLpsIn_mono_on hle03 (heapClosed_reach _ _) hRap hall⟩
        have hDeclR3 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle03
          (fun _ hq => TwoZoneReach.root hq) declPtr hDeclR
        exact pad_spec_to_lkCps (pz_storeConst0_true (fun _ h => by cases h) hci3 hDeclR3 hRun3)

end

#assert_std3 sfV2Plain_lkCheckNameSpec_of_align
#assert_std3 sfV2Plain_sfEnvAddConst0Spec_of_align
#assert_std3 sfV2Plain_sfExprCheckStructuralGenSpec_of_align
#assert_std3 sfV2Plain_sfEnvUpdateCleanSingleGenSpec_of_align
#assert_std3 sfV2Plain_sfDecRealSpec_of_align
#assert_std3 sfV2Plain_align_to_envAddQuot0Spec_alreadyInit
#assert_std3 sfV2Plain_align_to_envAddDecl0Spec_axDefnThm

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainAddDecl
