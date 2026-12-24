/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesGuard
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanAx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Canonical-Env Checkers for Leaf 3 (`lk_sf_v2_env_has_canon_*`)
(`SingleFile/UnivV2LoopAlignPostLeavesStd3Canon`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Read-only total-safety WPs for `lk_sf_v2_env_has_canon_{eq,iff,nonempty,quot_types}` over
arbitrary `LkTwoZoneExtInv + v2HeapInv + sfSafeEnvInv` with **ZERO `LkMpzAllocClosedOn` needed on
`env`** (safe even after `SimpleInductV2` adds arbitrary inductive/recursor constants!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesStd3Canon

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsDecl Env.ProofsDeclExtra Env.ProofsUpstreamBase
open Env.QuotProofs
open Kernel KernelV2 Wp FullWpCanon FullWpBadHdr FullWpL1Env
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaDriverWpModeV UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivAddDeclCoreWpTable UnivModeVTotalSafeRo UnivLeafUpdQuotSafeUpdRo
open UnivArenaSnapWpCleanAx
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivV2AccelTcPlugRo (plug_twoZoneExt_split_goodMpz plug_liveName_to_upNameAt)
open UnivV2SimpleIndSafeState
open UnivV2Std3GateWpBase UnivV2Std3GateWpTop
open UnivV2LoopInvAlignState
open UnivV2LoopAlignPostLeavesBase
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignPostLeavesStd3Canon leaked arch imports: {arch.toList}"

/-! ## 0. Public Specs & `LkLiveHeapInv` Step Helpers -/

public section

/-- Read-only `LkTwoZoneExtInv + v2HeapInv + sfSafeEnvInv` contract for `lk_sf_v2_env_has_canon_*`
(1-name variants `eq`, `iff`, `nonempty`; ZERO `LkMpzAllocClosedOn` required on `env`!). -/
@[expose] def v2EnvHasCanon1Spec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, envRaw, nmPtr, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (d : LkDecodeEnvData)
      (nm : LkName) (F : Mem 64 → Prop),
      sfSafeEnvInv (H, ext) envRaw d ∧ v2HeapInv H (bagAdd d.bag R) ∧ LiveNameIn H nmPtr nm ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m ∧
      ∀ r : BitVec 32, Q (r, ()) m

/-- Read-only `LkTwoZoneExtInv + v2HeapInv + sfSafeEnvInv` contract for
`lk_sf_v2_env_has_canon_quot_types` (ZERO `LkMpzAllocClosedOn` required on `env`!). -/
@[expose] def v2EnvHasCanonQuotSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (_pool, envRaw, qNmPtr, mNmPtr, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (d : LkDecodeEnvData)
      (qNm mNm : LkName) (F : Mem 64 → Prop),
      sfSafeEnvInv (H, ext) envRaw d ∧ v2HeapInv H (bagAdd d.bag R) ∧
      LiveNameIn H qNmPtr qNm ∧ LiveNameIn H mNmPtr mNm ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m ∧
      ∀ r : BitVec 32, Q (r, ()) m

end

private theorem sc_liveName_ne0 {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ | num _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

private theorem sc_liveCtor_tag {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (htLt : tag < 256) (hQ : Q (BitVec.ofNat 32 tag, ()) m) :
    lkObjTagSpec (p, ()) m Q X := by
  obtain ⟨hdr, R0, ht, _, _, hmC⟩ := liveCtor_sep hinv hc
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by simp [hc.2.1])]
  refine ⟨hdr, _, by fperm hmC, ?_⟩
  have hEq : hdr.tag.setWidth 32 = BitVec.ofNat 32 tag := by
    apply BitVec.eq_of_toNat_eq; wnf; omega
  rwa [hEq]

private theorem sc_liveCtor_get {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (i : Nat) (hi : i < objs.length) (hQ : Q (objs[i]'hi, ()) m) :
    lkCtorGetSpec (p, BitVec.ofNat 32 i, ()) m Q X := by
  obtain ⟨hdr, R0, _, _, hfit, hmC⟩ := liveCtor_sep hinv hc
  have hcell := univ_array64_cell_at hi (by omega)
    (R := LeanObjHdr.bytesRep.atPtr p hdr ⋆ bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
      R0) (m := m) (by fperm hmC)
  have haddr : p + 8#64 + ((BitVec.ofNat 32 i).setWidth 64 <<< 3) =
      p + 8#64 + BitVec.ofNat 64 (i * 8) := by
    congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
  exact ⟨objs[i]'hi, _, by rwa [haddr], hQ⟩

private theorem sc_liveCtor_u8 {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (k : Nat) (hk : k < sc.length) (hoff : objs.length * 8 + k < 2 ^ 32)
    (hQ : Q ((sc[k]'hk).toBitVec.setWidth 32, ()) m) :
    lkCtorGetU8Spec (p, BitVec.ofNat 32 (objs.length * 8 + k), ()) m Q X := by
  obtain ⟨hdr, R0, _, _, hfit, hmC⟩ := liveCtor_sep hinv hc
  have hsp : sc = sc.take k ++ ([sc[k]'hk] ++ sc.drop (k + 1)) := by
    have h1 := (List.take_append_drop k sc).symm; rw [List.drop_eq_getElem_cons hk] at h1; exact h1
  have hB : (bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ array64 (p + 8#64) objs ⋆ R0)) m := by fperm hmC
  rw [hsp] at hB
  have hLen1 : (sc.take k ++ ([sc[k]'hk] ++ sc.drop (k + 1))).length ≤ 2 ^ 64 := by
    rw [← hsp]; omega
  rw [bytes_append_split (p + BitVec.ofNat 64 (8 + objs.length * 8))
    (sc.take k) ([sc[k]'hk] ++ sc.drop (k + 1)) k (by simp; omega) hLen1] at hB
  have hLen2 : ([sc[k]'hk] ++ sc.drop (k + 1)).length ≤ 2 ^ 64 := by simp; omega
  rw [bytes_append_split (p + BitVec.ofNat 64 (8 + objs.length * 8) + BitVec.ofNat 64 k)
    [sc[k]'hk] (sc.drop (k + 1)) 1 rfl hLen2] at hB
  have hcell : (cell (t := i8) (p + 8#64 + (BitVec.ofNat 32 (objs.length * 8 + k)).setWidth 64)
      (sc[k]'hk).toBitVec ⋆
      (bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) (sc.take k) ⋆
       bytes (p + BitVec.ofNat 64 (8 + objs.length * 8) + BitVec.ofNat 64 k + 1#64)
         (sc.drop (k + 1)) ⋆
       LeanObjHdr.bytesRep.atPtr p hdr ⋆ array64 (p + 8#64) objs ⋆ R0)) m := by
    have haddr : p + 8#64 + (BitVec.ofNat 32 (objs.length * 8 + k)).setWidth 64 =
        p + BitVec.ofNat 64 (8 + objs.length * 8) + BitVec.ofNat 64 k := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
    rw [haddr]
    have h1 : (bytes (p + BitVec.ofNat 64 (8 + objs.length * 8) + BitVec.ofNat 64 k) [sc[k]'hk] ⋆
        (bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) (sc.take k) ⋆
         bytes (p + BitVec.ofNat 64 (8 + objs.length * 8) + BitVec.ofNat 64 k + 1#64)
           (sc.drop (k + 1)) ⋆
         LeanObjHdr.bytesRep.atPtr p hdr ⋆ array64 (p + 8#64) objs ⋆ R0)) m := by fperm hB
    have hcellEq : cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8) + BitVec.ofNat 64 k)
        (sc[k]'hk).toBitVec =
        bytes (p + BitVec.ofNat 64 (8 + objs.length * 8) + BitVec.ofNat 64 k) [sc[k]'hk] := by
      rw [FC.cell_i8_eq_bytes, ← Int.toBytes_emod, Int.take, BitVec.toInt_emod_two_pow]
      have hu : ((sc[k]'hk).toNat : Int) = ((sc[k]'hk).toBitVec.toNat : Int) := rfl
      rw [← hu, toBytes_u8]
    rw [hcellEq]; exact h1
  exact ⟨(sc[k]'hk).toBitVec, _, hcell, hQ⟩

private theorem sc_find_local {rt pool envRaw nmPtr : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R : Bag} {d : LkDecodeEnvData} {nm : LkName} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hInv : v2HeapInv H (bagAdd d.bag R))
    (hNm : LiveNameIn H nmPtr nm)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m)
    (hQ : ∀ ci : BitVec 64, (ci = 0#64 ∨ ∃ ciV : LkConstInfo, LiveCInfoIn H ci ciV) →
      Q (ci, ()) m) :
    lkSfEnvFindLocalSpec (pool, envRaw, nmPtr, ()) m Q X := by
  dsimp only [lkSfEnvFindLocalSpec]
  rw [ite_eq_right (not_or.mpr ⟨hEnv.1, sc_liveName_ne0 hNm⟩)]
  obtain ⟨w, mObjOk, mObjBad, hRoOk, hBad, hmSp, _⟩ :=
    plug_twoZoneExt_split_goodMpz hInv.1 (by fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) envRaw ⋆ F)) m)
  have hmSp' : (Eq mObjOk ⋆ Eq mObjBad ⋆ (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      d.mem (H, ext) envRaw ⋆ F)) m := by fperm hmSp
  have hUpOf : ∀ {q : BitVec 64} {qn : LkName}, LiveNameIn H q qn → UpNameAt m q qn :=
    fun hq => plug_liveName_to_upNameAt hRoOk hBad hInv.1.2.2.2.2.1 hmSp' hq
  obtain ⟨mE, mRest, hu, hd, hEm, hRest⟩ := sep_iff.mp (by fperm hm :
    (d.mem (H, ext) envRaw ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have hcap0 := (hEnv.2.1 hes).1
    have hM0 : (lkEnvFullMem envRaw 0#64 0#64 d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        Eq mRest) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩; rwa [hcap0] at t
    refine ⟨0#64, 0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; fperm hM0, ?_⟩
    rw [ite_eq_right (by decide)]; exact hQ 0#64 (Or.inl rfl)
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, _, hliveS, _, _⟩ := hEnv.2.2 hes
    rw [htok] at hEm; rcases hEm with ⟨_, _, hMemE⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    have hAll : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆
        (lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆
          Eq mRest)) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, rfl⟩; fperm t
    refine ⟨d.es, d.cap, _, by unfold lkEnvFullMem lkEnvStructMem at hAll; fperm hAll, ?_⟩
    rw [ite_eq_left ⟨hcapNe, hes⟩]
    classical
    let kns : Nat → Option LkName := fun i =>
      if hi : i < d.slots.length then
        if hst : ((d.slots[i]'hi).state &&& 3#64) = 1#64 then
          some (Classical.choose (hliveS _ (List.getElem_mem hi) hst))
        else none
      else none
    have hMeta : LkEnvSlotsMeta m d.slots kns := fun i hi => by
      dsimp only [kns]; rw [dite_eq_left hi]
      by_cases hst : ((d.slots[i]'hi).state &&& 3#64) = 1#64
      · rw [dite_eq_left hst]
        have hspec := Classical.choose_spec (hliveS _ (List.getElem_mem hi) hst)
        obtain ⟨_, hnm0, _, _, _⟩ := hspec
        exact fun _ => ⟨_, rfl, sc_liveName_ne0 hnm0, hUpOf hnm0⟩
      · rw [dite_eq_right hst]; exact fun h => absurd h hst
    refine ⟨d.slots, kns, nm, _, hpow, by omega, hsl, by fperm hAll, hUpOf hNm, hMeta, ?_⟩
    cases hpr : lkEnvFindSlot d.slots kns nm.hash nm (d.cap - 1#64)
        (nm.hash &&& (d.cap - 1#64)) d.cap.toNat with
    | none => dsimp only; exact hQ 0#64 (Or.inl rfl)
    | some j =>
      dsimp only
      have hj := lkEnvFindSlot_some_props hpr
      have hjlt : j < d.slots.length := hj.1
      rw [getElem!_pos d.slots j hjlt]
      obtain ⟨_, ciV, _, _, hCi, _⟩ := hliveS _ (List.getElem_mem hjlt) hj.2.1
      exact hQ _ (Or.inr ⟨ciV, hCi⟩)

/-! ## 1. Modular CPS Combinators & Fast C0 Steppers (Zero Context Explosion!) -/

private abbrev cCall {as bs : List Ty} (S : Spec as bs) (xs : Tup Val as)
    (K : Tup Val bs → Mem 64 → Prop) (m : Mem 64) : Prop :=
  S xs m K (fun _ _ _ _ => False)

private abbrev cPtr (SSc : Spec [i64] [i32]) (p : BitVec 64) (Q0 K : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  if p = 0#64 then Q0 m
  else cCall SSc (p, ()) (fun v m' => if v.1 = 0#32 then K m' else Q0 m') m

private abbrev cTag (SSc STag : Spec [i64] [i32]) (p : BitVec 64) (tag : BitVec 32)
    (Q0 K : Mem 64 → Prop) (m : Mem 64) : Prop :=
  cPtr SSc p Q0 (cCall STag (p, ()) (fun v m' => if v.1 = tag then K m' else Q0 m')) m

private abbrev cFind (SFind : Spec [i64, i64, i64] [i64]) (pool envRaw nm : BitVec 64)
    (K : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall SFind (pool, envRaw, nm, ()) (fun v m' => K v.1 m') m

private abbrev cGet (SGet : Spec [i64, i32] [i64]) (p : BitVec 64) (i : BitVec 32)
    (K : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall SGet (p, i, ()) (fun v m' => K v.1 m') m

private abbrev cNz {as : List Ty} (S : Spec as [i32]) (xs : Tup Val as)
    (Q0 K : Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall S xs (fun v m' => if v.1 = 0#32 then Q0 m' else K m') m

private abbrev cU8Z (SU8 : Spec [i64, i32] [i32]) (p : BitVec 64) (off : BitVec 32)
    (Q0 K : Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall SU8 (p, off, ()) (fun v m' => if v.1 = 0#32 then K m' else Q0 m') m

private abbrev cList1 (SSc : Spec [i64] [i32]) (SGet : Spec [i64, i32] [i64]) (p : BitVec 64)
    (Q0 : Mem 64 → Prop) (K : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cPtr SSc p Q0 (cGet SGet p 1#32 fun tl m1 =>
    if tl = 1#64 then cGet SGet p 0#32 K m1 else Q0 m1) m

private theorem sc_mFind : SpecMono lkSfEnvFindLocalSpec := lkSfEnvFindLocalSpec_mono
private theorem sc_mSc : SpecMono lkIsScalarSpec := fun ⟨_, ⟨⟩⟩ _ _ _ _ _ h hi => by
  dsimp only [lkIsScalarSpec] at h ⊢; exact hi _ _ h
private theorem sc_mTag : SpecMono lkObjTagSpec := fun ⟨p, ⟨⟩⟩ _ _ _ _ _ h hi => by
  dsimp only [lkObjTagSpec] at h ⊢
  by_cases hs : isTaggedScalar p = true
  · rw [ite_eq_left hs] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hs] at h ⊢; rcases h with ⟨a, b, c, d⟩; exact ⟨a, b, c, hi _ _ d⟩
private theorem sc_mGet : SpecMono lkCtorGetSpec :=
  fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩
private theorem sc_mU8 : SpecMono lkCtorGetU8Spec :=
  fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩
private theorem sc_mS1 : SpecMono sfScNameIsStr1RoSpec :=
  fun ⟨_, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨a, b, c, d, e, f⟩ hi => ⟨a, b, c, d, e, fun r => hi _ _ (f r)⟩
private theorem sc_mS2 : SpecMono sfScNameIsStr2RoSpec :=
  fun ⟨_, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨a, b, c, d, e, f⟩ hi => ⟨a, b, c, d, e, fun r => hi _ _
    (f r)⟩
private theorem sc_mPar : SpecMono sfScLvlIsParamRoSpec :=
  fun ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨a, b, c, d, e, f, g, h⟩ hi => ⟨a, b, c, d, e, f, g, fun r => hi _ _
    (h r)⟩
private theorem sc_mBv : SpecMono sfScExprIsBvarRoSpec :=
  fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨a, b, c, d, e, f⟩ hi => ⟨a, b, c, d, e, fun r => hi _ _ (f r)⟩
private theorem sc_mS0 : SpecMono sfScExprIsSortZeroRoSpec :=
  fun ⟨_, ⟨⟩⟩ _ _ _ _ _ ⟨a, b, c, d, e, f⟩ hi => ⟨a, b, c, d, e, fun r => hi _ _ (f r)⟩
private theorem sc_mC1 : SpecMono sfScExprIsConst1LvlRoSpec :=
  fun ⟨_, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨a, b, c, d, e, f, g⟩ hi => ⟨a, b, c, d, e, f, fun r =>
    hi _ _ (g r)⟩

private theorem wp_find_step {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SFind : Spec [i64, i64, i64] [i64]}
    (hF : Γ.Has "lk_sf_env_find_local" SFind) (mF : SpecMono SFind)
    {pool envRaw nm : BitVec 64} {K : BitVec 64 → Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i32]} {m : Mem 64}
    (h : cFind SFind pool envRaw nm K m)
    (hk : ∀ v m', K v m' → wp Γ Q X (k (v, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_sf_env_find_local"
      (Arg.var pool, Arg.var envRaw, Arg.var nm, ()) k) m := by
  c0_hcall hF; exact mF _ _ _ _ _ _ h fun ⟨v, ⟨⟩⟩ m' hK => hk v m' hK

private theorem wp_get_step {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SGet : Spec [i64, i32] [i64]} (hG : Γ.Has "lk_ctor_get" SGet) (mG : SpecMono SGet)
    {p : BitVec 64} {i : BitVec 32} {K : BitVec 64 → Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i32]} {m : Mem 64}
    (h : cGet SGet p i K m) (hk : ∀ v m', K v m' → wp Γ Q X (k (v, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
      (Arg.var p, Arg.imm i, ()) k) m := by
  c0_hcall hG; exact mG _ _ _ _ _ _ h fun ⟨v, ⟨⟩⟩ m' hK => hk v m' hK

private theorem wp_ptr_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SSc : Spec [i64] [i32]} (hSc : Γ.Has "lk_is_scalar" SSc) (mSc : SpecMono SSc)
    {p : BitVec 64} {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : cPtr SSc p (fun m' => Q (0#32, ()) m') K m)
    (hk : ∀ m', K m' → wp Γ Q X e m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var p, Arg.imm 0#64, ()) } fun p1 =>
        .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ()))
          (.call (as := [i64]) (bs := [i32]) "lk_is_scalar" (Arg.var p, ()) fun p2 =>
            .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                    args := (Arg.var p2.fst, Arg.imm 0#32, ()) } fun p3 =>
              .jnz (Arg.var p3.fst) (.ret (Arg.imm 0#32, ())) e)) m := by
  dsimp only [cPtr] at h; by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at h; subst hp; c0_hsteps; exact h
  · rw [ite_eq_right hp] at h; c0_hsteps; c0_hcall hSc
    exact mSc _ _ _ _ _ _ h fun ⟨v, ⟨⟩⟩ m' hv => by
      by_cases hv0 : v = 0#32
      · rw [ite_eq_left hv0] at hv; subst hv0; c0_hsteps; exact hk m' hv
      · rw [ite_eq_right hv0] at hv; c0_hsteps; exact hv

private theorem wp_tag_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SSc STag : Spec [i64] [i32]}
    (hSc : Γ.Has "lk_is_scalar" SSc) (mSc : SpecMono SSc)
    (hTag : Γ.Has "lk_obj_tag" STag) (mTag : SpecMono STag)
    {p : BitVec 64} {t : BitVec 32} {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : cTag SSc STag p t (fun m' => Q (0#32, ()) m') K m)
    (hk : ∀ m', K m' → wp Γ Q X e m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var p, Arg.imm 0#64, ()) } fun p1 =>
        .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ()))
          (.call (as := [i64]) (bs := [i32]) "lk_is_scalar" (Arg.var p, ()) fun p2 =>
            .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                    args := (Arg.var p2.fst, Arg.imm 0#32, ()) } fun p3 =>
              .jnz (Arg.var p3.fst) (.ret (Arg.imm 0#32, ()))
                (.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var p, ()) fun p4 =>
                  .let_ {
                    sig := [i32, i32]
                    code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl
                    args := (Arg.var p4.fst, Arg.imm t, ())
                  } fun p5 =>
                    .jnz (Arg.var p5.fst) (.ret (Arg.imm 0#32, ())) e))) m := by
  refine wp_ptr_ret0 hSc mSc h fun m' ht => ?_; c0_hcall hTag
  exact mTag _ _ _ _ _ _ ht fun ⟨v, ⟨⟩⟩ m'' hv => by
    by_cases hvt : v = t
    · rw [ite_eq_left hvt] at hv; subst hvt; c0_hsteps; exact hk m'' hv
    · rw [ite_eq_right hvt] at hv; c0_hsteps; exact hv

private theorem wp_u8z_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SU8 : Spec [i64, i32] [i32]} (hU8 : Γ.Has "lk_ctor_get_uint8" SU8) (mU8 : SpecMono SU8)
    {p : BitVec 64} {off : BitVec 32} {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : cU8Z SU8 p off (fun m' => Q (0#32, ()) m') K m)
    (hk : ∀ m', K m' → wp Γ Q X e m') :
    wp Γ Q X
      (.call (as := [i64, i32]) (bs := [i32]) "lk_ctor_get_uint8"
        (Arg.var p, Arg.imm off, ()) fun p1 =>
        .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                args := (Arg.var p1.fst, Arg.imm 0#32, ()) } fun p2 =>
          .jnz (Arg.var p2.fst) (.ret (Arg.imm 0#32, ())) e) m := by
  c0_hcall hU8
  exact mU8 _ _ _ _ _ _ h fun ⟨v, ⟨⟩⟩ m' hv => by
    by_cases hv0 : v = 0#32
    · rw [ite_eq_left hv0] at hv; subst hv0; c0_hsteps; exact hk m' hv
    · rw [ite_eq_right hv0] at hv; c0_hsteps; exact hv

private theorem wp_nz_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {fn : String} {as : List Ty} {S : Spec as [i32]} (hF : Γ.Has fn S) (mF : SpecMono S)
    {args : Tup (Arg Val) as} {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : cNz S (vals args) (fun m' => Q (0#32, ()) m') K m)
    (hk : ∀ m', K m' → wp Γ Q X e m') :
    wp Γ Q X
      (.call (as := as) (bs := [i32]) fn args fun p =>
        .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                args := (Arg.var p.fst, Arg.imm 0#32, ()) } fun p1 =>
          .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ())) e) m := by
  c0_hcall hF
  exact mF _ _ _ _ _ _ h fun ⟨v, ⟨⟩⟩ m' hv => by
    by_cases hv0 : v = 0#32
    · rw [ite_eq_left hv0] at hv; subst hv0; c0_hsteps; exact hv
    · rw [ite_eq_right hv0] at hv; c0_hsteps; exact hk m' hv

private theorem wp_eq64_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {v c : BitVec 64} {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : (if v = c then K else fun m' => Q (0#32, ()) m') m)
    (hk : v = c → K m → wp Γ Q X e m) :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
               args := (Arg.var v, Arg.imm c, ()) } fun p1 =>
        .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ())) e) m := by
  by_cases hv : v = c
  · subst hv; c0_hsteps; exact hk rfl (by simpa using h)
  · c0_hsteps; simpa [hv] using h

private theorem wp_list1_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SSc : Spec [i64] [i32]} {SGet : Spec [i64, i32] [i64]}
    (hSc : Γ.Has "lk_is_scalar" SSc) (mSc : SpecMono SSc)
    (hGet : Γ.Has "lk_ctor_get" SGet) (mGet : SpecMono SGet)
    {p : BitVec 64} {K : BitVec 64 → Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i32]} {m : Mem 64}
    (h : cList1 SSc SGet p (fun m' => Q (0#32, ()) m') K m)
    (hk : ∀ v m', K v m' → wp Γ Q X (k (v, ())) m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var p, Arg.imm 0#64, ()) } fun p1 =>
        .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ()))
          (.call (as := [i64]) (bs := [i32]) "lk_is_scalar" (Arg.var p, ()) fun p2 =>
            .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                    args := (Arg.var p2.fst, Arg.imm 0#32, ()) } fun p3 =>
              .jnz (Arg.var p3.fst) (.ret (Arg.imm 0#32, ()))
                (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                  (Arg.var p, Arg.imm 1#32, ()) fun p4 =>
                  .let_ {
                    sig := [i64, i64]
                    code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl
                    args := (Arg.var p4.fst, Arg.imm 1#64, ())
                  } fun p5 =>
                    .jnz (Arg.var p5.fst) (.ret (Arg.imm 0#32, ()))
                      (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                        (Arg.var p, Arg.imm 0#32, ()) k)))) m := by
  refine wp_ptr_ret0 hSc mSc h fun m1 ht => wp_get_step hGet mGet ht fun tl m2 htl => ?_
  by_cases he : tl = 1#64
  · subst he; c0_hsteps; exact wp_get_step hGet mGet (by simpa using htl) hk
  · c0_hsteps; simpa [he] using htl

local macro "sGet" hGet:ident mGet:ident v:ident h:ident : tactic =>
  `(tactic| (first | refine wp_get_step $hGet $mGet $h fun $v _ _ => ?_
                   | refine wp_find_step $hGet $mGet $h fun $v _ _ => ?_;
             clear $h:ident; rename_i $h:ident))
local macro "sPtr" hSc:ident mSc:ident h:ident : tactic =>
  `(tactic| (refine wp_ptr_ret0 $hSc $mSc $h fun _ _ => ?_; clear $h:ident; rename_i $h:ident))
local macro "sTag" hSc:ident mSc:ident hTag:ident mTag:ident h:ident : tactic =>
  `(tactic| (refine wp_tag_ret0 $hSc $mSc $hTag $mTag $h fun _ _ => ?_;
             clear $h:ident; rename_i $h:ident))
local macro "sU8Z" hU8:ident mU8:ident h:ident : tactic =>
  `(tactic| (refine wp_u8z_ret0 $hU8 $mU8 $h fun _ _ => ?_; clear $h:ident; rename_i $h:ident))
local macro "sNz" hF:ident mF:ident h:ident : tactic =>
  `(tactic| (refine wp_nz_ret0 $hF $mF $h fun _ _ => ?_; clear $h:ident; rename_i $h:ident))
local macro "sEq" h:ident : tactic =>
  `(tactic| (refine wp_eq64_ret0 $h fun _ _ => ?_; clear $h:ident; rename_i $h:ident))
local macro "sL1" hSc:ident mSc:ident hGet:ident mGet:ident v:ident h:ident : tactic =>
  `(tactic| (refine wp_list1_ret0 $hSc $mSc $hGet $mGet $h fun $v _ _ => ?_;
             clear $h:ident; rename_i $h:ident))

-- Pure live-heap CPS discharge helpers (ZERO `c0_hsteps`, ZERO `wp`!).
private theorem live_eq64 {a b : BitVec 64} {Q0 K : Mem 64 → Prop} {m : Mem 64}
    (h0 : Q0 m) (hK : a = b → K m) : (if a = b then K else Q0) m := by
  by_cases h : a = b
  · rw [ite_eq_left h]; exact hK h
  · rw [ite_eq_right h]; exact h0

private theorem live_cPtr {H : LkHeapMap} {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} {Q0 K : Mem 64 → Prop} {m : Mem 64}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) (hK : K m) :
    cPtr lkIsScalarSpec p Q0 K m := by
  dsimp only [cPtr, cCall, lkIsScalarSpec]
  simp only [hc.1, hc.2.1, ↓reduceIte]; exact hK

private theorem live_cTag_ci {rt p : BitVec 64} {H : LkHeapMap} {ciV : LkConstInfo}
    {t : BitVec 32} {Q0 K : Mem 64 → Prop} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hCi : LiveCInfoIn H p ciV) (ht56 : t = 5#32 ∨ t = 6#32)
    (h0 : Q0 m)
    (h5 : t = 5#32 → ∀ iv vp, ciV = .inductInfo iv →
      LkTwoZoneCtor H LkPersistMap.empty p 5 [vp] [] → iv.Realizes H LkPersistMap.empty vp → K m)
    (h6 : t = 6#32 → ∀ cv vp, ciV = .ctorInfo cv →
      LkTwoZoneCtor H LkPersistMap.empty p 6 [vp] [] → cv.Realizes H LkPersistMap.empty vp → K m) :
    cTag lkIsScalarSpec lkObjTagSpec p t Q0 K m := by
  cases ciV with
  | inductInfo iv =>
    rcases hCi with ⟨vp, hc, hv⟩
    refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    by_cases ht : (5#32 : BitVec 32) = t
    · rw [ite_eq_left ht]; exact h5 ht.symm iv vp rfl hc hv
    · rw [ite_eq_right ht]; exact h0
  | ctorInfo cv =>
    rcases hCi with ⟨vp, hc, hv⟩
    refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    by_cases ht : (6#32 : BitVec 32) = t
    · rw [ite_eq_left ht]; exact h6 ht.symm cv vp rfl hc hv
    · rw [ite_eq_right ht]; exact h0
  | axInfo _ =>
    rcases hCi with ⟨_, hc, _⟩; refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    rw [ite_eq_right (by rcases ht56 with rfl | rfl <;> decide)]; exact h0
  | defnInfo _ =>
    rcases hCi with ⟨_, hc, _⟩; refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    rw [ite_eq_right (by rcases ht56 with rfl | rfl <;> decide)]; exact h0
  | thmInfo _ =>
    rcases hCi with ⟨_, hc, _⟩; refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    rw [ite_eq_right (by rcases ht56 with rfl | rfl <;> decide)]; exact h0
  | opaqueInfo _ =>
    rcases hCi with ⟨_, hc, _⟩; refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    rw [ite_eq_right (by rcases ht56 with rfl | rfl <;> decide)]; exact h0
  | quotInfo _ =>
    rcases hCi with ⟨_, hc, _⟩; refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    rw [ite_eq_right (by rcases ht56 with rfl | rfl <;> decide)]; exact h0
  | recInfo _ =>
    rcases hCi with ⟨_, hc, _⟩; refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    rw [ite_eq_right (by rcases ht56 with rfl | rfl <;> decide)]; exact h0

private theorem live_cTag_expr {rt p : BitVec 64} {H : LkHeapMap} {eV : LkExpr}
    {t : BitVec 32} {Q0 K : Mem 64 → Prop} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p eV)
    (htOk : t = 7#32 ∨ t = 3#32 ∨ t = 5#32 ∨ t = 4#32) (h0 : Q0 m)
    (hFor : t = 7#32 → ∀ n d b bi np dp bp, eV = .forallE n d b bi →
      LkTwoZoneCtor H LkPersistMap.empty p 7 [np, dp, bp]
        (scalarToBytes i64 eV.data ++ [bi.toU8.toNat.toUInt8]) →
      LiveExprIn H dp d → LiveExprIn H bp b → K m)
    (hSort : t = 3#32 → ∀ u up, eV = .sort u →
      LkTwoZoneCtor H LkPersistMap.empty p 3 [up] (scalarToBytes i64 eV.data) →
      LiveLevelIn H up u → K m)
    (hApp : t = 5#32 → ∀ f a fp ap, eV = .app f a →
      LkTwoZoneCtor H LkPersistMap.empty p 5 [fp, ap] (scalarToBytes i64 eV.data) →
      LiveExprIn H fp f → LiveExprIn H ap a → K m)
    (hConst : t = 4#32 → ∀ nm us nmp usp, eV = .const nm us →
      LkTwoZoneCtor H LkPersistMap.empty p 4 [nmp, usp] (scalarToBytes i64 eV.data) →
      LiveNameIn H nmp nm → K m) :
    cTag lkIsScalarSpec lkObjTagSpec p t Q0 K m := by
  cases eV with
  | forallE n d b bi =>
    rcases he with ⟨np, dp, bp, hc, _, hd, hb⟩
    refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    by_cases ht : (7#32 : BitVec 32) = t
    · rw [ite_eq_left ht]; exact hFor ht.symm n d b bi np dp bp rfl hc hd hb
    · rw [ite_eq_right ht]; exact h0
  | sort u =>
    rcases he with ⟨up, hc, hu⟩
    refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    by_cases ht : (3#32 : BitVec 32) = t
    · rw [ite_eq_left ht]; exact hSort ht.symm u up rfl hc hu.1
    · rw [ite_eq_right ht]; exact h0
  | app f a =>
    rcases he with ⟨fp, ap, hc, hf, ha⟩
    refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    by_cases ht : (5#32 : BitVec 32) = t
    · rw [ite_eq_left ht]; exact hApp ht.symm f a fp ap rfl hc hf ha
    · rw [ite_eq_right ht]; exact h0
  | const nm us =>
    rcases he with ⟨nmp, usp, hc, hnm, _⟩
    refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    by_cases ht : (4#32 : BitVec 32) = t
    · rw [ite_eq_left ht]; exact hConst ht.symm nm us nmp usp rfl hc hnm
    · rw [ite_eq_right ht]; exact h0
  | bvar _ =>
    rcases he with ⟨_, hc, _⟩; refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    rw [ite_eq_right (by rcases htOk with rfl | rfl | rfl | rfl <;> decide)]; exact h0
  | fvar _ =>
    rcases he with ⟨_, hc, _⟩; refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    rw [ite_eq_right (by rcases htOk with rfl | rfl | rfl | rfl <;> decide)]; exact h0
  | mvar _ =>
    rcases he with ⟨_, hc, _⟩; refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    rw [ite_eq_right (by rcases htOk with rfl | rfl | rfl | rfl <;> decide)]; exact h0
  | lam _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    rw [ite_eq_right (by rcases htOk with rfl | rfl | rfl | rfl <;> decide)]; exact h0
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    rw [ite_eq_right (by rcases htOk with rfl | rfl | rfl | rfl <;> decide)]; exact h0
  | lit _ =>
    rcases he with ⟨_, hc, _⟩; refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    rw [ite_eq_right (by rcases htOk with rfl | rfl | rfl | rfl <;> decide)]; exact h0
  | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    rw [ite_eq_right (by rcases htOk with rfl | rfl | rfl | rfl <;> decide)]; exact h0
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; refine live_cPtr hc (sc_liveCtor_tag hinv hc (by decide) ?_)
    rw [ite_eq_right (by rcases htOk with rfl | rfl | rfl | rfl <;> decide)]; exact h0

private theorem live_cList1 {rt p : BitVec 64} {H : LkHeapMap} {ns : List LkName}
    {Q0 : Mem 64 → Prop} {K : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hl : LiveLpsIn H p ns) (h0 : Q0 m)
    (h1 : ∀ a hp, ns = [a] → LiveNameIn H hp a → K hp m) :
    cList1 lkIsScalarSpec lkCtorGetSpec p Q0 K m := by
  cases ns with
  | nil =>
    rw [LiveLpsIn, LkListRealizes] at hl; subst hl
    dsimp only [cList1, cPtr, cCall, lkIsScalarSpec]
    simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide,
      show isTaggedScalar 1#64 = true by decide, ↓reduceIte]
    exact h0
  | cons a tl =>
    rcases hl with ⟨hp, tp, hc, ha, htl⟩
    refine live_cPtr hc (sc_liveCtor_get hinv hc 1 (by simp) ?_)
    cases tl with
    | nil =>
      rw [LkListRealizes] at htl; subst htl
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ite_eq_left rfl]
      exact sc_liveCtor_get hinv hc 0 (by simp) (h1 a hp rfl ha)
    | cons _ _ =>
      rcases htl with ⟨_, _, hct, _, _⟩
      have hne1 : tp ≠ 1#64 := fun h => by have := hct.2.1; rw [h] at this; cases this
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ite_eq_right hne1]; exact h0

private theorem live_cU8Z_iu {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {b0 : UInt8} {iu : Bool} {tl : List UInt8}
    {Q0 K : Mem 64 → Prop} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs (b0 :: (if iu then 1 else 0) :: tl))
    (hoff : objs.length * 8 + 1 < 2 ^ 32) (h0 : Q0 m) (hK : iu = false → K m) :
    cU8Z lkCtorGetU8Spec p (BitVec.ofNat 32 (objs.length * 8 + 1)) Q0 K m := by
  refine sc_liveCtor_u8 hinv hc 1 (by simp) hoff ?_
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
  cases iu with
  | false => rw [ite_eq_left (by decide)]; exact hK rfl
  | true => rw [ite_eq_right (by decide)]; exact h0

private theorem live_cU8Z_iu0 {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {iu : Bool} {tl : List UInt8}
    {Q0 K : Mem 64 → Prop} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs ((if iu then 1 else 0) :: tl))
    (hoff : objs.length * 8 < 2 ^ 32) (h0 : Q0 m) (hK : iu = false → K m) :
    cU8Z lkCtorGetU8Spec p (BitVec.ofNat 32 (objs.length * 8)) Q0 K m := by
  refine sc_liveCtor_u8 hinv hc 0 (by simp) hoff ?_
  dsimp only [List.getElem_cons_zero]
  cases iu with
  | false => rw [ite_eq_left (by decide)]; exact hK rfl
  | true => rw [ite_eq_right (by decide)]; exact h0

private theorem live_cNz_s1 {rt p sz w0 w1 : BitVec 64} {H : LkHeapMap} {nm : LkName}
    {Q0 K : Mem 64 → Prop} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (hnm : LiveNameIn H p nm)
    (h0 : Q0 m) (hK : K m) : cNz sfScNameIsStr1RoSpec (p, sz, w0, w1, ()) Q0 K m :=
  ⟨rt, H, nm, hinv, hnm, fun r => by
    dsimp only; by_cases hr : r = 0#32
    · rw [ite_eq_left hr]; exact h0
    · rw [ite_eq_right hr]; exact hK⟩

private theorem live_cNz_s2 {rt p a b c d e : BitVec 64} {H : LkHeapMap} {nm : LkName}
    {Q0 K : Mem 64 → Prop} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (hnm : LiveNameIn H p nm)
    (h0 : Q0 m) (hK : K m) : cNz sfScNameIsStr2RoSpec (p, a, b, c, d, e, ()) Q0 K m :=
  ⟨rt, H, nm, hinv, hnm, fun r => by
    dsimp only; by_cases hr : r = 0#32
    · rw [ite_eq_left hr]; exact h0
    · rw [ite_eq_right hr]; exact hK⟩

private theorem live_cNz_par {rt pool lv un : BitVec 64} {H : LkHeapMap} {lvV : LkLevel}
    {unV : LkName} {Q0 K : Mem 64 → Prop} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hlv : LiveLevelIn H lv lvV) (hun : LiveNameIn H un unV) (h0 : Q0 m) (hK : K m) :
    cNz sfScLvlIsParamRoSpec (pool, lv, un, ()) Q0 K m :=
  ⟨rt, H, lvV, unV, hinv, hlv, hun, fun r => by
    dsimp only; by_cases hr : r = 0#32
    · rw [ite_eq_left hr]; exact h0
    · rw [ite_eq_right hr]; exact hK⟩

private theorem live_cNz_bv {rt e idx : BitVec 64} {H : LkHeapMap} {eV : LkExpr}
    {Q0 K : Mem 64 → Prop} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eV)
    (h0 : Q0 m) (hK : K m) : cNz sfScExprIsBvarRoSpec (e, idx, ()) Q0 K m :=
  ⟨rt, H, eV, hinv, he, fun r => by
    dsimp only; by_cases hr : r = 0#32
    · rw [ite_eq_left hr]; exact h0
    · rw [ite_eq_right hr]; exact hK⟩

private theorem live_cNz_s0 {rt e : BitVec 64} {H : LkHeapMap} {eV : LkExpr}
    {Q0 K : Mem 64 → Prop} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eV)
    (h0 : Q0 m) (hK : K m) : cNz sfScExprIsSortZeroRoSpec (e, ()) Q0 K m :=
  ⟨rt, H, eV, hinv, he, fun r => by
    dsimp only; by_cases hr : r = 0#32
    · rw [ite_eq_left hr]; exact h0
    · rw [ite_eq_right hr]; exact hK⟩

/-! ## 2. `lk_sf_v2_env_has_canon_eq` (`v2_env_has_canon_eq_wp`) -/

private def eqCpsCtor (pool envRaw reflNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  cFind lkSfEnvFindLocalSpec pool envRaw reflNm (fun ci =>
    cTag lkIsScalarSpec lkObjTagSpec ci 6#32 Q0 (cGet lkCtorGetSpec ci 0#32 fun rcv =>
      cPtr lkIsScalarSpec rcv Q0 (cU8Z lkCtorGetU8Spec rcv 40#32 Q0
        (cGet lkCtorGetSpec rcv 1#32 fun rind =>
          cNz sfScNameIsStr1RoSpec (rind, 3#64, 0x7145#64, 0#64, ()) Q0
            (cGet lkCtorGetSpec rcv 2#32 fun rcidx =>
              if rcidx = 1#64 then cGet lkCtorGetSpec rcv 3#32 fun rnp =>
                if rnp = 5#64 then cGet lkCtorGetSpec rcv 4#32 fun rnf =>
                  if rnf = 1#64 then cGet lkCtorGetSpec rcv 0#32 fun rcval =>
                    cPtr lkIsScalarSpec rcval Q0 (cGet lkCtorGetSpec rcval 0#32 fun rcnm =>
                      cNz sfScNameIsStr2RoSpec
      (rcnm, 3#64, 0x7145#64, 0#64, 5#64, 0x6C666572#64, ()) Q0
      (cGet lkCtorGetSpec rcval 1#32 fun rlps =>
      cList1 lkIsScalarSpec lkCtorGetSpec rlps Q0 fun ru =>
      cGet lkCtorGetSpec rcval 2#32 fun rty =>
      cTag lkIsScalarSpec lkObjTagSpec rty 7#32 Q0
      (cGet lkCtorGetSpec rty 1#32 fun rsu =>
      cTag lkIsScalarSpec lkObjTagSpec rsu 3#32 Q0
      (cGet lkCtorGetSpec rsu 0#32 fun rlv =>
      cNz sfScLvlIsParamRoSpec (pool, rlv, ru, ()) Q0
      (cGet lkCtorGetSpec rty 2#32 fun rb1 =>
      cTag lkIsScalarSpec lkObjTagSpec rb1 7#32 Q0
      (cGet lkCtorGetSpec rb1 1#32 fun rd1 =>
      cNz sfScExprIsBvarRoSpec (rd1, 0#64, ()) Q0
      (cGet lkCtorGetSpec rb1 2#32 fun rret =>
      cTag lkIsScalarSpec lkObjTagSpec rret 5#32 Q0
      (cGet lkCtorGetSpec rret 1#32 fun ra0 =>
      cNz sfScExprIsBvarRoSpec (ra0, 0#64, ()) Q0
      (cGet lkCtorGetSpec rret 0#32 fun e2 =>
      cTag lkIsScalarSpec lkObjTagSpec e2 5#32 Q0
      (cGet lkCtorGetSpec e2 1#32 fun ra1 =>
      cNz sfScExprIsBvarRoSpec
      (ra1, 0#64, ()) Q0
      (cGet lkCtorGetSpec e2 0#32 fun e1 =>
      cTag lkIsScalarSpec lkObjTagSpec e1
      5#32 Q0
      (cGet lkCtorGetSpec e1 1#32
      fun ra2 =>
      cNz sfScExprIsBvarRoSpec
      (ra2, 1#64, ()) Q0
      (cGet lkCtorGetSpec e1 0#32
      fun hd =>
      cCall
      sfScExprIsConst1LvlRoSpec
      (pool, hd, 3#64,
      0x7145#64, 1#32, ru, ())
      Q)))))))))))))
                  else Q0
                else Q0
              else Q0))))) m

private def eqCpsInd (pool envRaw eqNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  cFind lkSfEnvFindLocalSpec pool envRaw eqNm (fun ci =>
    cTag lkIsScalarSpec lkObjTagSpec ci 5#32 Q0 (cGet lkCtorGetSpec ci 0#32 fun iv =>
      cPtr lkIsScalarSpec iv Q0 (cU8Z lkCtorGetU8Spec iv 49#32 Q0
        (cGet lkCtorGetSpec iv 1#32 fun np =>
          if np = 5#64 then cGet lkCtorGetSpec iv 2#32 fun ni =>
            if ni = 3#64 then cGet lkCtorGetSpec iv 3#32 fun all =>
              cList1 lkIsScalarSpec lkCtorGetSpec all Q0 fun a0 =>
                cNz sfScNameIsStr1RoSpec (a0, 3#64, 0x7145#64, 0#64, ()) Q0
                  (cGet lkCtorGetSpec iv 4#32 fun ct =>
                    cList1 lkIsScalarSpec lkCtorGetSpec ct Q0 fun reflNm =>
                      cNz sfScNameIsStr2RoSpec
      (reflNm, 3#64, 0x7145#64, 0#64, 5#64, 0x6C666572#64, ()) Q0
      (cGet lkCtorGetSpec iv 0#32 fun cv =>
      cPtr lkIsScalarSpec cv Q0 (cGet lkCtorGetSpec cv 0#32 fun cvnm =>
      cNz sfScNameIsStr1RoSpec (cvnm, 3#64, 0x7145#64, 0#64, ()) Q0
      (cGet lkCtorGetSpec cv 1#32 fun lps =>
      cList1 lkIsScalarSpec lkCtorGetSpec lps Q0 fun uNm =>
      cGet lkCtorGetSpec cv 2#32 fun ty =>
      cTag lkIsScalarSpec lkObjTagSpec ty 7#32 Q0
      (cGet lkCtorGetSpec ty 1#32 fun su =>
      cTag lkIsScalarSpec lkObjTagSpec su 3#32 Q0
      (cGet lkCtorGetSpec su 0#32 fun lv =>
      cNz sfScLvlIsParamRoSpec (pool, lv, uNm, ()) Q0
      (cGet lkCtorGetSpec ty 2#32 fun b1 =>
      cTag lkIsScalarSpec lkObjTagSpec b1 7#32 Q0
      (cGet lkCtorGetSpec b1 1#32 fun d1 =>
      cNz sfScExprIsBvarRoSpec (d1, 0#64, ()) Q0
      (cGet lkCtorGetSpec b1 2#32 fun b2 =>
      cTag lkIsScalarSpec lkObjTagSpec b2 7#32 Q0
      (cGet lkCtorGetSpec b2 1#32 fun d2 =>
      cNz sfScExprIsBvarRoSpec
      (d2, 1#64, ()) Q0
      (cGet lkCtorGetSpec b2 2#32 fun r0 =>
      cNz sfScExprIsSortZeroRoSpec
      (r0, ()) Q0
      (eqCpsCtor pool envRaw reflNm
      Q))))))))))))
            else Q0
          else Q0)))) m

private theorem eq_cps_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" sfScNameIsStr1RoSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" sfScNameIsStr2RoSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" sfScLvlIsParamRoSpec)
    (hBv : Γ.Has "lk_sc_expr_is_bvar" sfScExprIsBvarRoSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" sfScExprIsSortZeroRoSpec)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" sfScExprIsConst1LvlRoSpec)
    {pool envRaw eqNm : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : eqCpsInd pool envRaw eqNm Q m) :
    Func.wp Γ lk_sf_v2_env_has_canon_eq.body (pool, envRaw, eqNm, ()) m Q X := by
  dsimp [lk_sf_v2_env_has_canon_eq]; unfold Func.wp lk_sf_v2_env_has_canon_eq_body
  unfold eqCpsInd at h; extract_lets at h
  sGet hFind sc_mFind ci h; sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet iv h
  sPtr hSc sc_mSc h; sU8Z hU8 sc_mU8 h; sGet hGet sc_mGet np h; sEq h
  sGet hGet sc_mGet ni h; sEq h; sGet hGet sc_mGet all h; sL1 hSc sc_mSc hGet sc_mGet a0 h
  sNz hS1 sc_mS1 h; sGet hGet sc_mGet ct h; sL1 hSc sc_mSc hGet sc_mGet reflNm h; sNz hS2 sc_mS2 h
  sGet hGet sc_mGet cv h; sPtr hSc sc_mSc h; sGet hGet sc_mGet cvnm h; sNz hS1 sc_mS1 h
  sGet hGet sc_mGet lps h; sL1 hSc sc_mSc hGet sc_mGet uNm h; sGet hGet sc_mGet ty h
  sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet su h; sTag hSc sc_mSc hTag sc_mTag h
  sGet hGet sc_mGet lv h; sNz hPar sc_mPar h; sGet hGet sc_mGet b1 h; sTag hSc sc_mSc hTag sc_mTag h
  sGet hGet sc_mGet d1 h; sNz hBv sc_mBv h; sGet hGet sc_mGet b2 h; sTag hSc sc_mSc hTag sc_mTag h
  sGet hGet sc_mGet d2 h; sNz hBv sc_mBv h; sGet hGet sc_mGet r0 h; sNz hS0 sc_mS0 h
  unfold eqCpsCtor at h; extract_lets at h
  sGet hFind sc_mFind rci h; sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet rcv h
  sPtr hSc sc_mSc h; sU8Z hU8 sc_mU8 h; sGet hGet sc_mGet rind h; sNz hS1 sc_mS1 h
  sGet hGet sc_mGet rcidx h; sEq h; sGet hGet sc_mGet rnp h; sEq h
  sGet hGet sc_mGet rnf h; sEq h; sGet hGet sc_mGet rcval h; sPtr hSc sc_mSc h
  sGet hGet sc_mGet rcnm h; sNz hS2 sc_mS2 h; sGet hGet sc_mGet rlps h
  sL1 hSc sc_mSc hGet sc_mGet ru h; sGet hGet sc_mGet rty h; sTag hSc sc_mSc hTag sc_mTag h
  sGet hGet sc_mGet rsu h; sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet rlv h
  sNz hPar sc_mPar h; sGet hGet sc_mGet rb1 h; sTag hSc sc_mSc hTag sc_mTag h
  sGet hGet sc_mGet rd1 h; sNz hBv sc_mBv h; sGet hGet sc_mGet rret h
  sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet ra0 h; sNz hBv sc_mBv h
  sGet hGet sc_mGet e2 h; sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet ra1 h
  sNz hBv sc_mBv h; sGet hGet sc_mGet e1 h; sTag hSc sc_mSc hTag sc_mTag h
  sGet hGet sc_mGet ra2 h; sNz hBv sc_mBv h; sGet hGet sc_mGet hd h; c0_hcall hC1
  exact sc_mC1 _ _ _ _ _ _ h fun ⟨r, ⟨⟩⟩ _ h => by c0_hsteps; exact h

private theorem eqCpsCtor_live {rt pool envRaw reflP : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {d : LkDecodeEnvData} {reflNm : LkName} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hInv : v2HeapInv H (bagAdd d.bag R))
    (hRefl : LiveNameIn H reflP reflNm)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m)
    (hQ : ∀ r : BitVec 32, Q (r, ()) m) : eqCpsCtor pool envRaw reflP Q m := by
  have hZ := hQ 0#32
  have hinv := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  unfold eqCpsCtor; dsimp only [cFind, cCall]
  refine sc_find_local hEnv hInv hRefl hm fun rci hrci => ?_
  rcases hrci with rfl | ⟨ciV, hCi⟩; · exact hZ
  refine live_cTag_ci hinv hCi (by decide) hZ (fun h => by cases h) fun _ rcv vp rfl hCci hRcv => ?_
  refine sc_liveCtor_get hinv hCci 0 (by simp) ?_
  rcases rcv with ⟨cv, ind, cidx, np, nf, iu⟩
  rcases hRcv with ⟨cvp, indp, cidxp, npp, nfp, hCrcv, hCvR, hIndR, _, _, _⟩
  refine live_cPtr hCrcv (live_cU8Z_iu0 hinv hCrcv (by simp) hZ fun _ => ?_)
  refine sc_liveCtor_get hinv hCrcv 1 (by simp) (live_cNz_s1 hinv hIndR hZ ?_)
  refine sc_liveCtor_get hinv hCrcv 2 (by simp) ?_; dsimp only; refine live_eq64 hZ fun _ => ?_
  refine sc_liveCtor_get hinv hCrcv 3 (by simp) ?_; dsimp only; refine live_eq64 hZ fun _ => ?_
  refine sc_liveCtor_get hinv hCrcv 4 (by simp) ?_; dsimp only; refine live_eq64 hZ fun _ => ?_
  refine sc_liveCtor_get hinv hCrcv 0 (by simp) ?_
  rcases hCvR with ⟨nmp, lpp, typ, hCcv, hNmR, hLpR, hTyR⟩
  refine live_cPtr hCcv (sc_liveCtor_get hinv hCcv 0 (by simp) (live_cNz_s2 hinv hNmR hZ ?_))
  refine sc_liveCtor_get hinv hCcv 1 (by simp) (live_cList1 hinv hLpR hZ fun ru rup _ hru => ?_)
  refine sc_liveCtor_get hinv hCcv 2 (by simp) ?_
  refine live_cTag_expr hinv hTyR (by decide) hZ (fun _ _ d0 b1 _ _ d0p b1p _ hCt0 hd0 hb1 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCt0 1 (by simp) ?_
  refine live_cTag_expr hinv hd0 (by decide) hZ (fun h => by cases h) (fun _ u up _ hCu hu => ?_)
    (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCu 0 (by simp) (live_cNz_par hinv hu hru hZ ?_)
  refine sc_liveCtor_get hinv hCt0 2 (by simp) ?_
  refine live_cTag_expr hinv hb1 (by decide) hZ (fun _ _ d1 ret _ _ d1p retp _ hCb1 hd1 hret => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCb1 1 (by simp) (live_cNz_bv hinv hd1 hZ ?_)
  refine sc_liveCtor_get hinv hCb1 2 (by simp) ?_
  refine live_cTag_expr hinv hret (by decide) hZ (fun h => by cases h) (fun h => by cases h)
    (fun _ e2 a0 _ _ _ hCr he2 ha0 => ?_) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCr 1 (by simp) (live_cNz_bv hinv ha0 hZ ?_)
  refine sc_liveCtor_get hinv hCr 0 (by simp) ?_
  refine live_cTag_expr hinv he2 (by decide) hZ (fun h => by cases h) (fun h => by cases h)
    (fun _ e1 a1 _ _ _ hCe2 he1 ha1 => ?_) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCe2 1 (by simp) (live_cNz_bv hinv ha1 hZ ?_)
  refine sc_liveCtor_get hinv hCe2 0 (by simp) ?_
  refine live_cTag_expr hinv he1 (by decide) hZ (fun h => by cases h) (fun h => by cases h)
    (fun _ hd a2 _ _ _ hCe1 hhd ha2 => ?_) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCe1 1 (by simp) (live_cNz_bv hinv ha2 hZ ?_)
  refine sc_liveCtor_get hinv hCe1 0 (by simp) ?_
  exact ⟨rt, H, hd, hinv, hhd, fun _ => ⟨ru, hru⟩, hQ⟩

public theorem v2_env_has_canon_eq_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" sfScNameIsStr1RoSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" sfScNameIsStr2RoSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" sfScLvlIsParamRoSpec)
    (hBv : Γ.Has "lk_sc_expr_is_bvar" sfScExprIsBvarRoSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" sfScExprIsSortZeroRoSpec)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" sfScExprIsConst1LvlRoSpec) :
    ∀ xs m Q X, v2EnvHasCanon1Spec xs m Q X →
      Func.wp Γ lk_sf_v2_env_has_canon_eq.body xs m Q X := by
  rintro ⟨pool, envRaw, eqNm, ⟨⟩⟩ m Q X ⟨rt, H, ext, R, d, nm, F, hEnv, hInv, hNm, hm, hQ⟩
  refine eq_cps_wp Γ hFind hSc hTag hGet hU8 hS1 hS2 hPar hBv hS0 hC1 ?_
  have hZ := hQ 0#32
  have hinv := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  unfold eqCpsInd; dsimp only [cFind, cCall]
  refine sc_find_local hEnv hInv hNm hm fun ci hci => ?_
  rcases hci with rfl | ⟨ciV, hCi⟩; · exact hZ
  refine live_cTag_ci hinv hCi (by decide) hZ (fun _ iv vp rfl hCci hIv => ?_) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCci 0 (by simp) ?_
  rcases iv with ⟨cv, np, ni, all, ct, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩
  rcases hIv with ⟨_, cvp, npp, nip, allp, ctp, nnp, hCiv, hCvR, _, _, hAllR, hCtR, _⟩
  refine live_cPtr hCiv (live_cU8Z_iu hinv hCiv (by simp) hZ fun _ => ?_)
  refine sc_liveCtor_get hinv hCiv 1 (by simp) ?_; dsimp only; refine live_eq64 hZ fun _ => ?_
  refine sc_liveCtor_get hinv hCiv 2 (by simp) ?_; dsimp only; refine live_eq64 hZ fun _ => ?_
  refine sc_liveCtor_get hinv hCiv 3 (by simp) ?_
  refine live_cList1 hinv hAllR hZ fun a0 a0p _ ha0 => live_cNz_s1 hinv ha0 hZ ?_
  refine sc_liveCtor_get hinv hCiv 4 (by simp) ?_
  refine live_cList1 hinv hCtR hZ fun rn rnp _ hrn => live_cNz_s2 hinv hrn hZ ?_
  refine sc_liveCtor_get hinv hCiv 0 (by simp) ?_
  rcases hCvR with ⟨nmp, lpp, typ, hCcv, hNmR, hLpR, hTyR⟩
  refine live_cPtr hCcv (sc_liveCtor_get hinv hCcv 0 (by simp) (live_cNz_s1 hinv hNmR hZ ?_))
  refine sc_liveCtor_get hinv hCcv 1 (by simp) (live_cList1 hinv hLpR hZ fun u up _ hu => ?_)
  refine sc_liveCtor_get hinv hCcv 2 (by simp) ?_
  refine live_cTag_expr hinv hTyR (by decide) hZ (fun _ _ d0 b1 _ _ _ _ _ hCt0 hd0 hb1 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCt0 1 (by simp) ?_
  refine live_cTag_expr hinv hd0 (by decide) hZ (fun h => by cases h) (fun _ lv lvp _ hClv hlv =>
    ?_)
    (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hClv 0 (by simp) (live_cNz_par hinv hlv hu hZ ?_)
  refine sc_liveCtor_get hinv hCt0 2 (by simp) ?_
  refine live_cTag_expr hinv hb1 (by decide) hZ (fun _ _ d1 b2 _ _ _ _ _ hCb1 hd1 hb2 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCb1 1 (by simp) (live_cNz_bv hinv hd1 hZ ?_)
  refine sc_liveCtor_get hinv hCb1 2 (by simp) ?_
  refine live_cTag_expr hinv hb2 (by decide) hZ (fun _ _ d2 r0 _ _ _ _ _ hCb2 hd2 hr0 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCb2 1 (by simp) (live_cNz_bv hinv hd2 hZ ?_)
  refine sc_liveCtor_get hinv hCb2 2 (by simp) (live_cNz_s0 hinv hr0 hZ ?_)
  exact eqCpsCtor_live hEnv hInv hrn hm hQ

/-! ## 3. `lk_sf_v2_env_has_canon_iff` (`v2_env_has_canon_iff_wp`) -/

private def iffCpsCtor (pool envRaw inNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  cFind lkSfEnvFindLocalSpec pool envRaw inNm (fun ci =>
    cTag lkIsScalarSpec lkObjTagSpec ci 6#32 Q0 (cGet lkCtorGetSpec ci 0#32 fun icv =>
      cPtr lkIsScalarSpec icv Q0 (cU8Z lkCtorGetU8Spec icv 40#32 Q0
        (cGet lkCtorGetSpec icv 1#32 fun iind =>
          cNz sfScNameIsStr1RoSpec (iind, 4#64, 0x666649#64, 0#64, ()) Q0
            (cGet lkCtorGetSpec icv 2#32 fun icidx =>
              if icidx = 1#64 then cGet lkCtorGetSpec icv 3#32 fun inp =>
                if inp = 5#64 then cGet lkCtorGetSpec icv 4#32 fun inf =>
                  if inf = 5#64 then cGet lkCtorGetSpec icv 0#32 fun icval =>
                    cPtr lkIsScalarSpec icval Q0 (cGet lkCtorGetSpec icval 0#32 fun icnm =>
                      cNz sfScNameIsStr2RoSpec
      (icnm, 4#64, 0x666649#64, 0#64, 6#64, 0x6F72746E69#64, ()) Q0
      (cGet lkCtorGetSpec icval 1#32 fun ilps =>
      if ilps = 1#64 then cGet lkCtorGetSpec icval 2#32 fun rty =>
      cTag lkIsScalarSpec lkObjTagSpec rty 7#32 Q0
      (cGet lkCtorGetSpec rty 1#32 fun rd0 =>
      cNz sfScExprIsSortZeroRoSpec (rd0, ()) Q0
      (cGet lkCtorGetSpec rty 2#32 fun rb1 =>
      cTag lkIsScalarSpec lkObjTagSpec rb1 7#32 Q0
      (cGet lkCtorGetSpec rb1 1#32 fun rd1 =>
      cNz sfScExprIsSortZeroRoSpec (rd1, ()) Q0
      (cGet lkCtorGetSpec rb1 2#32 fun rb2 =>
      cTag lkIsScalarSpec lkObjTagSpec rb2 7#32 Q0
      (cGet lkCtorGetSpec rb2 1#32 fun dmp =>
      cTag lkIsScalarSpec lkObjTagSpec dmp 7#32 Q0
      (cGet lkCtorGetSpec dmp 1#32 fun mp1 =>
      cNz sfScExprIsBvarRoSpec (mp1, 1#64, ()) Q0
      (cGet lkCtorGetSpec dmp 2#32 fun mp2 =>
      cNz sfScExprIsBvarRoSpec (mp2, 1#64, ()) Q0
      (cGet lkCtorGetSpec rb2 2#32 fun rb3 =>
      cTag lkIsScalarSpec lkObjTagSpec rb3
      7#32 Q0
      (cGet lkCtorGetSpec rb3 1#32 fun dmpr =>
      cTag lkIsScalarSpec lkObjTagSpec dmpr
      7#32 Q0
      (cGet lkCtorGetSpec dmpr 1#32
      fun mpr1 =>
      cNz sfScExprIsBvarRoSpec
      (mpr1, 1#64, ()) Q0
      (cGet lkCtorGetSpec dmpr 2#32
      fun mpr2 =>
      cNz sfScExprIsBvarRoSpec
      (mpr2, 3#64, ()) Q0
      (cGet lkCtorGetSpec rb3 2#32
      fun ret =>
      cTag lkIsScalarSpec
      lkObjTagSpec ret 5#32 Q0
      (cGet lkCtorGetSpec ret
      1#32 fun ra0 =>
      cNz
      sfScExprIsBvarRoSpec
      (ra0, 2#64, ()) Q0
      (cGet lkCtorGetSpec
      ret 0#32 fun e1 =>
      cTag
      lkIsScalarSpec
      lkObjTagSpec e1
      5#32 Q0
      (cGet
      lkCtorGetSpec
      e1 1#32
      fun ra1 =>
      cNz
      sfScExprIsBvarRoSpec
      (ra1, 3#64,
      ()) Q0
      (cGet
      lkCtorGetSpec
      e1 0#32
      fun hd =>
      cTag
      lkIsScalarSpec
      lkObjTagSpec
      hd 4#32
      Q0
      (cGet
      lkCtorGetSpec
      hd 1#32
      fun hus =>
      if hus = 1#64
      then
      cGet
      lkCtorGetSpec
      hd 0#32
      fun hnm =>
      cCall
      sfScNameIsStr1RoSpec
      (hnm,
      4#64,
      0x666649#64,
      0#64,
      ()) Q
      else Q0)))))))))))))))))
      else Q0))
                  else Q0
                else Q0
              else Q0))))) m

private def iffCpsInd (pool envRaw iffNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  cFind lkSfEnvFindLocalSpec pool envRaw iffNm (fun ci =>
    cTag lkIsScalarSpec lkObjTagSpec ci 5#32 Q0 (cGet lkCtorGetSpec ci 0#32 fun iv =>
      cPtr lkIsScalarSpec iv Q0 (cU8Z lkCtorGetU8Spec iv 49#32 Q0
        (cGet lkCtorGetSpec iv 1#32 fun np =>
          if np = 5#64 then cGet lkCtorGetSpec iv 2#32 fun ni =>
            if ni = 1#64 then cGet lkCtorGetSpec iv 3#32 fun all =>
              cList1 lkIsScalarSpec lkCtorGetSpec all Q0 fun a0 =>
                cNz sfScNameIsStr1RoSpec (a0, 4#64, 0x666649#64, 0#64, ()) Q0
                  (cGet lkCtorGetSpec iv 4#32 fun ct =>
                    cList1 lkIsScalarSpec lkCtorGetSpec ct Q0 fun inNm =>
                      cNz sfScNameIsStr2RoSpec
      (inNm, 4#64, 0x666649#64, 0#64, 6#64, 0x6F72746E69#64, ()) Q0
      (cGet lkCtorGetSpec iv 0#32 fun cv =>
      cPtr lkIsScalarSpec cv Q0 (cGet lkCtorGetSpec cv 0#32 fun cvnm =>
      cNz sfScNameIsStr1RoSpec (cvnm, 4#64, 0x666649#64, 0#64, ()) Q0
      (cGet lkCtorGetSpec cv 1#32 fun lps =>
      if lps = 1#64 then cGet lkCtorGetSpec cv 2#32 fun ty =>
      cTag lkIsScalarSpec lkObjTagSpec ty 7#32 Q0
      (cGet lkCtorGetSpec ty 1#32 fun d0 =>
      cNz sfScExprIsSortZeroRoSpec (d0, ()) Q0
      (cGet lkCtorGetSpec ty 2#32 fun b1 =>
      cTag lkIsScalarSpec lkObjTagSpec b1 7#32 Q0
      (cGet lkCtorGetSpec b1 1#32 fun d1 =>
      cNz sfScExprIsSortZeroRoSpec (d1, ()) Q0
      (cGet lkCtorGetSpec b1 2#32 fun r0 =>
      cNz sfScExprIsSortZeroRoSpec (r0, ()) Q0
      (iffCpsCtor pool envRaw inNm Q)))))
      else Q0))))
            else Q0
          else Q0)))) m

private theorem iff_cps_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" sfScNameIsStr1RoSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" sfScNameIsStr2RoSpec)
    (hBv : Γ.Has "lk_sc_expr_is_bvar" sfScExprIsBvarRoSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" sfScExprIsSortZeroRoSpec)
    {pool envRaw iffNm : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : iffCpsInd pool envRaw iffNm Q m) :
    Func.wp Γ lk_sf_v2_env_has_canon_iff.body (pool, envRaw, iffNm, ()) m Q X := by
  dsimp [lk_sf_v2_env_has_canon_iff]; unfold Func.wp lk_sf_v2_env_has_canon_iff_body
  unfold iffCpsInd at h; extract_lets at h
  sGet hFind sc_mFind ci h; sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet iv h
  sPtr hSc sc_mSc h; sU8Z hU8 sc_mU8 h; sGet hGet sc_mGet np h; sEq h
  sGet hGet sc_mGet ni h; sEq h; sGet hGet sc_mGet all h; sL1 hSc sc_mSc hGet sc_mGet a0 h
  sNz hS1 sc_mS1 h; sGet hGet sc_mGet ct h; sL1 hSc sc_mSc hGet sc_mGet inNm h; sNz hS2 sc_mS2 h
  sGet hGet sc_mGet cv h; sPtr hSc sc_mSc h; sGet hGet sc_mGet cvnm h; sNz hS1 sc_mS1 h
  sGet hGet sc_mGet lps h; sEq h; sGet hGet sc_mGet ty h; sTag hSc sc_mSc hTag sc_mTag h
  sGet hGet sc_mGet d0 h; sNz hS0 sc_mS0 h; sGet hGet sc_mGet b1 h; sTag hSc sc_mSc hTag sc_mTag h
  sGet hGet sc_mGet d1 h; sNz hS0 sc_mS0 h; sGet hGet sc_mGet r0 h; sNz hS0 sc_mS0 h
  unfold iffCpsCtor at h; extract_lets at h
  sGet hFind sc_mFind ici h; sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet icv h
  sPtr hSc sc_mSc h; sU8Z hU8 sc_mU8 h; sGet hGet sc_mGet iind h; sNz hS1 sc_mS1 h
  sGet hGet sc_mGet icidx h; sEq h; sGet hGet sc_mGet inp h; sEq h
  sGet hGet sc_mGet inf h; sEq h; sGet hGet sc_mGet icval h; sPtr hSc sc_mSc h
  sGet hGet sc_mGet icnm h; sNz hS2 sc_mS2 h; sGet hGet sc_mGet ilps h; sEq h
  sGet hGet sc_mGet rty h; sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet rd0 h; sNz hS0 sc_mS0 h
  sGet hGet sc_mGet rb1 h; sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet rd1 h; sNz hS0 sc_mS0 h
  sGet hGet sc_mGet rb2 h; sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet dmp h
  sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet mp1 h; sNz hBv sc_mBv h
  sGet hGet sc_mGet mp2 h; sNz hBv sc_mBv h; sGet hGet sc_mGet rb3 h
  sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet dmpr h; sTag hSc sc_mSc hTag sc_mTag h
  sGet hGet sc_mGet mpr1 h; sNz hBv sc_mBv h; sGet hGet sc_mGet mpr2 h; sNz hBv sc_mBv h
  sGet hGet sc_mGet ret h; sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet ra0 h; sNz hBv sc_mBv h
  sGet hGet sc_mGet e1 h; sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet ra1 h; sNz hBv sc_mBv h
  sGet hGet sc_mGet hd h; sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet hus h; sEq h
  sGet hGet sc_mGet hnm h; c0_hcall hS1
  exact sc_mS1 _ _ _ _ _ _ h fun ⟨r, ⟨⟩⟩ _ h => by c0_hsteps; exact h

private theorem iffCpsCtor_live {rt pool envRaw inP : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {d : LkDecodeEnvData} {inNm : LkName} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hInv : v2HeapInv H (bagAdd d.bag R))
    (hIn : LiveNameIn H inP inNm)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m)
    (hQ : ∀ r : BitVec 32, Q (r, ()) m) : iffCpsCtor pool envRaw inP Q m := by
  have hZ := hQ 0#32
  have hinv := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  unfold iffCpsCtor; dsimp only [cFind, cCall]
  refine sc_find_local hEnv hInv hIn hm fun ci hci => ?_
  rcases hci with rfl | ⟨ciV, hCi⟩; · exact hZ
  refine live_cTag_ci hinv hCi (by decide) hZ (fun h => by cases h) fun _ icv vp rfl hCci hIcv => ?_
  refine sc_liveCtor_get hinv hCci 0 (by simp) ?_
  rcases icv with ⟨cv, ind, cidx, np, nf, iu⟩
  rcases hIcv with ⟨cvp, indp, cidxp, npp, nfp, hCicv, hCvR, hIndR, _, _, _⟩
  refine live_cPtr hCicv (live_cU8Z_iu0 hinv hCicv (by simp) hZ fun _ => ?_)
  refine sc_liveCtor_get hinv hCicv 1 (by simp) (live_cNz_s1 hinv hIndR hZ ?_)
  refine sc_liveCtor_get hinv hCicv 2 (by simp) ?_; dsimp only; refine live_eq64 hZ fun _ => ?_
  refine sc_liveCtor_get hinv hCicv 3 (by simp) ?_; dsimp only; refine live_eq64 hZ fun _ => ?_
  refine sc_liveCtor_get hinv hCicv 4 (by simp) ?_; dsimp only; refine live_eq64 hZ fun _ => ?_
  refine sc_liveCtor_get hinv hCicv 0 (by simp) ?_
  rcases hCvR with ⟨nmp, lpp, typ, hCcv, hNmR, _, hTyR⟩
  refine live_cPtr hCcv (sc_liveCtor_get hinv hCcv 0 (by simp) (live_cNz_s2 hinv hNmR hZ ?_))
  refine sc_liveCtor_get hinv hCcv 1 (by simp) ?_; dsimp only; refine live_eq64 hZ fun _ => ?_
  refine sc_liveCtor_get hinv hCcv 2 (by simp) ?_
  refine live_cTag_expr hinv hTyR (by decide) hZ (fun _ _ rd0 rb1 _ _ _ _ _ hCt0 hrd0 hrb1 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCt0 1 (by simp) (live_cNz_s0 hinv hrd0 hZ ?_)
  refine sc_liveCtor_get hinv hCt0 2 (by simp) ?_
  refine live_cTag_expr hinv hrb1 (by decide) hZ (fun _ _ rd1 rb2 _ _ _ _ _ hCb1 hrd1 hrb2 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCb1 1 (by simp) (live_cNz_s0 hinv hrd1 hZ ?_)
  refine sc_liveCtor_get hinv hCb1 2 (by simp) ?_
  refine live_cTag_expr hinv hrb2 (by decide) hZ (fun _ _ dmp rb3 _ _ _ _ _ hCb2 hdmp hrb3 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCb2 1 (by simp) ?_
  refine live_cTag_expr hinv hdmp (by decide) hZ (fun _ _ mp1 mp2 _ _ _ _ _ hCmp hmp1 hmp2 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCmp 1 (by simp) (live_cNz_bv hinv hmp1 hZ ?_)
  refine sc_liveCtor_get hinv hCmp 2 (by simp) (live_cNz_bv hinv hmp2 hZ ?_)
  refine sc_liveCtor_get hinv hCb2 2 (by simp) ?_
  refine live_cTag_expr hinv hrb3 (by decide) hZ (fun _ _ dmpr ret _ _ _ _ _ hCb3 hdmpr hret => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCb3 1 (by simp) ?_
  refine live_cTag_expr hinv hdmpr (by decide) hZ (fun _ _ mpr1 mpr2 _ _ _ _ _ hCmpr hmpr1 hmpr2 =>
    ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCmpr 1 (by simp) (live_cNz_bv hinv hmpr1 hZ ?_)
  refine sc_liveCtor_get hinv hCmpr 2 (by simp) (live_cNz_bv hinv hmpr2 hZ ?_)
  refine sc_liveCtor_get hinv hCb3 2 (by simp) ?_
  refine live_cTag_expr hinv hret (by decide) hZ (fun h => by cases h) (fun h => by cases h)
    (fun _ e1 ra0 _ _ _ hCr he1 hra0 => ?_) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCr 1 (by simp) (live_cNz_bv hinv hra0 hZ ?_)
  refine sc_liveCtor_get hinv hCr 0 (by simp) ?_
  refine live_cTag_expr hinv he1 (by decide) hZ (fun h => by cases h) (fun h => by cases h)
    (fun _ hd ra1 _ _ _ hCe1 hhd hra1 => ?_) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCe1 1 (by simp) (live_cNz_bv hinv hra1 hZ ?_)
  refine sc_liveCtor_get hinv hCe1 0 (by simp) ?_
  refine live_cTag_expr hinv hhd (by decide) hZ (fun h => by cases h) (fun h => by cases h)
    (fun h => by cases h) (fun _ hnm _ _ husp _ hChd hhnm => ?_)
  refine sc_liveCtor_get hinv hChd 1 (by simp) ?_; dsimp only; refine live_eq64 hZ fun _ => ?_
  refine sc_liveCtor_get hinv hChd 0 (by simp) ?_
  exact ⟨rt, H, hnm, hinv, hhnm, hQ⟩

public theorem v2_env_has_canon_iff_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" sfScNameIsStr1RoSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" sfScNameIsStr2RoSpec)
    (hBv : Γ.Has "lk_sc_expr_is_bvar" sfScExprIsBvarRoSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" sfScExprIsSortZeroRoSpec) :
    ∀ xs m Q X, v2EnvHasCanon1Spec xs m Q X →
      Func.wp Γ lk_sf_v2_env_has_canon_iff.body xs m Q X := by
  rintro ⟨pool, envRaw, iffNm, ⟨⟩⟩ m Q X ⟨rt, H, ext, R, d, nm, F, hEnv, hInv, hNm, hm, hQ⟩
  refine iff_cps_wp Γ hFind hSc hTag hGet hU8 hS1 hS2 hBv hS0 ?_
  have hZ := hQ 0#32
  have hinv := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  unfold iffCpsInd; dsimp only [cFind, cCall]
  refine sc_find_local hEnv hInv hNm hm fun ci hci => ?_
  rcases hci with rfl | ⟨ciV, hCi⟩; · exact hZ
  refine live_cTag_ci hinv hCi (by decide) hZ (fun _ iv vp rfl hCci hIv => ?_) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCci 0 (by simp) ?_
  rcases iv with ⟨cv, np, ni, all, ct, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩
  rcases hIv with ⟨_, cvp, npp, nip, allp, ctp, nnp, hCiv, hCvR, _, _, hAllR, hCtR, _⟩
  refine live_cPtr hCiv (live_cU8Z_iu hinv hCiv (by simp) hZ fun _ => ?_)
  refine sc_liveCtor_get hinv hCiv 1 (by simp) ?_; dsimp only; refine live_eq64 hZ fun _ => ?_
  refine sc_liveCtor_get hinv hCiv 2 (by simp) ?_; dsimp only; refine live_eq64 hZ fun _ => ?_
  refine sc_liveCtor_get hinv hCiv 3 (by simp) ?_
  refine live_cList1 hinv hAllR hZ fun a0 a0p _ ha0 => live_cNz_s1 hinv ha0 hZ ?_
  refine sc_liveCtor_get hinv hCiv 4 (by simp) ?_
  refine live_cList1 hinv hCtR hZ fun in0 inp _ hin0 => live_cNz_s2 hinv hin0 hZ ?_
  refine sc_liveCtor_get hinv hCiv 0 (by simp) ?_
  rcases hCvR with ⟨nmp, lpp, typ, hCcv, hNmR, _, hTyR⟩
  refine live_cPtr hCcv (sc_liveCtor_get hinv hCcv 0 (by simp) (live_cNz_s1 hinv hNmR hZ ?_))
  refine sc_liveCtor_get hinv hCcv 1 (by simp) ?_; dsimp only; refine live_eq64 hZ fun _ => ?_
  refine sc_liveCtor_get hinv hCcv 2 (by simp) ?_
  refine live_cTag_expr hinv hTyR (by decide) hZ (fun _ _ d0 b1 _ _ _ _ _ hCt0 hd0 hb1 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCt0 1 (by simp) (live_cNz_s0 hinv hd0 hZ ?_)
  refine sc_liveCtor_get hinv hCt0 2 (by simp) ?_
  refine live_cTag_expr hinv hb1 (by decide) hZ (fun _ _ d1 r0 _ _ _ _ _ hCb1 hd1 hr0 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCb1 1 (by simp) (live_cNz_s0 hinv hd1 hZ ?_)
  refine sc_liveCtor_get hinv hCb1 2 (by simp) (live_cNz_s0 hinv hr0 hZ ?_)
  exact iffCpsCtor_live hEnv hInv hin0 hm hQ

/-! ## 4. `lk_sf_v2_env_has_canon_nonempty` (`v2_env_has_canon_nonempty_wp`) -/

private def neCpsCtor (pool envRaw inNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  cFind lkSfEnvFindLocalSpec pool envRaw inNm (fun ci =>
    cTag lkIsScalarSpec lkObjTagSpec ci 6#32 Q0 (cGet lkCtorGetSpec ci 0#32 fun icv =>
      cPtr lkIsScalarSpec icv Q0 (cU8Z lkCtorGetU8Spec icv 40#32 Q0
        (cGet lkCtorGetSpec icv 1#32 fun iind =>
          cNz sfScNameIsStr1RoSpec (iind, 9#64, 0x7974706D656E6F4E#64, 0#64, ()) Q0
            (cGet lkCtorGetSpec icv 2#32 fun icidx =>
              if icidx = 1#64 then cGet lkCtorGetSpec icv 3#32 fun inp =>
                if inp = 3#64 then cGet lkCtorGetSpec icv 4#32 fun inf =>
                  if inf = 3#64 then cGet lkCtorGetSpec icv 0#32 fun icval =>
                    cPtr lkIsScalarSpec icval Q0 (cGet lkCtorGetSpec icval 0#32 fun icnm =>
                      cNz sfScNameIsStr2RoSpec
      (icnm, 9#64, 0x7974706D656E6F4E#64, 0#64, 6#64, 0x6F72746E69#64, ()) Q0
      (cGet lkCtorGetSpec icval 1#32 fun ilps =>
      cList1 lkIsScalarSpec lkCtorGetSpec ilps Q0 fun ru =>
      cGet lkCtorGetSpec icval 2#32 fun rty =>
      cTag lkIsScalarSpec lkObjTagSpec rty 7#32 Q0
      (cGet lkCtorGetSpec rty 1#32 fun rsu =>
      cTag lkIsScalarSpec lkObjTagSpec rsu 3#32 Q0
      (cGet lkCtorGetSpec rsu 0#32 fun rlv =>
      cNz sfScLvlIsParamRoSpec (pool, rlv, ru, ()) Q0
      (cGet lkCtorGetSpec rty 2#32 fun rb1 =>
      cTag lkIsScalarSpec lkObjTagSpec rb1 7#32 Q0
      (cGet lkCtorGetSpec rb1 1#32 fun rd1 =>
      cNz sfScExprIsBvarRoSpec (rd1, 0#64, ()) Q0
      (cGet lkCtorGetSpec rb1 2#32 fun rret =>
      cTag lkIsScalarSpec lkObjTagSpec rret 5#32 Q0
      (cGet lkCtorGetSpec rret 1#32 fun ra0 =>
      cNz sfScExprIsBvarRoSpec (ra0, 1#64, ()) Q0
      (cGet lkCtorGetSpec rret 0#32 fun hd =>
      cCall sfScExprIsConst1LvlRoSpec
      (pool, hd, 9#64,
      0x7974706D656E6F4E#64, 1#32, ru, ())
      Q)))))))))
                  else Q0
                else Q0
              else Q0))))) m

private def neCpsInd (pool envRaw neNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  cFind lkSfEnvFindLocalSpec pool envRaw neNm (fun ci =>
    cTag lkIsScalarSpec lkObjTagSpec ci 5#32 Q0 (cGet lkCtorGetSpec ci 0#32 fun iv =>
      cPtr lkIsScalarSpec iv Q0 (cU8Z lkCtorGetU8Spec iv 49#32 Q0
        (cGet lkCtorGetSpec iv 1#32 fun np =>
          if np = 3#64 then cGet lkCtorGetSpec iv 2#32 fun ni =>
            if ni = 1#64 then cGet lkCtorGetSpec iv 3#32 fun all =>
              cList1 lkIsScalarSpec lkCtorGetSpec all Q0 fun a0 =>
                cNz sfScNameIsStr1RoSpec (a0, 9#64, 0x7974706D656E6F4E#64, 0#64, ()) Q0
                  (cGet lkCtorGetSpec iv 4#32 fun ct =>
                    cList1 lkIsScalarSpec lkCtorGetSpec ct Q0 fun inNm =>
                      cNz sfScNameIsStr2RoSpec
      (inNm, 9#64, 0x7974706D656E6F4E#64, 0#64, 6#64, 0x6F72746E69#64, ()) Q0
      (cGet lkCtorGetSpec iv 0#32 fun cv =>
      cPtr lkIsScalarSpec cv Q0 (cGet lkCtorGetSpec cv 0#32 fun cvnm =>
      cNz sfScNameIsStr1RoSpec
      (cvnm, 9#64, 0x7974706D656E6F4E#64, 0#64, ()) Q0
      (cGet lkCtorGetSpec cv 1#32 fun lps =>
      cList1 lkIsScalarSpec lkCtorGetSpec lps Q0 fun uNm =>
      cGet lkCtorGetSpec cv 2#32 fun ty =>
      cTag lkIsScalarSpec lkObjTagSpec ty 7#32 Q0
      (cGet lkCtorGetSpec ty 1#32 fun su =>
      cTag lkIsScalarSpec lkObjTagSpec su 3#32 Q0
      (cGet lkCtorGetSpec su 0#32 fun lv =>
      cNz sfScLvlIsParamRoSpec (pool, lv, uNm, ()) Q0
      (cGet lkCtorGetSpec ty 2#32 fun r0 =>
      cNz sfScExprIsSortZeroRoSpec (r0, ()) Q0
      (neCpsCtor pool envRaw inNm Q))))))))
            else Q0
          else Q0)))) m

private theorem ne_cps_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" sfScNameIsStr1RoSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" sfScNameIsStr2RoSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" sfScLvlIsParamRoSpec)
    (hBv : Γ.Has "lk_sc_expr_is_bvar" sfScExprIsBvarRoSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" sfScExprIsSortZeroRoSpec)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" sfScExprIsConst1LvlRoSpec)
    {pool envRaw neNm : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : neCpsInd pool envRaw neNm Q m) :
    Func.wp Γ lk_sf_v2_env_has_canon_nonempty.body (pool, envRaw, neNm, ()) m Q X := by
  dsimp [lk_sf_v2_env_has_canon_nonempty]; unfold Func.wp lk_sf_v2_env_has_canon_nonempty_body
  unfold neCpsInd at h; extract_lets at h
  sGet hFind sc_mFind ci h; sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet iv h
  sPtr hSc sc_mSc h; sU8Z hU8 sc_mU8 h; sGet hGet sc_mGet np h; sEq h
  sGet hGet sc_mGet ni h; sEq h; sGet hGet sc_mGet all h; sL1 hSc sc_mSc hGet sc_mGet a0 h
  sNz hS1 sc_mS1 h; sGet hGet sc_mGet ct h; sL1 hSc sc_mSc hGet sc_mGet inNm h; sNz hS2 sc_mS2 h
  sGet hGet sc_mGet cv h; sPtr hSc sc_mSc h; sGet hGet sc_mGet cvnm h; sNz hS1 sc_mS1 h
  sGet hGet sc_mGet lps h; sL1 hSc sc_mSc hGet sc_mGet uNm h; sGet hGet sc_mGet ty h
  sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet su h; sTag hSc sc_mSc hTag sc_mTag h
  sGet hGet sc_mGet lv h; sNz hPar sc_mPar h; sGet hGet sc_mGet r0 h; sNz hS0 sc_mS0 h
  unfold neCpsCtor at h; extract_lets at h
  sGet hFind sc_mFind ici h; sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet icv h
  sPtr hSc sc_mSc h; sU8Z hU8 sc_mU8 h; sGet hGet sc_mGet iind h; sNz hS1 sc_mS1 h
  sGet hGet sc_mGet icidx h; sEq h; sGet hGet sc_mGet inp h; sEq h
  sGet hGet sc_mGet inf h; sEq h; sGet hGet sc_mGet icval h; sPtr hSc sc_mSc h
  sGet hGet sc_mGet icnm h; sNz hS2 sc_mS2 h; sGet hGet sc_mGet ilps h
  sL1 hSc sc_mSc hGet sc_mGet ru h; sGet hGet sc_mGet rty h; sTag hSc sc_mSc hTag sc_mTag h
  sGet hGet sc_mGet rsu h; sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet rlv h
  sNz hPar sc_mPar h; sGet hGet sc_mGet rb1 h; sTag hSc sc_mSc hTag sc_mTag h
  sGet hGet sc_mGet rd1 h; sNz hBv sc_mBv h; sGet hGet sc_mGet rret h
  sTag hSc sc_mSc hTag sc_mTag h; sGet hGet sc_mGet ra0 h; sNz hBv sc_mBv h
  sGet hGet sc_mGet hd h; c0_hcall hC1
  exact sc_mC1 _ _ _ _ _ _ h fun ⟨r, ⟨⟩⟩ _ h => by c0_hsteps; exact h

private theorem neCpsCtor_live {rt pool envRaw inP : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {d : LkDecodeEnvData} {inNm : LkName} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hInv : v2HeapInv H (bagAdd d.bag R))
    (hIn : LiveNameIn H inP inNm)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m)
    (hQ : ∀ r : BitVec 32, Q (r, ()) m) : neCpsCtor pool envRaw inP Q m := by
  have hZ := hQ 0#32
  have hinv := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  unfold neCpsCtor; dsimp only [cFind, cCall]
  refine sc_find_local hEnv hInv hIn hm fun ci hci => ?_
  rcases hci with rfl | ⟨ciV, hCi⟩; · exact hZ
  refine live_cTag_ci hinv hCi (by decide) hZ (fun h => by cases h) fun _ icv vp rfl hCci hIcv => ?_
  refine sc_liveCtor_get hinv hCci 0 (by simp) ?_
  rcases icv with ⟨cv, ind, cidx, np, nf, iu⟩
  rcases hIcv with ⟨cvp, indp, cidxp, npp, nfp, hCicv, hCvR, hIndR, _, _, _⟩
  refine live_cPtr hCicv (live_cU8Z_iu0 hinv hCicv (by simp) hZ fun _ => ?_)
  refine sc_liveCtor_get hinv hCicv 1 (by simp) (live_cNz_s1 hinv hIndR hZ ?_)
  refine sc_liveCtor_get hinv hCicv 2 (by simp) ?_; dsimp only; refine live_eq64 hZ fun _ => ?_
  refine sc_liveCtor_get hinv hCicv 3 (by simp) ?_; dsimp only; refine live_eq64 hZ fun _ => ?_
  refine sc_liveCtor_get hinv hCicv 4 (by simp) ?_; dsimp only; refine live_eq64 hZ fun _ => ?_
  refine sc_liveCtor_get hinv hCicv 0 (by simp) ?_
  rcases hCvR with ⟨nmp, lpp, typ, hCcv, hNmR, hLpR, hTyR⟩
  refine live_cPtr hCcv (sc_liveCtor_get hinv hCcv 0 (by simp) (live_cNz_s2 hinv hNmR hZ ?_))
  refine sc_liveCtor_get hinv hCcv 1 (by simp) (live_cList1 hinv hLpR hZ fun ru rup _ hru => ?_)
  refine sc_liveCtor_get hinv hCcv 2 (by simp) ?_
  refine live_cTag_expr hinv hTyR (by decide) hZ (fun _ _ d0 rb1 _ _ _ _ _ hCt0 hd0 hrb1 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCt0 1 (by simp) ?_
  refine live_cTag_expr hinv hd0 (by decide) hZ (fun h => by cases h) (fun _ u up _ hCu hu => ?_)
    (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCu 0 (by simp) (live_cNz_par hinv hu hru hZ ?_)
  refine sc_liveCtor_get hinv hCt0 2 (by simp) ?_
  refine live_cTag_expr hinv hrb1 (by decide) hZ (fun _ _ d1 ret _ _ _ _ _ hCb1 hd1 hret => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCb1 1 (by simp) (live_cNz_bv hinv hd1 hZ ?_)
  refine sc_liveCtor_get hinv hCb1 2 (by simp) ?_
  refine live_cTag_expr hinv hret (by decide) hZ (fun h => by cases h) (fun h => by cases h)
    (fun _ hd a0 _ _ _ hCr hhd ha0 => ?_) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCr 1 (by simp) (live_cNz_bv hinv ha0 hZ ?_)
  refine sc_liveCtor_get hinv hCr 0 (by simp) ?_
  exact ⟨rt, H, hd, hinv, hhd, fun _ => ⟨ru, hru⟩, hQ⟩

public theorem v2_env_has_canon_nonempty_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" sfScNameIsStr1RoSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" sfScNameIsStr2RoSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" sfScLvlIsParamRoSpec)
    (hBv : Γ.Has "lk_sc_expr_is_bvar" sfScExprIsBvarRoSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" sfScExprIsSortZeroRoSpec)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" sfScExprIsConst1LvlRoSpec) :
    ∀ xs m Q X, v2EnvHasCanon1Spec xs m Q X →
      Func.wp Γ lk_sf_v2_env_has_canon_nonempty.body xs m Q X := by
  rintro ⟨pool, envRaw, neNm, ⟨⟩⟩ m Q X ⟨rt, H, ext, R, d, nm, F, hEnv, hInv, hNm, hm, hQ⟩
  refine ne_cps_wp Γ hFind hSc hTag hGet hU8 hS1 hS2 hPar hBv hS0 hC1 ?_
  have hZ := hQ 0#32
  have hinv := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  unfold neCpsInd; dsimp only [cFind, cCall]
  refine sc_find_local hEnv hInv hNm hm fun ci hci => ?_
  rcases hci with rfl | ⟨ciV, hCi⟩; · exact hZ
  refine live_cTag_ci hinv hCi (by decide) hZ (fun _ iv vp rfl hCci hIv => ?_) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCci 0 (by simp) ?_
  rcases iv with ⟨cv, np, ni, all, ct, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩
  rcases hIv with ⟨_, cvp, npp, nip, allp, ctp, nnp, hCiv, hCvR, _, _, hAllR, hCtR, _⟩
  refine live_cPtr hCiv (live_cU8Z_iu hinv hCiv (by simp) hZ fun _ => ?_)
  refine sc_liveCtor_get hinv hCiv 1 (by simp) ?_; dsimp only; refine live_eq64 hZ fun _ => ?_
  refine sc_liveCtor_get hinv hCiv 2 (by simp) ?_; dsimp only; refine live_eq64 hZ fun _ => ?_
  refine sc_liveCtor_get hinv hCiv 3 (by simp) ?_
  refine live_cList1 hinv hAllR hZ fun a0 a0p _ ha0 => live_cNz_s1 hinv ha0 hZ ?_
  refine sc_liveCtor_get hinv hCiv 4 (by simp) ?_
  refine live_cList1 hinv hCtR hZ fun in0 inp _ hin0 => live_cNz_s2 hinv hin0 hZ ?_
  refine sc_liveCtor_get hinv hCiv 0 (by simp) ?_
  rcases hCvR with ⟨nmp, lpp, typ, hCcv, hNmR, hLpR, hTyR⟩
  refine live_cPtr hCcv (sc_liveCtor_get hinv hCcv 0 (by simp) (live_cNz_s1 hinv hNmR hZ ?_))
  refine sc_liveCtor_get hinv hCcv 1 (by simp) (live_cList1 hinv hLpR hZ fun u up _ hu => ?_)
  refine sc_liveCtor_get hinv hCcv 2 (by simp) ?_
  refine live_cTag_expr hinv hTyR (by decide) hZ (fun _ _ d0 r0 _ _ _ _ _ hCt0 hd0 hr0 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hCt0 1 (by simp) ?_
  refine live_cTag_expr hinv hd0 (by decide) hZ (fun h => by cases h) (fun _ lv lvp _ hClv hlv =>
    ?_)
    (fun h => by cases h) (fun h => by cases h)
  refine sc_liveCtor_get hinv hClv 0 (by simp) (live_cNz_par hinv hlv hu hZ ?_)
  refine sc_liveCtor_get hinv hCt0 2 (by simp) (live_cNz_s0 hinv hr0 hZ ?_)
  exact neCpsCtor_live hEnv hInv hin0 hm hQ

/-! ## 5. `lk_sf_v2_env_has_canon_quot_types` (`v2_env_has_canon_quot_types_wp`) -/

private theorem qk_eq0 (k : LkQuotKind) : (k.toU8.toNat.toUInt8).toBitVec.setWidth 32 = 0#32 ↔
    k = .type := by cases k <;> decide

private theorem qk_eq1 (k : LkQuotKind) : (k.toU8.toNat.toUInt8).toBitVec.setWidth 32 = 1#32 ↔
    k = .ctor := by cases k <;> decide

private theorem ci_ne4_live {H : LkHeapMap} {ci : BitVec 64} {ciV : LkConstInfo}
    (h : LiveCInfoIn H ci ciV) :
    ∃ (tag : Nat) (vp : BitVec 64), tag < 256 ∧ LkTwoZoneCtor H LkPersistMap.empty ci tag [vp] [] ∧
      (BitVec.ofNat 32 tag ≠ 4#32 ∨
       (tag = 4 ∧ ∃ qv, ciV = .quotInfo qv ∧ qv.Realizes H LkPersistMap.empty vp)) := by
  cases ciV with
  | axInfo _ => rcases h with ⟨vp, hc, _⟩; exact ⟨0, vp, by decide, hc, Or.inl (by decide)⟩
  | defnInfo _ => rcases h with ⟨vp, hc, _⟩; exact ⟨1, vp, by decide, hc, Or.inl (by decide)⟩
  | thmInfo _ => rcases h with ⟨vp, hc, _⟩; exact ⟨2, vp, by decide, hc, Or.inl (by decide)⟩
  | opaqueInfo _ => rcases h with ⟨vp, hc, _⟩; exact ⟨3, vp, by decide, hc, Or.inl (by decide)⟩
  | quotInfo qv =>
    rcases h with ⟨vp, hc, hv⟩
    exact ⟨4, vp, by decide, hc, Or.inr ⟨rfl, qv, rfl, hv⟩⟩
  | inductInfo _ => rcases h with ⟨vp, hc, _⟩; exact ⟨5, vp, by decide, hc, Or.inl (by decide)⟩
  | ctorInfo _ => rcases h with ⟨vp, hc, _⟩; exact ⟨6, vp, by decide, hc, Or.inl (by decide)⟩
  | recInfo _ => rcases h with ⟨vp, hc, _⟩; exact ⟨7, vp, by decide, hc, Or.inl (by decide)⟩

public theorem v2_env_has_canon_quot_types_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, v2EnvHasCanonQuotSpec xs m Q X →
      Func.wp Γ lk_sf_v2_env_has_canon_quot_types.body xs m Q X := by
  dsimp [lk_sf_v2_env_has_canon_quot_types]
  rintro ⟨pool, envRaw, qNmPtr, mNmPtr, ⟨⟩⟩ m Q X
    ⟨rt, H, ext, R, d, qNm, mNm, F, hEnv, hInv, hQnm, hMnm, hm, hQ⟩
  have hZ := hQ 0#32
  have hinv := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  unfold Func.wp lk_sf_v2_env_has_canon_quot_types_body
  c0_hsteps; c0_hcall hFind
  refine sc_find_local hEnv hInv hQnm hm fun qci hqci => ?_
  rcases hqci with rfl | ⟨qciV, hQciL⟩; · c0_hsteps; exact hZ
  rcases ci_ne4_live hQciL with ⟨qT, qvp, hqTLt, hCqci, hQciC⟩
  have hqNe := hCqci.1; have hqNs := hCqci.2.1
  c0_hsteps; c0_hcall hSc; dsimp only [lkIsScalarSpec]; rw [ite_eq_right (by simp [hqNs])]
  c0_hsteps; c0_hcall hTag; refine sc_liveCtor_tag hinv hCqci hqTLt ?_
  rcases hQciC with hne4 | ⟨rfl, ⟨qcv, qk⟩, rfl, ⟨qcvp, hCqv, _⟩⟩; · c0_hsteps; exact hZ
  c0_hsteps; c0_hcall hGet; refine sc_liveCtor_get hinv hCqci 0 (by simp) ?_
  dsimp only [List.getElem_cons_zero]
  have hqvNe := hCqv.1; have hqvNs := hCqv.2.1
  c0_hsteps; c0_hcall hSc; dsimp only [lkIsScalarSpec]; rw [ite_eq_right (by simp [hqvNs])]
  c0_hsteps; c0_hcall hU8; refine sc_liveCtor_u8 hinv hCqv 0 (by simp) (by simp) ?_
  dsimp only [List.getElem_cons_zero]
  by_cases hQk : qk = .type; rotate_left
  · have hQkNe := mt (qk_eq0 qk).mp hQk; c0_hsteps; exact hZ
  rw [(qk_eq0 qk).mpr hQk]; c0_hsteps
  c0_hcall hFind; refine sc_find_local hEnv hInv hMnm hm fun mci hmci => ?_
  rcases hmci with rfl | ⟨mciV, hMciL⟩; · c0_hsteps; exact hZ
  rcases ci_ne4_live hMciL with ⟨mT, mvp, hmTLt, hCmci, hMciC⟩
  have hmNe := hCmci.1; have hmNs := hCmci.2.1
  c0_hsteps; c0_hcall hSc; dsimp only [lkIsScalarSpec]; rw [ite_eq_right (by simp [hmNs])]
  c0_hsteps; c0_hcall hTag; refine sc_liveCtor_tag hinv hCmci hmTLt ?_
  rcases hMciC with hne4m | ⟨rfl, ⟨mcv, mk⟩, rfl, ⟨mcvp, hCmv, _⟩⟩; · c0_hsteps; exact hZ
  c0_hsteps; c0_hcall hGet; refine sc_liveCtor_get hinv hCmci 0 (by simp) ?_
  dsimp only [List.getElem_cons_zero]
  have hmvNe := hCmv.1; have hmvNs := hCmv.2.1
  c0_hsteps; c0_hcall hSc; dsimp only [lkIsScalarSpec]; rw [ite_eq_right (by simp [hmvNs])]
  c0_hsteps; c0_hcall hU8; refine sc_liveCtor_u8 hinv hCmv 0 (by simp) (by simp) ?_
  dsimp only [List.getElem_cons_zero]
  by_cases hMk : mk = .ctor; rotate_left
  · have hMkNe := mt (qk_eq1 mk).mp hMk; c0_hsteps; exact hZ
  rw [(qk_eq1 mk).mpr hMk]; c0_hsteps; exact hQ 1#32

#assert_std3 v2EnvHasCanon1Spec
#assert_std3 v2EnvHasCanonQuotSpec
#assert_std3 v2_env_has_canon_eq_wp
#assert_std3 v2_env_has_canon_iff_wp
#assert_std3 v2_env_has_canon_nonempty_wp
#assert_std3 v2_env_has_canon_quot_types_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesStd3Canon
