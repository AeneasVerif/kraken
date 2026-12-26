/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesGuard
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesStd3Canon
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesStd3
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
import LeanQbe.T.WPGenLemmas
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
# V2 Grand Fusion — Sound Canonical-Env Checkers on `LkTwoZoneExtInv + v2HeapInv + sfSafeEnvInv`
(`SingleFile/UnivV2GrandFusionStd3Canon`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Read-only total-safety AND exact functional-soundness WPs for all `4` canonical-env checkers
(`lk_sf_v2_env_has_canon_{eq,iff,nonempty,quot_types}`) directly on `LkTwoZoneExtInv + v2HeapInv +
sfSafeEnvInv` (ZERO `LkMpzAllocClosedOn` required on `env`!), certifying `LkEnvHasCanon{Eq,Iff,
Nonempty,QuotTypes}`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionStd3Canon

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.Cert Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Abstract Core.Name Core.Spec Core.ProofsTwoZone Core.ProofsNameLevel
open Core.ProofsCoreAlgCommon
open Env.Decl Env.Spec Env.Std3CleanCacheC0 Env.ProofsEnv Env.ProofsDecl Env.ProofsDeclExtra
open Env.ProofsUpstreamBase Env.QuotProofs
open Accel.Hook.ProofGateSpec
open Kernel KernelV2 SimpleInductV2 Wp FullWpCanon FullWpBadHdr FullWpL1Env
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaDriverWpModeV UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivAddDeclCoreWpTable UnivModeVTotalSafeRo UnivLeafUpdQuotSafeUpdRo
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivV2AccelTcPlugRo (lkHeapGoodMpz plug_twoZoneExt_split_goodMpz
  plug_liveName_to_upNameAt)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeBase
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpEnv UnivV2Std3GateWpTop
open UnivCanonAxiomsWpBase
open UnivV2LoopInvAlignState
open UnivV2LoopAlignPostLeavesBase
open UnivV2LoopAlignPostLeavesGuard
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2GrandFusionStd3Canon leaked arch imports: {arch.toList}"

/-! ## 1. Live-Heap Helpers & Sound `lk_sc_*` Predicates on `LkTwoZoneExtInv` -/

private theorem gf_liveName_ne0 {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ | num _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

private theorem gf_liveCtor_tag {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (htLt : tag < 256) (t32 : BitVec 32 := BitVec.ofNat 32 tag)
    (htEq : t32 = BitVec.ofNat 32 tag := by rfl) (hQ : Q (t32, ()) m) :
    lkObjTagSpec (p, ()) m Q X := by
  obtain ⟨hdr, R0, ht, _, _, hmC⟩ := liveCtor_sep hinv hc
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by simp [hc.2.1])]
  refine ⟨hdr, _, by fperm hmC, ?_⟩
  have hEq : hdr.tag.setWidth 32 = t32 := by
    rw [htEq]; apply BitVec.eq_of_toNat_eq; wnf; omega
  rwa [hEq]

private theorem gf_liveCtor_get {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (i : Nat) (hi : i < objs.length) (v : BitVec 64 := objs[i]'hi)
    (hv : v = objs[i]'hi := by rfl) (hQ : Q (v, ()) m) :
    lkCtorGetSpec (p, BitVec.ofNat 32 i, ()) m Q X := by
  obtain ⟨hdr, R0, _, _, hfit, hmC⟩ := liveCtor_sep hinv hc
  have hcell := univ_array64_cell_at hi (by omega)
    (R := LeanObjHdr.bytesRep.atPtr p hdr ⋆ bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
      R0) (m := m) (by fperm hmC)
  have haddr : p + 8#64 + ((BitVec.ofNat 32 i).setWidth 64 <<< 3) =
      p + 8#64 + BitVec.ofNat 64 (i * 8) := by
    congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
  exact ⟨v, _, by rw [hv]; rwa [haddr], hQ⟩

private theorem gf_liveCtor_u8 {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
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

private theorem gf_liveStr_to_goodMpz {H : LkHeapMap} {p : BitVec 64} {bs : List UInt8}
    (hs : LiveStrIn H p bs) : LiveStrIn (lkHeapGoodMpz H) p bs := by
  rcases hs with ⟨hne, hns, hlt, h2⟩
  refine ⟨hne, hns, hlt, ?_⟩
  rcases h2 with ⟨o, szN, cap, ulen, hHo, htag, hpay, hsz⟩ | ⟨_, _, _, _, hp, _⟩
  · refine Or.inl ⟨o, szN, cap, ulen, ?_, htag, hpay, hsz⟩
    unfold lkHeapGoodMpz; rw [hHo]; dsimp only
    simp [UnivV2AccelTcPlugRo.lkObjGoodMpz, hpay]
  · cases hp

private theorem gf_liveNat_eq_box_iff {H : LkHeapMap} {p idx : BitVec 64} {n : Nat}
    (hwf : LkHeapWf H) (hn : LiveNatIn H p n) :
    p = ((idx <<< 1) ||| 1#64) ↔ n = roBvarIdx idx := by
  have hscBox : isTaggedScalar ((idx <<< 1) ||| 1#64) = true := by
    unfold isTaggedScalar; simp only [bne_iff_ne, ne_eq]
    intro h0; have h0b := congrArg (fun x : BitVec 64 => x.getLsbD 0) h0; simp at h0b
  rcases hn with (⟨hle, rfl⟩ | ⟨hgt, eo, _, _, _, _, _, hHe, _, _, _, _, _, _, _⟩) |
      ⟨_, _, _, _, hP, _⟩
  · unfold lkMaxSmallNat at hle; unfold lkBox roBvarIdx; constructor
    · intro heq
      have hsh := congrArg (fun x : BitVec 64 => (x >>> (1#64 : BitVec 64)).toNat) heq
      have hL : ((((BitVec.ofNat 64 n <<< 1) ||| 1#64) >>> (1#64 : BitVec 64))).toNat = n := by
        wnf; omega
      rw [hL] at hsh; exact hsh
    · intro heq; subst heq; rw [BitVec.ofNat_toNat]
      have hshL : ∀ a : BitVec 64, a <<< (1#64 : BitVec 64) = a <<< (1 : Nat) := fun a =>
        BitVec.eq_of_toNat_eq (by simp)
      have hshR : ∀ a : BitVec 64, a >>> (1#64 : BitVec 64) = a >>> (1 : Nat) := fun a =>
        BitVec.eq_of_toNat_eq (by simp)
      change (((idx <<< 1#64 ||| 1#64) >>> 1#64) <<< 1#64) ||| 1#64 = (idx <<< 1#64) ||| 1#64
      rw [hshL, hshR, hshL]
      apply BitVec.eq_of_getLsbD_eq; intro i hi64
      cases i with
      | zero => simp
      | succ j =>
        have h64 : 1 + j < 64 := by omega
        simp [hi64, h64]
  · have hns : isTaggedScalar p = false := (hwf p eo hHe).2
    constructor
    · intro heq; rw [heq, hscBox] at hns; cases hns
    · intro heq; exfalso; have hlt : roBvarIdx idx ≤ lkMaxSmallNat := by
        unfold roBvarIdx lkMaxSmallNat; wnf; omega
      omega
  · cases hP

private theorem gf_liveNat_eq_const {H : LkHeapMap} {p : BitVec 64} {n k : Nat}
    (hwf : LkHeapWf H) (hn : LiveNatIn H p n) (hk : k < 2 ^ 63)
    (heq : p = lkBox (BitVec.ofNat 64 k)) : n = k := by
  have h1 := gf_liveNat_eq_box_iff (idx := BitVec.ofNat 64 k) hwf hn
  have hrb : roBvarIdx (BitVec.ofNat 64 k) = k := by unfold roBvarIdx; wnf; omega
  rw [hrb] at h1; exact h1.mp heq

public section

@[expose] def gfScNameIsStr1LiveSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (nm, sz, w0, w1, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nmV : LkName)
      (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LiveNameIn H nm nmV ∧ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      Q (if roNameIsStr1Pure (lkNameToRo nmV) sz w0 w1 then 1#32 else 0#32, ()) m

@[expose] def gfScNameIsStr2LiveSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (nm, pSz, pW0, pW1, sSz, sW0, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nmV : LkName)
      (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LiveNameIn H nm nmV ∧ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      Q (if roNameIsStr2Pure (lkNameToRo nmV) pSz pW0 pW1 sSz sW0 then 1#32 else 0#32, ()) m

@[expose] def gfScLvlIsParamLiveSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, lv, uNm, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (uV : LkLevel) (unV : LkName)
      (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LiveLevelIn H lv uV ∧ LiveNameIn H uNm unV ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      Q (if uV = .param unV then 1#32 else 0#32, ()) m

@[expose] def gfScExprIsBvarLiveSpec : Spec [i64, i64] [i32] :=
  fun (e, idx, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (eV : LkExpr)
      (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LiveExprIn H e eV ∧ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      Q (if eV = .bvar (roBvarIdx idx) then 1#32 else 0#32, ()) m

@[expose] def gfScExprIsSortZeroLiveSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (eV : LkExpr)
      (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LiveExprIn H e eV ∧ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      Q (if eV = .sort .zero then 1#32 else 0#32, ()) m

@[expose] def gfScExprIsConst1LvlLiveSpec : Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (_pool, e, sz, w0, lvlKind, uNm, ()) m Q _ =>
    lvlKind = 1#32 ∧
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (eV : LkExpr) (unV : LkName)
      (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LiveExprIn H e eV ∧ LiveNameIn H uNm unV ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 ↔ ∃ nm lv, eV = .const nm [lv] ∧
          roNameIsStr1Pure (lkNameToRo nm) sz w0 0#64 = true ∧ lv = .param unV) → Q (r, ()) m

end

private theorem gf_mS1 : SpecMono gfScNameIsStr1LiveSpec :=
  fun ⟨_, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨rt, H, ext, R, n, F, h1, h2, h3, h4⟩ hi =>
    ⟨rt, H, ext, R, n, F, h1, h2, h3, hi _ _ h4⟩
private theorem gf_mS2 : SpecMono gfScNameIsStr2LiveSpec :=
  fun ⟨_, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨rt, H, ext, R, n, F, h1, h2, h3, h4⟩ hi =>
    ⟨rt, H, ext, R, n, F, h1, h2, h3, hi _ _ h4⟩
private theorem gf_mPar : SpecMono gfScLvlIsParamLiveSpec :=
  fun ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨rt, H, ext, R, u, n, F, h1, h2, h3, h4, h5⟩ hi =>
    ⟨rt, H, ext, R, u, n, F, h1, h2, h3, h4, hi _ _ h5⟩
private theorem gf_mBv : SpecMono gfScExprIsBvarLiveSpec :=
  fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨rt, H, ext, R, e, F, h1, h2, h3, h4⟩ hi =>
    ⟨rt, H, ext, R, e, F, h1, h2, h3, hi _ _ h4⟩
private theorem gf_mS0 : SpecMono gfScExprIsSortZeroLiveSpec :=
  fun ⟨_, ⟨⟩⟩ _ _ _ _ _ ⟨rt, H, ext, R, e, F, h1, h2, h3, h4⟩ hi =>
    ⟨rt, H, ext, R, e, F, h1, h2, h3, hi _ _ h4⟩
private theorem gf_mC1 : SpecMono gfScExprIsConst1LvlLiveSpec :=
  fun ⟨_, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ _ ⟨hlk, rt, H, ext, R, e, n, F, h1, h2, h3, h4, h5⟩ hi =>
    ⟨hlk, rt, H, ext, R, e, n, F, h1, h2, h3, h4, fun r hr hiff => hi _ _ (h5 r hr hiff)⟩

private def gfExprTag : LkExpr → Nat
  | .bvar _ => 0 | .fvar _ => 1 | .mvar _ => 2 | .sort _ => 3 | .const _ _ => 4 | .app _ _ => 5
  | .lam _ _ _ _ => 6 | .forallE _ _ _ _ => 7 | .letE _ _ _ _ _ => 8 | .lit _ => 9
  | .mdata _ _ => 10 | .proj _ _ _ => 11

private theorem gfExprTag_lt (e : LkExpr) : gfExprTag e < 256 := by
  cases e <;> simp [gfExprTag]

private theorem gf_liveExpr_ctor_tag {H : LkHeapMap} {e : BitVec 64} {eV : LkExpr}
    (he : LiveExprIn H e eV) :
    ∃ (objs : List (BitVec 64)) (sc : List UInt8),
      LkTwoZoneCtor H LkPersistMap.empty e (gfExprTag eV) objs sc := by
  cases eV with
  | bvar _ => rcases he with ⟨_, hc, _⟩; exact ⟨_, _, hc⟩
  | fvar _ => rcases he with ⟨_, hc, _⟩; exact ⟨_, _, hc⟩
  | mvar _ => rcases he with ⟨_, hc, _⟩; exact ⟨_, _, hc⟩
  | sort _ => rcases he with ⟨_, hc, _⟩; exact ⟨_, _, hc⟩
  | const _ _ => rcases he with ⟨_, _, hc, _⟩; exact ⟨_, _, hc⟩
  | app _ _ => rcases he with ⟨_, _, hc, _⟩; exact ⟨_, _, hc⟩
  | lam _ _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, hc⟩
  | forallE _ _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, hc⟩
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact ⟨_, _, hc⟩
  | lit _ => rcases he with ⟨_, hc, _⟩; exact ⟨_, _, hc⟩
  | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact ⟨_, _, hc⟩
  | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, hc⟩

private theorem gf_liveLevel_ne_zero_ctor {H : LkHeapMap} {lv : BitVec 64} {uV : LkLevel}
    (hlv : LiveLevelIn H lv uV) (hne : uV ≠ .zero) :
    ∃ (tag : Nat) (objs : List (BitVec 64)) (sc : List UInt8),
      LkTwoZoneCtor H LkPersistMap.empty lv tag objs sc ∧ tag < 256 ∧
      ((∀ pn, uV ≠ .param pn) → tag ≠ 4) := by
  cases uV with
  | zero => exact absurd rfl hne
  | succ _ => rcases hlv with ⟨_, hc, _⟩; exact ⟨1, _, _, hc, by decide, fun _ => by decide⟩
  | max _ _ => rcases hlv with ⟨_, _, hc, _⟩; exact ⟨2, _, _, hc, by decide, fun _ => by decide⟩
  | imax _ _ => rcases hlv with ⟨_, _, hc, _⟩; exact ⟨3, _, _, hc, by decide, fun _ => by decide⟩
  | param _ =>
    rcases hlv with ⟨_, hc, _⟩; exact ⟨4, _, _, hc, by decide, fun h => absurd rfl (h _)⟩
  | mvar _ => rcases hlv with ⟨_, hc, _⟩; exact ⟨5, _, _, hc, by decide, fun _ => by decide⟩

private theorem gf_sc_name_is_str1_live_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStr : Γ.Has "lk_sc_str_eq_packed" lkScStrEqPackedSoundSpec) :
    ∀ xs m Q X, gfScNameIsStr1LiveSpec xs m Q X →
      Func.wp Γ lk_sc_name_is_str1.body xs m Q X := by
  dsimp [lk_sc_name_is_str1]
  rintro ⟨nm, sz, w0, w1, ⟨⟩⟩ m Q X ⟨rt, H, ext, R, nmV, F, hInv, hnm, hm, hQ⟩
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
  unfold Func.wp lk_sc_name_is_str1_body
  cases nmV with
  | anonymous =>
    rw [LiveNameIn, LkName.Realizes] at hnm; subst hnm
    have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
    simp only [lkNameToRo, roNameIsStr1Pure, Bool.false_eq_true, ↓reduceIte] at hQ
    c0_hsteps; exact hQ
  | num _ _ =>
    rcases hnm with ⟨_, _, hC, _⟩
    have hne := hC.1; have hev : (nm &&& 1#64) = 0#64 := by
      have h := hC.2.1; unfold isTaggedScalar at h; simpa using h
    simp only [lkNameToRo, roNameIsStr1Pure, Bool.false_eq_true, ↓reduceIte] at hQ
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine gf_liveCtor_tag hinv hC (by decide) 2#32 rfl ?_; c0_hsteps; exact hQ
  | str pre s =>
    rcases hnm with ⟨pp, sp, hC, hpre, hs⟩
    have hne := hC.1; have hev : (nm &&& 1#64) = 0#64 := by
      have h := hC.2.1; unfold isTaggedScalar at h; simpa using h
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine gf_liveCtor_tag hinv hC (by decide) 1#32 rfl ?_; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine gf_liveCtor_get hinv hC 0 (by simp) pp rfl ?_
    cases pre with
    | anonymous =>
      rw [LkName.Realizes] at hpre; subst hpre; c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine gf_liveCtor_get hinv hC 1 (by simp) sp rfl ?_
      obtain ⟨_, mObj, _, hRo, _, hmSp, _⟩ := plug_twoZoneExt_split_goodMpz hInv.1 hm
      apply wp_call_of_spec; apply hStr; dsimp only [vals, Arg.val, lkScStrEqPackedSoundSpec]
      refine ⟨lkHeapGoodMpz H, mObj, s, _, hRo, gf_liveStr_to_goodMpz hs, by fperm hmSp, ?_⟩
      c0_hsteps
      simpa only [lkNameToRo, roNameIsStr1Pure, Bool.and_eq_true, decide_eq_true_eq,
        and_assoc] using hQ
    | str _ _ | num _ _ =>
      rcases hpre with ⟨_, _, hCp, _⟩
      have hppNe : pp ≠ 1#64 := fun h => by have := hCp.2.1; rw [h] at this; cases this
      simp only [lkNameToRo, roNameIsStr1Pure, Bool.false_eq_true, ↓reduceIte] at hQ
      c0_hsteps; exact hQ

private theorem gf_sc_name_is_str2_live_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" gfScNameIsStr1LiveSpec)
    (hStr : Γ.Has "lk_sc_str_eq_packed" lkScStrEqPackedSoundSpec) :
    ∀ xs m Q X, gfScNameIsStr2LiveSpec xs m Q X →
      Func.wp Γ lk_sc_name_is_str2.body xs m Q X := by
  dsimp [lk_sc_name_is_str2]
  rintro ⟨nm, pSz, pW0, pW1, sSz, sW0, ⟨⟩⟩ m Q X ⟨rt, H, ext, R, nmV, F, hInv, hnm, hm, hQ⟩
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
  unfold Func.wp lk_sc_name_is_str2_body
  cases nmV with
  | anonymous =>
    rw [LiveNameIn, LkName.Realizes] at hnm; subst hnm
    have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
    simp only [lkNameToRo, roNameIsStr2Pure, Bool.false_eq_true, ↓reduceIte] at hQ
    c0_hsteps; exact hQ
  | num _ _ =>
    rcases hnm with ⟨_, _, hC, _⟩
    have hne := hC.1; have hev : (nm &&& 1#64) = 0#64 := by
      have h := hC.2.1; unfold isTaggedScalar at h; simpa using h
    simp only [lkNameToRo, roNameIsStr2Pure, Bool.false_eq_true, ↓reduceIte] at hQ
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine gf_liveCtor_tag hinv hC (by decide) 2#32 rfl ?_; c0_hsteps; exact hQ
  | str pre s =>
    rcases hnm with ⟨pp, sp, hC, hpre, hs⟩
    have hne := hC.1; have hev : (nm &&& 1#64) = 0#64 := by
      have h := hC.2.1; unfold isTaggedScalar at h; simpa using h
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine gf_liveCtor_tag hinv hC (by decide) 1#32 rfl ?_; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine gf_liveCtor_get hinv hC 0 (by simp) pp rfl ?_
    apply wp_call_of_spec; apply hS1; dsimp only [vals, Arg.val, gfScNameIsStr1LiveSpec]
    refine ⟨rt, H, ext, R, pre, F, hInv, hpre, hm, ?_⟩
    by_cases hpOk : roNameIsStr1Pure (lkNameToRo pre) pSz pW0 pW1 = true
    · rw [ite_eq_left hpOk]; c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine gf_liveCtor_get hinv hC 1 (by simp) sp rfl ?_
      obtain ⟨_, mObj, _, hRo, _, hmSp, _⟩ := plug_twoZoneExt_split_goodMpz hInv.1 hm
      apply wp_call_of_spec; apply hStr; dsimp only [vals, Arg.val, lkScStrEqPackedSoundSpec]
      refine ⟨lkHeapGoodMpz H, mObj, s, _, hRo, gf_liveStr_to_goodMpz hs, by fperm hmSp, ?_⟩
      c0_hsteps
      cases pre with
      | str pre2 p =>
        cases pre2 with
        | anonymous =>
          simp only [lkNameToRo, roNameIsStr1Pure, Bool.and_eq_true, decide_eq_true_eq] at hpOk
          have hEq : (roNameIsStr2Pure (lkNameToRo (.str (.str .anonymous p) s)) pSz pW0 pW1 sSz
              sW0 = true) ↔ (1 ≤ sSz.toNat ∧ sSz.toNat ≤ 16 ∧
              (s ++ [0] == packedBytes sSz.toNat sW0 0) = true) := by
            simp [lkNameToRo, roNameIsStr2Pure, hpOk.1, hpOk.2, and_assoc]
          by_cases hsok : 1 ≤ sSz.toNat ∧ sSz.toNat ≤ 16 ∧
              (s ++ [0] == packedBytes sSz.toNat sW0 0) = true
          · rw [ite_eq_left hsok]; rw [ite_eq_left (hEq.mpr hsok)] at hQ; exact hQ
          · rw [ite_eq_right hsok]; rw [ite_eq_right (fun h => hsok (hEq.mp h))] at hQ; exact hQ
        | str _ _ | num _ _ => simp [lkNameToRo, roNameIsStr1Pure] at hpOk
      | anonymous | num _ _ => simp [lkNameToRo, roNameIsStr1Pure] at hpOk
    · rw [ite_eq_right hpOk]
      have hno : roNameIsStr2Pure (lkNameToRo (.str pre s)) pSz pW0 pW1 sSz sW0 = false := by
        cases pre with
        | str pre2 p =>
          cases pre2 with
          | anonymous =>
            simp only [lkNameToRo, roNameIsStr1Pure, Bool.and_eq_true, decide_eq_true_eq,
              not_and] at hpOk
            simp only [lkNameToRo, roNameIsStr2Pure, Bool.and_eq_false_iff,
              decide_eq_false_iff_not]
            by_cases h1 : 1 ≤ pSz.toNat ∧ pSz.toNat ≤ 16
            · left; left; right
              cases hb : (p ++ [0] == packedBytes pSz.toNat pW0 pW1)
              · rfl
              · exact absurd hb (hpOk h1)
            · left; left; left; exact h1
          | str _ _ | num _ _ => rfl
        | anonymous | num _ _ => rfl
      rw [hno] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
      c0_hsteps; exact hQ

private theorem gf_sc_lvl_is_param_live_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNeq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec) :
    ∀ xs m Q X, gfScLvlIsParamLiveSpec xs m Q X →
      Func.wp Γ lk_sc_lvl_is_param.body xs m Q X := by
  dsimp [lk_sc_lvl_is_param]
  rintro ⟨pool, lv, uNm, ⟨⟩⟩ m Q X ⟨rt, H, ext, R, uV, unV, F, hInv, hlv, hun, hm, hQ⟩
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
  unfold Func.wp lk_sc_lvl_is_param_body
  cases uV with
  | zero =>
    rw [LiveLevelIn, LkLevel.Realizes] at hlv; subst hlv
    simp only [reduceCtorEq, ↓reduceIte] at hQ
    have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
    c0_hsteps; exact hQ
  | param pnV =>
    rcases hlv with ⟨pn, hC, hpn⟩
    have hne := hC.1; have hev : (lv &&& 1#64) = 0#64 := by
      have h := hC.2.1; unfold isTaggedScalar at h; simpa using h
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine gf_liveCtor_tag hinv hC (by decide) 4#32 rfl ?_; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine gf_liveCtor_get hinv hC 0 (by simp) pn rfl ?_
    by_cases hpeq : pn = uNm
    · subst hpeq
      have hnvEq : pnV = unV := liveNameIn_func hInv.1.1 hpn hun
      subst hnvEq; simp only [↓reduceIte] at hQ; c0_hsteps; exact hQ
    · c0_hsteps; apply wp_call_of_spec; apply hNeq
      dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNameEqSpec]
      obtain ⟨w, mObjOk, mObjBad, hRoOk, hBad, hmSp, _⟩ := plug_twoZoneExt_split_goodMpz hInv.1 hm
      have hmSp' : (Eq mObjOk ⋆ Eq mObjBad ⋆ (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m :=
        by fperm hmSp
      refine ⟨pnV, unV, plug_liveName_to_upNameAt hRoOk hBad hInv.1.2.2.2.2.1 hmSp' hpn,
        plug_liveName_to_upNameAt hRoOk hBad hInv.1.2.2.2.2.1 hmSp' hun, ?_⟩
      by_cases hnvEq : pnV = unV
      · subst hnvEq; simp only [↓reduceIte] at hQ ⊢; c0_hsteps; exact hQ
      · rw [ite_eq_right hnvEq]
        simp only [LkLevel.param.injEq, hnvEq, ↓reduceIte] at hQ
        c0_hsteps; exact hQ
  | succ _ | max _ _ | imax _ _ | mvar _ =>
    obtain ⟨tag, objs, sc, hC, hlt, hne4⟩ :=
      gf_liveLevel_ne_zero_ctor hlv (by simp)
    have hne := hC.1; have hev : (lv &&& 1#64) = 0#64 := by
      have h := hC.2.1; unfold isTaggedScalar at h; simpa using h
    have htagNe4 : BitVec.ofNat 32 tag ≠ 4#32 := fun he => by
      have h1 := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
      exact hne4 (fun _ h => by cases h) h1
    simp only [reduceCtorEq, ↓reduceIte] at hQ
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine gf_liveCtor_tag hinv hC hlt _ rfl ?_; c0_hsteps; exact hQ

private theorem gf_sc_expr_is_bvar_live_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, gfScExprIsBvarLiveSpec xs m Q X →
      Func.wp Γ lk_sc_expr_is_bvar.body xs m Q X := by
  dsimp [lk_sc_expr_is_bvar]
  rintro ⟨e, idx, ⟨⟩⟩ m Q X ⟨rt, H, ext, R, eV, F, hInv, he, hm, hQ⟩
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
  obtain ⟨objs, sc, hCe⟩ := gf_liveExpr_ctor_tag he
  have hne := hCe.1; have hev : (e &&& 1#64) = 0#64 := by
    have h := hCe.2.1; unfold isTaggedScalar at h; simpa using h
  unfold Func.wp lk_sc_expr_is_bvar_body
  c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine gf_liveCtor_tag hinv hCe (gfExprTag_lt eV) _ rfl ?_
  cases eV with
  | bvar n =>
    dsimp only [gfExprTag]; rcases he with ⟨np, hC, hnat, _⟩
    have h0eq : BitVec.ofNat 32 0 = 0#32 := rfl; rw [h0eq]
    c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine gf_liveCtor_get hinv hC 0 (by simp) np rfl ?_
    have hiff := gf_liveNat_eq_box_iff (idx := idx) hInv.1.1 hnat
    by_cases h : np = ((idx <<< 1) ||| 1#64)
    · have hnEq : n = roBvarIdx idx := hiff.mp h
      rw [ite_eq_left (congrArg LkExpr.bvar hnEq)] at hQ
      c0_hsteps; exact hQ
    · have hneN : LkExpr.bvar n ≠ .bvar (roBvarIdx idx) := fun heq =>
        h (hiff.mpr (by injection heq))
      rw [ite_eq_right hneN] at hQ
      c0_hsteps; exact hQ
  | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    dsimp only [gfExprTag]; simp only [reduceCtorEq, ↓reduceIte] at hQ; c0_hsteps; exact hQ

private theorem gf_sc_expr_is_sort_zero_live_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, gfScExprIsSortZeroLiveSpec xs m Q X →
      Func.wp Γ lk_sc_expr_is_sort_zero.body xs m Q X := by
  dsimp [lk_sc_expr_is_sort_zero]
  rintro ⟨e, ⟨⟩⟩ m Q X ⟨rt, H, ext, R, eV, F, hInv, he, hm, hQ⟩
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
  obtain ⟨objs, sc, hCe⟩ := gf_liveExpr_ctor_tag he
  have hne := hCe.1; have hev : (e &&& 1#64) = 0#64 := by
    have h := hCe.2.1; unfold isTaggedScalar at h; simpa using h
  unfold Func.wp lk_sc_expr_is_sort_zero_body
  c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine gf_liveCtor_tag hinv hCe (gfExprTag_lt eV) _ rfl ?_
  cases eV with
  | sort u =>
    dsimp only [gfExprTag]; rcases he with ⟨up, hC, hu, _⟩
    have h3eq : BitVec.ofNat 32 3 = 3#32 := rfl; rw [h3eq]
    c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine gf_liveCtor_get hinv hC 0 (by simp) up rfl ?_
    cases u with
    | zero =>
      rw [LkLevel.Realizes] at hu; subst hu; simp only [↓reduceIte] at hQ; c0_hsteps; exact hQ
    | succ _ | max _ _ | imax _ _ | param _ | mvar _ =>
      obtain ⟨_, _, _, hCu, _⟩ := gf_liveLevel_ne_zero_ctor hu (by simp)
      have hne1 : up ≠ 1#64 := fun h => by have := hCu.2.1; rw [h] at this; cases this
      simp only [LkExpr.sort.injEq, reduceCtorEq, ↓reduceIte] at hQ; c0_hsteps; exact hQ
  | bvar _ | fvar _ | mvar _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    dsimp only [gfExprTag]; simp only [reduceCtorEq, ↓reduceIte] at hQ; c0_hsteps; exact hQ

private theorem gf_sc_expr_is_const1_lvl_live_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" gfScNameIsStr1LiveSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" gfScLvlIsParamLiveSpec) :
    ∀ xs m Q X, gfScExprIsConst1LvlLiveSpec xs m Q X →
      Func.wp Γ lk_sc_expr_is_const1_lvl.body xs m Q X := by
  dsimp [lk_sc_expr_is_const1_lvl]
  rintro ⟨pool, e, sz, w0, lk, uNm, ⟨⟩⟩ m Q X
    ⟨hlk, rt, H, ext, R, eV, unV, F, hInv, he, hun, hm, hQ⟩
  subst hlk
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
  obtain ⟨objs, sc, hCe⟩ := gf_liveExpr_ctor_tag he
  have hne := hCe.1; have hev : (e &&& 1#64) = 0#64 := by
    have h := hCe.2.1; unfold isTaggedScalar at h; simpa using h
  unfold Func.wp lk_sc_expr_is_const1_lvl_body
  c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine gf_liveCtor_tag hinv hCe (gfExprTag_lt eV) _ rfl ?_
  cases eV with
  | const nm us =>
    dsimp only [gfExprTag]; rcases he with ⟨np, usp, hC, hnm, hus, _⟩
    have h4eq : BitVec.ofNat 32 4 = 4#32 := rfl; rw [h4eq]
    c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine gf_liveCtor_get hinv hC 0 (by simp) np rfl ?_
    apply wp_call_of_spec; apply hS1; dsimp only [vals, Arg.val, gfScNameIsStr1LiveSpec]
    refine ⟨rt, H, ext, R, nm, F, hInv, hnm, hm, ?_⟩
    by_cases hnmOk : roNameIsStr1Pure (lkNameToRo nm) sz w0 0#64 = true
    · change wp Γ Q X _ m
      have h0eq : (0 : BitVec 64) = 0#64 := rfl
      rw [h0eq, hnmOk]; simp only [↓reduceIte]; c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine gf_liveCtor_get hinv hC 1 (by simp) usp rfl ?_
      cases us with
      | nil =>
        rw [LkListRealizes] at hus; subst hus
        have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
        c0_hsteps
        exact hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h), fun ⟨_, _, h, _, _⟩ => by cases h⟩
      | cons lv tl =>
        rcases hus with ⟨lvp, tlp, hCL, hlv, htl⟩
        have hlne := hCL.1; have hlev : (usp &&& 1#64) = 0#64 := by
          have h := hCL.2.1; unfold isTaggedScalar at h; simpa using h
        c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine gf_liveCtor_tag hinv hCL (by decide) 1#32 rfl ?_; c0_hsteps
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine gf_liveCtor_get hinv hCL 1 (by simp) tlp rfl ?_
        cases tl with
        | cons _ _ =>
          rcases htl with ⟨_, _, hCT, _⟩
          have htlNe : tlp ≠ 1#64 := fun h => by have := hCT.2.1; rw [h] at this; cases this
          c0_hsteps
          exact hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h), fun ⟨_, _, h, _, _⟩ => by cases h⟩
        | nil =>
          rw [LkListRealizes] at htl; subst htl; c0_hsteps
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine gf_liveCtor_get hinv hCL 0 (by simp) lvp rfl ?_; c0_hsteps
          apply wp_call_of_spec; apply hPar; dsimp only [vals, Arg.val, gfScLvlIsParamLiveSpec]
          refine ⟨rt, H, ext, R, lv, unV, F, hInv, hlv, hun, hm, ?_⟩
          by_cases hlvP : lv = .param unV
          · rw [ite_eq_left hlvP]; exact hQ 1#32 (Or.inr rfl) ⟨fun _ => ⟨nm, lv, rfl, hnmOk, hlvP⟩,
              fun _ => rfl⟩
          · rw [ite_eq_right hlvP]
            exact hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h),
              fun ⟨_, _, h, _, hp⟩ => False.elim (hlvP (by
                injection h with _ h2; injection h2 with h3; exact h3 ▸ hp))⟩
    · have h0eq : (0 : BitVec 64) = 0#64 := rfl
      have hF : roNameIsStr1Pure (lkNameToRo nm) sz w0 0#64 = false := Bool.eq_false_iff.mpr hnmOk
      rw [h0eq, hF]; simp only [Bool.false_eq_true, ↓reduceIte]; c0_hsteps
      exact hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h),
        fun ⟨_, _, h, hok, _⟩ => False.elim (hnmOk (by injection h with h1; exact h1 ▸ hok))⟩
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    dsimp only [gfExprTag]; c0_hsteps
    exact hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h), fun ⟨_, _, h, _, _⟩ => by cases h⟩

private theorem gf_sub_filter (p : Fn → Bool) {xs ys : List Fn}
    (h : ys.filter p = xs) : List.Sublist xs ys :=
  h ▸ List.filter_sublist

private abbrev gfScAxCoreCallees : List Fn :=
  [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8, lk_string_size, lk_string_byte_at, lk_name_eq]

private theorem gfScAxCore_sub_lt : List.Sublist gfScAxCoreCallees lkCoreFullMod.fns := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8, lk_string_size,
      lk_string_byte_at] lkObj_fns :=
    gf_sub_filter (fun f =>
      (["lk_obj_tag", "lk_ctor_get", "lk_ctor_get_uint8",
        "lk_string_size", "lk_string_byte_at"] : List Sym).contains f.name) rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns :=
    gf_sub_filter (·.name == "lk_name_eq") rfl
  have h := FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) hO hN
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  simpa only [List.nil_append, List.append_nil, List.cons_append] using h

private theorem gfScAx_has (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (k : Nat) {f : Fn} {S : Spec f.as f.rs}
    (htake : lkStd3CleanAxiom_fns.take (k + 1) = lkStd3CleanAxiom_fns.take k ++ [f])
    (hlive : (((gfScAxCoreCallees ++ lkStd3CleanAxiom_fns.take k) ++ [f]).map Fn.name).all
      FullWpEmbed.sfIsLiveName = true)
    (hwf : f.Wf)
    (hcalls : Module.checkFnsCallsOk []
      ((gfScAxCoreCallees ++ lkStd3CleanAxiom_fns.take k).map Fn.sig) [] [f] = true)
    (hnoind : fnNoCallInd f = true) (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (sfCanonΓL1 lkSfRtLiveMod ro) f.body xs m Q (fun _ _ _ _ => False)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hSub : List.Sublist ((gfScAxCoreCallees ++ lkStd3CleanAxiom_fns.take k) ++ [f])
      lkSfRtCoreEnv_fns := by
    have hSc : List.Sublist (lkStd3CleanAxiom_fns.take (k + 1)) lkStd3CleanCache_fns := by
      have h := std3Clean_parts_sub (List.nil_sublist _) (List.take_sublist (k + 1) _)
        (List.nil_sublist _)
      simpa only [List.nil_append, List.append_nil] using h
    have hAll := std3Clean_sub_l1 gfScAxCore_sub_lt (List.nil_sublist _) hSc
    rw [htake] at hAll; simpa only [List.append_nil, List.append_assoc] using hAll
  exact sfL1_has_of_sub_d2 ro hnd (callees := gfScAxCoreCallees ++ lkStd3CleanAxiom_fns.take k)
    (f := f) hSub hlive hwf hcalls hnoind hxf hwp

public theorem gf_sfCanonΓL1_has_sc_live (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_name_is_str1" gfScNameIsStr1LiveSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_name_is_str2" gfScNameIsStr2LiveSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_lvl_is_param" gfScLvlIsParamLiveSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_expr_is_bvar" gfScExprIsBvarLiveSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_expr_is_sort_zero" gfScExprIsSortZeroLiveSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_expr_is_const1_lvl" gfScExprIsConst1LvlLiveSpec := by
  have hTag := sfCanonΓL1_has_obj_tag ro hnd
  have hGet := sfCanonΓL1_has_ctor_get ro hnd
  have hSz := sfCanonΓL1_has_string_size ro hnd
  have hBy := sfCanonΓL1_has_string_byte_at ro hnd
  have hNeq := sfCanonΓL1_has_name_eq_ro ro hnd
  have h0 := gfScAx_has ro hnd 0 (f := lk_sc_str_eq_packed) rfl (by t_kernel_rfl)
    lk_sc_str_eq_packed_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_str_eq_packed_sound_wp _ hTag hSz hBy xs m Q _ hs)
  have h1 := gfScAx_has ro hnd 1 (f := lk_sc_name_is_str1) rfl (by t_kernel_rfl)
    lk_sc_name_is_str1_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => gf_sc_name_is_str1_live_wp _ hTag hGet h0 xs m Q _ hs)
  have h2 := gfScAx_has ro hnd 2 (f := lk_sc_name_is_str2) rfl (by t_kernel_rfl)
    lk_sc_name_is_str2_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => gf_sc_name_is_str2_live_wp _ hTag hGet h1 h0 xs m Q _ hs)
  have h5 := gfScAx_has ro hnd 5 (f := lk_sc_lvl_is_param) rfl (by t_kernel_rfl)
    lk_sc_lvl_is_param_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => gf_sc_lvl_is_param_live_wp _ hTag hGet hNeq xs m Q _ hs)
  have h7 := gfScAx_has ro hnd 7 (f := lk_sc_expr_is_bvar) rfl (by t_kernel_rfl)
    lk_sc_expr_is_bvar_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => gf_sc_expr_is_bvar_live_wp _ hTag hGet xs m Q _ hs)
  have h8 := gfScAx_has ro hnd 8 (f := lk_sc_expr_is_sort_zero) rfl (by t_kernel_rfl)
    lk_sc_expr_is_sort_zero_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => gf_sc_expr_is_sort_zero_live_wp _ hTag hGet xs m Q _ hs)
  have h9 := gfScAx_has ro hnd 9 (f := lk_sc_expr_is_const1_lvl) rfl (by t_kernel_rfl)
    lk_sc_expr_is_const1_lvl_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => gf_sc_expr_is_const1_lvl_live_wp _ hTag hGet h1 h5 xs m Q _ hs)
  exact ⟨h1, h2, h5, h7, h8, h9⟩

/-! ## 2. Sound Canonical-Env Checkers on `LkTwoZoneExtInv + v2HeapInv + sfSafeEnvInv` -/

public section

@[expose] def gfEnvHasCanonEqSoundSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, envRaw, eqNmPtr, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (d : LkDecodeEnvData)
      (eqNm : LkName) (F : Mem 64 → Prop),
      sfSafeEnvInv (H, ext) envRaw d ∧ v2HeapInv H (bagAdd d.bag R) ∧ LiveNameIn H eqNmPtr eqNm ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → eqNm = lkStrName1 "Eq" ∧ LkEnvHasCanonEq H d) → Q (r, ()) m

@[expose] def gfEnvHasCanonIffSoundSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, envRaw, iffNmPtr, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (d : LkDecodeEnvData)
      (iffNm : LkName) (F : Mem 64 → Prop),
      sfSafeEnvInv (H, ext) envRaw d ∧ v2HeapInv H (bagAdd d.bag R) ∧ LiveNameIn H iffNmPtr iffNm ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → iffNm = lkStrName1 "Iff" ∧ LkEnvHasCanonIff H d) → Q (r, ()) m

@[expose] def gfEnvHasCanonNonemptySoundSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, envRaw, neNmPtr, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (d : LkDecodeEnvData)
      (neNm : LkName) (F : Mem 64 → Prop),
      sfSafeEnvInv (H, ext) envRaw d ∧ v2HeapInv H (bagAdd d.bag R) ∧ LiveNameIn H neNmPtr neNm ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → neNm = lkStrName1 "Nonempty" ∧ LkEnvHasCanonNonempty H d) → Q (r, ()) m

@[expose] def gfEnvHasCanonQuotTypesSoundSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (_pool, envRaw, qNmPtr, mNmPtr, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (d : LkDecodeEnvData)
      (qNm mNm : LkName) (F : Mem 64 → Prop),
      sfSafeEnvInv (H, ext) envRaw d ∧ v2HeapInv H (bagAdd d.bag R) ∧
      LiveNameIn H qNmPtr qNm ∧ LiveNameIn H mNmPtr mNm ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → LkEnvHasCanonQuotTypes H d qNm mNm) → Q (r, ()) m

end

private theorem gf_find_local_sound {rt pool envRaw nmPtr : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R : Bag} {d : LkDecodeEnvData} {nm : LkName} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hInv : v2HeapInv H (bagAdd d.bag R))
    (hNm : LiveNameIn H nmPtr nm)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m)
    (hQ : ∀ ci : BitVec 64,
      (ci = 0#64 ∨ ∃ ciV : LkConstInfo, LiveCInfoIn H ci ciV ∧ LkEnvHasEntry H d nm ciV) →
      Q (ci, ()) m) :
    lkSfEnvFindLocalSpec (pool, envRaw, nmPtr, ()) m Q X := by
  dsimp only [lkSfEnvFindLocalSpec]
  rw [ite_eq_right (not_or.mpr ⟨hEnv.1, gf_liveName_ne0 hNm⟩)]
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
        exact fun _ => ⟨_, rfl, gf_liveName_ne0 hnm0, hUpOf hnm0⟩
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
      have hknsJ : kns j = some nm := hj.2.2.2
      dsimp only [kns] at hknsJ
      rw [dite_eq_left hjlt, dite_eq_left hj.2.1] at hknsJ
      have hnmEq : Classical.choose (hliveS _ (List.getElem_mem hjlt) hj.2.1) = nm :=
        Option.some.inj hknsJ
      obtain ⟨ciV, hNmJ, _, hCiJ, hCiNm⟩ :=
        Classical.choose_spec (hliveS _ (List.getElem_mem hjlt) hj.2.1)
      rw [hnmEq] at hNmJ hCiNm
      exact hQ _ (Or.inr ⟨ciV, hCiJ, d.slots[j]'hjlt, List.getElem_mem hjlt, hj.2.1,
        hNmJ, hCiJ, hCiNm⟩)

private abbrev gCall {as bs : List Ty} (S : Spec as bs) (xs : Tup Val as)
    (K : Tup Val bs → Mem 64 → Prop) (m : Mem 64) : Prop :=
  S xs m K (fun _ _ _ _ => False)

private abbrev gPtr (SSc : Spec [i64] [i32]) (p : BitVec 64) (Q0 K : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  if p = 0#64 then Q0 m
  else gCall SSc (p, ()) (fun v m' => if v.1 = 0#32 then K m' else Q0 m') m

private abbrev gTag (SSc STag : Spec [i64] [i32]) (p : BitVec 64) (tag : BitVec 32)
    (Q0 K : Mem 64 → Prop) (m : Mem 64) : Prop :=
  gPtr SSc p Q0 (gCall STag (p, ()) (fun v m' => if v.1 = tag then K m' else Q0 m')) m

private abbrev gFind (SFind : Spec [i64, i64, i64] [i64]) (pool envRaw nm : BitVec 64)
    (K : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  gCall SFind (pool, envRaw, nm, ()) (fun v m' => K v.1 m') m

private abbrev gGet (SGet : Spec [i64, i32] [i64]) (p : BitVec 64) (i : BitVec 32)
    (K : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  gCall SGet (p, i, ()) (fun v m' => K v.1 m') m

private abbrev gNz {as : List Ty} (S : Spec as [i32]) (xs : Tup Val as)
    (Q0 K : Mem 64 → Prop) (m : Mem 64) : Prop :=
  gCall S xs (fun v m' => if v.1 = 0#32 then Q0 m' else K m') m

private abbrev gU8Z (SU8 : Spec [i64, i32] [i32]) (p : BitVec 64) (off : BitVec 32)
    (Q0 K : Mem 64 → Prop) (m : Mem 64) : Prop :=
  gCall SU8 (p, off, ()) (fun v m' => if v.1 = 0#32 then K m' else Q0 m') m

private abbrev gList1 (SSc : Spec [i64] [i32]) (SGet : Spec [i64, i32] [i64]) (p : BitVec 64)
    (Q0 : Mem 64 → Prop) (K : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  gPtr SSc p Q0 (gGet SGet p 1#32 fun tl m1 =>
    if tl = 1#64 then gGet SGet p 0#32 K m1 else Q0 m1) m

private theorem gf_mFind : SpecMono lkSfEnvFindLocalSpec := lkSfEnvFindLocalSpec_mono
private theorem gf_mSc : SpecMono lkIsScalarSpec := fun ⟨_, ⟨⟩⟩ _ _ _ _ _ h hi => by
  dsimp only [lkIsScalarSpec] at h ⊢; exact hi _ _ h
private theorem gf_mTag : SpecMono lkObjTagSpec := fun ⟨p, ⟨⟩⟩ _ _ _ _ _ h hi => by
  dsimp only [lkObjTagSpec] at h ⊢
  by_cases hs : isTaggedScalar p = true
  · rw [ite_eq_left hs] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hs] at h ⊢; rcases h with ⟨a, b, c, d⟩; exact ⟨a, b, c, hi _ _ d⟩
private theorem gf_mGet : SpecMono lkCtorGetSpec :=
  fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩
private theorem gf_mU8 : SpecMono lkCtorGetU8Spec :=
  fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩

private theorem gf_wp_find_step {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SFind : Spec [i64, i64, i64] [i64]} (hF : Γ.Has "lk_sf_env_find_local" SFind)
    (mF : SpecMono SFind) {pool envRaw nm : BitVec 64} {K : BitVec 64 → Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i32]} {m : Mem 64}
    (h : gFind SFind pool envRaw nm K m) (hk : ∀ v m', K v m' → wp Γ Q X (k (v, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_sf_env_find_local"
      (Arg.var pool, Arg.var envRaw, Arg.var nm, ()) k) m := by
  c0_hcall hF; exact mF _ _ _ _ _ _ h fun ⟨v, ⟨⟩⟩ m' hv => hk v m' hv

private theorem gf_wp_get_step {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SGet : Spec [i64, i32] [i64]} (hG : Γ.Has "lk_ctor_get" SGet) (mG : SpecMono SGet)
    {p : BitVec 64} {idx : BitVec 32} {K : BitVec 64 → Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i32]} {m : Mem 64}
    (h : gGet SGet p idx K m) (hk : ∀ v m', K v m' → wp Γ Q X (k (v, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
      (Arg.var p, Arg.imm idx, ()) k) m := by
  c0_hcall hG; exact mG _ _ _ _ _ _ h fun ⟨v, ⟨⟩⟩ m' hv => hk v m' hv

private theorem gf_wp_ptr_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SSc : Spec [i64] [i32]} (hSc : Γ.Has "lk_is_scalar" SSc) (mSc : SpecMono SSc)
    {p : BitVec 64} {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : gPtr SSc p (fun m' => Q (0#32, ()) m') K m) (hk : ∀ m', K m' → wp Γ Q X e m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var p, Arg.imm 0#64, ()) } fun p1 =>
        .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ()))
          (.call (as := [i64]) (bs := [i32]) "lk_is_scalar" (Arg.var p, ()) fun p2 =>
            .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                    args := (Arg.var p2.fst, Arg.imm 0#32, ()) } fun p3 =>
              .jnz (Arg.var p3.fst) (.ret (Arg.imm 0#32, ())) e)) m := by
  dsimp only [gPtr] at h; by_cases hp0 : p = 0#64
  · rw [ite_eq_left hp0] at h; subst hp0; c0_hsteps; exact h
  · rw [ite_eq_right hp0] at h; c0_hsteps; c0_hcall hSc
    exact mSc _ _ _ _ _ _ h fun ⟨v, ⟨⟩⟩ m' hv => by
      by_cases hv0 : v = 0#32
      · rw [ite_eq_left hv0] at hv; subst hv0; c0_hsteps; exact hk m' hv
      · rw [ite_eq_right hv0] at hv; c0_hsteps; exact hv

private theorem gf_wp_tag_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SSc STag : Spec [i64] [i32]} (hSc : Γ.Has "lk_is_scalar" SSc) (mSc : SpecMono SSc)
    (hTag : Γ.Has "lk_obj_tag" STag) (mTag : SpecMono STag)
    {p : BitVec 64} {t : BitVec 32} {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : gTag SSc STag p t (fun m' => Q (0#32, ()) m') K m) (hk : ∀ m', K m' → wp Γ Q X e m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var p, Arg.imm 0#64, ()) } fun p1 =>
        .jnz (Arg.var p1.fst) (.ret (Arg.imm 0#32, ()))
          (.call (as := [i64]) (bs := [i32]) "lk_is_scalar" (Arg.var p, ()) fun p2 =>
            .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                    args := (Arg.var p2.fst, Arg.imm 0#32, ()) } fun p3 =>
              .jnz (Arg.var p3.fst) (.ret (Arg.imm 0#32, ()))
                (.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var p, ()) fun p4 =>
                  .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                          args := (Arg.var p4.fst, Arg.imm t, ()) } fun p5 =>
                    .jnz (Arg.var p5.fst) (.ret (Arg.imm 0#32, ())) e))) m := by
  refine gf_wp_ptr_ret0 hSc mSc h fun m' ht => ?_; c0_hcall hTag
  exact mTag _ _ _ _ _ _ ht fun ⟨v, ⟨⟩⟩ m'' hv => by
    by_cases hvt : v = t
    · rw [ite_eq_left hvt] at hv; subst hvt; c0_hsteps; exact hk m'' hv
    · rw [ite_eq_right hvt] at hv; c0_hsteps; exact hv

private theorem gf_wp_u8z_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SU8 : Spec [i64, i32] [i32]} (hU8 : Γ.Has "lk_ctor_get_uint8" SU8) (mU8 : SpecMono SU8)
    {p : BitVec 64} {off : BitVec 32} {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : gU8Z SU8 p off (fun m' => Q (0#32, ()) m') K m) (hk : ∀ m', K m' → wp Γ Q X e m') :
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

private theorem gf_wp_nz_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {fn : String} {as : List Ty} {S : Spec as [i32]} (hF : Γ.Has fn S) (mF : SpecMono S)
    {args : Tup (Arg Val) as} {K : Mem 64 → Prop} {e : Expr Val Cont [i32]} {m : Mem 64}
    (h : gNz S (vals args) (fun m' => Q (0#32, ()) m') K m) (hk : ∀ m', K m' → wp Γ Q X e m') :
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

private theorem gf_wp_eq64_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost}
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

private theorem gf_wp_list1_ret0 {Γ : Env} {Q : Post [i32]} {X : XPost}
    {SSc : Spec [i64] [i32]} {SGet : Spec [i64, i32] [i64]}
    (hSc : Γ.Has "lk_is_scalar" SSc) (mSc : SpecMono SSc)
    (hGet : Γ.Has "lk_ctor_get" SGet) (mGet : SpecMono SGet)
    {p : BitVec 64} {K : BitVec 64 → Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i32]} {m : Mem 64}
    (h : gList1 SSc SGet p (fun m' => Q (0#32, ()) m') K m)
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
                  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                          args := (Arg.var p4.fst, Arg.imm 1#64, ()) } fun p5 =>
                    .jnz (Arg.var p5.fst) (.ret (Arg.imm 0#32, ()))
                      (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                        (Arg.var p, Arg.imm 0#32, ()) k)))) m := by
  refine gf_wp_ptr_ret0 hSc mSc h fun m1 ht => gf_wp_get_step hGet mGet ht fun tl m2 htl => ?_
  by_cases he : tl = 1#64
  · subst he; c0_hsteps; exact gf_wp_get_step hGet mGet (by simpa using htl) hk
  · c0_hsteps; simpa [he] using htl

local macro "gGetS" hGet:ident mGet:ident v:ident h:ident : tactic =>
  `(tactic| (first | refine gf_wp_get_step $hGet $mGet $h fun $v _ _ => ?_
                   | refine gf_wp_find_step $hGet $mGet $h fun $v _ _ => ?_;
             clear $h:ident; rename_i $h:ident))
local macro "gPtrS" hSc:ident mSc:ident h:ident : tactic =>
  `(tactic| (refine gf_wp_ptr_ret0 $hSc $mSc $h fun _ _ => ?_; clear $h:ident; rename_i $h:ident))
local macro "gTagS" hSc:ident mSc:ident hTag:ident mTag:ident h:ident : tactic =>
  `(tactic| (refine gf_wp_tag_ret0 $hSc $mSc $hTag $mTag $h fun _ _ => ?_;
             clear $h:ident; rename_i $h:ident))
local macro "gU8S" hU8:ident mU8:ident h:ident : tactic =>
  `(tactic| (refine gf_wp_u8z_ret0 $hU8 $mU8 $h fun _ _ => ?_; clear $h:ident; rename_i $h:ident))
local macro "gNzS" hF:ident mF:ident h:ident : tactic =>
  `(tactic| (refine gf_wp_nz_ret0 $hF $mF $h fun _ _ => ?_; clear $h:ident; rename_i $h:ident))
local macro "gEqS" h:ident : tactic =>
  `(tactic| (refine gf_wp_eq64_ret0 $h fun _ _ => ?_; clear $h:ident; rename_i $h:ident))
local macro "gL1S" hSc:ident mSc:ident hGet:ident mGet:ident v:ident h:ident : tactic =>
  `(tactic| (refine gf_wp_list1_ret0 $hSc $mSc $hGet $mGet $h fun $v _ _ => ?_;
             clear $h:ident; rename_i $h:ident))

private theorem gLive_eq64 {a b : BitVec 64} {Q0 K : Mem 64 → Prop} {m : Mem 64}
    (h0 : Q0 m) (hK : a = b → K m) : (if a = b then K else Q0) m := by
  by_cases h : a = b
  · rw [ite_eq_left h]; exact hK h
  · rw [ite_eq_right h]; exact h0

private theorem gLive_cPtr {H : LkHeapMap} {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} {Q0 K : Mem 64 → Prop} {m : Mem 64}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) (hK : K m) :
    gPtr lkIsScalarSpec p Q0 K m := by
  dsimp only [gPtr, gCall, lkIsScalarSpec]; simp only [hc.1, hc.2.1, ↓reduceIte]; exact hK

private theorem gLive_cTag_ci {rt p : BitVec 64} {H : LkHeapMap} {ciV : LkConstInfo}
    {t : BitVec 32} {Q0 K : Mem 64 → Prop} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hCi : LiveCInfoIn H p ciV) (ht56 : t = 5#32 ∨ t = 6#32)
    (h0 : Q0 m)
    (h5 : t = 5#32 → ∀ iv vp, ciV = .inductInfo iv →
      LkTwoZoneCtor H LkPersistMap.empty p 5 [vp] [] → iv.Realizes H LkPersistMap.empty vp → K m)
    (h6 : t = 6#32 → ∀ cv vp, ciV = .ctorInfo cv →
      LkTwoZoneCtor H LkPersistMap.empty p 6 [vp] [] → cv.Realizes H LkPersistMap.empty vp → K m) :
    gTag lkIsScalarSpec lkObjTagSpec p t Q0 K m := by
  cases ciV with
  | inductInfo iv =>
    rcases hCi with ⟨vp, hc, hv⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 5#32 rfl ?_)
    by_cases ht : (5#32 : BitVec 32) = t
    · rw [ite_eq_left ht]; exact h5 ht.symm iv vp rfl hc hv
    · rw [ite_eq_right ht]; exact h0
  | ctorInfo cv =>
    rcases hCi with ⟨vp, hc, hv⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 6#32 rfl ?_)
    by_cases ht : (6#32 : BitVec 32) = t
    · rw [ite_eq_left ht]; exact h6 ht.symm cv vp rfl hc hv
    · rw [ite_eq_right ht]; exact h0
  | axInfo _ =>
    rcases hCi with ⟨_, hc, _⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 0#32 rfl ?_)
    rw [ite_eq_right (by rcases ht56 with rfl | rfl <;> decide)]; exact h0
  | defnInfo _ =>
    rcases hCi with ⟨_, hc, _⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 1#32 rfl ?_)
    rw [ite_eq_right (by rcases ht56 with rfl | rfl <;> decide)]; exact h0
  | thmInfo _ =>
    rcases hCi with ⟨_, hc, _⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 2#32 rfl ?_)
    rw [ite_eq_right (by rcases ht56 with rfl | rfl <;> decide)]; exact h0
  | opaqueInfo _ =>
    rcases hCi with ⟨_, hc, _⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 3#32 rfl ?_)
    rw [ite_eq_right (by rcases ht56 with rfl | rfl <;> decide)]; exact h0
  | quotInfo _ =>
    rcases hCi with ⟨_, hc, _⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 4#32 rfl ?_)
    rw [ite_eq_right (by rcases ht56 with rfl | rfl <;> decide)]; exact h0
  | recInfo _ =>
    rcases hCi with ⟨_, hc, _⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 7#32 rfl ?_)
    rw [ite_eq_right (by rcases ht56 with rfl | rfl <;> decide)]; exact h0

private theorem gLive_cTag_expr {rt p : BitVec 64} {H : LkHeapMap} {eV : LkExpr}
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
      LiveNameIn H nmp nm →
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us usp → K m) :
    gTag lkIsScalarSpec lkObjTagSpec p t Q0 K m := by
  cases eV with
  | forallE n d b bi =>
    rcases he with ⟨np, dp, bp, hc, _, hd, hb⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 7#32 rfl ?_)
    by_cases ht : (7#32 : BitVec 32) = t
    · rw [ite_eq_left ht]; exact hFor ht.symm n d b bi np dp bp rfl hc hd hb
    · rw [ite_eq_right ht]; exact h0
  | sort u =>
    rcases he with ⟨up, hc, hu⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 3#32 rfl ?_)
    by_cases ht : (3#32 : BitVec 32) = t
    · rw [ite_eq_left ht]; exact hSort ht.symm u up rfl hc hu.1
    · rw [ite_eq_right ht]; exact h0
  | app f a =>
    rcases he with ⟨fp, ap, hc, hf, ha⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 5#32 rfl ?_)
    by_cases ht : (5#32 : BitVec 32) = t
    · rw [ite_eq_left ht]; exact hApp ht.symm f a fp ap rfl hc hf ha
    · rw [ite_eq_right ht]; exact h0
  | const nm us =>
    rcases he with ⟨nmp, usp, hc, hnm, hus, _⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 4#32 rfl ?_)
    by_cases ht : (4#32 : BitVec 32) = t
    · rw [ite_eq_left ht]; exact hConst ht.symm nm us nmp usp rfl hc hnm hus
    · rw [ite_eq_right ht]; exact h0
  | bvar _ =>
    rcases he with ⟨_, hc, _⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 0#32 rfl ?_)
    rw [ite_eq_right (by rcases htOk with rfl | rfl | rfl | rfl <;> decide)]; exact h0
  | fvar _ =>
    rcases he with ⟨_, hc, _⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 1#32 rfl ?_)
    rw [ite_eq_right (by rcases htOk with rfl | rfl | rfl | rfl <;> decide)]; exact h0
  | mvar _ =>
    rcases he with ⟨_, hc, _⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 2#32 rfl ?_)
    rw [ite_eq_right (by rcases htOk with rfl | rfl | rfl | rfl <;> decide)]; exact h0
  | lam _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 6#32 rfl ?_)
    rw [ite_eq_right (by rcases htOk with rfl | rfl | rfl | rfl <;> decide)]; exact h0
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 8#32 rfl ?_)
    rw [ite_eq_right (by rcases htOk with rfl | rfl | rfl | rfl <;> decide)]; exact h0
  | lit _ =>
    rcases he with ⟨_, hc, _⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 9#32 rfl ?_)
    rw [ite_eq_right (by rcases htOk with rfl | rfl | rfl | rfl <;> decide)]; exact h0
  | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 10#32 rfl ?_)
    rw [ite_eq_right (by rcases htOk with rfl | rfl | rfl | rfl <;> decide)]; exact h0
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    refine gLive_cPtr hc (gf_liveCtor_tag hinv hc (by decide) 11#32 rfl ?_)
    rw [ite_eq_right (by rcases htOk with rfl | rfl | rfl | rfl <;> decide)]; exact h0

private theorem gLive_cList1 {rt p : BitVec 64} {H : LkHeapMap} {ns : List LkName}
    {Q0 : Mem 64 → Prop} {K : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hl : LiveLpsIn H p ns) (h0 : Q0 m)
    (h1 : ∀ a hp, ns = [a] → LiveNameIn H hp a → K hp m) :
    gList1 lkIsScalarSpec lkCtorGetSpec p Q0 K m := by
  cases ns with
  | nil =>
    rw [LiveLpsIn, LkListRealizes] at hl; subst hl
    dsimp only [gList1, gPtr, gCall, lkIsScalarSpec]
    simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide,
      show isTaggedScalar 1#64 = true by decide, ↓reduceIte]; exact h0
  | cons a tl =>
    rcases hl with ⟨hp, tp, hc, ha, htl⟩
    refine gLive_cPtr hc (gf_liveCtor_get hinv hc 1 (by simp) tp rfl ?_)
    cases tl with
    | nil =>
      rw [LkListRealizes] at htl; subst htl; rw [ite_eq_left rfl]
      exact gf_liveCtor_get hinv hc 0 (by simp) hp rfl (h1 a hp rfl ha)
    | cons _ _ =>
      rcases htl with ⟨_, _, hct, _, _⟩
      have hne1 : tp ≠ 1#64 := fun h => by have := hct.2.1; rw [h] at this; cases this
      rw [ite_eq_right hne1]; exact h0

private theorem gLive_cU8Z_iu {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {b0 : UInt8} {iu : Bool} {tl : List UInt8}
    {Q0 K : Mem 64 → Prop} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs (b0 :: (if iu then 1 else 0) :: tl))
    (hoff : objs.length * 8 + 1 < 2 ^ 32) (h0 : Q0 m) (hK : iu = false → K m) :
    gU8Z lkCtorGetU8Spec p (BitVec.ofNat 32 (objs.length * 8 + 1)) Q0 K m := by
  refine gf_liveCtor_u8 hinv hc 1 (by simp) hoff ?_
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
  cases iu with
  | false => rw [ite_eq_left (by decide)]; exact hK rfl
  | true => rw [ite_eq_right (by decide)]; exact h0

private theorem gLive_cU8Z_iu0 {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {iu : Bool} {tl : List UInt8}
    {Q0 K : Mem 64 → Prop} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs ((if iu then 1 else 0) :: tl))
    (hoff : objs.length * 8 < 2 ^ 32) (h0 : Q0 m) (hK : iu = false → K m) :
    gU8Z lkCtorGetU8Spec p (BitVec.ofNat 32 (objs.length * 8)) Q0 K m := by
  refine gf_liveCtor_u8 hinv hc 0 (by simp) hoff ?_
  dsimp only [List.getElem_cons_zero]
  cases iu with
  | false => rw [ite_eq_left (by decide)]; exact hK rfl
  | true => rw [ite_eq_right (by decide)]; exact h0

private theorem gLive_cNz_s1 {rt p sz w0 w1 : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {nm : LkName} {F Q0 K : Mem 64 → Prop} {m : Mem 64}
    (hInv : v2HeapInv H R) (hnm : LiveNameIn H p nm)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (h0 : Q0 m)
    (hK : roNameIsStr1Pure (lkNameToRo nm) sz w0 w1 = true → K m) :
    gNz gfScNameIsStr1LiveSpec (p, sz, w0, w1, ()) Q0 K m :=
  ⟨rt, H, ext, R, nm, F, hInv, hnm, hm, by
    dsimp only; by_cases h : roNameIsStr1Pure (lkNameToRo nm) sz w0 w1 = true
    · rw [ite_eq_left h, ite_eq_right (by decide)]; exact hK h
    · rw [ite_eq_right h, ite_eq_left rfl]; exact h0⟩

private theorem gLive_cNz_s2 {rt p a b c d e : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {nm : LkName} {F Q0 K : Mem 64 → Prop} {m : Mem 64}
    (hInv : v2HeapInv H R) (hnm : LiveNameIn H p nm)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (h0 : Q0 m)
    (hK : roNameIsStr2Pure (lkNameToRo nm) a b c d e = true → K m) :
    gNz gfScNameIsStr2LiveSpec (p, a, b, c, d, e, ()) Q0 K m :=
  ⟨rt, H, ext, R, nm, F, hInv, hnm, hm, by
    dsimp only; by_cases h : roNameIsStr2Pure (lkNameToRo nm) a b c d e = true
    · rw [ite_eq_left h, ite_eq_right (by decide)]; exact hK h
    · rw [ite_eq_right h, ite_eq_left rfl]; exact h0⟩

private theorem gLive_cNz_par {rt pool lv un : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {lvV : LkLevel} {unV : LkName} {F Q0 K : Mem 64 → Prop} {m : Mem 64}
    (hInv : v2HeapInv H R) (hlv : LiveLevelIn H lv lvV) (hun : LiveNameIn H un unV)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (h0 : Q0 m)
    (hK : lvV = .param unV → K m) :
    gNz gfScLvlIsParamLiveSpec (pool, lv, un, ()) Q0 K m :=
  ⟨rt, H, ext, R, lvV, unV, F, hInv, hlv, hun, hm, by
    dsimp only; by_cases h : lvV = .param unV
    · rw [ite_eq_left h, ite_eq_right (by decide)]; exact hK h
    · rw [ite_eq_right h, ite_eq_left rfl]; exact h0⟩

private theorem gLive_cNz_bv {rt e idx : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {eV : LkExpr} {F Q0 K : Mem 64 → Prop} {m : Mem 64}
    (hInv : v2HeapInv H R) (he : LiveExprIn H e eV)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (h0 : Q0 m)
    (hK : eV = .bvar (roBvarIdx idx) → K m) :
    gNz gfScExprIsBvarLiveSpec (e, idx, ()) Q0 K m :=
  ⟨rt, H, ext, R, eV, F, hInv, he, hm, by
    dsimp only; by_cases h : eV = .bvar (roBvarIdx idx)
    · rw [ite_eq_left h, ite_eq_right (by decide)]; exact hK h
    · rw [ite_eq_right h, ite_eq_left rfl]; exact h0⟩

private theorem gLive_cNz_s0 {rt e : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {eV : LkExpr} {F Q0 K : Mem 64 → Prop} {m : Mem 64}
    (hInv : v2HeapInv H R) (he : LiveExprIn H e eV)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (h0 : Q0 m)
    (hK : eV = .sort .zero → K m) :
    gNz gfScExprIsSortZeroLiveSpec (e, ()) Q0 K m :=
  ⟨rt, H, ext, R, eV, F, hInv, he, hm, by
    dsimp only; by_cases h : eV = .sort .zero
    · rw [ite_eq_left h, ite_eq_right (by decide)]; exact hK h
    · rw [ite_eq_right h, ite_eq_left rfl]; exact h0⟩

private theorem gf_nmEqIff {nm : LkName} :
    roNameIsStr1Pure (lkNameToRo nm) 3#64 0x7145#64 0#64 = true ↔ nm = lkStrName1 "Eq" :=
  sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_eq

private theorem gf_nmEqReflIff {nm : LkName} :
    roNameIsStr2Pure (lkNameToRo nm) 3#64 0x7145#64 0#64 5#64 0x6C666572#64 = true ↔
      nm = lkStrName2 "Eq" "refl" :=
  sc_roNameIsStr2Pure_iff (by decide) (by decide) sc_pb_eq (by decide) (by decide) sc_pb_refl

private theorem gf_nmIffIff {nm : LkName} :
    roNameIsStr1Pure (lkNameToRo nm) 4#64 0x666649#64 0#64 = true ↔ nm = lkStrName1 "Iff" :=
  sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_iff

private theorem gf_nmIffIntroIff {nm : LkName} :
    roNameIsStr2Pure (lkNameToRo nm) 4#64 0x666649#64 0#64 6#64 0x6F72746E69#64 = true ↔
      nm = lkStrName2 "Iff" "intro" :=
  sc_roNameIsStr2Pure_iff (by decide) (by decide) sc_pb_iff (by decide) (by decide) sc_pb_intro

private theorem gf_nmNeIff {nm : LkName} :
    roNameIsStr1Pure (lkNameToRo nm) 9#64 0x7974706D656E6F4E#64 0#64 = true ↔
      nm = lkStrName1 "Nonempty" :=
  sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_nonempty

private theorem gf_nmNeIntroIff {nm : LkName} :
    roNameIsStr2Pure (lkNameToRo nm) 9#64 0x7974706D656E6F4E#64 0#64 6#64 0x6F72746E69#64 = true ↔
      nm = lkStrName2 "Nonempty" "intro" :=
  sc_roNameIsStr2Pure_iff (by decide) (by decide) sc_pb_nonempty (by decide) (by decide) sc_pb_intro

private def gfEqCpsCtor (pool envRaw reflNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  gFind lkSfEnvFindLocalSpec pool envRaw reflNm (fun ci =>
    gTag lkIsScalarSpec lkObjTagSpec ci 6#32 Q0 <|
    gGet lkCtorGetSpec ci 0#32 fun rcv =>
    gPtr lkIsScalarSpec rcv Q0 <|
    gU8Z lkCtorGetU8Spec rcv 40#32 Q0 <|
    gGet lkCtorGetSpec rcv 1#32 fun rind =>
    gNz gfScNameIsStr1LiveSpec (rind, 3#64, 0x7145#64, 0#64, ()) Q0 <|
    gGet lkCtorGetSpec rcv 2#32 fun rcidx =>
    if rcidx = 1#64 then
      gGet lkCtorGetSpec rcv 3#32 fun rnp =>
      if rnp = 5#64 then
        gGet lkCtorGetSpec rcv 4#32 fun rnf =>
        if rnf = 1#64 then
          gGet lkCtorGetSpec rcv 0#32 fun rcval =>
          gPtr lkIsScalarSpec rcval Q0 <|
          gGet lkCtorGetSpec rcval 0#32 fun rcnm =>
          gNz gfScNameIsStr2LiveSpec
            (rcnm, 3#64, 0x7145#64, 0#64, 5#64, 0x6C666572#64, ()) Q0 <|
          gGet lkCtorGetSpec rcval 1#32 fun rlps =>
          gList1 lkIsScalarSpec lkCtorGetSpec rlps Q0 fun ru =>
          gGet lkCtorGetSpec rcval 2#32 fun rty =>
          gTag lkIsScalarSpec lkObjTagSpec rty 7#32 Q0 <|
          gGet lkCtorGetSpec rty 1#32 fun rsu =>
          gTag lkIsScalarSpec lkObjTagSpec rsu 3#32 Q0 <|
          gGet lkCtorGetSpec rsu 0#32 fun rlv =>
          gNz gfScLvlIsParamLiveSpec (pool, rlv, ru, ()) Q0 <|
          gGet lkCtorGetSpec rty 2#32 fun rb1 =>
          gTag lkIsScalarSpec lkObjTagSpec rb1 7#32 Q0 <|
          gGet lkCtorGetSpec rb1 1#32 fun rd1 =>
          gNz gfScExprIsBvarLiveSpec (rd1, 0#64, ()) Q0 <|
          gGet lkCtorGetSpec rb1 2#32 fun rret =>
          gTag lkIsScalarSpec lkObjTagSpec rret 5#32 Q0 <|
          gGet lkCtorGetSpec rret 1#32 fun ra0 =>
          gNz gfScExprIsBvarLiveSpec (ra0, 0#64, ()) Q0 <|
          gGet lkCtorGetSpec rret 0#32 fun e2 =>
          gTag lkIsScalarSpec lkObjTagSpec e2 5#32 Q0 <|
          gGet lkCtorGetSpec e2 1#32 fun ra1 =>
          gNz gfScExprIsBvarLiveSpec (ra1, 0#64, ()) Q0 <|
          gGet lkCtorGetSpec e2 0#32 fun e1 =>
          gTag lkIsScalarSpec lkObjTagSpec e1 5#32 Q0 <|
          gGet lkCtorGetSpec e1 1#32 fun ra2 =>
          gNz gfScExprIsBvarLiveSpec (ra2, 1#64, ()) Q0 <|
          gGet lkCtorGetSpec e1 0#32 fun hd =>
          gCall gfScExprIsConst1LvlLiveSpec (pool, hd, 3#64, 0x7145#64, 1#32, ru, ()) Q
        else Q0
      else Q0
    else Q0) m

private def gfEqCpsInd (pool envRaw eqNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  gFind lkSfEnvFindLocalSpec pool envRaw eqNm (fun ci =>
    gTag lkIsScalarSpec lkObjTagSpec ci 5#32 Q0 (gGet lkCtorGetSpec ci 0#32 fun iv =>
      gPtr lkIsScalarSpec iv Q0 (gU8Z lkCtorGetU8Spec iv 49#32 Q0
        (gGet lkCtorGetSpec iv 1#32 fun np =>
          if np = 5#64 then gGet lkCtorGetSpec iv 2#32 fun ni =>
            if ni = 3#64 then gGet lkCtorGetSpec iv 3#32 fun all =>
              gList1 lkIsScalarSpec lkCtorGetSpec all Q0 fun a0 =>
                gNz gfScNameIsStr1LiveSpec (a0, 3#64, 0x7145#64, 0#64, ()) Q0
                  (gGet lkCtorGetSpec iv 4#32 fun ct =>
                    gList1 lkIsScalarSpec lkCtorGetSpec ct Q0 fun reflNm =>
                      gNz gfScNameIsStr2LiveSpec
                        (reflNm, 3#64, 0x7145#64, 0#64, 5#64, 0x6C666572#64, ()) Q0
                        (gGet lkCtorGetSpec iv 0#32 fun cv =>
                          gPtr lkIsScalarSpec cv Q0 (gGet lkCtorGetSpec cv 0#32 fun cvnm =>
                            gNz gfScNameIsStr1LiveSpec (cvnm, 3#64, 0x7145#64, 0#64, ()) Q0
                              (gGet lkCtorGetSpec cv 1#32 fun lps =>
                                gList1 lkIsScalarSpec lkCtorGetSpec lps Q0 fun uNm =>
                                  gGet lkCtorGetSpec cv 2#32 fun ty =>
                                    gTag lkIsScalarSpec lkObjTagSpec ty 7#32 Q0
                                      (gGet lkCtorGetSpec ty 1#32 fun su =>
                                        gTag lkIsScalarSpec lkObjTagSpec su 3#32 Q0
                                          (gGet lkCtorGetSpec su 0#32 fun lv =>
                                            gNz gfScLvlIsParamLiveSpec (pool, lv, uNm, ()) Q0
                                              (gGet lkCtorGetSpec ty 2#32 fun b1 =>
                                                gTag lkIsScalarSpec lkObjTagSpec b1 7#32 Q0
                                                  (gGet lkCtorGetSpec b1 1#32 fun d1 =>
                                                    gNz gfScExprIsBvarLiveSpec (d1, 0#64, ()) Q0
                                                      (gGet lkCtorGetSpec b1 2#32 fun b2 =>
                                                        gTag lkIsScalarSpec lkObjTagSpec b2 7#32 Q0
                                                          (gGet lkCtorGetSpec b2 1#32 fun d2 =>
                                                            gNz gfScExprIsBvarLiveSpec
                                                              (d2, 1#64, ()) Q0
                                                              (gGet lkCtorGetSpec b2 2#32 fun r0 =>
                                                                gNz gfScExprIsSortZeroLiveSpec
                                                                  (r0, ()) Q0
                                                                  (gfEqCpsCtor pool envRaw reflNm
                                                                    Q))))))))))))
            else Q0
          else Q0)))) m

private theorem gf_eq_cps_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" gfScNameIsStr1LiveSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" gfScNameIsStr2LiveSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" gfScLvlIsParamLiveSpec)
    (hBv : Γ.Has "lk_sc_expr_is_bvar" gfScExprIsBvarLiveSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" gfScExprIsSortZeroLiveSpec)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" gfScExprIsConst1LvlLiveSpec)
    {pool envRaw eqNm : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : gfEqCpsInd pool envRaw eqNm Q m) :
    Func.wp Γ lk_sf_v2_env_has_canon_eq.body (pool, envRaw, eqNm, ()) m Q X := by
  dsimp [lk_sf_v2_env_has_canon_eq]; unfold Func.wp lk_sf_v2_env_has_canon_eq_body
  unfold gfEqCpsInd at h; extract_lets at h
  gGetS hFind gf_mFind ci h; gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet iv h
  gPtrS hSc gf_mSc h; gU8S hU8 gf_mU8 h; gGetS hGet gf_mGet np h; gEqS h
  gGetS hGet gf_mGet ni h; gEqS h; gGetS hGet gf_mGet all h; gL1S hSc gf_mSc hGet gf_mGet a0 h
  gNzS hS1 gf_mS1 h; gGetS hGet gf_mGet ct h; gL1S hSc gf_mSc hGet gf_mGet reflNm h
  gNzS hS2 gf_mS2 h; gGetS hGet gf_mGet cv h; gPtrS hSc gf_mSc h; gGetS hGet gf_mGet cvnm h
  gNzS hS1 gf_mS1 h; gGetS hGet gf_mGet lps h; gL1S hSc gf_mSc hGet gf_mGet uNm h
  gGetS hGet gf_mGet ty h; gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet su h
  gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet lv h; gNzS hPar gf_mPar h
  gGetS hGet gf_mGet b1 h; gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet d1 h
  gNzS hBv gf_mBv h; gGetS hGet gf_mGet b2 h; gTagS hSc gf_mSc hTag gf_mTag h
  gGetS hGet gf_mGet d2 h; gNzS hBv gf_mBv h; gGetS hGet gf_mGet r0 h; gNzS hS0 gf_mS0 h
  unfold gfEqCpsCtor at h; extract_lets at h
  gGetS hFind gf_mFind rci h; gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet rcv h
  gPtrS hSc gf_mSc h; gU8S hU8 gf_mU8 h; gGetS hGet gf_mGet rind h; gNzS hS1 gf_mS1 h
  gGetS hGet gf_mGet rcidx h; gEqS h; gGetS hGet gf_mGet rnp h; gEqS h
  gGetS hGet gf_mGet rnf h; gEqS h; gGetS hGet gf_mGet rcval h; gPtrS hSc gf_mSc h
  gGetS hGet gf_mGet rcnm h; gNzS hS2 gf_mS2 h; gGetS hGet gf_mGet rlps h
  gL1S hSc gf_mSc hGet gf_mGet ru h; gGetS hGet gf_mGet rty h; gTagS hSc gf_mSc hTag gf_mTag h
  gGetS hGet gf_mGet rsu h; gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet rlv h
  gNzS hPar gf_mPar h; gGetS hGet gf_mGet rb1 h; gTagS hSc gf_mSc hTag gf_mTag h
  gGetS hGet gf_mGet rd1 h; gNzS hBv gf_mBv h; gGetS hGet gf_mGet rret h
  gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet ra0 h; gNzS hBv gf_mBv h
  gGetS hGet gf_mGet e2 h; gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet ra1 h
  gNzS hBv gf_mBv h; gGetS hGet gf_mGet e1 h; gTagS hSc gf_mSc hTag gf_mTag h
  gGetS hGet gf_mGet ra2 h; gNzS hBv gf_mBv h; gGetS hGet gf_mGet hd h; c0_hcall hC1
  exact gf_mC1 _ _ _ _ _ _ h fun ⟨r, ⟨⟩⟩ _ h => by c0_hsteps; exact h

private theorem gf_eqCpsCtor_sound {rt pool envRaw reflP : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R : Bag} {d : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hInv : v2HeapInv H (bagAdd d.bag R))
    (hRefl : LiveNameIn H reflP (lkStrName2 "Eq" "refl"))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m)
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → ∃ rcv, LkEnvHasEntry H d (lkStrName2 "Eq" "refl") (.ctorInfo rcv) ∧
        LkCtorIsCanonEqRefl rcv) → Q (r, ()) m) :
    gfEqCpsCtor pool envRaw reflP Q m := by
  have hZ : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl) (fun h => by cases h)
  have hmT : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) envRaw ⋆ F)) m :=
    by fperm hm
  have hinv := lkTwoZoneExt_to_liveHeapInv hmT hInv.1.2.2.2.2.2.1
  unfold gfEqCpsCtor; dsimp only [gFind, gCall]
  refine gf_find_local_sound hEnv hInv hRefl hm fun rci hrci => ?_
  rcases hrci with rfl | ⟨rciV, hRci, hRciE⟩; · exact hZ
  refine gLive_cTag_ci hinv hRci (by decide) hZ (fun h => by cases h)
    (fun _ rcv rvp hRciEq hCrci hRcv => ?_)
  subst hRciEq
  refine gf_liveCtor_get hinv hCrci 0 (by simp) rvp rfl ?_
  rcases rcv with ⟨⟨rcNm, rcLps, rcTy⟩, rind, rcidx, rnp, rnf, riu⟩
  rcases hRcv with ⟨cvp2, indp, cidxp, npp2, nfp, hCrcv, hCvR2, hIndR, hCidxR, hNpR2, hNfR⟩
  refine gLive_cPtr hCrcv (gLive_cU8Z_iu0 hinv hCrcv (by simp) hZ fun hRiu => ?_)
  refine gf_liveCtor_get hinv hCrcv 1 (by simp) indp rfl
    (gLive_cNz_s1 hInv hIndR hmT hZ fun hIndOk => ?_)
  have hIndEq := gf_nmEqIff.mp hIndOk
  refine gf_liveCtor_get hinv hCrcv 2 (by simp) cidxp rfl ?_; dsimp only
  refine gLive_eq64 hZ fun hCidx => ?_
  have hCidx0 : rcidx = 0 := gf_liveNat_eq_const hInv.1.1 hCidxR (by decide) hCidx
  refine gf_liveCtor_get hinv hCrcv 3 (by simp) npp2 rfl ?_; dsimp only
  refine gLive_eq64 hZ fun hRnp => ?_
  have hRnp2 : rnp = 2 := gf_liveNat_eq_const hInv.1.1 hNpR2 (by decide) hRnp
  refine gf_liveCtor_get hinv hCrcv 4 (by simp) nfp rfl ?_; dsimp only
  refine gLive_eq64 hZ fun hRnf => ?_
  have hRnf0 : rnf = 0 := gf_liveNat_eq_const hInv.1.1 hNfR (by decide) hRnf
  refine gf_liveCtor_get hinv hCrcv 0 (by simp) cvp2 rfl ?_
  rcases hCvR2 with ⟨nmp2, lpp2, typ2, hCcv2, hNmR2, hLpR2, hTyR2⟩
  refine gLive_cPtr hCcv2 (gf_liveCtor_get hinv hCcv2 0 (by simp) nmp2 rfl
    (gLive_cNz_s2 hInv hNmR2 hmT hZ fun hRcNmOk => ?_))
  have hRcNmEq := gf_nmEqReflIff.mp hRcNmOk
  refine gf_liveCtor_get hinv hCcv2 1 (by simp) lpp2 rfl
    (gLive_cList1 hinv hLpR2 hZ fun ru rup hRLps hru => ?_)
  refine gf_liveCtor_get hinv hCcv2 2 (by simp) typ2 rfl ?_
  refine gLive_cTag_expr hinv hTyR2 (by decide) hZ
    (fun _ rn0 rd0 rb1 rbi0 _ rd0p rb1p hRTyEq hCrt0 hrd0 hrb1 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCrt0 1 (by simp) rd0p rfl ?_
  refine gLive_cTag_expr hinv hrd0 (by decide) hZ (fun h => by cases h)
    (fun _ rlv rlvp hRD0Eq hCrlv hrlv => ?_) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCrlv 0 (by simp) rlvp rfl
    (gLive_cNz_par hInv hrlv hru hmT hZ fun hRLvEq => ?_)
  refine gf_liveCtor_get hinv hCrt0 2 (by simp) rb1p rfl ?_
  refine gLive_cTag_expr hinv hrb1 (by decide) hZ
    (fun _ rn1 rd1 rret rbi1 _ rd1p rretp hRB1Eq hCrb1 hrd1 hrret => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCrb1 1 (by simp) rd1p rfl
    (gLive_cNz_bv hInv hrd1 hmT hZ fun hRD1Eq => ?_)
  refine gf_liveCtor_get hinv hCrb1 2 (by simp) rretp rfl ?_
  refine gLive_cTag_expr hinv hrret (by decide) hZ (fun h => by cases h) (fun h => by cases h)
    (fun _ e2 a0 e2p a0p hRRetEq hCrr he2 ha0 => ?_) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCrr 1 (by simp) a0p rfl
    (gLive_cNz_bv hInv ha0 hmT hZ fun hA0Eq => ?_)
  refine gf_liveCtor_get hinv hCrr 0 (by simp) e2p rfl ?_
  refine gLive_cTag_expr hinv he2 (by decide) hZ (fun h => by cases h) (fun h => by cases h)
    (fun _ e1 a1 e1p a1p hE2Eq hCe2 he1 ha1 => ?_) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCe2 1 (by simp) a1p rfl
    (gLive_cNz_bv hInv ha1 hmT hZ fun hA1Eq => ?_)
  refine gf_liveCtor_get hinv hCe2 0 (by simp) e1p rfl ?_
  refine gLive_cTag_expr hinv he1 (by decide) hZ (fun h => by cases h) (fun h => by cases h)
    (fun _ hd a2 hdp a2p hE1Eq hCe1 hhd ha2 => ?_) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCe1 1 (by simp) a2p rfl
    (gLive_cNz_bv hInv ha2 hmT hZ fun hA2Eq => ?_)
  refine gf_liveCtor_get hinv hCe1 0 (by simp) hdp rfl ?_
  refine ⟨rfl, rt, H, ext, bagAdd d.bag R, hd, ru, d.mem (H, ext) envRaw ⋆ F, hInv, hhd, hru, hmT,
    fun r hr hiff => hQ r hr fun hr1 => ?_⟩
  obtain ⟨hNm', lv', hHdEq, hhNm, hLv'⟩ := hiff.mp hr1
  have hNmEq := gf_nmEqIff.mp hhNm
  refine ⟨_, hRciE, hRiu, hIndEq, hCidx0, hRnp2, hRnf0, hRcNmEq,
    ru, rn0, rn1, rbi0, rbi1, hRLps, ?_⟩
  rw [hRTyEq, hRD0Eq, hRLvEq, hRB1Eq, hRD1Eq, hRRetEq, hA0Eq, hE2Eq, hA1Eq, hE1Eq, hA2Eq, hHdEq,
    hNmEq, hLv']; rfl

public theorem gf_env_has_canon_eq_sound_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" gfScNameIsStr1LiveSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" gfScNameIsStr2LiveSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" gfScLvlIsParamLiveSpec)
    (hBv : Γ.Has "lk_sc_expr_is_bvar" gfScExprIsBvarLiveSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" gfScExprIsSortZeroLiveSpec)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" gfScExprIsConst1LvlLiveSpec) :
    ∀ xs m Q X, gfEnvHasCanonEqSoundSpec xs m Q X →
      Func.wp Γ lk_sf_v2_env_has_canon_eq.body xs m Q X := by
  rintro ⟨pool, envRaw, eqNm, ⟨⟩⟩ m Q X ⟨rt, H, ext, R, d, nm, F, hEnv, hInv, hNm, hm, hQ⟩
  refine gf_eq_cps_wp Γ hFind hSc hTag hGet hU8 hS1 hS2 hPar hBv hS0 hC1 ?_
  have hZ : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl) (fun h => by cases h)
  have hmT : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) envRaw ⋆ F)) m :=
    by fperm hm
  have hinv := lkTwoZoneExt_to_liveHeapInv hmT hInv.1.2.2.2.2.2.1
  unfold gfEqCpsInd; dsimp only [gFind, gCall]
  refine gf_find_local_sound hEnv hInv hNm hm fun ci hci => ?_
  rcases hci with rfl | ⟨ciV, hCi, hCiE⟩; · exact hZ
  refine gLive_cTag_ci hinv hCi (by decide) hZ (fun _ iv vp hCiEq hCci hIv => ?_)
    (fun h => by cases h)
  subst hCiEq
  refine gf_liveCtor_get hinv hCci 0 (by simp) vp rfl ?_
  rcases iv with ⟨⟨cvNm, cvLps, cvTy⟩, np, ni, all, ct, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩
  rcases hIv with ⟨_, cvp, npp, nip, allp, ctp, nnp, hCiv, hCvR, hNpR, hNiR, hAllR, hCtR, _⟩
  refine gLive_cPtr hCiv (gLive_cU8Z_iu hinv hCiv (by simp) hZ fun hIu => ?_)
  refine gf_liveCtor_get hinv hCiv 1 (by simp) npp rfl ?_; dsimp only
  refine gLive_eq64 hZ fun hNp => ?_
  have hNp2 : np = 2 := gf_liveNat_eq_const hInv.1.1 hNpR (by decide) hNp
  refine gf_liveCtor_get hinv hCiv 2 (by simp) nip rfl ?_; dsimp only
  refine gLive_eq64 hZ fun hNi => ?_
  have hNi1 : ni = 1 := gf_liveNat_eq_const hInv.1.1 hNiR (by decide) hNi
  refine gf_liveCtor_get hinv hCiv 3 (by simp) allp rfl ?_
  refine gLive_cList1 hinv hAllR hZ fun a0 a0p hAll ha0 =>
    gLive_cNz_s1 hInv ha0 hmT hZ fun ha0Ok => ?_
  have ha0Eq := gf_nmEqIff.mp ha0Ok
  refine gf_liveCtor_get hinv hCiv 4 (by simp) ctp rfl ?_
  refine gLive_cList1 hinv hCtR hZ fun rn rnp hCt hrn =>
    gLive_cNz_s2 hInv hrn hmT hZ fun hrnOk => ?_
  have hrnEq := gf_nmEqReflIff.mp hrnOk
  refine gf_liveCtor_get hinv hCiv 0 (by simp) cvp rfl ?_
  rcases hCvR with ⟨nmp, lpp, typ, hCcv, hNmR, hLpR, hTyR⟩
  refine gLive_cPtr hCcv (gf_liveCtor_get hinv hCcv 0 (by simp) nmp rfl
    (gLive_cNz_s1 hInv hNmR hmT hZ fun hcvNmOk => ?_))
  have hcvNmEq := gf_nmEqIff.mp hcvNmOk
  refine gf_liveCtor_get hinv hCcv 1 (by simp) lpp rfl
    (gLive_cList1 hinv hLpR hZ fun u up hLps hu => ?_)
  refine gf_liveCtor_get hinv hCcv 2 (by simp) typ rfl ?_
  refine gLive_cTag_expr hinv hTyR (by decide) hZ
    (fun _ n0 d0 b1 bi0 _ d0p b1p hTyEq hCt0 hd0 hb1 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCt0 1 (by simp) d0p rfl ?_
  refine gLive_cTag_expr hinv hd0 (by decide) hZ (fun h => by cases h)
    (fun _ lv lvp hD0Eq hClv hlv => ?_) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hClv 0 (by simp) lvp rfl
    (gLive_cNz_par hInv hlv hu hmT hZ fun hLvEq => ?_)
  refine gf_liveCtor_get hinv hCt0 2 (by simp) b1p rfl ?_
  refine gLive_cTag_expr hinv hb1 (by decide) hZ
    (fun _ n1 d1 b2 bi1 _ d1p b2p hB1Eq hCb1 hd1 hb2 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCb1 1 (by simp) d1p rfl
    (gLive_cNz_bv hInv hd1 hmT hZ fun hD1Eq => ?_)
  refine gf_liveCtor_get hinv hCb1 2 (by simp) b2p rfl ?_
  refine gLive_cTag_expr hinv hb2 (by decide) hZ
    (fun _ n2 d2 r0 bi2 _ d2p r0p hB2Eq hCb2 hd2 hr0 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCb2 1 (by simp) d2p rfl
    (gLive_cNz_bv hInv hd2 hmT hZ fun hD2Eq => ?_)
  refine gf_liveCtor_get hinv hCb2 2 (by simp) r0p rfl
    (gLive_cNz_s0 hInv hr0 hmT hZ fun hR0Eq => ?_)
  have hEqNmEq : nm = lkStrName1 "Eq" := by
    obtain ⟨_, _, _, _, _, hcin⟩ := hCiE
    dsimp [LkConstInfo.name, LkConstInfo.toConstantVal] at hcin; rw [← hcin, hcvNmEq]
  have hInd : ∃ iv, LkEnvHasEntry H d (lkStrName1 "Eq") (.inductInfo iv) ∧
      LkInductIsCanonEq iv :=
    ⟨_, hEqNmEq ▸ hCiE, hIu, hNp2, hNi1, by rw [hAll, ha0Eq], by rw [hCt, hrnEq], hcvNmEq,
      u, n0, n1, n2, bi0, bi1, bi2, hLps,
      (by simp only [hTyEq, hD0Eq, hLvEq, hB1Eq, hD1Eq, hB2Eq, hD2Eq, hR0Eq]; rfl)⟩
  exact gf_eqCpsCtor_sound hEnv hInv (hrnEq ▸ hrn) hm fun r hr hc =>
    hQ r hr fun hr1 => ⟨hEqNmEq, hInd, hc hr1⟩

private def gfIffCpsCtor (pool envRaw inNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  let kRet (ret : BitVec 64) : Mem 64 → Prop :=
    gTag lkIsScalarSpec lkObjTagSpec ret 5#32 Q0 <|
    gGet lkCtorGetSpec ret 1#32 fun ra0 =>
    gNz gfScExprIsBvarLiveSpec (ra0, 2#64, ()) Q0 <|
    gGet lkCtorGetSpec ret 0#32 fun e1 =>
    gTag lkIsScalarSpec lkObjTagSpec e1 5#32 Q0 <|
    gGet lkCtorGetSpec e1 1#32 fun ra1 =>
    gNz gfScExprIsBvarLiveSpec (ra1, 3#64, ()) Q0 <|
    gGet lkCtorGetSpec e1 0#32 fun hd =>
    gTag lkIsScalarSpec lkObjTagSpec hd 4#32 Q0 <|
    gGet lkCtorGetSpec hd 1#32 fun hus =>
    if hus = 1#64 then
      gGet lkCtorGetSpec hd 0#32 fun hnm =>
      gCall gfScNameIsStr1LiveSpec (hnm, 4#64, 0x666649#64, 0#64, ()) Q
    else Q0
  gFind lkSfEnvFindLocalSpec pool envRaw inNm (fun ci =>
    gTag lkIsScalarSpec lkObjTagSpec ci 6#32 Q0 <|
    gGet lkCtorGetSpec ci 0#32 fun icv =>
    gPtr lkIsScalarSpec icv Q0 <|
    gU8Z lkCtorGetU8Spec icv 40#32 Q0 <|
    gGet lkCtorGetSpec icv 1#32 fun iind =>
    gNz gfScNameIsStr1LiveSpec (iind, 4#64, 0x666649#64, 0#64, ()) Q0 <|
    gGet lkCtorGetSpec icv 2#32 fun icidx =>
    if icidx = 1#64 then
      gGet lkCtorGetSpec icv 3#32 fun inp =>
      if inp = 5#64 then
        gGet lkCtorGetSpec icv 4#32 fun inf =>
        if inf = 5#64 then
          gGet lkCtorGetSpec icv 0#32 fun icval =>
          gPtr lkIsScalarSpec icval Q0 <|
          gGet lkCtorGetSpec icval 0#32 fun icnm =>
          gNz gfScNameIsStr2LiveSpec
            (icnm, 4#64, 0x666649#64, 0#64, 6#64, 0x6F72746E69#64, ()) Q0 <|
          gGet lkCtorGetSpec icval 1#32 fun ilps =>
          if ilps = 1#64 then
            gGet lkCtorGetSpec icval 2#32 fun rty =>
            gTag lkIsScalarSpec lkObjTagSpec rty 7#32 Q0 <|
            gGet lkCtorGetSpec rty 1#32 fun rd0 =>
            gNz gfScExprIsSortZeroLiveSpec (rd0, ()) Q0 <|
            gGet lkCtorGetSpec rty 2#32 fun rb1 =>
            gTag lkIsScalarSpec lkObjTagSpec rb1 7#32 Q0 <|
            gGet lkCtorGetSpec rb1 1#32 fun rd1 =>
            gNz gfScExprIsSortZeroLiveSpec (rd1, ()) Q0 <|
            gGet lkCtorGetSpec rb1 2#32 fun rb2 =>
            gTag lkIsScalarSpec lkObjTagSpec rb2 7#32 Q0 <|
            gGet lkCtorGetSpec rb2 1#32 fun dmp =>
            gTag lkIsScalarSpec lkObjTagSpec dmp 7#32 Q0 <|
            gGet lkCtorGetSpec dmp 1#32 fun mp1 =>
            gNz gfScExprIsBvarLiveSpec (mp1, 1#64, ()) Q0 <|
            gGet lkCtorGetSpec dmp 2#32 fun mp2 =>
            gNz gfScExprIsBvarLiveSpec (mp2, 1#64, ()) Q0 <|
            gGet lkCtorGetSpec rb2 2#32 fun rb3 =>
            gTag lkIsScalarSpec lkObjTagSpec rb3 7#32 Q0 <|
            gGet lkCtorGetSpec rb3 1#32 fun dmpr =>
            gTag lkIsScalarSpec lkObjTagSpec dmpr 7#32 Q0 <|
            gGet lkCtorGetSpec dmpr 1#32 fun mpr1 =>
            gNz gfScExprIsBvarLiveSpec (mpr1, 1#64, ()) Q0 <|
            gGet lkCtorGetSpec dmpr 2#32 fun mpr2 =>
            gNz gfScExprIsBvarLiveSpec (mpr2, 3#64, ()) Q0 <|
            gGet lkCtorGetSpec rb3 2#32 kRet
          else Q0
        else Q0
      else Q0
    else Q0) m

private def gfIffCpsInd (pool envRaw iffNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  gFind lkSfEnvFindLocalSpec pool envRaw iffNm (fun ci =>
    gTag lkIsScalarSpec lkObjTagSpec ci 5#32 Q0 (gGet lkCtorGetSpec ci 0#32 fun iv =>
      gPtr lkIsScalarSpec iv Q0 (gU8Z lkCtorGetU8Spec iv 49#32 Q0
        (gGet lkCtorGetSpec iv 1#32 fun np =>
          if np = 5#64 then gGet lkCtorGetSpec iv 2#32 fun ni =>
            if ni = 1#64 then gGet lkCtorGetSpec iv 3#32 fun all =>
              gList1 lkIsScalarSpec lkCtorGetSpec all Q0 fun a0 =>
                gNz gfScNameIsStr1LiveSpec (a0, 4#64, 0x666649#64, 0#64, ()) Q0
                  (gGet lkCtorGetSpec iv 4#32 fun ct =>
                    gList1 lkIsScalarSpec lkCtorGetSpec ct Q0 fun inNm =>
                      gNz gfScNameIsStr2LiveSpec
                        (inNm, 4#64, 0x666649#64, 0#64, 6#64, 0x6F72746E69#64, ()) Q0
                        (gGet lkCtorGetSpec iv 0#32 fun cv =>
                          gPtr lkIsScalarSpec cv Q0 (gGet lkCtorGetSpec cv 0#32 fun cvnm =>
                            gNz gfScNameIsStr1LiveSpec (cvnm, 4#64, 0x666649#64, 0#64, ()) Q0
                              (gGet lkCtorGetSpec cv 1#32 fun lps =>
                                if lps = 1#64 then gGet lkCtorGetSpec cv 2#32 fun ty =>
                                  gTag lkIsScalarSpec lkObjTagSpec ty 7#32 Q0
                                    (gGet lkCtorGetSpec ty 1#32 fun d0 =>
                                      gNz gfScExprIsSortZeroLiveSpec (d0, ()) Q0
                                        (gGet lkCtorGetSpec ty 2#32 fun b1 =>
                                          gTag lkIsScalarSpec lkObjTagSpec b1 7#32 Q0
                                            (gGet lkCtorGetSpec b1 1#32 fun d1 =>
                                              gNz gfScExprIsSortZeroLiveSpec (d1, ()) Q0
                                                (gGet lkCtorGetSpec b1 2#32 fun r0 =>
                                                  gNz gfScExprIsSortZeroLiveSpec (r0, ()) Q0
                                                    (gfIffCpsCtor pool envRaw inNm Q)))))
                                else Q0))))
            else Q0
          else Q0)))) m

private theorem gf_iff_cps_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" gfScNameIsStr1LiveSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" gfScNameIsStr2LiveSpec)
    (hBv : Γ.Has "lk_sc_expr_is_bvar" gfScExprIsBvarLiveSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" gfScExprIsSortZeroLiveSpec)
    {pool envRaw iffNm : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : gfIffCpsInd pool envRaw iffNm Q m) :
    Func.wp Γ lk_sf_v2_env_has_canon_iff.body (pool, envRaw, iffNm, ()) m Q X := by
  dsimp [lk_sf_v2_env_has_canon_iff]; unfold Func.wp lk_sf_v2_env_has_canon_iff_body
  unfold gfIffCpsInd at h; extract_lets at h
  gGetS hFind gf_mFind ci h; gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet iv h
  gPtrS hSc gf_mSc h; gU8S hU8 gf_mU8 h; gGetS hGet gf_mGet np h; gEqS h
  gGetS hGet gf_mGet ni h; gEqS h; gGetS hGet gf_mGet all h; gL1S hSc gf_mSc hGet gf_mGet a0 h
  gNzS hS1 gf_mS1 h; gGetS hGet gf_mGet ct h; gL1S hSc gf_mSc hGet gf_mGet inNm h; gNzS hS2 gf_mS2 h
  gGetS hGet gf_mGet cv h; gPtrS hSc gf_mSc h; gGetS hGet gf_mGet cvnm h; gNzS hS1 gf_mS1 h
  gGetS hGet gf_mGet lps h; gEqS h; gGetS hGet gf_mGet ty h; gTagS hSc gf_mSc hTag gf_mTag h
  gGetS hGet gf_mGet d0 h; gNzS hS0 gf_mS0 h; gGetS hGet gf_mGet b1 h
  gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet d1 h; gNzS hS0 gf_mS0 h
  gGetS hGet gf_mGet r0 h; gNzS hS0 gf_mS0 h
  unfold gfIffCpsCtor at h; extract_lets at h
  gGetS hFind gf_mFind ici h; gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet icv h
  gPtrS hSc gf_mSc h; gU8S hU8 gf_mU8 h; gGetS hGet gf_mGet iind h; gNzS hS1 gf_mS1 h
  gGetS hGet gf_mGet icidx h; gEqS h; gGetS hGet gf_mGet inp h; gEqS h
  gGetS hGet gf_mGet inf h; gEqS h; gGetS hGet gf_mGet icval h; gPtrS hSc gf_mSc h
  gGetS hGet gf_mGet icnm h; gNzS hS2 gf_mS2 h; gGetS hGet gf_mGet ilps h; gEqS h
  gGetS hGet gf_mGet rty h; gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet rd0 h
  gNzS hS0 gf_mS0 h; gGetS hGet gf_mGet rb1 h; gTagS hSc gf_mSc hTag gf_mTag h
  gGetS hGet gf_mGet rd1 h; gNzS hS0 gf_mS0 h; gGetS hGet gf_mGet rb2 h
  gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet dmp h; gTagS hSc gf_mSc hTag gf_mTag h
  gGetS hGet gf_mGet mp1 h; gNzS hBv gf_mBv h; gGetS hGet gf_mGet mp2 h; gNzS hBv gf_mBv h
  gGetS hGet gf_mGet rb3 h; gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet dmpr h
  gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet mpr1 h; gNzS hBv gf_mBv h
  gGetS hGet gf_mGet mpr2 h; gNzS hBv gf_mBv h; gGetS hGet gf_mGet ret h
  gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet ra0 h; gNzS hBv gf_mBv h
  gGetS hGet gf_mGet e1 h; gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet ra1 h
  gNzS hBv gf_mBv h; gGetS hGet gf_mGet hd h; gTagS hSc gf_mSc hTag gf_mTag h
  gGetS hGet gf_mGet hus h; gEqS h; gGetS hGet gf_mGet hnm h; c0_hcall hS1
  exact gf_mS1 _ _ _ _ _ _ h fun ⟨r, ⟨⟩⟩ _ h => by c0_hsteps; exact h

private theorem gf_iffCpsCtor_sound {rt pool envRaw inP : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R : Bag} {d : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hInv : v2HeapInv H (bagAdd d.bag R))
    (hIn : LiveNameIn H inP (lkStrName2 "Iff" "intro"))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m)
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → ∃ icv, LkEnvHasEntry H d (lkStrName2 "Iff" "intro") (.ctorInfo icv) ∧
        LkCtorIsCanonIffIntro icv) → Q (r, ()) m) :
    gfIffCpsCtor pool envRaw inP Q m := by
  have hZ : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl) (fun h => by cases h)
  have hmT : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) envRaw ⋆ F)) m :=
    by fperm hm
  have hinv := lkTwoZoneExt_to_liveHeapInv hmT hInv.1.2.2.2.2.2.1
  unfold gfIffCpsCtor; dsimp only [gFind, gCall]
  refine gf_find_local_sound hEnv hInv hIn hm fun ici hici => ?_
  rcases hici with rfl | ⟨iciV, hIci, hIciE⟩; · exact hZ
  refine gLive_cTag_ci hinv hIci (by decide) hZ (fun h => by cases h)
    (fun _ icv ivp hIciEq hCici hIcv => ?_)
  subst hIciEq
  refine gf_liveCtor_get hinv hCici 0 (by simp) ivp rfl ?_
  rcases icv with ⟨⟨icNm, icLps, icTy⟩, iind, icidx, inp, inf, iiu⟩
  rcases hIcv with ⟨cvp2, indp, cidxp, npp2, nfp, hCicv, hCvR2, hIndR, hCidxR, hNpR2, hNfR⟩
  refine gLive_cPtr hCicv (gLive_cU8Z_iu0 hinv hCicv (by simp) hZ fun hIiu => ?_)
  refine gf_liveCtor_get hinv hCicv 1 (by simp) indp rfl
    (gLive_cNz_s1 hInv hIndR hmT hZ fun hIndOk => ?_)
  have hIndEq := gf_nmIffIff.mp hIndOk
  refine gf_liveCtor_get hinv hCicv 2 (by simp) cidxp rfl ?_; dsimp only
  refine gLive_eq64 hZ fun hCidx => ?_
  have hCidx0 : icidx = 0 := gf_liveNat_eq_const hInv.1.1 hCidxR (by decide) hCidx
  refine gf_liveCtor_get hinv hCicv 3 (by simp) npp2 rfl ?_; dsimp only
  refine gLive_eq64 hZ fun hInp => ?_
  have hInp2 : inp = 2 := gf_liveNat_eq_const hInv.1.1 hNpR2 (by decide) hInp
  refine gf_liveCtor_get hinv hCicv 4 (by simp) nfp rfl ?_; dsimp only
  refine gLive_eq64 hZ fun hInf => ?_
  have hInf2 : inf = 2 := gf_liveNat_eq_const hInv.1.1 hNfR (by decide) hInf
  refine gf_liveCtor_get hinv hCicv 0 (by simp) cvp2 rfl ?_
  rcases hCvR2 with ⟨nmp2, lpp2, typ2, hCcv2, hNmR2, hLpR2, hTyR2⟩
  refine gLive_cPtr hCcv2 (gf_liveCtor_get hinv hCcv2 0 (by simp) nmp2 rfl
    (gLive_cNz_s2 hInv hNmR2 hmT hZ fun hIcNmOk => ?_))
  have hIcNmEq := gf_nmIffIntroIff.mp hIcNmOk
  refine gf_liveCtor_get hinv hCcv2 1 (by simp) lpp2 rfl ?_; dsimp only
  refine gLive_eq64 hZ fun hILpp1 => ?_
  have hILpsNil : icLps = [] := by
    cases icLps with | nil => rfl | cons _ _ =>
      rcases hLpR2 with ⟨_, _, hC, _⟩; have := hC.2.1; rw [hILpp1] at this; cases this
  refine gf_liveCtor_get hinv hCcv2 2 (by simp) typ2 rfl ?_
  refine gLive_cTag_expr hinv hTyR2 (by decide) hZ
    (fun _ rn0 rd0 rb1 rbi0 _ rd0p rb1p hRTyEq hCrt0 hrd0 hrb1 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCrt0 1 (by simp) rd0p rfl
    (gLive_cNz_s0 hInv hrd0 hmT hZ fun hRD0Eq => ?_)
  refine gf_liveCtor_get hinv hCrt0 2 (by simp) rb1p rfl ?_
  refine gLive_cTag_expr hinv hrb1 (by decide) hZ
    (fun _ rn1 rd1 rb2 rbi1 _ rd1p rb2p hRB1Eq hCrb1 hrd1 hrb2 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCrb1 1 (by simp) rd1p rfl
    (gLive_cNz_s0 hInv hrd1 hmT hZ fun hRD1Eq => ?_)
  refine gf_liveCtor_get hinv hCrb1 2 (by simp) rb2p rfl ?_
  refine gLive_cTag_expr hinv hrb2 (by decide) hZ
    (fun _ rn2 dmp rb3 rbi2 _ dmpp rb3p hRB2Eq hCrb2 hdmp hrb3 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCrb2 1 (by simp) dmpp rfl ?_
  refine gLive_cTag_expr hinv hdmp (by decide) hZ
    (fun _ rn2a mp1 mp2 rbi2a _ mp1p mp2p hDmpEq hCmp hmp1 hmp2 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCmp 1 (by simp) mp1p rfl
    (gLive_cNz_bv hInv hmp1 hmT hZ fun hMp1Eq => ?_)
  refine gf_liveCtor_get hinv hCmp 2 (by simp) mp2p rfl
    (gLive_cNz_bv hInv hmp2 hmT hZ fun hMp2Eq => ?_)
  refine gf_liveCtor_get hinv hCrb2 2 (by simp) rb3p rfl ?_
  refine gLive_cTag_expr hinv hrb3 (by decide) hZ
    (fun _ rn3 dmpr ret rbi3 _ dmprp retp hRB3Eq hCrb3 hdmpr hret => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCrb3 1 (by simp) dmprp rfl ?_
  refine gLive_cTag_expr hinv hdmpr (by decide) hZ
    (fun _ rn3a mpr1 mpr2 rbi3a _ mpr1p mpr2p hDmprEq hCmpr hmpr1 hmpr2 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCmpr 1 (by simp) mpr1p rfl
    (gLive_cNz_bv hInv hmpr1 hmT hZ fun hMpr1Eq => ?_)
  refine gf_liveCtor_get hinv hCmpr 2 (by simp) mpr2p rfl
    (gLive_cNz_bv hInv hmpr2 hmT hZ fun hMpr2Eq => ?_)
  refine gf_liveCtor_get hinv hCrb3 2 (by simp) retp rfl ?_
  refine gLive_cTag_expr hinv hret (by decide) hZ (fun h => by cases h) (fun h => by cases h)
    (fun _ e1 ra0 e1p ra0p hRetEq hCret he1 hra0 => ?_) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCret 1 (by simp) ra0p rfl
    (gLive_cNz_bv hInv hra0 hmT hZ fun hRa0Eq => ?_)
  refine gf_liveCtor_get hinv hCret 0 (by simp) e1p rfl ?_
  refine gLive_cTag_expr hinv he1 (by decide) hZ (fun h => by cases h) (fun h => by cases h)
    (fun _ hd ra1 hdp ra1p hE1Eq hCe1 hhd hra1 => ?_) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCe1 1 (by simp) ra1p rfl
    (gLive_cNz_bv hInv hra1 hmT hZ fun hRa1Eq => ?_)
  refine gf_liveCtor_get hinv hCe1 0 (by simp) hdp rfl ?_
  refine gLive_cTag_expr hinv hhd (by decide) hZ (fun h => by cases h) (fun h => by cases h)
    (fun h => by cases h) (fun _ hnm hus hnmp husp hHdEq hChd hhnm hHusR => ?_)
  refine gf_liveCtor_get hinv hChd 1 (by simp) husp rfl ?_; dsimp only
  refine gLive_eq64 hZ fun hHusp1 => ?_
  have hHusNil : hus = [] := by
    cases hus with | nil => rfl | cons _ _ =>
      rcases hHusR with ⟨_, _, hC, _⟩; have := hC.2.1; rw [hHusp1] at this; cases this
  refine gf_liveCtor_get hinv hChd 0 (by simp) hnmp rfl ?_
  refine ⟨rt, H, ext, bagAdd d.bag R, hnm, d.mem (H, ext) envRaw ⋆ F, hInv, hhnm, hmT, ?_⟩
  by_cases hHnmOk : roNameIsStr1Pure (lkNameToRo hnm) 4#64 0x666649#64 0#64 = true
  · rw [ite_eq_left hHnmOk]
    have hHnmEq := gf_nmIffIff.mp hHnmOk
    exact hQ 1#32 (Or.inr rfl) fun _ => ⟨_, hIciE, hIiu, hIndEq, hCidx0, hInp2,
      hInf2, hIcNmEq, hILpsNil, rn0, rn1, rn2, rn2a, rn3, rn3a, rbi0, rbi1, rbi2, rbi2a, rbi3,
      rbi3a, by rw [hRTyEq, hRD0Eq, hRB1Eq, hRD1Eq, hRB2Eq, hDmpEq, hMp1Eq, hMp2Eq, hRB3Eq,
        hDmprEq, hMpr1Eq, hMpr2Eq, hRetEq, hRa0Eq, hE1Eq, hRa1Eq, hHdEq, hHnmEq, hHusNil]; rfl⟩
  · rw [ite_eq_right hHnmOk]; exact hZ

public theorem gf_env_has_canon_iff_sound_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" gfScNameIsStr1LiveSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" gfScNameIsStr2LiveSpec)
    (hBv : Γ.Has "lk_sc_expr_is_bvar" gfScExprIsBvarLiveSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" gfScExprIsSortZeroLiveSpec) :
    ∀ xs m Q X, gfEnvHasCanonIffSoundSpec xs m Q X →
      Func.wp Γ lk_sf_v2_env_has_canon_iff.body xs m Q X := by
  rintro ⟨pool, envRaw, iffNm, ⟨⟩⟩ m Q X ⟨rt, H, ext, R, d, nm, F, hEnv, hInv, hNm, hm, hQ⟩
  refine gf_iff_cps_wp Γ hFind hSc hTag hGet hU8 hS1 hS2 hBv hS0 ?_
  have hZ : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl) (fun h => by cases h)
  have hmT : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) envRaw ⋆ F)) m :=
    by fperm hm
  have hinv := lkTwoZoneExt_to_liveHeapInv hmT hInv.1.2.2.2.2.2.1
  unfold gfIffCpsInd; dsimp only [gFind, gCall]
  refine gf_find_local_sound hEnv hInv hNm hm fun ci hci => ?_
  rcases hci with rfl | ⟨ciV, hCi, hCiE⟩; · exact hZ
  refine gLive_cTag_ci hinv hCi (by decide) hZ (fun _ iv vp hCiEq hCci hIv => ?_)
    (fun h => by cases h)
  subst hCiEq
  refine gf_liveCtor_get hinv hCci 0 (by simp) vp rfl ?_
  rcases iv with ⟨⟨cvNm, cvLps, cvTy⟩, np, ni, all, ct, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩
  rcases hIv with ⟨_, cvp, npp, nip, allp, ctp, nnp, hCiv, hCvR, hNpR, hNiR, hAllR, hCtR, _⟩
  refine gLive_cPtr hCiv (gLive_cU8Z_iu hinv hCiv (by simp) hZ fun hIu => ?_)
  refine gf_liveCtor_get hinv hCiv 1 (by simp) npp rfl ?_; dsimp only
  refine gLive_eq64 hZ fun hNp => ?_
  have hNp2 : np = 2 := gf_liveNat_eq_const hInv.1.1 hNpR (by decide) hNp
  refine gf_liveCtor_get hinv hCiv 2 (by simp) nip rfl ?_; dsimp only
  refine gLive_eq64 hZ fun hNi => ?_
  have hNi0 : ni = 0 := gf_liveNat_eq_const hInv.1.1 hNiR (by decide) hNi
  refine gf_liveCtor_get hinv hCiv 3 (by simp) allp rfl ?_
  refine gLive_cList1 hinv hAllR hZ fun a0 a0p hAll ha0 =>
    gLive_cNz_s1 hInv ha0 hmT hZ fun ha0Ok => ?_
  have ha0Eq := gf_nmIffIff.mp ha0Ok
  refine gf_liveCtor_get hinv hCiv 4 (by simp) ctp rfl ?_
  refine gLive_cList1 hinv hCtR hZ fun in0 inp hCt hin =>
    gLive_cNz_s2 hInv hin hmT hZ fun hinOk => ?_
  have hinEq := gf_nmIffIntroIff.mp hinOk
  refine gf_liveCtor_get hinv hCiv 0 (by simp) cvp rfl ?_
  rcases hCvR with ⟨nmp, lpp, typ, hCcv, hNmR, hLpR, hTyR⟩
  refine gLive_cPtr hCcv (gf_liveCtor_get hinv hCcv 0 (by simp) nmp rfl
    (gLive_cNz_s1 hInv hNmR hmT hZ fun hcvNmOk => ?_))
  have hcvNmEq := gf_nmIffIff.mp hcvNmOk
  refine gf_liveCtor_get hinv hCcv 1 (by simp) lpp rfl ?_; dsimp only
  refine gLive_eq64 hZ fun hLpp1 => ?_
  have hLpsNil : cvLps = [] := by
    cases cvLps with | nil => rfl | cons _ _ =>
      rcases hLpR with ⟨_, _, hC, _⟩; have := hC.2.1; rw [hLpp1] at this; cases this
  refine gf_liveCtor_get hinv hCcv 2 (by simp) typ rfl ?_
  refine gLive_cTag_expr hinv hTyR (by decide) hZ
    (fun _ n0 d0 b1 bi0 _ d0p b1p hTyEq hCt0 hd0 hb1 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCt0 1 (by simp) d0p rfl
    (gLive_cNz_s0 hInv hd0 hmT hZ fun hD0Eq => ?_)
  refine gf_liveCtor_get hinv hCt0 2 (by simp) b1p rfl ?_
  refine gLive_cTag_expr hinv hb1 (by decide) hZ
    (fun _ n1 d1 r0 bi1 _ d1p r0p hB1Eq hCb1 hd1 hr0 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCb1 1 (by simp) d1p rfl
    (gLive_cNz_s0 hInv hd1 hmT hZ fun hD1Eq => ?_)
  refine gf_liveCtor_get hinv hCb1 2 (by simp) r0p rfl
    (gLive_cNz_s0 hInv hr0 hmT hZ fun hR0Eq => ?_)
  have hIffNmEq : nm = lkStrName1 "Iff" := by
    obtain ⟨_, _, _, _, _, hcin⟩ := hCiE
    dsimp [LkConstInfo.name, LkConstInfo.toConstantVal] at hcin; rw [← hcin, hcvNmEq]
  have hInd : ∃ iv, LkEnvHasEntry H d (lkStrName1 "Iff") (.inductInfo iv) ∧
      LkInductIsCanonIff iv :=
    ⟨_, hIffNmEq ▸ hCiE, hIu, hNp2, hNi0, by rw [hAll, ha0Eq], by rw [hCt, hinEq], hcvNmEq,
      hLpsNil, n0, n1, bi0, bi1, by rw [hTyEq, hD0Eq, hB1Eq, hD1Eq, hR0Eq]⟩
  exact gf_iffCpsCtor_sound hEnv hInv (hinEq ▸ hin) hm fun r hr hc =>
    hQ r hr fun hr1 => ⟨hIffNmEq, hInd, hc hr1⟩

private def gfNeCpsCtor (pool envRaw inNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  gFind lkSfEnvFindLocalSpec pool envRaw inNm (fun ci =>
    gTag lkIsScalarSpec lkObjTagSpec ci 6#32 Q0 (gGet lkCtorGetSpec ci 0#32 fun icv =>
      gPtr lkIsScalarSpec icv Q0 (gU8Z lkCtorGetU8Spec icv 40#32 Q0
        (gGet lkCtorGetSpec icv 1#32 fun iind =>
          gNz gfScNameIsStr1LiveSpec (iind, 9#64, 0x7974706D656E6F4E#64, 0#64, ()) Q0
            (gGet lkCtorGetSpec icv 2#32 fun icidx =>
              if icidx = 1#64 then gGet lkCtorGetSpec icv 3#32 fun inp =>
                if inp = 3#64 then gGet lkCtorGetSpec icv 4#32 fun inf =>
                  if inf = 3#64 then gGet lkCtorGetSpec icv 0#32 fun icval =>
                    gPtr lkIsScalarSpec icval Q0 (gGet lkCtorGetSpec icval 0#32 fun icnm =>
                      gNz gfScNameIsStr2LiveSpec
                        (icnm, 9#64, 0x7974706D656E6F4E#64, 0#64, 6#64, 0x6F72746E69#64, ()) Q0
                        (gGet lkCtorGetSpec icval 1#32 fun ilps =>
                          gList1 lkIsScalarSpec lkCtorGetSpec ilps Q0 fun ru =>
                            gGet lkCtorGetSpec icval 2#32 fun rty =>
                              gTag lkIsScalarSpec lkObjTagSpec rty 7#32 Q0
                                (gGet lkCtorGetSpec rty 1#32 fun rsu =>
                                  gTag lkIsScalarSpec lkObjTagSpec rsu 3#32 Q0
                                    (gGet lkCtorGetSpec rsu 0#32 fun rlv =>
                                      gNz gfScLvlIsParamLiveSpec (pool, rlv, ru, ()) Q0
                                        (gGet lkCtorGetSpec rty 2#32 fun rb1 =>
                                          gTag lkIsScalarSpec lkObjTagSpec rb1 7#32 Q0
                                            (gGet lkCtorGetSpec rb1 1#32 fun rd1 =>
                                              gNz gfScExprIsBvarLiveSpec (rd1, 0#64, ()) Q0
                                                (gGet lkCtorGetSpec rb1 2#32 fun rret =>
                                                  gTag lkIsScalarSpec lkObjTagSpec rret 5#32 Q0
                                                    (gGet lkCtorGetSpec rret 1#32 fun ra0 =>
                                                      gNz gfScExprIsBvarLiveSpec (ra0, 1#64, ()) Q0
                                                        (gGet lkCtorGetSpec rret 0#32 fun hd =>
                                                          gCall gfScExprIsConst1LvlLiveSpec
                                                            (pool, hd, 9#64,
                                                              0x7974706D656E6F4E#64, 1#32, ru, ())
                                                            Q)))))))))
                  else Q0
                else Q0
              else Q0))))) m

private def gfNeCpsInd (pool envRaw neNm : BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  let Q0 := fun m' => Q (0#32, ()) m'
  gFind lkSfEnvFindLocalSpec pool envRaw neNm (fun ci =>
    gTag lkIsScalarSpec lkObjTagSpec ci 5#32 Q0 (gGet lkCtorGetSpec ci 0#32 fun iv =>
      gPtr lkIsScalarSpec iv Q0 (gU8Z lkCtorGetU8Spec iv 49#32 Q0
        (gGet lkCtorGetSpec iv 1#32 fun np =>
          if np = 3#64 then gGet lkCtorGetSpec iv 2#32 fun ni =>
            if ni = 1#64 then gGet lkCtorGetSpec iv 3#32 fun all =>
              gList1 lkIsScalarSpec lkCtorGetSpec all Q0 fun a0 =>
                gNz gfScNameIsStr1LiveSpec (a0, 9#64, 0x7974706D656E6F4E#64, 0#64, ()) Q0
                  (gGet lkCtorGetSpec iv 4#32 fun ct =>
                    gList1 lkIsScalarSpec lkCtorGetSpec ct Q0 fun inNm =>
                      gNz gfScNameIsStr2LiveSpec
                        (inNm, 9#64, 0x7974706D656E6F4E#64, 0#64, 6#64, 0x6F72746E69#64, ()) Q0
                        (gGet lkCtorGetSpec iv 0#32 fun cv =>
                          gPtr lkIsScalarSpec cv Q0 (gGet lkCtorGetSpec cv 0#32 fun cvnm =>
                            gNz gfScNameIsStr1LiveSpec
                              (cvnm, 9#64, 0x7974706D656E6F4E#64, 0#64, ()) Q0
                              (gGet lkCtorGetSpec cv 1#32 fun lps =>
                                gList1 lkIsScalarSpec lkCtorGetSpec lps Q0 fun uNm =>
                                  gGet lkCtorGetSpec cv 2#32 fun ty =>
                                    gTag lkIsScalarSpec lkObjTagSpec ty 7#32 Q0
                                      (gGet lkCtorGetSpec ty 1#32 fun su =>
                                        gTag lkIsScalarSpec lkObjTagSpec su 3#32 Q0
                                          (gGet lkCtorGetSpec su 0#32 fun lv =>
                                            gNz gfScLvlIsParamLiveSpec (pool, lv, uNm, ()) Q0
                                              (gGet lkCtorGetSpec ty 2#32 fun r0 =>
                                                gNz gfScExprIsSortZeroLiveSpec (r0, ()) Q0
                                                  (gfNeCpsCtor pool envRaw inNm Q))))))))
            else Q0
          else Q0)))) m

private theorem gf_ne_cps_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" gfScNameIsStr1LiveSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" gfScNameIsStr2LiveSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" gfScLvlIsParamLiveSpec)
    (hBv : Γ.Has "lk_sc_expr_is_bvar" gfScExprIsBvarLiveSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" gfScExprIsSortZeroLiveSpec)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" gfScExprIsConst1LvlLiveSpec)
    {pool envRaw neNm : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : gfNeCpsInd pool envRaw neNm Q m) :
    Func.wp Γ lk_sf_v2_env_has_canon_nonempty.body (pool, envRaw, neNm, ()) m Q X := by
  dsimp [lk_sf_v2_env_has_canon_nonempty]; unfold Func.wp lk_sf_v2_env_has_canon_nonempty_body
  unfold gfNeCpsInd at h; extract_lets at h
  gGetS hFind gf_mFind ci h; gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet iv h
  gPtrS hSc gf_mSc h; gU8S hU8 gf_mU8 h; gGetS hGet gf_mGet np h; gEqS h
  gGetS hGet gf_mGet ni h; gEqS h; gGetS hGet gf_mGet all h; gL1S hSc gf_mSc hGet gf_mGet a0 h
  gNzS hS1 gf_mS1 h; gGetS hGet gf_mGet ct h; gL1S hSc gf_mSc hGet gf_mGet inNm h; gNzS hS2 gf_mS2 h
  gGetS hGet gf_mGet cv h; gPtrS hSc gf_mSc h; gGetS hGet gf_mGet cvnm h; gNzS hS1 gf_mS1 h
  gGetS hGet gf_mGet lps h; gL1S hSc gf_mSc hGet gf_mGet uNm h; gGetS hGet gf_mGet ty h
  gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet su h; gTagS hSc gf_mSc hTag gf_mTag h
  gGetS hGet gf_mGet lv h; gNzS hPar gf_mPar h; gGetS hGet gf_mGet r0 h; gNzS hS0 gf_mS0 h
  unfold gfNeCpsCtor at h; extract_lets at h
  gGetS hFind gf_mFind ici h; gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet icv h
  gPtrS hSc gf_mSc h; gU8S hU8 gf_mU8 h; gGetS hGet gf_mGet iind h; gNzS hS1 gf_mS1 h
  gGetS hGet gf_mGet icidx h; gEqS h; gGetS hGet gf_mGet inp h; gEqS h
  gGetS hGet gf_mGet inf h; gEqS h; gGetS hGet gf_mGet icval h; gPtrS hSc gf_mSc h
  gGetS hGet gf_mGet icnm h; gNzS hS2 gf_mS2 h; gGetS hGet gf_mGet ilps h
  gL1S hSc gf_mSc hGet gf_mGet ru h; gGetS hGet gf_mGet rty h; gTagS hSc gf_mSc hTag gf_mTag h
  gGetS hGet gf_mGet rsu h; gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet rlv h
  gNzS hPar gf_mPar h; gGetS hGet gf_mGet rb1 h; gTagS hSc gf_mSc hTag gf_mTag h
  gGetS hGet gf_mGet rd1 h; gNzS hBv gf_mBv h; gGetS hGet gf_mGet rret h
  gTagS hSc gf_mSc hTag gf_mTag h; gGetS hGet gf_mGet ra0 h; gNzS hBv gf_mBv h
  gGetS hGet gf_mGet hd h; c0_hcall hC1
  exact gf_mC1 _ _ _ _ _ _ h fun ⟨r, ⟨⟩⟩ _ h => by c0_hsteps; exact h

private theorem gf_neCpsCtor_sound {rt pool envRaw inP : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R : Bag} {d : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hInv : v2HeapInv H (bagAdd d.bag R))
    (hIn : LiveNameIn H inP (lkStrName2 "Nonempty" "intro"))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m)
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → ∃ icv, LkEnvHasEntry H d (lkStrName2 "Nonempty" "intro") (.ctorInfo icv) ∧
        LkCtorIsCanonNonemptyIntro icv) → Q (r, ()) m) :
    gfNeCpsCtor pool envRaw inP Q m := by
  have hZ : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl) (fun h => by cases h)
  have hmT : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) envRaw ⋆ F)) m :=
    by fperm hm
  have hinv := lkTwoZoneExt_to_liveHeapInv hmT hInv.1.2.2.2.2.2.1
  unfold gfNeCpsCtor; dsimp only [gFind, gCall]
  refine gf_find_local_sound hEnv hInv hIn hm fun ici hici => ?_
  rcases hici with rfl | ⟨iciV, hIci, hIciE⟩; · exact hZ
  refine gLive_cTag_ci hinv hIci (by decide) hZ (fun h => by cases h)
    (fun _ icv ivp hIciEq hCici hIcv => ?_)
  subst hIciEq
  refine gf_liveCtor_get hinv hCici 0 (by simp) ivp rfl ?_
  rcases icv with ⟨⟨icNm, icLps, icTy⟩, iind, icidx, inp, inf, iiu⟩
  rcases hIcv with ⟨cvp2, indp, cidxp, npp2, nfp, hCicv, hCvR2, hIndR, hCidxR, hNpR2, hNfR⟩
  refine gLive_cPtr hCicv (gLive_cU8Z_iu0 hinv hCicv (by simp) hZ fun hIiu => ?_)
  refine gf_liveCtor_get hinv hCicv 1 (by simp) indp rfl
    (gLive_cNz_s1 hInv hIndR hmT hZ fun hIndOk => ?_)
  have hIndEq := gf_nmNeIff.mp hIndOk
  refine gf_liveCtor_get hinv hCicv 2 (by simp) cidxp rfl ?_; dsimp only
  refine gLive_eq64 hZ fun hCidx => ?_
  have hCidx0 : icidx = 0 := gf_liveNat_eq_const hInv.1.1 hCidxR (by decide) hCidx
  refine gf_liveCtor_get hinv hCicv 3 (by simp) npp2 rfl ?_; dsimp only
  refine gLive_eq64 hZ fun hInp => ?_
  have hInp1 : inp = 1 := gf_liveNat_eq_const hInv.1.1 hNpR2 (by decide) hInp
  refine gf_liveCtor_get hinv hCicv 4 (by simp) nfp rfl ?_; dsimp only
  refine gLive_eq64 hZ fun hInf => ?_
  have hInf1 : inf = 1 := gf_liveNat_eq_const hInv.1.1 hNfR (by decide) hInf
  refine gf_liveCtor_get hinv hCicv 0 (by simp) cvp2 rfl ?_
  rcases hCvR2 with ⟨nmp2, lpp2, typ2, hCcv2, hNmR2, hLpR2, hTyR2⟩
  refine gLive_cPtr hCcv2 (gf_liveCtor_get hinv hCcv2 0 (by simp) nmp2 rfl
    (gLive_cNz_s2 hInv hNmR2 hmT hZ fun hIcNmOk => ?_))
  have hIcNmEq := gf_nmNeIntroIff.mp hIcNmOk
  refine gf_liveCtor_get hinv hCcv2 1 (by simp) lpp2 rfl
    (gLive_cList1 hinv hLpR2 hZ fun ru rup hRLps hru => ?_)
  refine gf_liveCtor_get hinv hCcv2 2 (by simp) typ2 rfl ?_
  refine gLive_cTag_expr hinv hTyR2 (by decide) hZ
    (fun _ rn0 rd0 rb1 rbi0 _ rd0p rb1p hRTyEq hCrt0 hrd0 hrb1 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCrt0 1 (by simp) rd0p rfl ?_
  refine gLive_cTag_expr hinv hrd0 (by decide) hZ (fun h => by cases h)
    (fun _ rlv rlvp hRD0Eq hCrlv hrlv => ?_) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCrlv 0 (by simp) rlvp rfl
    (gLive_cNz_par hInv hrlv hru hmT hZ fun hRLvEq => ?_)
  refine gf_liveCtor_get hinv hCrt0 2 (by simp) rb1p rfl ?_
  refine gLive_cTag_expr hinv hrb1 (by decide) hZ
    (fun _ rn1 rd1 rret rbi1 _ rd1p rretp hRB1Eq hCrb1 hrd1 hrret => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCrb1 1 (by simp) rd1p rfl
    (gLive_cNz_bv hInv hrd1 hmT hZ fun hRD1Eq => ?_)
  refine gf_liveCtor_get hinv hCrb1 2 (by simp) rretp rfl ?_
  refine gLive_cTag_expr hinv hrret (by decide) hZ (fun h => by cases h) (fun h => by cases h)
    (fun _ hd a0 hdp a0p hRRetEq hCrr hhd ha0 => ?_) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCrr 1 (by simp) a0p rfl
    (gLive_cNz_bv hInv ha0 hmT hZ fun hA0Eq => ?_)
  refine gf_liveCtor_get hinv hCrr 0 (by simp) hdp rfl ?_
  refine ⟨rfl, rt, H, ext, bagAdd d.bag R, hd, ru, d.mem (H, ext) envRaw ⋆ F, hInv, hhd, hru, hmT,
    fun r hr hiff => hQ r hr fun hr1 => ?_⟩
  obtain ⟨hNm', lv', hHdEq, hhNm, hLv'⟩ := hiff.mp hr1
  have hNmEq := gf_nmNeIff.mp hhNm
  refine ⟨_, hIciE, hIiu, hIndEq, hCidx0, hInp1, hInf1, hIcNmEq,
    ru, rn0, rn1, rbi0, rbi1, hRLps, ?_⟩
  rw [hRTyEq, hRD0Eq, hRLvEq, hRB1Eq, hRD1Eq, hRRetEq, hA0Eq, hHdEq, hNmEq, hLv']; rfl

public theorem gf_env_has_canon_nonempty_sound_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" gfScNameIsStr1LiveSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" gfScNameIsStr2LiveSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" gfScLvlIsParamLiveSpec)
    (hBv : Γ.Has "lk_sc_expr_is_bvar" gfScExprIsBvarLiveSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" gfScExprIsSortZeroLiveSpec)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" gfScExprIsConst1LvlLiveSpec) :
    ∀ xs m Q X, gfEnvHasCanonNonemptySoundSpec xs m Q X →
      Func.wp Γ lk_sf_v2_env_has_canon_nonempty.body xs m Q X := by
  rintro ⟨pool, envRaw, neNm, ⟨⟩⟩ m Q X ⟨rt, H, ext, R, d, nm, F, hEnv, hInv, hNm, hm, hQ⟩
  refine gf_ne_cps_wp Γ hFind hSc hTag hGet hU8 hS1 hS2 hPar hBv hS0 hC1 ?_
  have hZ : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl) (fun h => by cases h)
  have hmT : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) envRaw ⋆ F)) m :=
    by fperm hm
  have hinv := lkTwoZoneExt_to_liveHeapInv hmT hInv.1.2.2.2.2.2.1
  unfold gfNeCpsInd; dsimp only [gFind, gCall]
  refine gf_find_local_sound hEnv hInv hNm hm fun ci hci => ?_
  rcases hci with rfl | ⟨ciV, hCi, hCiE⟩; · exact hZ
  refine gLive_cTag_ci hinv hCi (by decide) hZ (fun _ iv vp hCiEq hCci hIv => ?_)
    (fun h => by cases h)
  subst hCiEq
  refine gf_liveCtor_get hinv hCci 0 (by simp) vp rfl ?_
  rcases iv with ⟨⟨cvNm, cvLps, cvTy⟩, np, ni, all, ct, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩
  rcases hIv with ⟨_, cvp, npp, nip, allp, ctp, nnp, hCiv, hCvR, hNpR, hNiR, hAllR, hCtR, _⟩
  refine gLive_cPtr hCiv (gLive_cU8Z_iu hinv hCiv (by simp) hZ fun hIu => ?_)
  refine gf_liveCtor_get hinv hCiv 1 (by simp) npp rfl ?_; dsimp only
  refine gLive_eq64 hZ fun hNp => ?_
  have hNp1 : np = 1 := gf_liveNat_eq_const hInv.1.1 hNpR (by decide) hNp
  refine gf_liveCtor_get hinv hCiv 2 (by simp) nip rfl ?_; dsimp only
  refine gLive_eq64 hZ fun hNi => ?_
  have hNi0 : ni = 0 := gf_liveNat_eq_const hInv.1.1 hNiR (by decide) hNi
  refine gf_liveCtor_get hinv hCiv 3 (by simp) allp rfl ?_
  refine gLive_cList1 hinv hAllR hZ fun a0 a0p hAll ha0 =>
    gLive_cNz_s1 hInv ha0 hmT hZ fun ha0Ok => ?_
  have ha0Eq := gf_nmNeIff.mp ha0Ok
  refine gf_liveCtor_get hinv hCiv 4 (by simp) ctp rfl ?_
  refine gLive_cList1 hinv hCtR hZ fun in0 inp hCt hin =>
    gLive_cNz_s2 hInv hin hmT hZ fun hinOk => ?_
  have hinEq := gf_nmNeIntroIff.mp hinOk
  refine gf_liveCtor_get hinv hCiv 0 (by simp) cvp rfl ?_
  rcases hCvR with ⟨nmp, lpp, typ, hCcv, hNmR, hLpR, hTyR⟩
  refine gLive_cPtr hCcv (gf_liveCtor_get hinv hCcv 0 (by simp) nmp rfl
    (gLive_cNz_s1 hInv hNmR hmT hZ fun hcvNmOk => ?_))
  have hcvNmEq := gf_nmNeIff.mp hcvNmOk
  refine gf_liveCtor_get hinv hCcv 1 (by simp) lpp rfl
    (gLive_cList1 hinv hLpR hZ fun u up hLps hu => ?_)
  refine gf_liveCtor_get hinv hCcv 2 (by simp) typ rfl ?_
  refine gLive_cTag_expr hinv hTyR (by decide) hZ
    (fun _ n0 d0 r0 bi0 _ d0p r0p hTyEq hCt0 hd0 hr0 => ?_)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hCt0 1 (by simp) d0p rfl ?_
  refine gLive_cTag_expr hinv hd0 (by decide) hZ (fun h => by cases h)
    (fun _ lv lvp hD0Eq hClv hlv => ?_) (fun h => by cases h) (fun h => by cases h)
  refine gf_liveCtor_get hinv hClv 0 (by simp) lvp rfl
    (gLive_cNz_par hInv hlv hu hmT hZ fun hLvEq => ?_)
  refine gf_liveCtor_get hinv hCt0 2 (by simp) r0p rfl
    (gLive_cNz_s0 hInv hr0 hmT hZ fun hR0Eq => ?_)
  have hNeNmEq : nm = lkStrName1 "Nonempty" := by
    obtain ⟨_, _, _, _, _, hcin⟩ := hCiE
    dsimp [LkConstInfo.name, LkConstInfo.toConstantVal] at hcin; rw [← hcin, hcvNmEq]
  have hInd : ∃ iv, LkEnvHasEntry H d (lkStrName1 "Nonempty") (.inductInfo iv) ∧
      LkInductIsCanonNonempty iv :=
    ⟨_, hNeNmEq ▸ hCiE, hIu, hNp1, hNi0, by rw [hAll, ha0Eq], by rw [hCt, hinEq], hcvNmEq,
      u, n0, bi0, hLps, by rw [hTyEq, hD0Eq, hLvEq, hR0Eq]⟩
  exact gf_neCpsCtor_sound hEnv hInv (hinEq ▸ hin) hm fun r hr hc =>
    hQ r hr fun hr1 => ⟨hNeNmEq, hInd, hc hr1⟩

private theorem gf_qk_eq0 (k : LkQuotKind) : (k.toU8.toNat.toUInt8).toBitVec.setWidth 32 = 0#32 ↔
    k = .type := by cases k <;> decide

private theorem gf_qk_eq1 (k : LkQuotKind) : (k.toU8.toNat.toUInt8).toBitVec.setWidth 32 = 1#32 ↔
    k = .ctor := by cases k <;> decide

private theorem gf_ci_ne4_live {H : LkHeapMap} {ci : BitVec 64} {ciV : LkConstInfo}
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
    rcases h with ⟨vp, hc, hv⟩; exact ⟨4, vp, by decide, hc, Or.inr ⟨rfl, qv, rfl, hv⟩⟩
  | inductInfo _ => rcases h with ⟨vp, hc, _⟩; exact ⟨5, vp, by decide, hc, Or.inl (by decide)⟩
  | ctorInfo _ => rcases h with ⟨vp, hc, _⟩; exact ⟨6, vp, by decide, hc, Or.inl (by decide)⟩
  | recInfo _ => rcases h with ⟨vp, hc, _⟩; exact ⟨7, vp, by decide, hc, Or.inl (by decide)⟩

public theorem gf_env_has_canon_quot_types_sound_wp (Γ : Env)
    (hFind : Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, gfEnvHasCanonQuotTypesSoundSpec xs m Q X →
      Func.wp Γ lk_sf_v2_env_has_canon_quot_types.body xs m Q X := by
  dsimp [lk_sf_v2_env_has_canon_quot_types]
  rintro ⟨pool, envRaw, qNmPtr, mNmPtr, ⟨⟩⟩ m Q X
    ⟨rt, H, ext, R, d, qNm, mNm, F, hEnv, hInv, hQnm, hMnm, hm, hQ⟩
  have hZ : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl) (fun h => by cases h)
  have hinv := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  unfold Func.wp lk_sf_v2_env_has_canon_quot_types_body
  c0_hsteps; c0_hcall hFind
  refine gf_find_local_sound hEnv hInv hQnm hm fun qci hqci => ?_
  rcases hqci with rfl | ⟨qciV, hQciL, hQciE⟩; · c0_hsteps; exact hZ
  rcases gf_ci_ne4_live hQciL with ⟨qT, qvp, hqTLt, hCqci, hQciC⟩
  have hqNe := hCqci.1; have hqNs := hCqci.2.1
  c0_hsteps; c0_hcall hSc; dsimp only [lkIsScalarSpec]; rw [ite_eq_right (by simp [hqNs])]
  c0_hsteps; c0_hcall hTag; refine gf_liveCtor_tag hinv hCqci hqTLt _ rfl ?_
  rcases hQciC with hne4 | ⟨rfl, ⟨qcv, qk⟩, rfl, ⟨qcvp, hCqv, _⟩⟩; · c0_hsteps; exact hZ
  have h4q : BitVec.ofNat 32 4 = 4#32 := rfl; rw [h4q]
  c0_hsteps; c0_hcall hGet; refine gf_liveCtor_get hinv hCqci 0 (by simp) qvp rfl ?_
  have hqvNe := hCqv.1; have hqvNs := hCqv.2.1
  c0_hsteps; c0_hcall hSc; dsimp only [lkIsScalarSpec]; rw [ite_eq_right (by simp [hqvNs])]
  c0_hsteps; c0_hcall hU8; refine gf_liveCtor_u8 hinv hCqv 0 (by simp) (by simp) ?_
  dsimp only [List.getElem_cons_zero]
  by_cases hQk : qk = .type; rotate_left
  · have hQkNe := mt (gf_qk_eq0 qk).mp hQk; c0_hsteps; exact hZ
  rw [(gf_qk_eq0 qk).mpr hQk]; c0_hsteps
  c0_hcall hFind; refine gf_find_local_sound hEnv hInv hMnm hm fun mci hmci => ?_
  rcases hmci with rfl | ⟨mciV, hMciL, hMciE⟩; · c0_hsteps; exact hZ
  rcases gf_ci_ne4_live hMciL with ⟨mT, mvp, hmTLt, hCmci, hMciC⟩
  have hmNe := hCmci.1; have hmNs := hCmci.2.1
  c0_hsteps; c0_hcall hSc; dsimp only [lkIsScalarSpec]; rw [ite_eq_right (by simp [hmNs])]
  c0_hsteps; c0_hcall hTag; refine gf_liveCtor_tag hinv hCmci hmTLt _ rfl ?_
  rcases hMciC with hne4m | ⟨rfl, ⟨mcv, mk⟩, rfl, ⟨mcvp, hCmv, _⟩⟩; · c0_hsteps; exact hZ
  rw [h4q]; c0_hsteps; c0_hcall hGet; refine gf_liveCtor_get hinv hCmci 0 (by simp) mvp rfl ?_
  have hmvNe := hCmv.1; have hmvNs := hCmv.2.1
  c0_hsteps; c0_hcall hSc; dsimp only [lkIsScalarSpec]; rw [ite_eq_right (by simp [hmvNs])]
  c0_hsteps; c0_hcall hU8; refine gf_liveCtor_u8 hinv hCmv 0 (by simp) (by simp) ?_
  dsimp only [List.getElem_cons_zero]
  by_cases hMk : mk = .ctor; rotate_left
  · have hMkNe := mt (gf_qk_eq1 mk).mp hMk; c0_hsteps; exact hZ
  rw [(gf_qk_eq1 mk).mpr hMk]; c0_hsteps
  exact hQ 1#32 (Or.inr rfl) fun _ => ⟨⟨_, hQciE, hQk⟩, ⟨_, hMciE, hMk⟩⟩

#assert_std3 gfScNameIsStr1LiveSpec
#assert_std3 gfScNameIsStr2LiveSpec
#assert_std3 gfScLvlIsParamLiveSpec
#assert_std3 gfScExprIsBvarLiveSpec
#assert_std3 gfScExprIsSortZeroLiveSpec
#assert_std3 gfScExprIsConst1LvlLiveSpec
#assert_std3 gf_sfCanonΓL1_has_sc_live
#assert_std3 gfEnvHasCanonEqSoundSpec
#assert_std3 gfEnvHasCanonIffSoundSpec
#assert_std3 gfEnvHasCanonNonemptySoundSpec
#assert_std3 gfEnvHasCanonQuotTypesSoundSpec
#assert_std3 gf_env_has_canon_eq_sound_wp
#assert_std3 gf_env_has_canon_iff_sound_wp
#assert_std3 gf_env_has_canon_nonempty_sound_wp
#assert_std3 gf_env_has_canon_quot_types_sound_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionStd3Canon
