/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpDec2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotWl
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Disjoint `RawMap` Zone Core & Conjunctive `sfDecRealSpec` (`SingleFile/UnivArenaSnapWpZone`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`, `100%`
`#assert_std3`) foundation closing Round-2 `[P0-R2-1]`, `[P0-R2-2]`, and `[P0-R2-3]`:

1. **`SfZoneCore rt H raw`** (`:= LkDecodeZoneCoreInv rt H ∅ [] raw 0 ∅`):
   owns `MultiHeapInv ⋆ lkRtMetaMem ⋆ LkDelStackIdleMem ⋆ lkHeapObjsMem H` with disjoint
   caller `RawMap` (`raw`) — **ZERO `LkExtFramed`**, **ZERO `ExtraLivePinSafe`**!
   Comes directly in `1` line from `lkDecodeModel.inv` (`lkDecodeInv_to_sfZoneCore`), and
   preserves `raw` verbatim across `lk_dec`, `lk_inc`, `lk_alloc_*`, and `c0_mheap_{malloc,free}`!
2. **`sfDecRealSpec`** (`:= sfL1WpEnv "lk_dec" [i64, i64] [i32]`):
   real compiled C0 `lk_dec.body` WP in conjunctive `sfL1WpEnv` (`sfDecRealSpec_conj`), refined by
   BOTH `lkDecDisjSpec` (`0` `ExtraLivePinSafe`!) AND `lkDecExtOrDecodeSpec` (`lkDecCoreSpec ∨
   lkDecExtUncondSpec ∨ lkDecObjSpec lkDecodeModel`)!
3. **`SfZoneEnvCore` & `sfOpsLkHeapDenFramedZone`**:
   well-formed hash-table `LkHeapDen` backed by `SfZoneCore` + `lkEnvLiveMemWf` +
   `OwnedDropChainZone` with **ZERO `ExtraLivePinSafe`** and **ZERO `SfDeclStepWfAt`**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZone

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Name Core.Level Core.Expr Core.ExprEq Core.Spec Core.ProofsTwoZone
open Core.Abstract Core.Cert Core.FullCert
open Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.AddDeclProofs Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open TypeChecker.EngineWpState
open Kernel Wp
open FullWpCanon hiding sfCanonΓ_of_L1
open FullWpL1Env
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclCoreWpBase UnivAddDeclCoreWpQuotWl
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivDecodeBridgeWpDec UnivDecodeBridgeWpDec2
open UnivTcCicEnvWpZoneEx UnivArenaDriverWpBase UnivArenaSnapWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpZone leaked arch imports: {arch.toList}"

attribute [local irreducible] sfL1WpEnv sfQuotWpEnv sfCanonΓL1

private meta def elemMatchesZ (h target : Lean.Expr) : Lean.MetaM Bool := do
  let h' := h.consumeMData; let t' := target.consumeMData
  if h' == t' then return true
  if t'.isAppOfArity ``SpecEntry.mk 5 then
    let tNm := (t'.getArg! 0).consumeMData
    let hU ← if h'.isConst then do
        match ← Lean.Meta.unfoldDefinition? h' with
        | some e => pure e.consumeMData
        | none => pure h'
      else pure h'
    if hU.isAppOfArity ``SpecEntry.mk 5 && (hU.getArg! 0).consumeMData == tNm then return true
  return false

private meta def findMemProofZ (u : Lean.Level) (elTy target : Lean.Expr) :
    Nat → Lean.Expr → Lean.MetaM (Option Lean.Expr)
  | 0, _ => return none
  | fuel + 1, l0 => do
    let l := l0.consumeMData
    if let .letE _ _ val body _ := l then
      return ← findMemProofZ u elTy target fuel (body.instantiate1 val)
    else if l.isAppOfArity ``HAppend.hAppend 6 then
      let a := l.getArg! 4; let b := l.getArg! 5
      if let some p ← findMemProofZ u elTy target fuel a then
        return some (Lean.mkApp5 (.const ``List.mem_append_left [u]) elTy target a b p)
      if let some p ← findMemProofZ u elTy target fuel b then
        return some (Lean.mkApp5 (.const ``List.mem_append_right [u]) elTy target a b p)
      return none
    else if l.isAppOfArity ``List.append 3 then
      let a := l.getArg! 1; let b := l.getArg! 2
      if let some p ← findMemProofZ u elTy target fuel a then
        return some (Lean.mkApp5 (.const ``List.mem_append_left [u]) elTy target a b p)
      if let some p ← findMemProofZ u elTy target fuel b then
        return some (Lean.mkApp5 (.const ``List.mem_append_right [u]) elTy target a b p)
      return none
    else if l.isAppOfArity ``List.cons 3 then
      let h := l.getArg! 1; let t := l.getArg! 2
      if ← elemMatchesZ h target then
        return some (Lean.mkApp3 (.const ``List.mem_cons_self [u]) elTy target t)
      if let some p ← findMemProofZ u elTy target fuel t then
        return some (Lean.mkApp5 (.const ``List.mem_cons_of_mem [u]) elTy h target t p)
      return none
    else if l.isAppOf ``List.nil then return none
    else if l.isAppOfArity ``LeanQbe.T.Module.fns 1 then
      if let some m' ← Lean.Meta.unfoldDefinition? (l.getArg! 0) then
        if m'.isAppOf ``LeanQbe.T.Module.mk then
          return ← findMemProofZ u elTy target fuel (m'.getAppArgs[0]!)
      return none
    else if let .proj _ 0 m := l then
      if let some m' ← Lean.Meta.unfoldDefinition? m then
        if m'.isAppOf ``LeanQbe.T.Module.mk then
          return ← findMemProofZ u elTy target fuel (m'.getAppArgs[0]!)
      return none
    else if l.isConst then
      if let some l' ← Lean.Meta.unfoldDefinition? l then
        return ← findMemProofZ u elTy target fuel l'
      return none
    else return none

local elab "tbl_mem_z" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← g.getType
  if !ty.isAppOfArity ``Membership.mem 5 then
    throwError "tbl_mem_z: expected membership goal, got {ty}"
  let elTy := ty.getArg! 0; let listExpr := ty.getArg! 3; let target := ty.getArg! 4
  let u ← Lean.Meta.getLevel elTy
  let u' := match u with | .succ v => v | _ => .zero
  let some proof ← findMemProofZ u' elTy target 500 listExpr
    | throwError "tbl_mem_z: could not find {target} in {listExpr}"
  g.assign proof

private theorem lkCore_sub_rtCoreEnv_z :
    List.Sublist lkCoreFullMod.fns lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  iterate 13 refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
  exact List.Sublist.refl _

private theorem list_sub_filt_z {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : xs.filter p = ys) : List.Sublist ys xs :=
  h ▸ List.filter_sublist

private theorem lkCore_sub_c0_obj_z {a b : List Fn}
    (h1 : List.Sublist a c0MultiHeapMod.fns) (h2 : List.Sublist b lkObj_fns) :
    List.Sublist (a ++ b) lkSfRtCoreEnv_fns := by
  have hSubCore : List.Sublist (a ++ b) lkCoreFullMod.fns := by
    simpa [List.append_assoc] using FullWpL1Check.lkCore_sub_of_parts h1 h2 (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  exact hSubCore.trans lkCore_sub_rtCoreEnv_z

private theorem lkObj_fn_wf_z (f : Fn) (hf : f ∈ lkObj_fns) : f.Wf :=
  lkSfRtCoreEnv_fns_wf f ((lkCore_sub_c0_obj_z (List.nil_sublist _) (List.Sublist.refl _)).subset
    (by simpa using hf))

private theorem lkDecodeZone_unpack_z {rt : BitVec 64} {H Hq : LkHeapMap} {Q : List (BitVec 64)}
    {raw : RawMap} {extraObjs : Nat} {popLive : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkDecodeZoneCoreInv rt H Hq Q raw extraObjs popLive ⋆ F) m) :
    ∃ w : LkDecodeZoneData rt H Hq Q raw extraObjs popLive, (w.mem ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, h1⟩, h2⟩ := sep_iff.mp hm
  exact ⟨w, sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩⟩

private theorem lkDecodeZone_pack_z {rt : BitVec 64} {H Hq : LkHeapMap} {Q : List (BitVec 64)}
    {raw : RawMap} {extraObjs : Nat} {popLive : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (w : LkDecodeZoneData rt H Hq Q raw extraObjs popLive) (hm : (w.mem ⋆ F) m) :
    (LkDecodeZoneCoreInv rt H Hq Q raw extraObjs popLive ⋆ F) m :=
  sep_mono (fun _ hx => ⟨w, hx⟩) hm

private theorem lkDelStackMem_nil_to_idle_z {rm : LkRtMeta} {live : AllocMap}
    {dsRest : List (BitVec 64)} {dsCapBytes : Nat} {m : Mem 64}
    (hLen : rm.delLen = 0)
    (hCap0 : rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0)
    (hCapPos : 0 < rm.delCap →
      rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
      rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ 0 + dsRest.length = rm.delCap)
    (hm : lkDelStackMem rm [] dsRest dsCapBytes m) :
    LkDelStackIdleMem rm live m := by
  refine ⟨hLen, fun h0 => ?_, fun hpos => ?_⟩
  · have ⟨hs0, _, _⟩ := hCap0 h0
    unfold lkDelStackMem at hm; rw [ite_eq_left h0] at hm; exact ⟨hs0, hm⟩
  · have ⟨hne, hlv, hle, hfit, hlen⟩ := hCapPos hpos
    unfold lkDelStackMem at hm; rw [ite_eq_right (by omega)] at hm
    simp only [List.nil_append] at hm
    exact ⟨dsRest, dsCapBytes, hne, hlv, hle, hfit, by omega, hm⟩

private theorem sfL1HasCore_z (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (f : Fn)
    (hf1 : f ∈ sfCoreNoEmFns) (hf2 : !sfCoreDead25.contains f.name = true)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hn : f.name = nm) (ha : f.as = as) (hb : f.rs = bs)
    (hs : (⟨nm, as, bs, S, false⟩ : SpecEntry) ∈ lkCoreFullCertSpecs) :
    sfL1WpEnv.Has nm S := by
  subst hn; subst ha; subst hb
  exact fun xs m Q X h => sfQuotWpEnv_le_sfL1WpEnv hnd f.name f.as f.rs xs m Q X
    (sfQuotWpEnv_embeds_coreFullCert hnd f (List.mem_filter.mpr ⟨hf1, hf2⟩) xs m Q X X
      (Env.Sat.has_of_noExit_false lkCoreFullCertEnv_sat hs rfl xs m Q X h))

private theorem leanObjHdr_toWord_inj_z {h1 h2 : LeanObjHdr} (heq : h1.toWord = h2.toWord) :
    h1 = h2 := by
  rcases h1 with ⟨r1, c1, o1, t1⟩; rcases h2 with ⟨r2, c2, o2, t2⟩
  dsimp only [LeanObjHdr.toWord] at heq
  have hbit : ∀ i (hi : i < 64),
      ((r1.setWidth 64 ||| (c1.setWidth 64 <<< 32) ||| (o1.setWidth 64 <<< 48) |||
        (t1.setWidth 64 <<< 56)).getLsbD i) =
      ((r2.setWidth 64 ||| (c2.setWidth 64 <<< 32) ||| (o2.setWidth 64 <<< 48) |||
        (t2.setWidth 64 <<< 56)).getLsbD i) := fun i _ => congrArg (·.getLsbD i) heq
  congr 1
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h := hbit i (by omega)
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show i < 64 by omega, show i < 32 by omega, show i < 48 by omega, show i < 56 by omega,
      decide_true, Bool.not_true, Bool.false_and, Bool.true_and, Bool.or_false] at h
    exact h
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h := hbit (i + 32) (by omega)
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show i + 32 < 64 by omega, show ¬ (i + 32 < 32) by omega,
      show i + 32 < 48 by omega, show i + 32 < 56 by omega,
      show i + 32 - 32 = i by omega, show i < 64 by omega,
      BitVec.getLsbD_of_ge r1 (i + 32) (by omega), BitVec.getLsbD_of_ge r2 (i + 32) (by omega),
      decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or] at h
    exact h
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h := hbit (i + 48) (by omega)
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show i + 48 < 64 by omega, show ¬ (i + 48 < 32) by omega,
      show ¬ (i + 48 < 48) by omega, show i + 48 < 56 by omega,
      show i + 48 - 32 < 64 by omega, show i + 48 - 48 = i by omega, show i < 64 by omega,
      BitVec.getLsbD_of_ge r1 (i + 48) (by omega), BitVec.getLsbD_of_ge r2 (i + 48) (by omega),
      BitVec.getLsbD_of_ge c1 (i + 48 - 32) (by omega),
      BitVec.getLsbD_of_ge c2 (i + 48 - 32) (by omega),
      decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or] at h
    exact h
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h := hbit (i + 56) (by omega)
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show i + 56 < 64 by omega, show ¬ (i + 56 < 32) by omega,
      show ¬ (i + 56 < 48) by omega, show ¬ (i + 56 < 56) by omega,
      show i + 56 - 32 < 64 by omega, show i + 56 - 48 < 64 by omega,
      show i + 56 - 56 = i by omega, show i < 64 by omega,
      BitVec.getLsbD_of_ge r1 (i + 56) (by omega), BitVec.getLsbD_of_ge r2 (i + 56) (by omega),
      BitVec.getLsbD_of_ge c1 (i + 56 - 32) (by omega),
      BitVec.getLsbD_of_ge c2 (i + 56 - 32) (by omega),
      BitVec.getLsbD_of_ge o1 (i + 56 - 48) (by omega),
      BitVec.getLsbD_of_ge o2 (i + 56 - 48) (by omega),
      decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.false_or] at h
    exact h

private theorem lkIncRcN_fields_z (h : LeanObjHdr) (n : Nat) :
    (lkIncRcN h n).tag = h.tag ∧ (lkIncRcN h n).other = h.other ∧
    (lkIncRcN h n).csSz = h.csSz := by
  unfold lkIncRcN; split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩

public section

/-! ## 1. `SfZoneCore` (`LkDecodeZoneCoreInv` with `0` `ExtraLivePinSafe`, `0` `LkExtFramed`) -/

/-- Exact `LkDecodeZoneCoreInv` with empty worklist (`Q = []`, `Hq = ∅`, `extraObjs = 0`,
`popLive = ∅`): owns `MultiHeapInv ⋆ lkRtMetaMem ⋆ LkDelStackIdleMem ⋆ lkHeapObjsMem H` with
disjoint caller `RawMap` (`raw`). ZERO `LkExtFramed`, ZERO `ExtraLivePinSafe`! -/
@[expose] def SfZoneCore (rt : BitVec 64) (H : LkHeapMap) (raw : RawMap) : Mem 64 → Prop :=
  LkDecodeZoneCoreInv rt H LkHeapMap.empty [] raw 0 AllocMap.empty

theorem lkDecodeInv_to_sfZoneCore {rt : BitVec 64} {st : DecodeSt} {roots : Bag} {m : Mem 64}
    (h : lkDecodeInv rt st roots m) : SfZoneCore rt st.1 st.2 m :=
  let ⟨w, _, _, _, hm⟩ := h; ⟨w, hm⟩

theorem sfZoneCore_to_liveHeapInvCore {rt : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {m : Mem 64} (h : SfZoneCore rt H raw m) :
    ∃ Fds : Mem 64 → Prop, (LkLiveHeapInvCore rt H ⋆ Fds) m := by
  rcases h with ⟨w, hw⟩; dsimp only [LkDecodeZoneData.mem] at hw
  refine ⟨lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [],
    sep_mono (fun _ hc => ⟨w.regs, w.live, w.rm, w.addrs, w.nd, w.domH,
      fun p o ho => w.objWf p o (Or.inl ho), hc⟩) (by fperm hw)⟩

theorem sfZoneCore_to_liveHeapInv {rt : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (SfZoneCore rt H raw ⋆ F) m) :
    LkLiveHeapInv rt H m := by
  obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp hm
  obtain ⟨Fds, hCore⟩ := sfZoneCore_to_liveHeapInvCore h1
  exact ⟨Fds ⋆ Eq m2, by
    have t : ((LkLiveHeapInvCore rt H ⋆ Fds) ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hd, hCore, rfl⟩
    fperm t⟩

theorem sfZoneCore_raw_live {rt p : BitVec 64} {H : LkHeapMap} {raw : RawMap} {cap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (SfZoneCore rt H raw ⋆ F) m)
    (hraw : raw p = some cap) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ R) m ∧ live p = some cap := by
  obtain ⟨w, hw⟩ := lkDecodeZone_unpack_z (by fperm hm : (SfZoneCore rt H raw ⋆ _) m)
  dsimp only [LkDecodeZoneData.mem] at hw
  exact ⟨w.regs, w.live, _, by fperm hw, w.rawInLive p cap hraw⟩

theorem sfZoneCore_scratchOwn_of_raw {rt sz p : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (SfZoneCore rt H raw ⋆ F) m)
    (hraw : raw p = some (allocCap sz.toNat)) :
    sfScratchOwn rt sz p m :=
  sfZoneCore_raw_live hm hraw

/-- `c0MheapMallocSpec` preservation on `SfZoneCore rt H raw`, inserting `(p, cap)` into `raw`
and returning `region p sz.toNat ⋆ sfScratchPad sz p` (ZERO `ExtraLivePinSafe`!). -/
theorem sfZoneCore_mheap_malloc_pres {rt sz : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {P : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hszPos : 0 < sz.toNat)
    (hCore : (SfZoneCore rt H raw ⋆ P) m)
    (hMal : c0MheapMallocSpec (rt, sz, ()) m Q (fun _ _ _ _ => False)) :
    c0MheapMallocSpec (rt, sz, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (p ≠ 0#64 →
          p.toNat % 16 = 0 ∧ raw p = none ∧
          (SfZoneCore rt H (AllocMap.insert raw p (allocCap sz.toNat)) ⋆
           region p sz.toNat ⋆ sfScratchPad sz p ⋆ P) m'))
      (fun _ _ _ _ => False) := by
  rcases hMal with ⟨regs, live, R, hmR, hk⟩
  obtain ⟨w, hw⟩ := lkDecodeZone_unpack_z (by fperm hCore : (SfZoneCore rt H raw ⋆ _) m)
  dsimp only [LkDecodeZoneData.mem] at hw
  obtain ⟨mA0, hMh0, hA0⟩ := sep_tighten_r (by fperm hw : (MultiHeapInv rt w.regs w.live ⋆ _) m)
  obtain ⟨mA1, hMh1, hA1⟩ := sep_tighten_r hmR
  obtain ⟨rfl, rfl, hAEq⟩ := multiHeapInv_det_split hMh0 hMh1
  subst hAEq
  refine ⟨w.regs, w.live, Eq mA0, hMh0, fun p m' hres => ?_⟩
  have hQ' := hk p m' (by
    rcases hres with ⟨rfl, ho, hm'⟩ |
      ⟨rg', cap, hg, hp0, hpal, hle, hcap, h16, hmod, hfit, hnone, hm'⟩
    · exact Or.inl ⟨rfl, ho, sep_mono_r (fun _ h => h ▸ hA1) hm'⟩
    · exact Or.inr ⟨rg', cap, hg, hp0, hpal, hle, hcap, h16, hmod, hfit, hnone,
        sep_mono_r (fun _ h => h ▸ hA1) hm'⟩)
  refine ⟨hQ', fun hp0 => ?_⟩
  rcases hres with ⟨rfl, _, _⟩ |
    ⟨rg', cap, _, _, hpal, hle, hcap, _, _, hfit, hnone, hm'⟩
  · exact absurd rfl hp0
  have hp_notA : p ∉ w.addrs := fun h => by
    obtain ⟨_, h1⟩ := (w.domH p).mpr h
    have := (w.objWf p _ (Or.inl h1)).2.2.2.2.1; rw [hnone] at this; cases this
  have hp_H_none : H p = none := by
    cases hHp : H p with
    | none => rfl
    | some o => exact absurd ((w.domH p).mp ⟨o, hHp⟩) hp_notA
  have hp_raw_none : raw p = none := by
    cases hr : raw p with
    | none => rfl
    | some c => have := w.rawInLive p c hr; rw [hnone] at this; cases this
  have hp_neDS : 0 < w.rm.delCap → p ≠ w.rm.delStack := fun hpos heq => by
    subst heq; have := (w.capPos hpos).2.1; rw [hnone] at this; cases this
  have hp_notMpz : ∀ q o lc, (H q = some o ∨ LkHeapMap.empty q = some o) →
      o.pay.mpzBuf? = some (p, lc) → False := fun q o lc hqo hmb => by
    have := ((w.objWf q o hqo).2.2.2.2.2.2.2 p lc hmb).2.2; rw [hnone] at this; cases this
  subst hcap
  let raw' : RawMap := AllocMap.insert raw p (allocCap sz.toNat)
  let w' : LkDecodeZoneData rt H LkHeapMap.empty [] raw' 0 AllocMap.empty :=
    { w with
      regs := rg', live := AllocMap.insert w.live p (allocCap sz.toNat),
      capPos := fun hp =>
        have ⟨a, b, c, d, e⟩ := w.capPos hp
        ⟨a, by rw [AllocMap.insert_ne _ (Ne.symm (hp_neDS hp))]; exact b, c, d, e⟩,
      rawInLive := fun q c hqc => by
        dsimp only [raw'] at hqc
        by_cases hqp : q = p
        · subst hqp; rw [AllocMap.insert_self, Option.some.injEq] at hqc; subst hqc
          exact AllocMap.insert_self _ _ _
        · rw [AllocMap.insert_ne _ hqp] at hqc ⊢; exact w.rawInLive q c hqc,
      popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
      rawDisj := fun q c hqc => by
        dsimp only [raw'] at hqc
        by_cases hqp : q = p
        · subst hqp; exact ⟨hp_H_none, rfl, hp_neDS, hp_notMpz⟩
        · rw [AllocMap.insert_ne _ hqp] at hqc; exact w.rawDisj q c hqc,
      rawDisjPop := fun _ _ _ => rfl,
      objWf := fun q o hqo => by
        have hwf := w.objWf q o hqo
        have hqp : q ≠ p := fun heq => by
          subst heq; rcases hqo with h1 | h2
          · exact hp_notA ((w.domH q).mp ⟨o, h1⟩)
          · simp [LkHeapMap.empty] at h2
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
          by rw [AllocMap.insert_ne _ hqp]; exact hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, fun d l hdl => ?_⟩
        have hd_ne : d ≠ p := fun heq => hp_notMpz q o l hqo (heq ▸ hdl)
        have ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2.2 d l hdl
        exact ⟨a, b, by rw [AllocMap.insert_ne _ hd_ne]; exact hl⟩,
      liveDom := fun q => by
        by_cases hqp : q = p
        · subst hqp; simp [raw', AllocMap.insert_self]
        · simp only [raw', AllocMap.insert_ne _ hqp, w.liveDom q] }
  have hhm' := sep_mono_r (fun _ h => h ▸ hA0) hm'
  have hsp : region p (allocCap sz.toNat) =
      (region p sz.toNat ⋆ region (p + sz) (allocCap sz.toNat - sz.toNat)) := by
    have h0 := (region_merge_eq (a := p)
      (by omega : sz.toNat + (allocCap sz.toNat - sz.toNat) = allocCap sz.toNat) (by omega)).symm
    simpa [BitVec.ofNat_toNat] using h0
  rw [hsp] at hhm'
  have _ := hszPos
  refine ⟨hpal, hp_raw_none, ?_⟩
  have hPad : (sfScratchPad sz p ⋆
      (w'.mem ⋆ region p sz.toNat ⋆ P)) m' :=
    sep_mono (P := region (p + sz) (allocCap sz.toNat - sz.toNat)) (P' := sfScratchPad sz p)
      (fun _ hr => ⟨hle, by omega, hr⟩) (by dsimp only [LkDecodeZoneData.mem, w']; fperm hhm')
  have hpack := lkDecodeZone_pack_z (F := region p sz.toNat ⋆ sfScratchPad sz p ⋆ P) w'
    (by fperm hPad)
  have hpack' : (SfZoneCore rt H (AllocMap.insert raw p (allocCap sz.toNat)) ⋆
      (region p sz.toNat ⋆ sfScratchPad sz p ⋆ P)) m' := hpack
  fperm hpack'

/-- `c0MheapFreeSpec` preservation on `SfZoneCore rt H raw`, erasing `p` from `raw` and preserving
`H`, `P`, and every `q ≠ p` in `raw`! -/
theorem sfZoneCore_mheap_free_pres {rt sz p : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {P : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hp0 : p ≠ 0#64) (hraw : raw p = some (allocCap sz.toNat))
    (hFit : sz.toNat ≤ allocCap sz.toNat ∧ allocCap sz.toNat ≤ 2 ^ 64)
    (hCore : (SfZoneCore rt H raw ⋆ region p sz.toNat ⋆ sfScratchPad sz p ⋆ P) m)
    (hFree : c0MheapFreeSpec (rt, p, ()) m Q (fun _ _ _ _ => False)) :
    c0MheapFreeSpec (rt, p, ()) m
      (fun () m' => Q () m' ∧ (SfZoneCore rt H (AllocMap.erase raw p) ⋆ P) m')
      (fun _ _ _ _ => False) := by
  rcases hFree with ⟨regs, live, R, hbr⟩
  rw [ite_eq_right hp0] at hbr
  rcases hbr with ⟨cap, hlv, hmR, hk⟩
  obtain ⟨w, hw⟩ := lkDecodeZone_unpack_z (by fperm hCore : (SfZoneCore rt H raw ⋆ _) m)
  dsimp only [LkDecodeZoneData.mem] at hw
  have hMg : (region p sz.toNat ⋆ region (p + sz)
      (allocCap sz.toNat - sz.toNat)) = region p (allocCap sz.toNat) := by
    have h0 := region_merge_eq (a := p) (by omega : sz.toNat + (allocCap sz.toNat - sz.toNat) =
      allocCap sz.toNat) (by omega)
    simpa [BitVec.ofNat_toNat] using h0
  have hMerged : (MultiHeapInv rt w.regs w.live ⋆
      (region p (allocCap sz.toNat) ⋆
       (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ P))) m := by
    have t0 : (region (p + sz) (allocCap sz.toNat - sz.toNat) ⋆
        (region p sz.toNat ⋆ MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
         lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ P)) m :=
      sep_mono (P := sfScratchPad sz p) (P' := region (p + sz) (allocCap sz.toNat - sz.toNat))
        (fun _ hs => hs.2.2) (by fperm hw)
    have t1 : ((region p sz.toNat ⋆ region (p + sz) (allocCap sz.toNat - sz.toNat)) ⋆
        (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
         lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ P)) m := by fperm t0
    rw [hMg] at t1; fperm t1
  obtain ⟨mA0, hMh0, hA0⟩ := sep_tighten_r hMerged
  obtain ⟨mA1, hMh1, hA1⟩ := sep_tighten_r (by fperm hmR :
    (MultiHeapInv rt regs live ⋆ (region p cap ⋆ R)) m)
  obtain ⟨hRgEq, hLvEq, hAEq⟩ := multiHeapInv_det_split hMh0 hMh1
  subst hRgEq; subst hAEq
  have hcapEq : cap = allocCap sz.toNat :=
    Option.some.inj (hlv.symm.trans (hLvEq ▸ w.rawInLive p _ hraw))
  subst hcapEq
  obtain ⟨mB0, hReg0, hB0⟩ := sep_tighten_r hA0
  obtain ⟨mB1, hReg1, hB1⟩ := sep_tighten_r hA1
  have hBEq : mB0 = mB1 :=
    sep_fixedDom_cancel (hasFixedDom_region p _) (hasFixedDom_region p _) hReg0 hReg1
  subst hBEq
  have hmTight : (MultiHeapInv rt w.regs w.live ⋆ region p (allocCap sz.toNat) ⋆ Eq mB0) m := by
    obtain ⟨m1, _, hu1, hd1, hm1, rfl⟩ := sep_iff.mp hMh0
    have t : (MultiHeapInv rt w.regs w.live ⋆ (region p (allocCap sz.toNat) ⋆ Eq mB0)) m :=
      sep_iff.mpr ⟨m1, mA0, hu1, hd1, hm1, hReg0⟩
    fperm t
  refine ⟨w.regs, w.live, Eq mB0, ?_⟩
  rw [ite_eq_right hp0]
  refine ⟨allocCap sz.toNat, w.rawInLive p _ hraw, hmTight, fun rg' m' hg' hm' => ?_⟩
  have hQ' := hk rg' m' hg' (by rw [← hLvEq]; exact sep_mono_r (fun _ h => h ▸ hB1) hm')
  have hm'0 := sep_mono_r (fun _ h => h ▸ hB0) hm'
  have ⟨hpH, _, hpDS, hpMpz⟩ := w.rawDisj p _ hraw
  let raw' : RawMap := AllocMap.erase raw p
  let w' : LkDecodeZoneData rt H LkHeapMap.empty [] raw' 0 AllocMap.empty :=
    { w with
      regs := rg', live := AllocMap.erase w.live p,
      capPos := fun hp =>
        have ⟨a, b, c, d, e⟩ := w.capPos hp
        ⟨a, by rw [AllocMap.erase_ne _ (Ne.symm (hpDS hp))]; exact b, c, d, e⟩,
      rawInLive := fun q c hqc => by
        dsimp only [raw'] at hqc
        by_cases hqp : q = p
        · subst hqp; simp [AllocMap.erase] at hqc
        · rw [AllocMap.erase_ne _ hqp] at hqc ⊢; exact w.rawInLive q c hqc,
      popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
      rawDisj := fun q c hqc => by
        dsimp only [raw'] at hqc
        by_cases hqp : q = p
        · subst hqp; simp [AllocMap.erase] at hqc
        · rw [AllocMap.erase_ne _ hqp] at hqc; exact w.rawDisj q c hqc,
      rawDisjPop := fun _ _ _ => rfl,
      objWf := fun q o hqo => by
        have hwf := w.objWf q o hqo
        have hqp : q ≠ p := fun heq => by
          subst heq; rcases hqo with h1 | h2
          · rw [hpH] at h1; cases h1
          · simp [LkHeapMap.empty] at h2
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
          by rw [AllocMap.erase_ne _ hqp]; exact hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, fun d l hdl => ?_⟩
        have hd_ne : d ≠ p := fun heq => hpMpz q o l hqo (heq ▸ hdl)
        have ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2.2 d l hdl
        exact ⟨a, b, by rw [AllocMap.erase_ne _ hd_ne]; exact hl⟩,
      liveDom := fun q => by
        by_cases hqp : q = p
        · subst hqp
          simp only [raw', AllocMap.erase_self, reduceCtorEq, exists_false, false_iff, not_or]
          refine ⟨(fun hA => by obtain ⟨_, ho⟩ := (w.domH q).mpr hA; rw [hpH] at ho; cases ho),
            (fun h => by cases h),
            (fun ⟨hpos, heq⟩ => hpDS hpos heq),
            (fun h => False.elim h),
            (fun ⟨_, h⟩ => by simp [AllocMap.empty] at h),
            fun ⟨r, obj, lc, hro, hmb⟩ => hpMpz r obj lc hro hmb⟩
        · simp only [raw', AllocMap.erase_ne _ hqp, w.liveDom q] }
  exact ⟨hQ', lkDecodeZone_pack_z w' (by dsimp only [LkDecodeZoneData.mem, w']; fperm hm'0)⟩

/-! ## 2. Conjunctive Real `lk_dec` Spec (`sfDecRealSpec`) in `sfL1WpEnv` -/

theorem sfL1WpEnv_has_c0_mheap_malloc (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "c0_mheap_malloc" c0MheapMallocSpec :=
  sfL1HasCore_z hnd c0_mheap_malloc (by tbl_mem_z) (by decide) rfl rfl rfl (by tbl_mem_z)

theorem sfL1WpEnv_has_c0_mheap_free (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "c0_mheap_free" c0MheapFreeSpec :=
  sfL1HasCore_z hnd c0_mheap_free (by tbl_mem_z) (by decide) rfl rfl rfl (by tbl_mem_z)

theorem sfL1WpEnv_has_c0_mheap_realloc (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "c0_mheap_realloc" c0MheapReallocSpec :=
  sfL1HasCore_z hnd c0_mheap_realloc (by tbl_mem_z) (by decide) rfl rfl rfl (by tbl_mem_z)

private theorem sfL1WpEnv_has_drop_children_disj (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "lk_drop_children" lkDropChildrenDisjSpec := by
  have hRe := sfL1WpEnv_has_c0_mheap_realloc hnd
  have hFr := sfL1WpEnv_has_c0_mheap_free hnd
  have hDelPush : sfL1WpEnv.Has "lk_del_push" lkDelPushFreshSpec :=
    sfL1Wp_has_of_sub hnd (callees := [c0_mheap_realloc]) (f := lk_del_push)
      (lkCore_sub_c0_obj_z (list_sub_filt_z (·.name == "c0_mheap_realloc") rfl)
        (list_sub_filt_z (·.name == "lk_del_push") rfl))
      (by t_kernel_rfl)
      (lkObj_fn_wf_z lk_del_push (by tbl_mem_z))
      (by t_kernel_rfl) lkDelPushFreshSpec_xfree
      (fun xs m Q hs => lk_del_push_fresh_wp _ hRe xs m Q _ hs)
  have hDecChild : sfL1WpEnv.Has "lk_dec_child" lkDecChildDisjSpec :=
    sfL1Wp_has_of_sub hnd (callees := [lk_del_push]) (f := lk_dec_child)
      (by
        have hO : List.Sublist [lk_del_push, lk_dec_child] lkObj_fns :=
          list_sub_filt_z (fun f => f.name == "lk_del_push" || f.name == "lk_dec_child") rfl
        simpa [List.append_assoc] using lkCore_sub_c0_obj_z (List.nil_sublist _) hO)
      (by t_kernel_rfl)
      (lkObj_fn_wf_z lk_dec_child (by tbl_mem_z))
      (by t_kernel_rfl) lkDecChildDisjSpec_xfree
      (fun xs m Q hs => lk_dec_child_disj_wp _ hDelPush xs m Q _ hs)
  exact sfL1Wp_has_of_sub hnd (callees := [c0_mheap_free, lk_dec_child]) (f := lk_drop_children)
    (by
      have hM : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
        list_sub_filt_z (·.name == "c0_mheap_free") rfl
      have hO : List.Sublist [lk_dec_child, lk_drop_children] lkObj_fns :=
        list_sub_filt_z (fun f => f.name == "lk_dec_child" || f.name == "lk_drop_children") rfl
      simpa [List.append_assoc] using lkCore_sub_c0_obj_z hM hO)
    (by t_kernel_rfl)
    (lkObj_fn_wf_z lk_drop_children (by tbl_mem_z))
    (by t_kernel_rfl) lkDropChildrenDisjSpec_xfree
    (fun xs m Q hs => lk_drop_children_disj_wp _ hDecChild hFr xs m Q _ hs)

/-- Real compiled `lk_dec.body` satisfies `lkDecDisjSpec` (`0` `LkExtFramed`, `0`
`ExtraLivePinSafe`!) inside conjunctive `sfL1WpEnv`! -/
theorem sfL1WpEnv_has_dec_disj (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "lk_dec" lkDecDisjSpec :=
  sfL1Wp_has_of_sub hnd (callees := [c0_mheap_free, lk_drop_children]) (f := lk_dec)
    (by
      have hM : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
        list_sub_filt_z (·.name == "c0_mheap_free") rfl
      have hO : List.Sublist [lk_drop_children, lk_dec] lkObj_fns :=
        list_sub_filt_z (fun f => f.name == "lk_drop_children" || f.name == "lk_dec") rfl
      simpa [List.append_assoc] using lkCore_sub_c0_obj_z hM hO)
    (by t_kernel_rfl)
    (lkObj_fn_wf_z lk_dec (by tbl_mem_z))
    (by t_kernel_rfl) lkDecDisjSpec_xfree
    (fun xs m Q hs => lk_dec_disj_wp _ (sfL1WpEnv_has_drop_children_disj hnd)
      (sfL1WpEnv_has_c0_mheap_free hnd) xs m Q _ hs)

theorem sfL1WpEnv_has_dec_obj (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "lk_dec" (lkDecObjSpec lkDecodeModel) :=
  sfL1Wp_has_of_sub hnd (callees := [c0_mheap_free, lk_drop_children]) (f := lk_dec)
    (by
      have hM : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
        list_sub_filt_z (·.name == "c0_mheap_free") rfl
      have hO : List.Sublist [lk_drop_children, lk_dec] lkObj_fns :=
        list_sub_filt_z (fun f => f.name == "lk_drop_children" || f.name == "lk_dec") rfl
      simpa [List.append_assoc] using lkCore_sub_c0_obj_z hM hO)
    (by t_kernel_rfl)
    (lkObj_fn_wf_z lk_dec (by tbl_mem_z))
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_dec_obj_wp _ (sfL1WpEnv_has_drop_children_disj hnd)
      (sfL1WpEnv_has_c0_mheap_free hnd) xs m Q _ hs)

theorem sfL1WpEnv_has_dec_ext_core (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "lk_dec" lkDecExtCoreSpec := by
  have hFr := sfL1WpEnv_has_c0_mheap_free hnd
  have hDc : sfL1WpEnv.Has "lk_dec_child" lkDecChildFullSpec :=
    sfL1HasCore_z hnd lk_dec_child (by tbl_mem_z) (by decide) rfl rfl rfl (by tbl_mem_z)
  have hDropCore : sfL1WpEnv.Has "lk_drop_children" lkDropChildrenExtCoreSpec :=
    sfL1Wp_has_of_sub hnd (callees := [c0_mheap_free, lk_dec_child]) (f := lk_drop_children)
      (by
        have hM : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
          list_sub_filt_z (·.name == "c0_mheap_free") rfl
        have hO : List.Sublist [lk_dec_child, lk_drop_children] lkObj_fns :=
          list_sub_filt_z (fun f => f.name == "lk_dec_child" || f.name == "lk_drop_children") rfl
        simpa [List.append_assoc] using lkCore_sub_c0_obj_z hM hO)
      (by t_kernel_rfl)
      (lkObj_fn_wf_z lk_drop_children (by tbl_mem_z))
      (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_drop_children_ext_core_wp _ hDc hFr xs m Q _ hs)
  have hDropExt : sfL1WpEnv.Has "lk_drop_children" lkDropChildrenExtSpec :=
    sfL1Wp_has_of_sub hnd (callees := [c0_mheap_free, lk_dec_child]) (f := lk_drop_children)
      (by
        have hM : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
          list_sub_filt_z (·.name == "c0_mheap_free") rfl
        have hO : List.Sublist [lk_dec_child, lk_drop_children] lkObj_fns :=
          list_sub_filt_z (fun f => f.name == "lk_dec_child" || f.name == "lk_drop_children") rfl
        simpa [List.append_assoc] using lkCore_sub_c0_obj_z hM hO)
      (by t_kernel_rfl)
      (lkObj_fn_wf_z lk_drop_children (by tbl_mem_z))
      (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_drop_children_ext_wp _
        (fun x m0 Q0 X0 h0 => hDc x m0 Q0 X0 (Or.inl h0)) hFr xs m Q _ hs)
  exact sfL1Wp_has_of_sub hnd (callees := [c0_mheap_free, lk_drop_children]) (f := lk_dec)
    (by
      have hM : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
        list_sub_filt_z (·.name == "c0_mheap_free") rfl
      have hO : List.Sublist [lk_drop_children, lk_dec] lkObj_fns :=
        list_sub_filt_z (fun f => f.name == "lk_drop_children" || f.name == "lk_dec") rfl
      simpa [List.append_assoc] using lkCore_sub_c0_obj_z hM hO)
    (by t_kernel_rfl)
    (lkObj_fn_wf_z lk_dec (by tbl_mem_z))
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_dec_ext_core_wp _ hDropCore hDropExt hFr xs m Q _ hs)

theorem sfL1WpEnv_has_dec_ext_or_decode (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "lk_dec" lkDecExtOrDecodeSpec := fun xs m Q X h =>
  h.elim (sfL1WpEnv_has_dec_ext_core hnd xs m Q X) (sfL1WpEnv_has_dec_obj hnd xs m Q X)

/-- Real conjunctive compiled-C0 `lk_dec` specification in `sfL1WpEnv`: refined by ALL THREE of
`lkDecDisjSpec`, `lkDecExtOrDecodeSpec`, and `lkDecCoreSpec`, AND closed under postcondition
conjunction (`sfDecRealSpec_conj`)! -/
@[expose] def sfDecRealSpec : Spec [i64, i64] [i32] :=
  fun xs m Q _ => sfL1WpEnv "lk_dec" [i64, i64] [i32] xs m Q (fun _ _ _ _ => False)

theorem sfDecRealSpec_mono : SpecMono sfDecRealSpec :=
  fun _ _ _ _ _ _ h hi => sfL1WpEnv_postMono _ _ _ _ _ _ _ _ hi h

theorem sfDecRealSpec_xfree : sfDecRealSpec.XFree := fun _ _ _ _ _ h => h

theorem sfDecRealSpec_conj {xs : Tup Val [i64, i64]} {m : Mem 64} {Q₁ Q₂ : Post [i32]}
    (h₁ : sfDecRealSpec xs m Q₁ (fun _ _ _ _ => False))
    (h₂ : sfDecRealSpec xs m Q₂ (fun _ _ _ _ => False)) :
    sfDecRealSpec xs m (fun r m' => Q₁ r m' ∧ Q₂ r m') (fun _ _ _ _ => False) :=
  sfL1WpEnv_xFree _ _ _ _ _ _ _ _ (sfL1WpEnv_conj _ _ _ _ _ _ _ _ _ h₁ h₂)

theorem lkDecDisjSpec_le_sfDecReal (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ xs m Q X, lkDecDisjSpec xs m Q X → sfDecRealSpec xs m Q X :=
  fun xs m Q X h => sfL1WpEnv_xFree _ _ _ _ _ _ _ _ (sfL1WpEnv_has_dec_disj hnd xs m Q X h)

theorem lkDecExtOrDecodeSpec_le_sfDecReal (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ xs m Q X, lkDecExtOrDecodeSpec xs m Q X → sfDecRealSpec xs m Q X :=
  fun xs m Q X h =>
    sfL1WpEnv_xFree _ _ _ _ _ _ _ _ (sfL1WpEnv_has_dec_ext_or_decode hnd xs m Q X h)

theorem lkDecCoreSpec_le_sfDecReal (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ xs m Q X, lkDecCoreSpec xs m Q X → sfDecRealSpec xs m Q X :=
  fun xs m Q X h => lkDecExtOrDecodeSpec_le_sfDecReal hnd xs m Q X (Or.inl (Or.inl h))

/-! ## 3. `SfZoneCore` `lk_inc` & `sfDecRealSpec` Steps (`0` `ExtraLivePinSafe`!) -/

theorem sfZoneCore_inc_pres {rt p : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hIn : p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ eo, H p = some eo)
    (hCore : (SfZoneCore rt H raw ⋆ F) m)
    (hInc : lkIncSpec (p, ()) m Q (fun _ _ _ _ => False)) :
    lkIncSpec (p, ()) m
      (fun () m' => Q () m' ∧ (SfZoneCore rt (H.incAtN p 1) raw ⋆ F) m')
      (fun _ _ _ _ => False) := by
  obtain ⟨w, hw⟩ := lkDecodeZone_unpack_z (by fperm hCore : (SfZoneCore rt H raw ⋆ _) m)
  dsimp only [lkIncSpec] at hInc ⊢
  by_cases hsc : p = 0#64 ∨ isTaggedScalar p = true
  · rw [ite_eq_left hsc] at hInc ⊢
    have hEq : H.incAtN p 1 = H := by
      unfold LkHeapMap.incAtN
      cases hp : H p with
      | none => rfl
      | some o =>
        have hw0 := w.objWf p o (Or.inl hp)
        rcases hsc with rfl | hs
        · exact absurd rfl hw0.1
        · rw [hs] at hw0; cases hw0.2.1
    rw [hEq]; exact ⟨hInc, hCore⟩
  · rw [ite_eq_right hsc] at hInc ⊢
    rcases hIn with h0 | hs | ⟨eo, hHp⟩
    · exact absurd (Or.inl h0) hsc
    · exact absurd (Or.inr hs) hsc
    rcases hInc with ⟨hdr, R, hmR, hk⟩
    have hpMem := (w.domH p).mp ⟨eo, hHp⟩
    have hwf := w.objWf p eo (Or.inl hHp)
    have hsplit : (LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆
        (eo.pay.atPtr p eo.cap ⋆ lkHeapObjsMem H (w.addrs.erase p) ⋆
         MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
      dsimp only [LkDecodeZoneData.mem] at hw
      rw [lkHeapObjsMem_split_mem H w.nd hpMem hHp] at hw
      dsimp only [LkHeapObj.atPtr] at hw; fperm hw
    have hEqHdr : hdr = eo.hdr := by
      have h1 := loadVal_cell64 hmR; have h2 := loadVal_cell64 hsplit
      rw [h1] at h2
      exact leanObjHdr_toWord_inj_z (Option.some.inj h2)
    subst hEqHdr
    obtain ⟨mR0, hH0, hRest0⟩ := sep_tighten_r hsplit
    obtain ⟨mR1, hH1, hRest1⟩ := sep_tighten_r hmR
    have hREq : mR0 = mR1 :=
      sep_fixedDom_cancel (hasFixedDom_cell64 p _) (hasFixedDom_cell64 p _) hH0 hH1
    subst hREq
    refine ⟨eo.hdr, Eq mR0, hH0, fun m' hm' => ?_⟩
    have hQ' := hk m' (sep_mono_r (fun _ h => h ▸ hRest1) hm')
    have hm'0 := sep_mono_r (fun _ h => h ▸ hRest0) hm'
    have hrc' : (lkIncRcN eo.hdr 1).rc ≠ 0#32 := lkIncRcN_never_zero eo.hdr 1 hwf.2.2.2.1
    have hFl := lkIncRcN_fields_z eo.hdr 1
    let eo' : LkHeapObj := { eo with hdr := lkIncRcN eo.hdr 1 }
    let H' : LkHeapMap := H.insert p eo'
    have hIncEq : H.incAtN p 1 = H' := by unfold LkHeapMap.incAtN; rw [hHp]
    rw [hIncEq]
    have hPayWf' : eo'.pay.Wf eo'.hdr eo'.cap := by
      have hpW := hwf.2.2.2.2.2.1
      cases hpy : eo.pay <;> rw [hpy] at hpW <;>
        simp only [eo', LkObjPayload.Wf, hFl.1, hFl.2.1] at hpW ⊢ <;> exact hpW
    have hCs' : LkObjCsSzWf eo' := fun a b hpy => by
      dsimp only [eo'] at hpy ⊢; rw [hFl.2.2]; exact hwf.2.2.2.2.2.2.1 a b hpy
    let w' : LkDecodeZoneData rt H' LkHeapMap.empty [] raw 0 AllocMap.empty :=
      { w with
        disjHQ := fun _ => Or.inr rfl,
        domH := fun q => by
          by_cases hqp : q = p
          · subst hqp; exact ⟨fun _ => hpMem, fun _ => ⟨eo', by simp [H', LkHeapMap.insert]⟩⟩
          · simp only [H', LkHeapMap.insert, hqp, ↓reduceIte]; exact w.domH q,
        rawDisj := fun q c hqc => by
          have ⟨h1, h2, h3, h4⟩ := w.rawDisj q c hqc
          have hqp : q ≠ p := fun heq => by subst heq; rw [hHp] at h1; cases h1
          refine ⟨by simp [H', LkHeapMap.insert, hqp, h1], h2, h3, fun r o lc hro hmb => ?_⟩
          rcases hro with hH | hQ
          · by_cases hrp : r = p
            · subst hrp; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hH
              subst hH; exact h4 r eo lc (Or.inl hHp) hmb
            · simp only [H', LkHeapMap.insert, hrp, ↓reduceIte] at hH
              exact h4 r o lc (Or.inl hH) hmb
          · exact h4 r o lc (Or.inr hQ) hmb,
        objWf := fun q o hqo => by
          rcases hqo with h1 | h2
          · by_cases hqp : q = p
            · subst hqp; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1
              subst h1
              exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hrc', hwf.2.2.2.2.1, hPayWf', hCs',
                hwf.2.2.2.2.2.2.2⟩
            · simp only [H', LkHeapMap.insert, hqp, ↓reduceIte] at h1
              exact w.objWf q o (Or.inl h1)
          · exact w.objWf q o (Or.inr h2),
        mpzWf := fun q o ma ms md ls lc hqo hpy => by
          rcases hqo with h1 | h2
          · by_cases hqp : q = p
            · subst hqp; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1
              subst h1; exact w.mpzWf q eo ma ms md ls lc (Or.inl hHp) hpy
            · simp only [H', LkHeapMap.insert, hqp, ↓reduceIte] at h1
              exact w.mpzWf q o ma ms md ls lc (Or.inl h1) hpy
          · exact w.mpzWf q o ma ms md ls lc (Or.inr h2) hpy,
        liveDom := fun q => by
          rw [w.liveDom q]
          refine Iff.intro (fun h => ?_) (fun h => ?_)
          · rcases h with h1 | h2 | h3 | h4 | h5 | ⟨r, o, lc, hro, hmb⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
            · rcases hro with hH | hQ
              · by_cases hrp : r = p
                · subst hrp; rw [hHp] at hH; cases hH
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨r, eo', lc, Or.inl (by simp [H', LkHeapMap.insert]), hmb⟩))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨r, o, lc, Or.inl (by simp [H', LkHeapMap.insert, hrp, hH]), hmb⟩))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inr hQ, hmb⟩))))
          · rcases h with h1 | h2 | h3 | h4 | h5 | ⟨r, o, lc, hro, hmb⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
            · rcases hro with hH | hQ
              · by_cases hrp : r = p
                · subst hrp; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hH
                  subst hH
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, eo, lc, Or.inl hHp, hmb⟩))))
                · simp only [H', LkHeapMap.insert, hrp, ↓reduceIte] at hH
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl hH, hmb⟩))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inr hQ, hmb⟩)))) }
    have hcongr : lkHeapObjsMem H' (w.addrs.erase p) = lkHeapObjsMem H (w.addrs.erase p) :=
      lkHeapObjsMem_congr (w.addrs.erase p) fun q hq => by
        have hne : q ≠ p := ne_of_mem_erase_nodup w.nd hq
        simp [H', LkHeapMap.insert, hne]
    have hObjs' : (w'.mem ⋆ F) m' := by
      dsimp only [LkDecodeZoneData.mem, w']
      rw [lkHeapObjsMem_split_mem H' w.nd hpMem (lkHeapMap_insert_self H p eo'), hcongr]
      dsimp only [LkHeapObj.atPtr, eo']; fperm hm'0
    exact ⟨hQ', lkDecodeZone_pack_z w' hObjs'⟩

/-- Non-last-ref / scalar `sfDecRealSpec` step on `SfZoneCore rt H raw` (`0` `ExtraLivePinSafe`!).
-/
theorem sfZoneCore_dec_nonLast (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt p : BitVec 64} {H : LkHeapMap} {raw : RawMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]}
    (hCond : p = 0#64 ∨ isTaggedScalar p = true ∨
      ∃ eo, H p = some eo ∧ lkRcIsLastRef eo.hdr.rc = false)
    (hCore : (SfZoneCore rt H raw ⋆ F) m)
    (hDec : sfDecRealSpec (rt, p, ()) m Q (fun _ _ _ _ => False)) :
    sfDecRealSpec (rt, p, ()) m
      (fun r m' => Q r m' ∧ (SfZoneCore rt (H.decSharedAt p) raw ⋆ F) m')
      (fun _ _ _ _ => False) :=
  sfDecRealSpec_conj hDec
    (lkDecDisjSpec_le_sfDecReal hnd _ _ _ _
      ⟨H, raw, F, hCore, Or.inl ⟨hCond, fun _ hm' => hm'⟩⟩)

/-- Freeing temporary-DAG `sfDecRealSpec` step on `SfZoneCore rt H raw` using `lkDecDisjSpec` +
`sfDecRealSpec_conj` — **ZERO `ExtraLivePinSafe`**, **ZERO `LkExtFramed`**, preserves `raw` AND
arbitrary separated frame `F` byte-for-byte! -/
theorem sfZoneCore_dec_freeTemp (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt root : BitVec 64} {H : LkHeapMap} {raw : RawMap} {o_root : LkHeapObj}
    {steps : Nat} {PostH : LkHeapMap → Prop}
    {D B : BitVec 64 → Prop} {parent : BitVec 64 → BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hRoot : H root = some o_root) (hLast : lkRcIsLastRef o_root.hdr.rc = true)
    (hRootD : D root) (hDag : TempDagWf H D B parent)
    (hDrop : LkWorklistDropOomSafe LkPersistMap.empty PostH steps root o_root (H.erase root)
      [] LkHeapMap.empty)
    (hCore : (SfZoneCore rt H raw ⋆ F) m)
    (hDec : sfDecRealSpec (rt, root, ()) m Q (fun _ _ _ _ => False)) :
    sfDecRealSpec (rt, root, ()) m
      (fun r m' => Q r m' ∧ ∃ H_new : LkHeapMap,
        TempDagPost H H_new D B ∧ (SfZoneCore rt H_new raw ⋆ F) m')
      (fun _ _ _ _ => False) :=
  sfDecRealSpec_conj hDec
    (lkDecDisjSpec_le_sfDecReal hnd _ _ _ _
      ⟨H, raw, F, hCore, Or.inr ⟨o_root, steps, _, hRoot, hLast,
        lkWorklistDropOomSafe_tempDagPost hRoot hRootD hDag hDrop,
        fun H' _ hp hm' => ⟨H', hp.2, hm'⟩⟩⟩)

/-! ## 4. `SfZoneEnvCore` & `sfOpsLkHeapDenFramedZone` (`0` `ExtraLivePinSafe`!) -/

/-- Exact unframed `SfZoneCore rt H raw ⋆ lkEnvLiveMemWf` with `cap ≠ 0 → raw es = some
(allocCap (cap * 32))`. ZERO `ExtraLivePinSafe`, ZERO `LkExtFramed`! -/
@[expose] def SfZoneEnvCoreAt (rt : BitVec 64) (H : LkHeapMap) (raw : RawMap) (envPtr : BitVec 64)
    (lkenv : LkEnv) (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32)
    (slots : List LkEnvSlot) (m : Mem 64) : Prop :=
  envPtr ≠ 0#64 ∧
  ((qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ tl.toNat = lkenv.trustLevel ∧
  slots.length = cap.toNat ∧
  (cap = 0#64 → es = 0#64 ∧ len = 0#64) ∧
  (cap ≠ 0#64 → es ≠ 0#64 ∧ (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
    cap.toNat * 32 ≤ allocCap (cap.toNat * 32) ∧ allocCap (cap.toNat * 32) ≤ 2 ^ 64 ∧
    raw es = some (allocCap (cap.toNat * 32))) ∧
  lkEnvCountUsed slots = len.toNat ∧
  LkEnvProbeWf slots ∧
  (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
    ∃ (nm : LkName) (ci : LkConstInfo),
      LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
      LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
  (∀ nm ci, lkenv.find? nm = some ci →
    ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
      LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci) ∧
  (∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64) ∧
  (SfZoneCore rt H raw ⋆
   lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
   (if cap = 0#64 then emp
    else lkEnvSlots es slots ⋆
         region (es + BitVec.ofNat 64 (cap.toNat * 32))
           (allocCap (cap.toNat * 32) - cap.toNat * 32))) m

/-- Existentially-packaged `SfZoneEnvCoreAt`. -/
@[expose] def SfZoneEnvCore (rt : BitVec 64) (H : LkHeapMap) (raw : RawMap) (envPtr : BitVec 64)
    (lkenv : LkEnv) (m : Mem 64) : Prop :=
  ∃ (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot),
    SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots m

theorem sfZoneEnvCoreAt_to_sfEnvLiveCoreAt {rt : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {envPtr es cap len tomb ver upGen : BitVec 64} {qi tl : BitVec 32}
    {slots : List LkEnvSlot} {lkenv : LkEnv} {m : Mem 64}
    (h : SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots m) :
    SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots m := by
  rcases h with ⟨hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp, hunu, hm⟩
  obtain ⟨w, hw⟩ := lkDecodeZone_unpack_z (by fperm hm : (SfZoneCore rt H raw ⋆ _) m)
  dsimp only [LkDecodeZoneData.mem] at hw
  refine ⟨w.regs, w.live, w.rm, w.addrs, w.nd, w.domH, fun p o ho => w.objWf p o (Or.inl ho),
    hne, hqi, htl, hsl, hc0, fun hcn =>
      let ⟨a, b, c, d, e, hr⟩ := hcne hcn
      ⟨a, b, c, d, e, w.rawInLive es _ hr⟩,
    hcnt, hpwf, hsnd, hcmp, hunu, ?_⟩
  have hm1 : (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H w.addrs) ⋆
       (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))))) m := by
    simp only [lkHeapObjsMem, sep_emp] at hw; fperm hw
  have hm2 := sep_mono (P' := LkDelStackIdleMem w.rm w.live)
    (fun _ hx => lkDelStackMem_nil_to_idle_z (live := w.live) w.delLen w.cap0 w.capPos hx) hm1
  fperm hm2

theorem sfZoneEnvCore_to_sfEnvLiveCore {rt : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {envPtr : BitVec 64} {lkenv : LkEnv} {m : Mem 64}
    (h : SfZoneEnvCore rt H raw envPtr lkenv m) :
    SfEnvLiveCore rt H envPtr lkenv m := by
  rcases h with ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots, hAt⟩
  exact ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots, sfZoneEnvCoreAt_to_sfEnvLiveCoreAt hAt⟩

theorem sfZoneEnvCore_of_empty {rt envPtr : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {F : Mem 64 → Prop} {m : Mem 64} (hne : envPtr ≠ 0#64)
    (hm : (SfZoneCore rt H raw ⋆
      lkEnvFullMem envPtr 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆ F) m) :
    (SfZoneEnvCore rt H raw envPtr {} ⋆ F) m := by
  have h1 : ((SfZoneCore rt H raw ⋆
      lkEnvFullMem envPtr 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆ emp) ⋆ F) m := by
    rw [sep_emp]; fperm hm
  refine sep_mono (fun _ hCore => ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 256#32, 0#32, [],
    hne, by decide, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h,
    by decide, lkEnvProbeWf_nil, (fun _ h => by cases h),
    (fun _ _ hf => by simp [LkEnv.find?] at hf), (fun _ h => by cases h), ?_⟩) h1
  simp only [↓reduceIte]; exact hCore

/-- Inductive ST refcount ownership certificate for `SfZoneCore` (`OwnedDropChainZone`),
extending `OwnedDropChain` with explicit `LkWorklistDropOomSafe` witnesses so freeing `rc = 1`
temporaries runs directly on `lkDecDisjSpec` with **ZERO `ExtraLivePinSafe`**! -/
inductive OwnedDropChainZone (S_prot : BitVec 64 → Prop) :
    LkHeapMap → List (BitVec 64) → Prop
  | nil {H : LkHeapMap} : OwnedDropChainZone S_prot H []
  | scalar {H : LkHeapMap} {o : BitVec 64} {rest : List (BitVec 64)} :
      (o = 0#64 ∨ isTaggedScalar o = true) →
      OwnedDropChainZone S_prot H rest →
      OwnedDropChainZone S_prot H (o :: rest)
  | nonLast {H : LkHeapMap} {o : BitVec 64} {obj : LkHeapObj} {rest : List (BitVec 64)} :
      H o = some obj →
      lkRcIsLastRef obj.hdr.rc = false →
      OwnedDropChainZone S_prot (H.insert o { obj with hdr := lkDecRc1 obj.hdr }) rest →
      OwnedDropChainZone S_prot H (o :: rest)
  | freeTemp {H : LkHeapMap} {o : BitVec 64} {obj : LkHeapObj}
      {steps : Nat} {PostH : LkHeapMap → Prop}
      {D B : BitVec 64 → Prop} {parent : BitVec 64 → BitVec 64} {rest : List (BitVec 64)} :
      H o = some obj →
      lkRcIsLastRef obj.hdr.rc = true →
      D o →
      (∀ x, D x → ¬ S_prot x) →
      TempDagWf H D B parent →
      LkWorklistDropOomSafe LkPersistMap.empty PostH steps o obj (H.erase o) [] LkHeapMap.empty →
      (∀ H', TempDagPost H H' D B → OwnedDropChainZone S_prot H' rest) →
      OwnedDropChainZone S_prot H (o :: rest)

/-- Concrete `denEnv` for `sfOpsLkHeapDenFramedZone` (`0` `ExtraLivePinSafe`!): tracks
`SfZoneEnvCoreAt rt H raw envPtr lkenv ...` AND `∀ bp ∈ kept, raw bp.2 = some (allocCap bp.1)`! -/
@[expose] def sfOpsDenEnvFramedZone (rt : BitVec 64)
    (addrs : LkTcCallbackAddrs) (opsPtr : BitVec 64)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop) (ExtFrame : Mem 64 → Prop)
    (kept : List (BitVec 64 × BitVec 64))
    (m : Mem 64) (envPtr : BitVec 64) (lkenv : LkEnv) : Prop :=
  ∃ (H : LkHeapMap) (raw : RawMap) (errBuf pad : BitVec 32) (F : Mem 64 → Prop)
    (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot),
    LkHeapLeOn (HeapReach H0 Roots) H0 H ∧
    (∀ bp ∈ kept, raw bp.2 = some (allocCap bp.1.toNat)) ∧
    (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
     lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
       addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
     ExtFrame ⋆ F) m

/-- Concrete `denOwn` for `sfOpsLkHeapDenFramedZone` (`0` `ExtraLivePinSafe` even for `os ≠ []`!):
packages `SfZoneEnvCoreAt` + `OwnedDropChainZone (SfProtected H0 Roots H slots) H os`! -/
@[expose] def sfOpsDenOwnFramedZone (rt : BitVec 64)
    (addrs : LkTcCallbackAddrs) (opsPtr : BitVec 64)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop) (ExtFrame : Mem 64 → Prop)
    (kept : List (BitVec 64 × BitVec 64))
    (m : Mem 64) (envPtr : BitVec 64) (lkenv : LkEnv) (os : List (BitVec 64)) : Prop :=
  ∃ (H : LkHeapMap) (raw : RawMap) (errBuf pad : BitVec 32) (F : Mem 64 → Prop)
    (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot),
    LkHeapLeOn (HeapReach H0 Roots) H0 H ∧
    (∀ bp ∈ kept, raw bp.2 = some (allocCap bp.1.toNat)) ∧
    (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
     lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
       addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
     ExtFrame ⋆ F) m ∧
    OwnedDropChainZone (SfProtected H0 Roots H slots) H os

theorem sfOpsDenEnvFramedZone_own_nil {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {lkenv : LkEnv} {m : Mem 64}
    (h : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv) :
    sfOpsDenOwnFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv [] := by
  rcases h with ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, hLe, hK, hm⟩
  exact ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, hLe, hK, hm, .nil⟩

theorem sfOpsDenOwnFramedZone_to_denEnv {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {lkenv : LkEnv} {m : Mem 64} {os : List (BitVec 64)}
    (h : sfOpsDenOwnFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv os) :
    sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv := by
  rcases h with ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, hLe, hK, hm, _⟩
  exact ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, hLe, hK, hm⟩

theorem sfOpsDenEnvFramedZone_to_sfOpsDenEnvFramedWf_false {rt : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv} {m : Mem 64}
    (h : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv) :
    sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) kept) false m envPtr lkenv := by
  rcases h with ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, hLe, hK, hm⟩
  have hOwn : SfScratchOwned (sfScratchOwn rt) kept m := fun bp hbp => by
    obtain ⟨m1, m2, hu, hd, hZ, _⟩ := sep_iff.mp (by fperm hm :
      (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆ _) m)
    have hsep : (SfZoneCore rt H raw ⋆
        ((lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq m2)) m := by
      have t : ((SfZoneCore rt H raw ⋆
          lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq m2) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hZ.2.2.2.2.2.2.2.2.2.2.2, rfl⟩
      fperm t
    exact sfZoneCore_scratchOwn_of_raw hsep (hK bp hbp)
  have hhm' : (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆ ExtFrame ⋆ F)) m := by fperm hm
  have h1 := sep_mono
    (P' := SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots)
    (fun _ hx => sfZoneEnvCoreAt_to_sfEnvLiveCoreAt hx) hhm'
  refine ⟨H, eb, pd, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, hLe, hOwn, by fperm h1,
    fun hf => absurd hf (by decide)⟩

/-- Concrete `LkHeapDen` built over `SfZoneEnvCore` with **ZERO `ExtraLivePinSafe`**! -/
@[expose] def sfOpsLkHeapDenFramedZone (rt : BitVec 64)
    (addrs : LkTcCallbackAddrs) (opsPtr : BitVec 64)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop) (ExtFrame : Mem 64 → Prop)
    (kept : List (BitVec 64 × BitVec 64))
    (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName) : LkHeapDen :=
  { (lkConcreteHeapDen rt).toLkHeapDenWith ((lkConcreteHeapDen rt).cvalHeapOf opsPtr)
      (fun m p v => ∃ H eE, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧ LiveExprIn H p eE ∧
        TrExprS env lkenv lps .empty eE v)
      (fun m p Δ => ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧
        LiveVLCtxIn env lkenv lps H m p Δ)
      (sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept) with
    denOwn := sfOpsDenOwnFramedZone rt addrs opsPtr H0 Roots ExtFrame kept }

end

#assert_std3 SfZoneCore
#assert_std3 lkDecodeInv_to_sfZoneCore
#assert_std3 sfZoneCore_to_liveHeapInvCore
#assert_std3 sfZoneCore_to_liveHeapInv
#assert_std3 sfZoneCore_raw_live
#assert_std3 sfZoneCore_scratchOwn_of_raw
#assert_std3 sfZoneCore_mheap_malloc_pres
#assert_std3 sfZoneCore_mheap_free_pres
#assert_std3 sfL1WpEnv_has_c0_mheap_malloc
#assert_std3 sfL1WpEnv_has_c0_mheap_free
#assert_std3 sfL1WpEnv_has_c0_mheap_realloc
#assert_std3 sfL1WpEnv_has_dec_disj
#assert_std3 sfL1WpEnv_has_dec_obj
#assert_std3 sfL1WpEnv_has_dec_ext_core
#assert_std3 sfL1WpEnv_has_dec_ext_or_decode
#assert_std3 sfDecRealSpec
#assert_std3 sfDecRealSpec_mono
#assert_std3 sfDecRealSpec_xfree
#assert_std3 sfDecRealSpec_conj
#assert_std3 lkDecDisjSpec_le_sfDecReal
#assert_std3 lkDecExtOrDecodeSpec_le_sfDecReal
#assert_std3 lkDecCoreSpec_le_sfDecReal
#assert_std3 sfZoneCore_inc_pres
#assert_std3 sfZoneCore_dec_nonLast
#assert_std3 sfZoneCore_dec_freeTemp
#assert_std3 SfZoneEnvCoreAt
#assert_std3 SfZoneEnvCore
#assert_std3 sfZoneEnvCoreAt_to_sfEnvLiveCoreAt
#assert_std3 sfZoneEnvCore_to_sfEnvLiveCore
#assert_std3 sfZoneEnvCore_of_empty
#assert_std3 OwnedDropChainZone
#assert_std3 sfOpsDenEnvFramedZone
#assert_std3 sfOpsDenOwnFramedZone
#assert_std3 sfOpsDenEnvFramedZone_own_nil
#assert_std3 sfOpsDenOwnFramedZone_to_denEnv
#assert_std3 sfOpsDenEnvFramedZone_to_sfOpsDenEnvFramedWf_false
#assert_std3 sfOpsLkHeapDenFramedZone

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZone
