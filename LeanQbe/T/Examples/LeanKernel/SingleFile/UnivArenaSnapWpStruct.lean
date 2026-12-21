/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# General Compiled-C0 Structural Validator WPs (`SingleFile/UnivArenaSnapWpStruct`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `0` `sorry`,
`0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, `100%` direct `#assert_std3`) Wave-E Round-2
closure of `[P0-4]` Part 1 (`lk_expr_check_structural` across ALL 12 `LkExpr` constructors!):

1. **Reusable `MultiHeapInv` + `LkHashMap` + Dynamic Pair/Word Stack Infrastructure:**
   - `sfHmapLive`, `SfVisOk`, `SfLiveHeapInFrame`, `sfVis_getOr_step`, `sfVis_insert_step`,
     `sfVis_destroy_step`, `sfArray64_focus_pair_bv`, `sfArray64_unfocus_pair_bv`,
     `sfArray64_realloc_step`, `sfArray64_realloc8_step`, `sfCanonΓL1_has_hmap_insert_sem`.
2. **General `lk_level_check_with_vis` at `lparams = 0#64` (ALL 6 `LkLevel` ctors):**
   - `sfLevelCheckWithVis0Spec`, `lk_level_check_with_vis_gen0_wp`,
     `sfCanonΓL1_has_level_check_with_vis_gen0`.
3. **General `lk_expr_check_structural` (ALL 12 `LkExpr` ctors, OOM-safe, `0` leaks):**
   - `sfExprCheckStructuralGenSpec`, `sfExprCheckStructuralGenSpec_mono`,
     `lk_expr_check_structural_gen_wp`, `sfCanonΓL1_has_expr_check_structural_gen`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpStruct

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open Runtime.LeanObj Runtime.HashMap Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsContainers
open Runtime.ProofsHashMap
open Core.Spec Core.Expr Core.Level Core.Name Core.ProofsData
open Env.Environment Env.Spec
open Kernel FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL1Check
open UnivHeapDen UnivAddDeclCoreWpBase UnivTcCicEnvWpBase UnivTcCicEnvWpLvlChk UnivArenaDriverWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpStruct leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1

private theorem list_sub_filt_s {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys := h ▸ List.filter_sublist

private theorem bv64_add_toNat_s {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_sub1_toNat_s {a : BitVec 64} (h : 0 < a.toNat) :
    (a - (1 : BitVec 64)).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
    show ((1 : BitVec 64)).toNat = 1 from rfl]

private theorem leanObjHdr_toWord_fields_s (hdr : LeanObjHdr) :
    (hdr.toWord >>> (56 : Nat)).setWidth 32 = hdr.tag.setWidth 32 ∧
    ((hdr.toWord >>> (48 : Nat)) &&& 255#64).setWidth 32 = hdr.other.setWidth 32 ∧
    ((hdr.toWord >>> (32 : Nat)) &&& 65535#64) = hdr.csSz.setWidth 64 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := leanObjHdr_toWord_tag hdr
    have h2 : (hdr.toWord >>> (56 : Nat)) = (hdr.toWord >>> (56 : Nat)) &&& 255#64 := by
      apply BitVec.eq_of_toNat_eq
      have hlt : (hdr.toWord >>> (56 : Nat)).toNat < 256 := by
        rw [BitVec.toNat_ushiftRight]; have := hdr.toWord.isLt; omega
      rw [BitVec.toNat_and]; change _ = _ &&& 255
      rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt hlt]
    rw [h2, h1]; exact BitVec.setWidth_setWidth_of_le hdr.tag (by decide)
  · rw [leanObjHdr_toWord_other hdr]; exact BitVec.setWidth_setWidth_of_le hdr.other (by decide)
  · have hcs := congrArg LeanObjHdr.csSz (LeanObjHdr.fromWord_toWord hdr)
    have hEq : hdr.csSz = BitVec.setWidth 16 (hdr.toWord >>> (32 : Nat)) := hcs.symm
    rw [hEq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have hlt : (hdr.toWord >>> (32 : Nat)).toNat % 65536 < 2 ^ 64 := by omega
    rw [show (65535#64 : BitVec 64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show 2 ^ 16 = 65536 from rfl, Nat.mod_eq_of_lt hlt]

private theorem leanObjHdr_atPtr_eq_s {p : BitVec 64} {h1 h2 : LeanObjHdr}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm1 : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ R1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ R2) m) : h1 = h2 := by
  have heq : h1.toWord = h2.toWord :=
    Option.some.inj ((loadVal_cell64 (m := m) hm1).symm.trans (loadVal_cell64 (m := m) hm2))
  rw [← LeanObjHdr.fromWord_toWord h1, ← LeanObjHdr.fromWord_toWord h2, heq]

private theorem list_exists_snoc_s {α : Type} : ∀ {xs : List α}, xs ≠ [] → ∃ ys y, xs = ys ++ [y]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: tl, _ =>
    let ⟨ys, z, hz⟩ := list_exists_snoc_s (xs := y :: tl) (by simp)
    ⟨x :: ys, z, by simp [hz]⟩

private theorem bytesOf_i64_take_s (xs : List (BitVec 64)) :
    ∀ k : Nat, bytesOf (t := i64) (xs.take k) = (bytesOf (t := i64) xs).take (8 * k) := by
  induction xs with
  | nil => intro k; simp [bytesOf]
  | cons x tl ih =>
    intro k; cases k with
    | zero => simp [bytesOf]
    | succ j =>
      simp only [List.take_succ_cons, bytesOf, show 8 * (j + 1) = 8 + 8 * j by omega]
      change Int.toBytes 8 x.toInt ++ bytesOf (t := i64) (tl.take j) =
        (Int.toBytes 8 x.toInt ++ bytesOf (t := i64) tl).take (8 + 8 * j)
      rw [ih j, List.take_append, Int.toBytes_length, Nat.add_sub_cancel_left,
        List.take_of_length_le (l := Int.toBytes 8 x.toInt) (by rw [Int.toBytes_length]; omega)]

public section

/-- Extend a base `AllocMap` by an optional `LkHashMap` backing array `(visE, visAC)`. -/
@[expose] def sfHmapLive (visE : BitVec 64) (visAC : Nat) (liveBase : AllocMap) : AllocMap :=
  if visE = 0#64 then liveBase else AllocMap.insert liveBase visE visAC

/-- Well-formedness of a scratch `LkHashMap` `(visE, visCap, visLen, visEs, visAC)` over
`liveBase` (`Sem := fun _ _ => True`). -/
@[expose] def SfVisOk (liveBase : AllocMap) (visE visCap visLen : BitVec 64)
    (visEs : List (BitVec 64 × BitVec 64 × BitVec 64)) (visAC : Nat) : Prop :=
  (visE ≠ 0#64 → liveBase visE = none) ∧
  (visE = 0#64 ↔ visCap = 0#64) ∧
  (visE = 0#64 → visLen = 0#64) ∧
  (visE ≠ 0#64 →
    visEs.length = visCap.toNat ∧ visCap.toNat ≤ 0x08000000 ∧
    visLen.toNat ≤ visCap.toNat ∧ lkHmapCountUsed visEs ≤ visLen.toNat ∧
    visCap.toNat * 24 ≤ visAC ∧ visAC ≤ 2 ^ 64 ∧
    (∀ e ∈ visEs, e.2.2 = 0#64 ∨ e.2.2 = 1#64))

/-- Runtime-independent live-heap footprint inside a frozen frame memory `mR` relative to base
`live0`, invariant across all temporary `MultiHeapInv` scratch allocations/rehashes/frees! -/
@[expose] def SfLiveHeapInFrame (rt : BitVec 64) (H : LkHeapMap) (live0 : AllocMap)
    (mR : Mem 64) : Prop :=
  ∃ (rm : LkRtMeta) (addrs : List (BitVec 64)) (F : Mem 64 → Prop),
    addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
    (∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live0 p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      LkObjCsSzWf o ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live0 mpD = some lcap)) ∧
    (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆ F) mR

theorem sfLiveHeapInFrame_of_inv {rt : BitVec 64} {H : LkHeapMap}
    {regs0 : List RegionEntry} {live0 : AllocMap} {m0 mR : Mem 64}
    (hinv0 : LkLiveHeapInv rt H m0)
    (hm0 : (MultiHeapInv rt regs0 live0 ⋆ Eq mR) m0) :
    SfLiveHeapInFrame rt H live0 mR := by
  rcases hinv0 with ⟨F, hsep⟩
  obtain ⟨mCore, mF, hu0, hd0, ⟨regsH, liveH, rm, addrs, hnd, hdom, hwf, hmCore⟩, hF⟩ :=
    sep_iff.mp hsep
  have hAll : (MultiHeapInv rt regsH liveH ⋆
      (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆ F)) m0 := by
    have t : ((MultiHeapInv rt regsH liveH ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ F) m0 :=
      sep_iff.mpr ⟨mCore, mF, hu0, hd0, hmCore, hF⟩
    fperm t
  obtain ⟨mA, mB, huA, hdA, hA, hB⟩ := sep_iff.mp hAll
  obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split (sep_iff.mpr ⟨mA, mB, huA, hdA, hA, rfl⟩) hm0
  exact ⟨rm, addrs, F, hnd, hdom, hwf, hB⟩

theorem sfLiveHeapInFrame_to_inv {rt : BitVec 64} {H : LkHeapMap}
    {regs1 : List RegionEntry} {live0 live1 : AllocMap} {Extra : Mem 64 → Prop} {mR m1 : Mem 64}
    (hFr : SfLiveHeapInFrame rt H live0 mR)
    (hSub : ∀ p c, live0 p = some c → live1 p = some c)
    (hm1 : (MultiHeapInv rt regs1 live1 ⋆ Extra ⋆ Eq mR) m1) :
    LkLiveHeapInv rt H m1 := by
  rcases hFr with ⟨rm, addrs, F, hnd, hdom, hwf, hB⟩
  have h1 : ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆
      (Extra ⋆ F)) m1 := by
    have hm1' : (Eq mR ⋆ (MultiHeapInv rt regs1 live1 ⋆ Extra)) m1 := by fperm hm1
    have h1' := sep_mono (P := Eq mR) (P' := lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆ F)
      (fun _ heq => heq ▸ hB) hm1'
    fperm h1'
  obtain ⟨mC1, mE1, hu1, hd1, hC1, hE1⟩ := sep_iff.mp h1
  exact ⟨Extra ⋆ F, sep_iff.mpr ⟨mC1, mE1, hu1, hd1,
    ⟨regs1, live1, rm, addrs, hnd, hdom, fun p o hp =>
      let ⟨a, b, c, d, elv, f, g, h⟩ := hwf p o hp
      ⟨a, b, c, d, hSub p o.cap elv, f, g, fun mpD lcap hm =>
        let ⟨x, y, z⟩ := h mpD lcap hm; ⟨x, y, hSub mpD lcap z⟩⟩, hC1⟩, hE1⟩⟩

theorem sfHmapLive_sub {visE : BitVec 64} {visAC : Nat} {liveBase : AllocMap}
    (hNone : visE ≠ 0#64 → liveBase visE = none) :
    ∀ p c, liveBase p = some c → sfHmapLive visE visAC liveBase p = some c := by
  intro p c hp; unfold sfHmapLive
  by_cases hv : visE = 0#64
  · rw [ite_eq_left hv]; exact hp
  · rw [ite_eq_right hv]
    have hne : p ≠ visE := fun h => by subst h; rw [hNone hv] at hp; cases hp
    rw [AllocMap.insert_ne _ hne]; exact hp

theorem sfHmapLive_insert_comm {visE stk : BitVec 64} {visAC sCap : Nat}
    {liveBase : AllocMap} (hnone : sfHmapLive visE visAC liveBase stk = none) :
    AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap =
      sfHmapLive visE visAC (AllocMap.insert liveBase stk sCap) := by
  funext q; unfold sfHmapLive
  by_cases hv0 : visE = 0#64
  · rw [ite_eq_left hv0, ite_eq_left hv0]
  · rw [ite_eq_right hv0, ite_eq_right hv0]
    have hne : stk ≠ visE := fun h => by
      subst h; unfold sfHmapLive at hnone; rw [ite_eq_right hv0, AllocMap.insert_self] at hnone
      cases hnone
    by_cases hqs : q = stk
    · subst hqs; rw [AllocMap.insert_self, AllocMap.insert_ne _ hne, AllocMap.insert_self]
    · by_cases hqv : q = visE
      · subst hqv; rw [AllocMap.insert_ne _ hqs, AllocMap.insert_self, AllocMap.insert_self]
      · rw [AllocMap.insert_ne _ hqs, AllocMap.insert_ne _ hqv,
          AllocMap.insert_ne _ hqv, AllocMap.insert_ne _ hqs]

theorem sfVis_getOr_step {liveBase : AllocMap} {vis k visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {visAC : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hV : SfVisOk liveBase visE visCap visLen visEs visAC)
    (hm : (lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
      lkSlot24BufFoot visE visCap visEs visAC ⋆ R) m)
    (hQ : ∀ cv, Q (cv, ()) m) :
    lkHmapGetOrSpec (vis, k, 0#64, ()) m Q X := by
  dsimp only [lkHmapGetOrSpec]
  refine ⟨visE, visCap, visLen, 0#64, visEs,
    (if visE = 0#64 then emp
     else region (visE + BitVec.ofNat 64 (visCap.toNat * 24))
            (visAC - visCap.toNat * 24)) ⋆ R,
    fun _ he0 => ⟨(hV.2.2.2 he0).1, by have := (hV.2.2.2 he0).2.1; omega⟩, ?_, hQ _⟩
  unfold lkSlot24BufFoot at hm
  by_cases he0 : visE = 0#64
  · rw [ite_eq_left he0] at hm; rw [ite_eq_left he0, ite_eq_left (Or.inr he0)]
    simp only [sep_emp] at hm ⊢; fperm hm
  · have hc0 : visCap ≠ 0#64 := fun h => he0 (hV.2.1.mpr h)
    rw [ite_eq_right he0] at hm
    rw [ite_eq_right he0, ite_eq_right (not_or.mpr ⟨hc0, he0⟩)]; fperm hm

theorem sfVis_insert_step {rt vis key val : BitVec 64} {regs : List RegionEntry}
    {liveBase : AllocMap} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {visAC : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hV : SfVisOk liveBase visE visCap visLen visEs visAC)
    (hm : (MultiHeapInv rt regs (sfHmapLive visE visAC liveBase) ⋆
      lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
      lkSlot24BufFoot visE visCap visEs visAC ⋆ R) m)
    (hQ : ∀ ok regs' visE' visCap' visLen' visEs' visAC' m',
      SameRegionsGeom regs regs' →
      SfVisOk liveBase visE' visCap' visLen' visEs' visAC' →
      (MultiHeapInv rt regs' (sfHmapLive visE' visAC' liveBase) ⋆
        lkHmapHdrMem vis visE' visCap' visLen' 0#64 ⋆
        lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆ R) m' →
      Q (ok, ()) m') :
    lkHmapInsertSemSpec (rt, vis, key, val, ()) m Q X := by
  have hwf0 : LkHmapStateWf (sfHmapLive visE visAC liveBase) (fun _ _ => True)
      visE visCap visLen 0#64 visEs visAC := by
    refine ⟨rfl, hV.2.1, hV.2.2.1, fun hne => ?_⟩
    obtain ⟨a, b, c, d, e, f, g⟩ := hV.2.2.2 hne
    exact ⟨a, b, c, d, e, f, by unfold sfHmapLive; rw [ite_eq_right hne, AllocMap.insert_self],
      g, fun _ _ _ => trivial⟩
  refine ⟨regs, sfHmapLive visE visAC liveBase, fun _ _ => True, visE, visCap, visLen, 0#64,
    visEs, visAC, R, hwf0, hm, fun ok m' ⟨regs', live', visE', visCap', visLen', tombs',
      visEs', visAC', hgeom, hlvCase, hwf', hm'⟩ => ?_⟩
  rcases hwf' with ⟨rfl, hec', hzero', hnz'⟩
  have hEqAndNone : (visE' ≠ 0#64 → liveBase visE' = none) ∧
      live' = sfHmapLive visE' visAC' liveBase := by
    rcases hlvCase with ⟨rfl, rfl, rfl⟩ | ⟨hne', hnone', rfl⟩
    · exact ⟨hV.1, rfl⟩
    · have hbaseNone : liveBase visE' = none := by
        unfold sfHmapLive at hnone'
        by_cases hv0 : visE = 0#64
        · rw [ite_eq_left hv0] at hnone'; exact hnone'
        · rw [ite_eq_right hv0] at hnone'
          by_cases hEq : visE' = visE
          · subst hEq; rw [AllocMap.insert_self] at hnone'; cases hnone'
          · rw [AllocMap.insert_ne _ hEq] at hnone'; exact hnone'
      refine ⟨fun _ => hbaseNone, ?_⟩
      funext q; unfold sfHmapLive; rw [ite_eq_right hne']
      by_cases hv0 : visE = 0#64
      · rw [ite_eq_left hv0, ite_eq_left hv0]
      · rw [ite_eq_right hv0, ite_eq_right hv0]
        have hnePair : visE' ≠ visE := fun hEq => by
          subst hEq; unfold sfHmapLive at hnone'
          rw [ite_eq_right hv0, AllocMap.insert_self] at hnone'; cases hnone'
        by_cases hq1 : q = visE
        · subst hq1; rw [AllocMap.erase_self, AllocMap.insert_ne _ hnePair.symm]
          exact (hV.1 hv0).symm
        · rw [AllocMap.erase_ne _ hq1]
          by_cases hq2 : q = visE'
          · subst hq2; rw [AllocMap.insert_self, AllocMap.insert_self]
          · rw [AllocMap.insert_ne _ hq2, AllocMap.insert_ne _ hq1, AllocMap.insert_ne _ hq2]
  rw [hEqAndNone.2] at hm'
  exact hQ ok regs' visE' visCap' visLen' visEs' visAC' m' hgeom
    ⟨hEqAndNone.1, hec', hzero', fun hne =>
      let ⟨a, b, c, d, e, f, _, g, _⟩ := hnz' hne; ⟨a, b, c, d, e, f, g⟩⟩ hm'

theorem sfVis_destroy_step {rt vis : BitVec 64} {regs : List RegionEntry}
    {liveBase : AllocMap} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {visAC : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hV : SfVisOk liveBase visE visCap visLen visEs visAC)
    (hm : (MultiHeapInv rt regs (sfHmapLive visE visAC liveBase) ⋆
      lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
      lkSlot24BufFoot visE visCap visEs visAC ⋆ R) m)
    (hQ : ∀ regs' m', SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' liveBase ⋆ lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆ R) m' →
      Q () m') :
    lkHmapDestroySpec (rt, vis, ()) m Q X := by
  dsimp only [lkHmapDestroySpec]
  refine ⟨regs, sfHmapLive visE visAC liveBase, visE, visCap, visLen, 0#64, R, ?_⟩
  by_cases hv0 : visE = 0#64
  · rw [ite_eq_left hv0]
    unfold sfHmapLive lkSlot24BufFoot at hm; rw [ite_eq_left hv0, ite_eq_left hv0, sep_emp] at hm
    refine ⟨by subst hv0; fperm hm, fun m' hm' => ?_⟩
    unfold sfHmapLive at hm'; rw [ite_eq_left hv0] at hm'
    exact hQ regs m' (SameRegionsGeom.refl _) hm'
  · rw [ite_eq_right hv0]
    obtain ⟨hesLen, hcapLe, _, _, hcapAC, hACfit, _⟩ := hV.2.2.2 hv0
    have hA : ∀ (base : BitVec 64) (xs : List (BitVec 64 × BitVec 64 × BitVec 64)) (mx : Mem 64),
        xs.length * 24 ≤ 2 ^ 64 → lkSlot24Array base xs mx →
        region base (xs.length * 24) mx := by
      intro base xs; induction xs generalizing base with
      | nil => intro mx _ hmx; simpa [lkSlot24Array, region_zero] using hmx
      | cons a tl ih =>
        intro mx hlt hmx; unfold lkSlot24Array lkSlot24Cell at hmx
        have h3 : (array64 base [a.1, a.2.1, a.2.2] ⋆ lkSlot24Array (base + 24#64) tl) mx := by
          simp only [array64, sep_emp, BitVec.add_assoc]; fperm hmx
        have hR24 := sep_mono (P' := region base 24)
          (fun _ ha => array64_to_region (by simp) ha) h3
        have hRtl := sep_mono_r (Q' := region (base + 24#64) (tl.length * 24))
          (fun _ ht => ih (base + 24#64) _ (by simp at hlt; omega) ht) hR24
        rw [region_merge_eq (a := base) (n1 := 24) (n2 := tl.length * 24)
          (n := (a :: tl).length * 24) (by simp; omega) (by omega)] at hRtl
        exact hRtl
    have hFoot : ∀ mx, lkSlot24BufFoot visE visCap visEs visAC mx → region visE visAC mx := by
      intro mx hmx; unfold lkSlot24BufFoot at hmx; rw [ite_eq_right hv0] at hmx
      have h1 := sep_mono (P' := region visE (visCap.toNat * 24))
        (fun _ ha => hesLen ▸ hA visE visEs _ (by omega) ha) hmx
      rw [region_merge_eq (a := visE) (n1 := visCap.toNat * 24)
        (n2 := visAC - visCap.toNat * 24) (n := visAC) (by omega) hACfit] at h1
      exact h1
    have hreg := sep_mono (P' := region visE visAC) hFoot
      (by fperm hm : (lkSlot24BufFoot visE visCap visEs visAC ⋆
        (MultiHeapInv rt regs (sfHmapLive visE visAC liveBase) ⋆
         lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ R)) m)
    refine ⟨visAC, by unfold sfHmapLive; rw [ite_eq_right hv0, AllocMap.insert_self],
      by fperm hreg, fun regs' m' hg' hm' => ?_⟩
    have hEr : AllocMap.erase (sfHmapLive visE visAC liveBase) visE = liveBase := by
      funext q; unfold sfHmapLive AllocMap.erase AllocMap.insert; rw [ite_eq_right hv0]
      by_cases hq : q = visE; · subst hq; simp [hV.1 hv0]
      · simp [hq]
    rw [hEr] at hm'; exact hQ regs' m' hg' hm'

/-- Rest of pair-stack `array64` around slot `idx`. -/
@[expose] def SfStkPairRest (stk : BitVec 64) (ws : List (BitVec 64)) (idx : Nat)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 stk (ws.take (2 * idx)) ⋆
  array64 (stk + BitVec.ofNat 64 (16 * idx + 16)) (ws.drop (2 * idx + 2)) ⋆ R

private theorem bv64_stk_addr0_s (stk t : BitVec 64) (ht : t.toNat ≤ 0x01000000) :
    stk + (t <<< (1 : Nat)) * (8 : BitVec 64) = stk + BitVec.ofNat 64 (16 * t.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show ((8 : BitVec 64)).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_stk_addr1_s (stk t : BitVec 64) (ht : t.toNat ≤ 0x01000000) :
    stk + ((t <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (16 * t.toNat + 8) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show ((1 : BitVec 64)).toNat = 1 from rfl, show ((8 : BitVec 64)).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem sfArray64_focus_pair_bv {stk t : BitVec 64} {ws : List (BitVec 64)} {idx : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ht : t.toNat = idx) (htLe : idx ≤ 0x01000000)
    (hidx : 2 * idx + 1 < ws.length) (_hfit : 8 * ws.length < 2 ^ 64)
    (hm : (array64 stk ws ⋆ R) m) :
    (cell64 (stk + (t <<< (1 : Nat)) * (8 : BitVec 64)) (ws[2 * idx]'(by omega)) ⋆
     cell64 (stk + ((t <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)) (ws[2 * idx + 1]'hidx) ⋆
     SfStkPairRest stk ws idx R) m := by
  rw [bv64_stk_addr0_s stk t (by omega), bv64_stk_addr1_s stk t (by omega), ht]
  have hsp1 : ws = ws.take (2 * idx) ++
      (ws[2 * idx]'(by omega) :: ws[2 * idx + 1]'hidx :: ws.drop (2 * idx + 2)) := by
    have h0 := (List.take_append_drop (2 * idx) ws).symm
    have hd1 := List.drop_eq_getElem_cons (i := 2 * idx) (l := ws) (by omega)
    have hd2 := List.drop_eq_getElem_cons (i := 2 * idx + 1) (l := ws) hidx
    rw [hd1, hd2] at h0; exact h0
  have htl : (ws.take (2 * idx)).length = 2 * idx := by rw [List.length_take]; omega
  have ha1 : array64 stk ws = (array64 stk (ws.take (2 * idx)) ⋆
      array64 (stk + BitVec.ofNat 64 (16 * idx))
        (ws[2 * idx]'(by omega) :: ws[2 * idx + 1]'hidx :: ws.drop (2 * idx + 2))) := by
    have h0 : array64 stk ws = array64 stk (ws.take (2 * idx) ++
        (ws[2 * idx]'(by omega) :: ws[2 * idx + 1]'hidx :: ws.drop (2 * idx + 2))) :=
      congrArg (array64 stk) hsp1
    rw [h0, array64_append, htl, show 8 * (2 * idx) = 16 * idx by omega]
  rw [ha1, array64_cons, array64_cons] at hm
  have h1 : stk + BitVec.ofNat 64 (16 * idx) + 8 = stk + BitVec.ofNat 64 (16 * idx + 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 16 * idx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * idx + 8 < 2 ^ 64)]
  have h2 : stk + BitVec.ofNat 64 (16 * idx + 8) + 8 = stk + BitVec.ofNat 64 (16 * idx + 16) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 16 * idx + 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * idx + 16 < 2 ^ 64)]
  rw [h1, h2] at hm; unfold SfStkPairRest; fperm hm

theorem sfArray64_unfocus_pair_bv {stk t v0 v1 : BitVec 64} {ws : List (BitVec 64)} {idx : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (stk + (t <<< (1 : Nat)) * (8 : BitVec 64)) v0 ⋆
     cell64 (stk + ((t <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)) v1 ⋆
     SfStkPairRest stk ws idx R) m)
    (ht : t.toNat = idx) (htLe : idx ≤ 0x01000000)
    (hidx : 2 * idx + 1 < ws.length) (_hfit : 8 * ws.length < 2 ^ 64) :
    (array64 stk ((ws.set (2 * idx) v0).set (2 * idx + 1) v1) ⋆ R) m := by
  rw [bv64_stk_addr0_s stk t (by omega), bv64_stk_addr1_s stk t (by omega), ht] at hm
  have hsp : (ws.set (2 * idx) v0).set (2 * idx + 1) v1 =
      ws.take (2 * idx) ++ (v0 :: v1 :: ws.drop (2 * idx + 2)) := by
    apply List.ext_getElem (by simp; omega)
    intro j hj1 hj2
    have htl : (ws.take (2 * idx)).length = 2 * idx := by rw [List.length_take]; omega
    by_cases hlt : j < 2 * idx
    · rw [List.getElem_append_left (by omega), List.getElem_take,
        List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    · rw [List.getElem_append_right (by omega)]; simp only [htl]
      by_cases hj0 : j = 2 * idx
      · subst hj0; simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [List.getElem_set_ne (by omega), List.getElem_set_self]
      · by_cases hj1' : j = 2 * idx + 1
        · subst hj1'; simp only [show 2 * idx + 1 - 2 * idx = 1 by omega, List.getElem_cons_succ,
            List.getElem_cons_zero, List.getElem_set_self]
        · have hge2 : j - 2 * idx = (j - (2 * idx + 2)) + 2 := by omega
          simp only [hge2, List.getElem_cons_succ, List.getElem_drop,
            show 2 * idx + 2 + (j - (2 * idx + 2)) = j by omega]
          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  have h1 : stk + BitVec.ofNat 64 (16 * idx) + 8 = stk + BitVec.ofNat 64 (16 * idx + 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 16 * idx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * idx + 8 < 2 ^ 64)]
  have h2 : stk + BitVec.ofNat 64 (16 * idx + 8) + 8 = stk + BitVec.ofNat 64 (16 * idx + 16) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 16 * idx + 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * idx + 16 < 2 ^ 64)]
  have ha : array64 stk ((ws.set (2 * idx) v0).set (2 * idx + 1) v1) =
      (array64 stk (ws.take (2 * idx)) ⋆
       cell64 (stk + BitVec.ofNat 64 (16 * idx)) v0 ⋆
       cell64 (stk + BitVec.ofNat 64 (16 * idx + 8)) v1 ⋆
       array64 (stk + BitVec.ofNat 64 (16 * idx + 16)) (ws.drop (2 * idx + 2))) := by
    rw [hsp, array64_append, List.length_take, Nat.min_eq_left (by omega),
      show 8 * (2 * idx) = 16 * idx by omega, array64_cons, array64_cons, h1, h2]; ac_rfl
  rw [ha]; unfold SfStkPairRest at hm; fperm hm

/-- `MultiHeapInv`-direct `c0_mheap_realloc` helper for `cap * 16` pair stacks (`2 * cap`
`u64`s). -/
theorem sfArray64_realloc_step {rt stk ncap cap : BitVec 64} {sCap : Nat}
    {ws : List (BitVec 64)} {regs : List RegionEntry} {liveRest : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hstk0 : stk ≠ 0#64) (hcapPos : 0 < cap.toNat) (hcapLe : cap.toNat ≤ ncap.toNat)
    (hncapLe : ncap.toNat ≤ 0x01000000) (hwsLen : ws.length = 2 * cap.toNat)
    (hsCapLe : 16 * cap.toNat ≤ sCap) (hsCapFit : sCap ≤ 2 ^ 64)
    (hlvNone : liveRest stk = none)
    (hm : (MultiHeapInv rt regs (AllocMap.insert liveRest stk sCap) ⋆
      array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
      F) m)
    (hQ : ∀ np m',
      ((np = 0#64 ∧
        (MultiHeapInv rt regs (AllocMap.insert liveRest stk sCap) ⋆
          array64 stk ws ⋆
          region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆ F) m') ∨
       (∃ regs' newCap ws', SameRegionsGeom regs regs' ∧
         np ≠ 0#64 ∧ 16 * ncap.toNat ≤ newCap ∧ newCap ≤ 2 ^ 64 ∧
         liveRest np = none ∧ ws'.length = 2 * ncap.toNat ∧ ws'.take (2 * cap.toNat) = ws ∧
         (MultiHeapInv rt regs' (AllocMap.insert liveRest np newCap) ⋆
           array64 np ws' ⋆
           region (np + BitVec.ofNat 64 (16 * ncap.toNat)) (newCap - 16 * ncap.toNat) ⋆
           F) m')) →
      Q (np, ()) m') :
    c0MheapReallocSpec (rt, stk, ncap <<< (4 : Nat), ()) m Q X := by
  have h16n : (ncap <<< (4 : Nat)).toNat = 16 * ncap.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 4 = 16 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hnsz0 : (ncap <<< (4 : Nat)) ≠ 0#64 := fun h => by
    have ht := congrArg BitVec.toNat h; rw [h16n] at ht
    change 16 * ncap.toNat = 0 at ht; omega
  have hBytesLen : (bytesOf (t := i64) ws).length = 16 * cap.toNat := by
    rw [bytesOf_i64_length, hwsLen]; omega
  obtain ⟨mReg, mRest0, hu0, hd0, ⟨tailBs, htailLen, htailM⟩, hRest0⟩ := sep_iff.mp (by fperm hm :
    (region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
      (MultiHeapInv rt regs (AllocMap.insert liveRest stk sCap) ⋆ array64 stk ws ⋆ F)) m)
  have hmComb : (MultiHeapInv rt regs (AllocMap.insert liveRest stk sCap) ⋆
      bytes stk (bytesOf (t := i64) ws ++ tailBs) ⋆ F) m := by
    have h0 : (array64 stk ws ⋆
        (MultiHeapInv rt regs (AllocMap.insert liveRest stk sCap) ⋆
         bytes (stk + BitVec.ofNat 64 (16 * cap.toNat)) tailBs ⋆ F)) m := by
      have h' : (bytes (stk + BitVec.ofNat 64 (16 * cap.toNat)) tailBs ⋆
          (MultiHeapInv rt regs (AllocMap.insert liveRest stk sCap) ⋆
           array64 stk ws ⋆ F)) m := sep_iff.mpr ⟨mReg, mRest0, hu0, hd0, htailM.symm, hRest0⟩
      fperm h'
    have h1 := sep_mono (P' := bytes stk (bytesOf (t := i64) ws))
      (fun _ ha => array64_to_bytes stk ws (by omega) _ ha) h0
    have hsp := bytes_append_split stk (bytesOf (t := i64) ws) tailBs (16 * cap.toNat)
      hBytesLen (by rw [List.length_append, hBytesLen, htailLen]; omega)
    have h2 : ((bytes stk (bytesOf (t := i64) ws) ⋆
        bytes (stk + BitVec.ofNat 64 (16 * cap.toNat)) tailBs) ⋆
        (MultiHeapInv rt regs (AllocMap.insert liveRest stk sCap) ⋆ F)) m := by fperm h1
    rw [← hsp] at h2; fperm h2
  dsimp only [c0MheapReallocSpec]; rw [ite_eq_right hstk0]
  refine ⟨regs, AllocMap.insert liveRest stk sCap, F, sCap, bytesOf (t := i64) ws ++ tailBs,
    AllocMap.insert_self liveRest stk sCap,
    by rw [List.length_append, hBytesLen, htailLen]; omega, hmComb, ?_⟩
  rw [ite_eq_right hnsz0]; intro np m' hres
  rcases hres with ⟨rfl, _, hmF⟩ | ⟨regs', newCap, bs', hgeom, hnp0, _, hnszLe, _, _, _, hfit',
      hErNone, hbs'Len, htake, hm'⟩
  · have hsp := bytes_append_split stk (bytesOf (t := i64) ws) tailBs (16 * cap.toNat)
      hBytesLen (by rw [List.length_append, hBytesLen, htailLen]; omega)
    rw [hsp] at hmF
    obtain ⟨ws0, hws0L, hws0B, hws0Eq⟩ := bytes_to_array64 (p := stk) (k := 2 * cap.toNat)
      (bs := bytesOf (t := i64) ws) (by omega) (by rw [hBytesLen]; omega)
    have hwsEq : ws0 = ws := bytesOf_i64_inj (by omega) hws0B
    rw [hws0Eq, hwsEq] at hmF
    have hTR := sep_mono (P' := region (stk + BitVec.ofNat 64 (16 * cap.toNat))
        (sCap - 16 * cap.toNat))
      (fun _ hb => htailLen ▸ bytes_to_region hb)
      (by fperm hmF : (bytes (stk + BitVec.ofNat 64 (16 * cap.toNat)) tailBs ⋆
        (MultiHeapInv rt regs (AllocMap.insert liveRest stk sCap) ⋆ array64 stk ws ⋆ F)) m')
    exact hQ 0#64 m' (Or.inl ⟨rfl, by fperm hTR⟩)
  · have hEr : AllocMap.erase (AllocMap.insert liveRest stk sCap) stk = liveRest := by
      funext q; unfold AllocMap.erase AllocMap.insert
      by_cases hq : q = stk; · subst hq; simp [hlvNone]
      · simp [hq]
    rw [hEr] at hErNone hm'; rw [h16n] at hnszLe htake
    have hsp' := bytes_append_split np (bs'.take (16 * ncap.toNat))
      (bs'.drop (16 * ncap.toNat)) (16 * ncap.toNat)
      (by rw [List.length_take]; omega)
      (by rw [List.length_append, List.length_take, List.length_drop]; omega)
    rw [List.take_append_drop] at hsp'
    have hmSp : ((bytes np (bs'.take (16 * ncap.toNat)) ⋆
        bytes (np + BitVec.ofNat 64 (16 * ncap.toNat)) (bs'.drop (16 * ncap.toNat))) ⋆
        (MultiHeapInv rt regs' (AllocMap.insert liveRest np newCap) ⋆ F)) m' := by
      rw [← hsp']; fperm hm'
    obtain ⟨ws', hws'Len, hws'Bytes, hws'Eq⟩ := bytes_to_array64 (p := np) (k := 2 * ncap.toNat)
      (bs := bs'.take (16 * ncap.toNat)) (by omega) (by rw [List.length_take]; omega)
    rw [hws'Eq] at hmSp
    have hTR := sep_mono
      (P' := region (np + BitVec.ofNat 64 (16 * ncap.toNat)) (newCap - 16 * ncap.toNat))
      (fun _ hb => by
        have hl : (bs'.drop (16 * ncap.toNat)).length = newCap - 16 * ncap.toNat := by
          rw [List.length_drop, hbs'Len]
        exact hl ▸ bytes_to_region hb)
      (by fperm hmSp : (bytes (np + BitVec.ofNat 64 (16 * ncap.toNat))
          (bs'.drop (16 * ncap.toNat)) ⋆
        (MultiHeapInv rt regs' (AllocMap.insert liveRest np newCap) ⋆ array64 np ws' ⋆ F)) m')
    have htakeWs : ws'.take (2 * cap.toNat) = ws := by
      apply bytesOf_i64_inj (by rw [List.length_take, hws'Len, hwsLen]; omega)
      rw [bytesOf_i64_take_s ws' (2 * cap.toNat), hws'Bytes, List.take_take,
        Nat.min_eq_left (by omega)]
      have hm1 := congrArg (List.take (16 * cap.toNat)) htake
      rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at hm1
      rw [show 8 * (2 * cap.toNat) = 16 * cap.toNat by omega, hm1,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact hQ np m' (Or.inr ⟨regs', newCap, ws', hgeom, hnp0, hnszLe, by omega, hErNone, hws'Len,
      htakeWs, by fperm hTR⟩)

/-- `MultiHeapInv`-direct `c0_mheap_realloc` helper for `cap * 8` word stacks (`cap` `u64`s). -/
theorem sfArray64_realloc8_step {rt stk ncap cap : BitVec 64} {sCap : Nat}
    {ws : List (BitVec 64)} {regs : List RegionEntry} {liveRest : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hstk0 : stk ≠ 0#64) (hcapPos : 0 < cap.toNat) (hcapLe : cap.toNat ≤ ncap.toNat)
    (hncapLe : ncap.toNat ≤ 0x01000000) (hwsLen : ws.length = cap.toNat)
    (hsCapLe : 8 * cap.toNat ≤ sCap) (hsCapFit : sCap ≤ 2 ^ 64)
    (hlvNone : liveRest stk = none)
    (hm : (MultiHeapInv rt regs (AllocMap.insert liveRest stk sCap) ⋆
      array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (8 * cap.toNat)) (sCap - 8 * cap.toNat) ⋆
      F) m)
    (hQ : ∀ np m',
      ((np = 0#64 ∧
        (MultiHeapInv rt regs (AllocMap.insert liveRest stk sCap) ⋆
          array64 stk ws ⋆
          region (stk + BitVec.ofNat 64 (8 * cap.toNat)) (sCap - 8 * cap.toNat) ⋆ F) m') ∨
       (∃ regs' newCap ws', SameRegionsGeom regs regs' ∧
         np ≠ 0#64 ∧ 8 * ncap.toNat ≤ newCap ∧ newCap ≤ 2 ^ 64 ∧
         liveRest np = none ∧ ws'.length = ncap.toNat ∧ ws'.take cap.toNat = ws ∧
         (MultiHeapInv rt regs' (AllocMap.insert liveRest np newCap) ⋆
           array64 np ws' ⋆
           region (np + BitVec.ofNat 64 (8 * ncap.toNat)) (newCap - 8 * ncap.toNat) ⋆
           F) m')) →
      Q (np, ()) m') :
    c0MheapReallocSpec (rt, stk, ncap <<< (3 : Nat), ()) m Q X := by
  have h8n : (ncap <<< (3 : Nat)).toNat = 8 * ncap.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hnsz0 : (ncap <<< (3 : Nat)) ≠ 0#64 := fun h => by
    have ht := congrArg BitVec.toNat h; rw [h8n] at ht; change 8 * ncap.toNat = 0 at ht; omega
  have hBytesLen : (bytesOf (t := i64) ws).length = 8 * cap.toNat := by
    rw [bytesOf_i64_length, hwsLen]
  obtain ⟨mReg, mRest0, hu0, hd0, ⟨tailBs, htailLen, htailM⟩, hRest0⟩ := sep_iff.mp (by fperm hm :
    (region (stk + BitVec.ofNat 64 (8 * cap.toNat)) (sCap - 8 * cap.toNat) ⋆
      (MultiHeapInv rt regs (AllocMap.insert liveRest stk sCap) ⋆ array64 stk ws ⋆ F)) m)
  have hmComb : (MultiHeapInv rt regs (AllocMap.insert liveRest stk sCap) ⋆
      bytes stk (bytesOf (t := i64) ws ++ tailBs) ⋆ F) m := by
    have h0 : (array64 stk ws ⋆
        (MultiHeapInv rt regs (AllocMap.insert liveRest stk sCap) ⋆
         bytes (stk + BitVec.ofNat 64 (8 * cap.toNat)) tailBs ⋆ F)) m := by
      have h' : (bytes (stk + BitVec.ofNat 64 (8 * cap.toNat)) tailBs ⋆
          (MultiHeapInv rt regs (AllocMap.insert liveRest stk sCap) ⋆
           array64 stk ws ⋆ F)) m := sep_iff.mpr ⟨mReg, mRest0, hu0, hd0, htailM.symm, hRest0⟩
      fperm h'
    have h1 := sep_mono (P' := bytes stk (bytesOf (t := i64) ws))
      (fun _ ha => array64_to_bytes stk ws (by omega) _ ha) h0
    have hsp := bytes_append_split stk (bytesOf (t := i64) ws) tailBs (8 * cap.toNat)
      hBytesLen (by rw [List.length_append, hBytesLen, htailLen]; omega)
    have h2 : ((bytes stk (bytesOf (t := i64) ws) ⋆
        bytes (stk + BitVec.ofNat 64 (8 * cap.toNat)) tailBs) ⋆
        (MultiHeapInv rt regs (AllocMap.insert liveRest stk sCap) ⋆ F)) m := by fperm h1
    rw [← hsp] at h2; fperm h2
  dsimp only [c0MheapReallocSpec]; rw [ite_eq_right hstk0]
  refine ⟨regs, AllocMap.insert liveRest stk sCap, F, sCap, bytesOf (t := i64) ws ++ tailBs,
    AllocMap.insert_self liveRest stk sCap,
    by rw [List.length_append, hBytesLen, htailLen]; omega, hmComb, ?_⟩
  rw [ite_eq_right hnsz0]; intro np m' hres
  rcases hres with ⟨rfl, _, hmF⟩ | ⟨regs', newCap, bs', hgeom, hnp0, _, hnszLe, _, _, _, hfit',
      hErNone, hbs'Len, htake, hm'⟩
  · have hsp := bytes_append_split stk (bytesOf (t := i64) ws) tailBs (8 * cap.toNat)
      hBytesLen (by rw [List.length_append, hBytesLen, htailLen]; omega)
    rw [hsp] at hmF
    obtain ⟨ws0, hws0L, hws0B, hws0Eq⟩ := bytes_to_array64 (p := stk) (k := cap.toNat)
      (bs := bytesOf (t := i64) ws) (by omega) hBytesLen
    have hwsEq : ws0 = ws := bytesOf_i64_inj (by omega) hws0B
    rw [hws0Eq, hwsEq] at hmF
    have hTR := sep_mono (P' := region (stk + BitVec.ofNat 64 (8 * cap.toNat))
        (sCap - 8 * cap.toNat))
      (fun _ hb => htailLen ▸ bytes_to_region hb)
      (by fperm hmF : (bytes (stk + BitVec.ofNat 64 (8 * cap.toNat)) tailBs ⋆
        (MultiHeapInv rt regs (AllocMap.insert liveRest stk sCap) ⋆ array64 stk ws ⋆ F)) m')
    exact hQ 0#64 m' (Or.inl ⟨rfl, by fperm hTR⟩)
  · have hEr : AllocMap.erase (AllocMap.insert liveRest stk sCap) stk = liveRest := by
      funext q; unfold AllocMap.erase AllocMap.insert
      by_cases hq : q = stk; · subst hq; simp [hlvNone]
      · simp [hq]
    rw [hEr] at hErNone hm'; rw [h8n] at hnszLe htake
    have hsp' := bytes_append_split np (bs'.take (8 * ncap.toNat))
      (bs'.drop (8 * ncap.toNat)) (8 * ncap.toNat)
      (by rw [List.length_take]; omega)
      (by rw [List.length_append, List.length_take, List.length_drop]; omega)
    rw [List.take_append_drop] at hsp'
    have hmSp : ((bytes np (bs'.take (8 * ncap.toNat)) ⋆
        bytes (np + BitVec.ofNat 64 (8 * ncap.toNat)) (bs'.drop (8 * ncap.toNat))) ⋆
        (MultiHeapInv rt regs' (AllocMap.insert liveRest np newCap) ⋆ F)) m' := by
      rw [← hsp']; fperm hm'
    obtain ⟨ws', hws'Len, hws'Bytes, hws'Eq⟩ := bytes_to_array64 (p := np) (k := ncap.toNat)
      (bs := bs'.take (8 * ncap.toNat)) (by omega) (by rw [List.length_take]; omega)
    rw [hws'Eq] at hmSp
    have hTR := sep_mono
      (P' := region (np + BitVec.ofNat 64 (8 * ncap.toNat)) (newCap - 8 * ncap.toNat))
      (fun _ hb => by
        have hl : (bs'.drop (8 * ncap.toNat)).length = newCap - 8 * ncap.toNat := by
          rw [List.length_drop, hbs'Len]
        exact hl ▸ bytes_to_region hb)
      (by fperm hmSp : (bytes (np + BitVec.ofNat 64 (8 * ncap.toNat))
          (bs'.drop (8 * ncap.toNat)) ⋆
        (MultiHeapInv rt regs' (AllocMap.insert liveRest np newCap) ⋆ array64 np ws' ⋆ F)) m')
    have htakeWs : ws'.take cap.toNat = ws := by
      apply bytesOf_i64_inj (by rw [List.length_take, hws'Len, hwsLen]; omega)
      rw [bytesOf_i64_take_s ws' cap.toNat, hws'Bytes, List.take_take, Nat.min_eq_left (by omega)]
      have hm1 := congrArg (List.take (8 * cap.toNat)) htake
      rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at hm1
      rw [hm1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact hQ np m' (Or.inr ⟨regs', newCap, ws', hgeom, hnp0, hnszLe, by omega, hErNone, hws'Len,
      htakeWs, by fperm hTR⟩)

/-- Lift semantic `lk_hmap_insert` (`lkHmapInsertSemSpec`) directly into `sfCanonΓL1`. -/
theorem sfCanonΓL1_has_hmap_insert_sem (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_hmap_insert" lkHmapInsertSemSpec := by
  have hHm : List.Sublist [lk_hash_u64, lk_hmap_rehash, lk_hmap_insert] lkHashMap_fns :=
    list_sub_filt_s (fun f =>
      f.name == "lk_hash_u64" || f.name == "lk_hmap_rehash" || f.name == "lk_hmap_insert") rfl
  have hCore : List.Sublist [lk_hash_u64, lk_hmap_rehash, lk_hmap_insert]
      Core.Abstract.lkCoreFullMod.fns := by
    simpa using lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hHm (List.nil_sublist _)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_hash_u64, lk_hmap_rehash]) (f := lk_hmap_insert)
    (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_hmap_insert_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_hmap_insert_sem_wp _ (sfCanonΓL1_has_hash_u64 ro hnd) (sfCanonΓL1_has_hmap_rehash ro hnd)
        xs m Q _ hs)

/-! ## 2. General `lk_level_check_with_vis` at `lparams = 0#64` (ALL 6 `LkLevel` Ctors) -/

/-- General DAG specification of `lk_level_check_with_vis(rt, pool, vis, l, 0)` covering ALL 6
`LkLevel` constructors over `MultiHeapInv` + `SfLiveHeapInFrame` (OOM-safe, `0` leaks,
preserving `SameRegionsGeom` & `Eq mR`!). -/
@[expose] def sfLevelCheckWithVis0Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, vis, l, lpsP, ()) m Q _ =>
    lpsP = 0#64 ∧ rt ≠ 0#64 ∧ vis ≠ 0#64 ∧
    ∃ (H : LkHeapMap) (uE : LkLevel) (regs : List RegionEntry) (live0 liveBase : AllocMap)
      (visE visCap visLen : BitVec 64) (visEs : List (BitVec 64 × BitVec 64 × BitVec 64))
      (visAC : Nat) (Extra : Mem 64 → Prop) (mR : Mem 64),
      SfLiveHeapInFrame rt H live0 mR ∧
      (∀ p c, live0 p = some c → liveBase p = some c) ∧
      LiveLevelIn H l uE ∧
      SfVisOk liveBase visE visCap visLen visEs visAC ∧
      (MultiHeapInv rt regs (sfHmapLive visE visAC liveBase) ⋆
        lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
        lkSlot24BufFoot visE visCap visEs visAC ⋆ Extra ⋆ Eq mR) m ∧
      ∀ (res : BitVec 64) (regs' : List RegionEntry)
        (visE' visCap' visLen' : BitVec 64)
        (visEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (visAC' : Nat) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        SfVisOk liveBase visE' visCap' visLen' visEs' visAC' →
        (MultiHeapInv rt regs' (sfHmapLive visE' visAC' liveBase) ⋆
          lkHmapHdrMem vis visE' visCap' visLen' 0#64 ⋆
          lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆ Extra ⋆ Eq mR) m' →
        Q (res, ()) m'

end

private theorem liveLevel_props_s {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) {cur : BitVec 64} {u : LkLevel}
    (hu : LiveLevelIn H cur u) (hne1 : cur ≠ 1#64) :
    cur ≠ 0#64 ∧ isTaggedScalar cur = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ R) m ∧
      (hdr.tag = 1#8 → hdr.other = 1#8 ∧ 24 ≤ hdr.csSz.toNat ∧
        ∃ (a : LkLevel) (ap : BitVec 64), u = .succ a ∧ LiveLevelIn H ap a ∧
        (∃ Ra, (cell64 (cur + 8#64) ap ⋆ Ra) m) ∧
        (∃ Rd, (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
          cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) u.data ⋆ Rd) m)) ∧
      (hdr.tag = 2#8 → hdr.other = 2#8 ∧ 32 ≤ hdr.csSz.toNat ∧
        ∃ (a b : LkLevel) (ap bp : BitVec 64), u = .max a b ∧
        LiveLevelIn H ap a ∧ LiveLevelIn H bp b ∧
        (∃ Ra, (cell64 (cur + 8#64) ap ⋆ Ra) m) ∧ (∃ Rb, (cell64 (cur + 16#64) bp ⋆ Rb) m) ∧
        (∃ Rd, (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
          cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) u.data ⋆ Rd) m)) ∧
      (hdr.tag = 3#8 → hdr.other = 2#8 ∧ 32 ≤ hdr.csSz.toNat ∧
        ∃ (a b : LkLevel) (ap bp : BitVec 64), u = .imax a b ∧
        LiveLevelIn H ap a ∧ LiveLevelIn H bp b ∧
        (∃ Ra, (cell64 (cur + 8#64) ap ⋆ Ra) m) ∧ (∃ Rb, (cell64 (cur + 16#64) bp ⋆ Rb) m) ∧
        (∃ Rd, (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
          cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) u.data ⋆ Rd) m)) ∧
      (hdr.tag = 4#8 → hdr.other = 1#8 ∧ 24 ≤ hdr.csSz.toNat ∧
        ∃ (nm : LkName) (np : BitVec 64), u = .param nm ∧ LiveNameIn H np nm ∧
        (∃ Rn, (cell64 (cur + 8#64) np ⋆ Rn) m) ∧
        (∃ Rd, (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
          cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) u.data ⋆ Rd) m)) ∧
      (hdr.tag = 1#8 ∨ hdr.tag = 2#8 ∨ hdr.tag = 3#8 ∨ hdr.tag = 4#8 ∨ hdr.tag = 5#8) := by
  have hcs : ∀ p o, H p = some o → LkObjCsSzWf o := by
    rcases hinv with ⟨_, hsep⟩
    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hw, _⟩, _⟩ := sep_iff.mp hsep
    exact fun p o ho => (hw p o ho).2.2.2.2.2.2.1
  have mkData : ∀ {tag : Nat} {objs : List (BitVec 64)}
      (hc : LkTwoZoneCtor H LkPersistMap.empty cur tag objs (scalarToBytes i64 u.data)),
      ∃ hdr R, (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ R) m ∧ hdr.tag.toNat = tag ∧
        hdr.other.toNat = objs.length ∧ 8 + objs.length * 8 + 8 ≤ hdr.csSz.toNat ∧
        (∃ Rd, (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
          cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) u.data ⋆ Rd) m) := by
    intro tag objs hc
    obtain ⟨hdr, F, ht, ho, _, hmC⟩ := liveCtor_sep hinv hc
    have hcsGe : 8 + objs.length * 8 + 8 ≤ hdr.csSz.toNat := by
      rcases hc with ⟨_, _, ⟨o, hoH, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
      · have h1 := (hcs cur o hoH) objs (scalarToBytes i64 u.data) hpay
        have hEq : o.hdr = hdr := by
          obtain ⟨R0, hR0'⟩ := lkLiveHeapInv_obj_sep hinv hoH
          dsimp only [LkHeapObj.atPtr] at hR0'
          rw [hpay] at hR0'; dsimp only [LkObjPayload.atPtr] at hR0'
          exact leanObjHdr_atPtr_eq_s (by fperm hR0') (by fperm hmC)
        have hsl : (scalarToBytes i64 u.data).length = 8 := by simp [scalarToBytes, Ty.bytes,
          Ty.size]
        rw [← hEq]; omega
      · cases hp
    have h8 : hdr.other.setWidth 64 <<< 3 = BitVec.ofNat 64 (objs.length * 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by have := hdr.other.isLt; omega),
        ho, Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hdr.other.isLt; omega),
        Nat.mod_eq_of_lt (by have := hdr.other.isLt; omega)]
    have hadd : cur + 8#64 + (hdr.other.setWidth 64 <<< 3) =
        cur + BitVec.ofNat 64 (8 + objs.length * 8) := by
      rw [h8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]
    rw [bytes_scalarToBytes_i64, ← hadd] at hmC
    exact ⟨hdr, array64 (cur + 8#64) objs ⋆
      cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) u.data ⋆ F,
      by fperm hmC, ht, ho, hcsGe, array64 (cur + 8#64) objs ⋆ F, by fperm hmC⟩
  cases u with
  | zero => exact absurd hu hne1
  | succ a =>
    rcases hu with ⟨ap, hc, ha⟩; obtain ⟨hdr, R, hmH, ht, hoth, hcsGe, hD⟩ := mkData hc
    have ht1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq ht
    obtain ⟨Ra, hRa⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
    rw [show cur + BitVec.ofNat 64 (8 + 0 * 8) = cur + 8#64 from rfl] at hRa
    exact ⟨hc.1, hc.2.1, hdr, R, hmH,
      (fun _ => ⟨BitVec.eq_of_toNat_eq hoth, by simpa using hcsGe, a, ap, rfl, ha, ⟨Ra, hRa⟩, hD⟩),
      (fun h => by rw [ht1] at h; cases h), (fun h => by rw [ht1] at h; cases h),
      (fun h => by rw [ht1] at h; cases h), Or.inl ht1⟩
  | max a b =>
    rcases hu with ⟨ap, bp, hc, ha, hb⟩; obtain ⟨hdr, R, hmH, ht, hoth, hcsGe, hD⟩ := mkData hc
    have ht2 : hdr.tag = 2#8 := BitVec.eq_of_toNat_eq ht
    obtain ⟨Ra, hRa⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
    obtain ⟨Rb, hRb⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
    rw [show cur + BitVec.ofNat 64 (8 + 0 * 8) = cur + 8#64 from rfl] at hRa
    rw [show cur + BitVec.ofNat 64 (8 + 1 * 8) = cur + 16#64 from rfl] at hRb
    exact ⟨hc.1, hc.2.1, hdr, R, hmH, (fun h => by rw [ht2] at h; cases h),
      (fun _ => ⟨BitVec.eq_of_toNat_eq hoth, by simpa using hcsGe, a, b, ap, bp, rfl, ha, hb,
        ⟨Ra, hRa⟩, ⟨Rb, hRb⟩, hD⟩),
      (fun h => by rw [ht2] at h; cases h), (fun h => by rw [ht2] at h; cases h),
      Or.inr (Or.inl ht2)⟩
  | imax a b =>
    rcases hu with ⟨ap, bp, hc, ha, hb⟩; obtain ⟨hdr, R, hmH, ht, hoth, hcsGe, hD⟩ := mkData hc
    have ht3 : hdr.tag = 3#8 := BitVec.eq_of_toNat_eq ht
    obtain ⟨Ra, hRa⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
    obtain ⟨Rb, hRb⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
    rw [show cur + BitVec.ofNat 64 (8 + 0 * 8) = cur + 8#64 from rfl] at hRa
    rw [show cur + BitVec.ofNat 64 (8 + 1 * 8) = cur + 16#64 from rfl] at hRb
    exact ⟨hc.1, hc.2.1, hdr, R, hmH, (fun h => by rw [ht3] at h; cases h),
      (fun h => by rw [ht3] at h; cases h),
      (fun _ => ⟨BitVec.eq_of_toNat_eq hoth, by simpa using hcsGe, a, b, ap, bp, rfl, ha, hb,
        ⟨Ra, hRa⟩, ⟨Rb, hRb⟩, hD⟩),
      (fun h => by rw [ht3] at h; cases h), Or.inr (Or.inr (Or.inl ht3))⟩
  | param nm =>
    rcases hu with ⟨np, hc, hn⟩; obtain ⟨hdr, R, hmH, ht, hoth, hcsGe, hD⟩ := mkData hc
    have ht4 : hdr.tag = 4#8 := BitVec.eq_of_toNat_eq ht
    obtain ⟨Rn, hRn⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
    rw [show cur + BitVec.ofNat 64 (8 + 0 * 8) = cur + 8#64 from rfl] at hRn
    exact ⟨hc.1, hc.2.1, hdr, R, hmH, (fun h => by rw [ht4] at h; cases h),
      (fun h => by rw [ht4] at h; cases h), (fun h => by rw [ht4] at h; cases h),
      (fun _ => ⟨BitVec.eq_of_toNat_eq hoth, by simpa using hcsGe, nm, np, rfl, hn, ⟨Rn, hRn⟩, hD⟩),
      Or.inr (Or.inr (Or.inr (Or.inl ht4)))⟩
  | mvar _ =>
    rcases hu with ⟨_, hc, _⟩; obtain ⟨hdr, R, hmH, ht, _, _, _⟩ := mkData hc
    have ht5 : hdr.tag = 5#8 := BitVec.eq_of_toNat_eq ht
    exact ⟨hc.1, hc.2.1, hdr, R, hmH, (fun h => by rw [ht5] at h; cases h),
      (fun h => by rw [ht5] at h; cases h), (fun h => by rw [ht5] at h; cases h),
      (fun h => by rw [ht5] at h; cases h), Or.inr (Or.inr (Or.inr (Or.inr ht5)))⟩

private theorem sfLvl_grow_arith {cap t : BitVec 64} {n : Nat}
    (hcapPos : 0 < cap.toNat) (hcapLe : cap.toNat ≤ 0x01000000) (ht : t.toNat = n)
    (hn : n ≤ cap.toNat) :
    (n + 3 ≤ cap.toNat → BitVec.ult cap (t + (3 : BitVec 64)) = false) ∧
    (¬ n + 3 ≤ cap.toNat → BitVec.ult cap (t + (3 : BitVec 64)) = true) ∧
    (cap <<< (1 : Nat)).toNat = 2 * cap.toNat ∧
    BitVec.ule (cap <<< (1 : Nat)) cap = false ∧
    (2 * cap.toNat ≤ 0x01000000 → BitVec.ult (0x01000000 : BitVec 64) (cap <<< (1 : Nat)) = false) ∧
    (¬ 2 * cap.toNat ≤ 0x01000000 →
      BitVec.ult (0x01000000 : BitVec 64) (cap <<< (1 : Nat)) = true) := by
  have ht3 : (t + (3 : BitVec 64)).toNat = n + 3 := by
    rw [bv64_add_toNat_s (by rw [ht]; change n + 3 < _; omega), ht]; rfl
  have hnc : (cap <<< (1 : Nat)).toNat = 2 * cap.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨fun h => by unfold BitVec.ult; rw [ht3]; exact decide_eq_false (by omega),
    fun h => by unfold BitVec.ult; rw [ht3]; exact decide_eq_true (by omega), hnc,
    by unfold BitVec.ule; rw [hnc]; exact decide_eq_false (by omega),
    fun h => by
      unfold BitVec.ult; rw [hnc]; change decide (0x01000000 < 2 * cap.toNat) = false
      exact decide_eq_false (by omega),
    fun h => by
      unfold BitVec.ult; rw [hnc]; change decide (0x01000000 < 2 * cap.toNat) = true
      exact decide_eq_true (by omega)⟩

private def SfLvlLoopInv (rt vis : BitVec 64) (H : LkHeapMap) (regs0 : List RegionEntry)
    (liveBase : AllocMap) (Extra : Mem 64 → Prop) (mR : Mem 64)
    (s : List (BitVec 64 × LkLevel × Bool) × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
    (mL : Mem 64) : Prop :=
  let (fs, cap, stk, top, _res) := s
  ∃ (regs : List RegionEntry) (sCap : Nat) (ws : List (BitVec 64))
    (visE visCap visLen : BitVec 64) (visEs : List (BitVec 64 × BitVec 64 × BitVec 64))
    (visAC : Nat),
    SameRegionsGeom regs0 regs ∧
    stk ≠ 0#64 ∧ 16 ≤ cap.toNat ∧ cap.toNat ≤ 0x01000000 ∧
    ws.length = 2 * cap.toNat ∧ 16 * cap.toNat ≤ sCap ∧ sCap ≤ 2 ^ 64 ∧
    top.toNat = fs.length ∧ fs.length ≤ cap.toNat ∧ lkStkWordsOk fs ws ∧
    (∀ fr ∈ fs, LiveLevelIn H fr.1 fr.2.1 ∧
      (fr.2.2 = true → fr.1 ≠ 1#64 ∧
        ((∃ a, fr.2.1 = .succ a) ∨ (∃ a b, fr.2.1 = .max a b) ∨
         (∃ a b, fr.2.1 = .imax a b)))) ∧
    sfHmapLive visE visAC liveBase stk = none ∧
    SfVisOk liveBase visE visCap visLen visEs visAC ∧
    (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
     array64 stk ws ⋆
     region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
     lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
     lkSlot24BufFoot visE visCap visEs visAC ⋆ Extra ⋆ Eq mR) mL

private theorem sfLvl_break_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {rt vis : BitVec 64} {regs0 regs : List RegionEntry} {liveBase : AllocMap}
    {Extra : Mem 64 → Prop} {mR mB : Mem 64} {cap stk res : BitVec 64} {sCap : Nat}
    {ws : List (BitVec 64)} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {visAC : Nat}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hgeom : SameRegionsGeom regs0 regs) (hstk0 : stk ≠ 0#64)
    (_hcapLe : cap.toNat ≤ 0x01000000) (hwsLen : ws.length = 2 * cap.toNat)
    (hsCapLe : 16 * cap.toNat ≤ sCap) (hsCapFit : sCap ≤ 2 ^ 64)
    (hstkNone : sfHmapLive visE visAC liveBase stk = none)
    (hVOk : SfVisOk liveBase visE visCap visLen visEs visAC)
    (hmB : (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
       array64 stk ws ⋆
       region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
       lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
       lkSlot24BufFoot visE visCap visEs visAC ⋆ Extra ⋆ Eq mR) mB)
    (hRet : ∀ (res' : BitVec 64) (regs' : List RegionEntry)
        (visE' visCap' visLen' : BitVec 64)
        (visEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (visAC' : Nat) (m' : Mem 64),
        SameRegionsGeom regs0 regs' →
        SfVisOk liveBase visE' visCap' visLen' visEs' visAC' →
        (MultiHeapInv rt regs' (sfHmapLive visE' visAC' liveBase) ⋆
          lkHmapHdrMem vis visE' visCap' visLen' 0#64 ⋆
          lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆ Extra ⋆ Eq mR) m' →
        Q (res', ()) m') :
    wp Γ Q X (Expr.call "c0_mheap_free" (as := [i64, i64]) (bs := [])
      (Arg.var rt, Arg.var stk, PUnit.unit) fun _ =>
      Expr.ret (rs := [i64]) (Arg.var res, PUnit.unit)) mB := by
  have hmReg : (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
      region stk sCap ⋆
      (lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
       lkSlot24BufFoot visE visCap visEs visAC ⋆ Extra ⋆ Eq mR)) mB := by
    have hR1 := sep_mono (P' := region stk (16 * cap.toNat))
      (fun _ ha => by
        have := array64_to_region (by omega) ha
        rwa [show 8 * ws.length = 16 * cap.toNat by omega] at this)
      (by fperm hmB : (array64 stk ws ⋆
        (region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
         lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
         lkSlot24BufFoot visE visCap visEs visAC ⋆ Extra ⋆ Eq mR)) mB)
    have hMrg : ((region stk (16 * cap.toNat) ⋆
        region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat)) ⋆
        (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
         lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
         lkSlot24BufFoot visE visCap visEs visAC ⋆ Extra ⋆ Eq mR)) mB := by fperm hR1
    rw [region_merge_eq (a := stk) (n1 := 16 * cap.toNat)
      (n2 := sCap - 16 * cap.toNat) (n := sCap) (by omega) hsCapFit] at hMrg
    fperm hMrg
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
  refine ⟨regs, AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap,
    lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
      Extra ⋆ Eq mR, ?_⟩
  rw [ite_eq_right hstk0]
  refine ⟨sCap, AllocMap.insert_self _ stk sCap, hmReg, fun regsF mF hgF hmF => ?_⟩
  have hEr : AllocMap.erase (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) stk =
      sfHmapLive visE visAC liveBase := by
    funext q; unfold AllocMap.erase AllocMap.insert
    by_cases hq : q = stk; · subst hq; simp [hstkNone]
    · simp [hq]
  rw [hEr] at hmF
  have hq := hRet res regsF visE visCap visLen visEs visAC mF (sf_geom_trans hgeom hgF) hVOk
    (by fperm hmF)
  clear hRet; sym => fsteps

private theorem sfLvl_vis_insert_stk {rt vis stk key val : BitVec 64} {sCap : Nat}
    {regs : List RegionEntry} {liveBase : AllocMap}
    {visE visCap visLen : BitVec 64} {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {visAC : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hV : SfVisOk liveBase visE visCap visLen visEs visAC)
    (hstkNone : sfHmapLive visE visAC liveBase stk = none)
    (hm : (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
      lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
      lkSlot24BufFoot visE visCap visEs visAC ⋆ R) m)
    (hQ : ∀ ok regs' visE' visCap' visLen' visEs' visAC' m',
      SameRegionsGeom regs regs' →
      SfVisOk liveBase visE' visCap' visLen' visEs' visAC' →
      sfHmapLive visE' visAC' liveBase stk = none →
      (MultiHeapInv rt regs' (AllocMap.insert (sfHmapLive visE' visAC' liveBase) stk sCap) ⋆
        lkHmapHdrMem vis visE' visCap' visLen' 0#64 ⋆
        lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆ R) m' →
      Q (ok, ()) m') :
    lkHmapInsertSemSpec (rt, vis, key, val, ()) m Q X := by
  have hBaseStk : liveBase stk = none := by
    unfold sfHmapLive at hstkNone; split at hstkNone
    · exact hstkNone
    · by_cases hEq : stk = visE
      · subst hEq; rw [AllocMap.insert_self] at hstkNone; cases hstkNone
      · rw [AllocMap.insert_ne _ hEq] at hstkNone; exact hstkNone
  have hneV : visE ≠ 0#64 → visE ≠ stk := fun h0 hEq => by
    subst hEq; unfold sfHmapLive at hstkNone; rw [ite_eq_right h0, AllocMap.insert_self] at hstkNone
    cases hstkNone
  rw [sfHmapLive_insert_comm hstkNone] at hm
  have hVIns : SfVisOk (AllocMap.insert liveBase stk sCap) visE visCap visLen visEs visAC :=
    ⟨fun h0 => by rw [AllocMap.insert_ne _ (hneV h0)]; exact hV.1 h0, hV.2⟩
  refine sfVis_insert_step hVIns hm fun ok regs' visE' visCap' visLen' visEs' visAC' m'
      hg' hV' hm' => ?_
  have hst' : sfHmapLive visE' visAC' liveBase stk = none := by
    unfold sfHmapLive; by_cases hv' : visE' = 0#64
    · rw [ite_eq_left hv']; exact hBaseStk
    · rw [ite_eq_right hv']
      have hne' : stk ≠ visE' := fun h => by
        subst h; have h1 := hV'.1 hv'; rw [AllocMap.insert_self] at h1; cases h1
      rw [AllocMap.insert_ne _ hne']; exact hBaseStk
  have hVOut : SfVisOk liveBase visE' visCap' visLen' visEs' visAC' :=
    ⟨fun hv' => by
      have h1 := hV'.1 hv'
      by_cases hEq : visE' = stk
      · subst hEq; rw [AllocMap.insert_self] at h1; cases h1
      · rw [AllocMap.insert_ne _ hEq] at h1; exact h1, hV'.2⟩
  rw [← sfHmapLive_insert_comm hst'] at hm'
  exact hQ ok regs' visE' visCap' visLen' visEs' visAC' m' hg' hVOut hst' hm'

private theorem sfLvl_liveAt {rt : BitVec 64} {H : LkHeapMap} {live0 liveBase : AllocMap}
    {regs : List RegionEntry} {visE visCap visLen stk : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {visAC sCap : Nat}
    {Extra R : Mem 64 → Prop} {mR m : Mem 64}
    (hFr : SfLiveHeapInFrame rt H live0 mR)
    (hSub0 : ∀ p c, live0 p = some c → liveBase p = some c)
    (hV : SfVisOk liveBase visE visCap visLen visEs visAC)
    (hsn : sfHmapLive visE visAC liveBase stk = none)
    (hm : (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
      R ⋆ Extra ⋆ Eq mR) m) :
    LkLiveHeapInv rt H m := by
  refine sfLiveHeapInFrame_to_inv hFr (fun p c hp => ?_)
    (Extra := R ⋆ Extra) (by fperm hm)
  have h1 := sfHmapLive_sub (visAC := visAC) hV.1 p c (hSub0 p c hp)
  have hne : p ≠ stk := fun h => by subst h; rw [hsn] at h1; cases h1
  rw [AllocMap.insert_ne _ hne]; exact h1

private theorem sfLvl_tag123_arith {hdr : LeanObjHdr}
    (ht123 : hdr.tag = 1#8 ∨ hdr.tag = 2#8 ∨ hdr.tag = 3#8)
    (hOth : (hdr.tag = 1#8 → hdr.other = 1#8 ∧ 24 ≤ hdr.csSz.toNat) ∧
            (hdr.tag = 2#8 → hdr.other = 2#8 ∧ 32 ≤ hdr.csSz.toNat) ∧
            (hdr.tag = 3#8 → hdr.other = 2#8 ∧ 32 ≤ hdr.csSz.toNat)) :
    (hdr.toWord >>> (56 : Nat)).setWidth 32 = hdr.tag.setWidth 32 ∧
    hdr.tag.setWidth 32 ≠ 5#32 ∧ hdr.tag.setWidth 32 ≠ 4#32 ∧
    ((hdr.tag.setWidth 32 == 1#32) || (hdr.tag.setWidth 32 == 2#32) ||
     (hdr.tag.setWidth 32 == 3#32)) = true ∧
    ((hdr.toWord >>> (48 : Nat)) &&& 255#64).setWidth 32 =
      (if hdr.tag.setWidth 32 == 1#32 then 1#32 else 2#32) ∧
    ((hdr.toWord >>> (32 : Nat)) &&& 65535#64).ult
      (if hdr.tag.setWidth 32 == 1#32 then 24#64 else 32#64) = false := by
  have hF := leanObjHdr_toWord_fields_s hdr
  refine ⟨hF.1, ?_, ?_, ?_, ?_, ?_⟩
  · rcases ht123 with h | h | h <;> (rw [h]; decide)
  · rcases ht123 with h | h | h <;> (rw [h]; decide)
  · rcases ht123 with h | h | h <;> (rw [h]; rfl)
  · rw [hF.2.1]; rcases ht123 with h | h | h
    · rw [h, (hOth.1 h).1]; rfl
    · rw [h, (hOth.2.1 h).1]; rfl
    · rw [h, (hOth.2.2 h).1]; rfl
  · rw [hF.2.2]; unfold BitVec.ult
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.csSz.isLt; omega)]
    rcases ht123 with h | h | h
    · have := (hOth.1 h).2; rw [h]; change decide (hdr.csSz.toNat < 24) = false
      exact decide_eq_false (by omega)
    · have := (hOth.2.1 h).2; rw [h]; change decide (hdr.csSz.toNat < 32) = false
      exact decide_eq_false (by omega)
    · have := (hOth.2.2 h).2; rw [h]; change decide (hdr.csSz.toNat < 32) = false
      exact decide_eq_false (by omega)

/-! ### Sub-`Expr` Extractors & Factored Branch WPs for `lk_level_check_with_vis` -/

private def kLetS {ts : List Ty} (x : Tup Val ts) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := ts') _ k => if h : ts' = ts then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kLoadS (x : BitVec 64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (t := t') _ k => if h : t' = i64 then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kCallS {bs : List Ty} (x : Tup Val bs) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call _ (bs := bs') _ k _ => if h : bs' = bs then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kJnzTS : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t | _ => .ret (.imm 0, ())
private def kJnzES : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ e => e | _ => .ret (.imm 0, ())
private def kGrpB0S {ts : List Ty} (J : Cont ts) (x : Tup Val ts) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := s) b _ =>
    if h : s = [ts] then Blocks.get (h ▸ b (h ▸ (J, ()))) .here x else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kGrpES {ts : List Ty} (J : Cont ts) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := s) _ e => if h : s = [ts] then e (h ▸ (J, ())) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kSkipStoreS : Nat → Expr Val Cont [i64] → Expr Val Cont [i64]
  | 0, e => e
  | n + 1, .let_ (ts := ts') _ k =>
    if h : ts' = [Ty.bits 64] then kSkipStoreS n (k (h ▸ ((0#64 : BitVec 64), ())))
    else .ret (.imm 0, ())
  | _ + 1, .store _ _ k => k
  | _ + 1, _ => .ret (.imm 0, ())
private def kSkipLoadS (v : BitVec 64) : Nat → Expr Val Cont [i64] → Expr Val Cont [i64]
  | 0, e => e
  | n + 1, .let_ (ts := ts') _ k =>
    if h : ts' = [Ty.bits 64] then kSkipLoadS v n (k (h ▸ ((0#64 : BitVec 64), ())))
    else .ret (.imm 0, ())
  | _ + 1, .load (t := t') _ k =>
    if h : t' = Ty.bits 64 then k (h ▸ v) else .ret (.imm 0, ())
  | _ + 1, _ => .ret (.imm 0, ())
private abbrev kFS (e : Expr Val Cont [i64]) :=
  e |> kLetS (ts := [Ty.bool]) (false, ()) |> kJnzES
private abbrev kTS (e : Expr Val Cont [i64]) :=
  e |> kLetS (ts := [Ty.bool]) (true, ()) |> kJnzTS
private abbrev kL0S (e : Expr Val Cont [i64]) :=
  e |> kLetS (ts := [Ty.bits 64]) (0#64, ())

private def sfLvlIterExpr (rt pool vis l : BitVec 64)
    (Jbrk L Jcont : Cont [i64, i64, i64, i64])
    (cap stk top cur post : BitVec 64) : Expr Val Cont [i64] :=
  lk_level_check_with_vis_body Val Cont (rt, pool, vis, l, 0#64, ())
  |> kFS |> kFS
  |> kFS
  |> kFS |> kL0S |> kFS
  |> kCallS (bs := [i64]) (0#64, ()) |> kFS
  |> kL0S |> kCallS (bs := [i64]) (0#64, ()) |> kFS
  |> kSkipStoreS 5 |> kSkipStoreS 5
  |> kGrpES Jbrk |> kGrpB0S L (cap, stk, top, 0#64, ())
  |> kTS |> kTS
  |> kLetS (ts := [Ty.bits 64]) (top - (1 : BitVec 64), ())
  |> kSkipLoadS cur 6 |> kSkipLoadS post 6
  |> kGrpES Jcont

private def sfLvlPostTrueExpr (rt pool vis l : BitVec 64)
    (Jbrk L Jcont : Cont [i64, i64, i64, i64]) (cap stk top cur : BitVec 64) :
    Expr Val Cont [i64] :=
  sfLvlIterExpr rt pool vis l Jbrk L Jcont cap stk top cur 1#64 |> kFS

private def sfLvlTagSplitExpr (rt pool vis l : BitVec 64)
    (Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]) (cap stk top cur hdrW : BitVec 64) :
    Expr Val Cont [i64] :=
  sfLvlIterExpr rt pool vis l Jbrk L Jcont cap stk top cur 0#64
  |> kTS |> kFS |> kFS |> kL0S |> kFS
  |> kCallS (bs := [i64]) (0#64, ()) |> kFS
  |> kLoadS hdrW
  |> kL0S |> kLetS (ts := [Ty.bits 64]) ((hdrW >>> 32) &&& 65535#64, ())
  |> kL0S |> kL0S |> kLetS (ts := [Ty.bits 32]) (((hdrW >>> 48) &&& 255#64).setWidth 32, ())
  |> kL0S |> kLetS (ts := [Ty.bits 32]) ((hdrW >>> 56).setWidth 32, ())
  |> kFS |> kGrpES Jtag

private def sfLvlTag4Expr (rt pool vis l : BitVec 64)
    (Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]) (cap stk top cur hdrW : BitVec 64) :
    Expr Val Cont [i64] :=
  sfLvlTagSplitExpr rt pool vis l Jbrk L Jcont Jtag cap stk top cur hdrW |> kTS |> kFS |> kFS

private def sfLvlTag123Expr (rt pool vis l : BitVec 64)
    (Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]) (cap stk top cur hdrW : BitVec 64) :
    Expr Val Cont [i64] :=
  sfLvlTagSplitExpr rt pool vis l Jbrk L Jcont Jtag cap stk top cur hdrW |> kFS

private theorem sfLvl_tag123_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {rt pool vis l cap stk top cur : BitVec 64} {H : LkHeapMap} {u : LkLevel}
    {fs' : List (BitVec 64 × LkLevel × Bool)} {regs0 regs : List RegionEntry}
    {live0 liveBase : AllocMap} {Extra : Mem 64 → Prop} {mR mL : Mem 64}
    {sCap visAC : Nat} {ws : List (BitVec 64)} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {hdr : LeanObjHdr}
    {Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hFr : SfLiveHeapInFrame rt H live0 mR)
    (hSub0 : ∀ p c, live0 p = some c → liveBase p = some c)
    (hgeom : SameRegionsGeom regs0 regs) (hstk : stk ≠ 0#64)
    (hcapPos : 16 ≤ cap.toNat) (hcapLe : cap.toNat ≤ 0x01000000)
    (hwsLen : ws.length = 2 * cap.toNat) (hsCapLe : 16 * cap.toNat ≤ sCap)
    (hsCapFit : sCap ≤ 2 ^ 64) (htopSub : (top - (1 : BitVec 64)).toNat = fs'.length)
    (hfs'Le : fs'.length ≤ cap.toNat) (hwsOk' : lkStkWordsOk fs' ws)
    (hcurLive : LiveLevelIn H cur u) (hcur1 : cur ≠ 1#64)
    (hfs'Live : ∀ fr ∈ fs', LiveLevelIn H fr.1 fr.2.1 ∧
      (fr.2.2 = true → fr.1 ≠ 1#64 ∧
        ((∃ a, fr.2.1 = .succ a) ∨ (∃ a b, fr.2.1 = .max a b) ∨
         (∃ a b, fr.2.1 = .imax a b))))
    (hstkNone : sfHmapLive visE visAC liveBase stk = none)
    (hVOk : SfVisOk liveBase visE visCap visLen visEs visAC)
    (hmL : (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
      array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
      lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
      Extra ⋆ Eq mR) mL)
    (ht123 : hdr.tag = 1#8 ∨ hdr.tag = 2#8 ∨ hdr.tag = 3#8)
    (hT1 : hdr.tag = 1#8 → hdr.other = 1#8 ∧ 24 ≤ hdr.csSz.toNat ∧ ∃ a, u = .succ a)
    (hT2 : hdr.tag = 2#8 → hdr.other = 2#8 ∧ 32 ≤ hdr.csSz.toNat ∧ ∃ a b, u = .max a b)
    (hT3 : hdr.tag = 3#8 → hdr.other = 2#8 ∧ 32 ≤ hdr.csSz.toNat ∧ ∃ a b, u = .imax a b)
    (hFail : ∀ (r' : BitVec 64) (regsF : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mF : Mem 64),
        r' ≠ 0#64 → SameRegionsGeom regs0 regsF →
        sfHmapLive vE' vAC' liveBase stk = none → SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt regsF (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
         array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         Extra ⋆ Eq mR) mF →
        Jbrk (cap, stk, top - (1 : BitVec 64), r', ()) mF)
    (hJtag : ∀ xs m', wp Γ Q X (Expr.jump Jcont (Arg.var xs.1, Arg.var xs.2.1, Arg.var xs.2.2.1,
        Arg.var xs.2.2.2.1, PUnit.unit)) m' → Jtag xs m')
    (hJcont : ∀ xs m', wp Γ Q X (Expr.jump L (Arg.var xs.1, Arg.var xs.2.1, Arg.var xs.2.2.1,
        Arg.var xs.2.2.2.1, PUnit.unit)) m' → Jcont xs m')
    (ih : ∀ (st' : List (BitVec 64 × LkLevel × Bool) × BitVec 64 × BitVec 64 × BitVec 64 ×
        BitVec 64) (ml' : Mem 64),
        (if st'.2.2.2.2 = 0#64 then lkStkMeasure st'.1 + 1 else 0) <
          lkStkMeasure (fs' ++ [(cur, u, false)]) + 1 →
        SfLvlLoopInv rt vis H regs0 liveBase Extra mR st' ml' →
        L (st'.2.1, st'.2.2.1, st'.2.2.2.1, st'.2.2.2.2, ()) ml') :
    wp Γ Q X (sfLvlTag123Expr rt pool vis l Jbrk L Jcont Jtag cap stk top cur hdr.toWord) mL := by
  dsimp only [sfLvlTag123Expr, sfLvlTagSplitExpr, sfLvlIterExpr, kTS, kFS, kL0S,
    kLetS, kLoadS, kCallS, kJnzTS, kJnzES, kGrpB0S, kGrpES, kSkipStoreS, kSkipLoadS,
    lk_level_check_with_vis_body, Blocks.get]
  obtain ⟨hT32, _, _, _, hOthW, hCsW⟩ :=
    sfLvl_tag123_arith ht123 ⟨fun h => let ⟨a, b, _⟩ := hT1 h; ⟨a, b⟩,
      fun h => let ⟨a, b, _⟩ := hT2 h; ⟨a, b⟩, fun h => let ⟨a, b, _⟩ := hT3 h; ⟨a, b⟩⟩
  rintro ⟨_J123, ⟨⟩⟩ ⟨hJ123, _⟩
  have hRun123 : _J123 () mL := by
    refine hJ123 () mL ?_; clear hJ123; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jwo, ⟨⟩⟩ ⟨hJwo, _⟩
      have hRunWo : ∀ (wO : BitVec 32),
          wO = (if hdr.tag.setWidth 32 == 1#32 then 1#32 else 2#32) → _Jwo (wO, ()) mL := by
        intro wO hwO; refine hJwo (wO, ()) mL ?_; clear hJwo; sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jms, ⟨⟩⟩ ⟨hJms, _⟩
          have hRunMs : ∀ (mSz : BitVec 64),
              mSz = (if hdr.tag.setWidth 32 == 1#32 then 24#64 else 32#64) →
              _Jms (mSz, ()) mL := by
            intro mSz hmSz; refine hJms (mSz, ()) mL ?_; clear hJms
            rw [← hwO] at hOthW; rw [← hmSz] at hCsW
            sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
                refine sfLvl_vis_insert_stk hVOk hstkNone (by fperm hmL)
                  fun ok1 rg1 vE1 vC1 vL1 vEs1 vAC1 m1 hg1 hV1 hsn1 hm1 => ?_
                by_cases hok1 : ok1 = 0#64
                · subst hok1
                  have hJ := hFail 2#64 rg1 vE1 vC1 vL1 vEs1 vAC1 m1 (by decide)
                    (sf_geom_trans hgeom hg1) hsn1 hV1 (by fperm hm1)
                  clear hJtag hJcont ih hm1 hmL; sym => fsteps_nogrp; ftactic => exact hJ
                · sym => fsteps_nogrp; ftactic =>
                    rintro ⟨_Jgrow, ⟨⟩⟩ ⟨hJgrow, _⟩
                    have hPush : ∀ (capG stkG : BitVec 64) (rgG : List RegionEntry) (sCapG : Nat)
                        (wsG : List (BitVec 64)) (mG : Mem 64),
                        SameRegionsGeom regs0 rgG → stkG ≠ 0#64 → 16 ≤ capG.toNat →
                        capG.toNat ≤ 0x01000000 → fs'.length + 3 ≤ capG.toNat →
                        wsG.length = 2 * capG.toNat → 16 * capG.toNat ≤ sCapG → sCapG ≤ 2 ^ 64 →
                        lkStkWordsOk fs' wsG → sfHmapLive vE1 vAC1 liveBase stkG = none →
                        (MultiHeapInv rt rgG
                          (AllocMap.insert (sfHmapLive vE1 vAC1 liveBase) stkG sCapG) ⋆
                          array64 stkG wsG ⋆
                          region (stkG + BitVec.ofNat 64 (16 * capG.toNat))
                            (sCapG - 16 * capG.toNat) ⋆
                          lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆
                          lkSlot24BufFoot vE1 vC1 vEs1 vAC1 ⋆ Extra ⋆ Eq mR) mG →
                        _Jgrow (capG, stkG, 0#64, ()) mG := by
                      intro capG stkG rgG sCapG wsG mG hrgG hskG hcPosG hcLeG hfitG hwlG hsLeG
                        hsFitG hwsOkG hsnG hmG
                      refine hJgrow (capG, stkG, 0#64, ()) mG ?_; clear hJgrow
                      have ht1n : ((top - (1 : BitVec 64)) + (1 : BitVec 64)).toNat =
                          fs'.length + 1 := by
                        rw [bv64_add_toNat_s
                          (by rw [htopSub, show ((1 : BitVec 64)).toNat = 1 from rfl]; omega),
                          htopSub]; rfl
                      have hmF1 := sfArray64_focus_pair_bv (t := top - (1 : BitVec 64)) (ws := wsG)
                        (idx := fs'.length) htopSub (by omega) (by omega) (by omega) (by fperm hmG)
                      clear hmG hm1 hmL; sym => fsteps_nogrp; ftactic =>
                        rename_i mG1 hmG1
                        let wsG1 := (wsG.set (2 * fs'.length) cur).set (2 * fs'.length + 1) 1#64
                        have hwl1 : wsG1.length = 2 * capG.toNat := by
                          simp only [wsG1, List.length_set, hwlG]
                        have hws1 := sfArray64_unfocus_pair_bv (ws := wsG)
                          (by fperm hmG1 :
                            (cell64 (stkG + ((top - (1 : BitVec 64)) <<< (1 : Nat)) *
                               (8 : BitVec 64)) cur ⋆
                             cell64 (stkG + (((top - (1 : BitVec 64)) <<< (1 : Nat)) +
                               (1 : BitVec 64)) * (8 : BitVec 64)) 1#64 ⋆
                             SfStkPairRest stkG wsG fs'.length _) mG1)
                          htopSub (by omega) (by omega) (by omega)
                        clear hmG1
                        have hinvG1 := sfLvl_liveAt hFr hSub0 hV1 hsnG
                          (R := array64 stkG wsG1 ⋆
                            region (stkG + BitVec.ofNat 64 (16 * capG.toNat))
                              (sCapG - 16 * capG.toNat) ⋆
                            lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1)
                          (by fperm hws1)
                        rintro ⟨_Jw, ⟨⟩⟩ ⟨hJw, _⟩
                        rcases ht123 with ht1 | ht23
                        · obtain ⟨_, _, a, hu1⟩ := hT1 ht1
                          obtain ⟨ap', hcA', ha'⟩ := by rw [hu1] at hcurLive; exact hcurLive
                          obtain ⟨Ra1, hRa1⟩ := liveCtor_field_cell64 hinvG1 hcA' (i := 0) (by simp)
                          have hW1 : wO = 1#32 := by rw [hwO, ht1]; rfl
                          have hJ2 : _Jw ((top - (1 : BitVec 64)) + (1 : BitVec 64), ()) mG1 := by
                            refine hJw _ mG1 ?_; clear hJw
                            sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                              refine ⟨ap', Ra1, by simpa using hRa1, ?_⟩
                              have hmF2 := sfArray64_focus_pair_bv (ws := wsG1)
                                (t := (top - (1 : BitVec 64)) + (1 : BitVec 64))
                                (idx := fs'.length + 1) ht1n (by omega) (by omega) (by omega)
                                (by fperm hws1)
                              clear hws1 hRa1; sym => fsteps_nogrp; ftactic =>
                                rename_i mG2 hmG2
                                have hws2 := sfArray64_unfocus_pair_bv (ws := wsG1)
                                  (by fperm hmG2 :
                                    (cell64 (stkG + (((top - (1 : BitVec 64)) + (1 : BitVec 64))
                                       <<< (1 : Nat)) * (8 : BitVec 64)) ap' ⋆
                                     cell64 (stkG + ((((top - (1 : BitVec 64)) + (1 : BitVec 64))
                                       <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)) 0#64 ⋆
                                     SfStkPairRest stkG wsG1 (fs'.length + 1) _) mG2)
                                  ht1n (by omega) (by omega) (by omega)
                                have hNext : L (capG, stkG,
                                    ((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64),
                                    0#64, ()) mG2 := by
                                  refine ih (fs' ++ [(cur, u, true), (ap', a, false)], capG, stkG,
                                    ((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64),
                                    0#64) mG2 ?_
                                    ⟨rgG, sCapG, (wsG1.set (2 * (fs'.length + 1)) ap').set
                                      (2 * (fs'.length + 1) + 1) 0#64, vE1, vC1, vL1, vEs1, vAC1,
                                      hrgG, hskG, hcPosG, hcLeG, by simp [hwl1], hsLeG, hsFitG,
                                      by rw [bv64_add_toNat_s (by rw [ht1n,
                                          show ((1 : BitVec 64)).toNat = 1 from rfl]; omega),
                                        ht1n]; simp,
                                      by simp; omega, ?_, ?_, hsnG, hV1, by fperm hws2⟩
                                  · dsimp only
                                    rw [ite_eq_left rfl, lkStkMeasure_append, lkStkMeasure_append]
                                    simp only [lkStkMeasure, hu1, lkLevelTreeSize, ↓reduceIte,
                                      Bool.false_eq_true]; omega
                                  · have hw1 := lkStkWordsOk_push (p := cur) (u := u) (post := true)
                                      hwsOkG (by omega)
                                    have hw2 := lkStkWordsOk_push (p := ap') (u := a)
                                      (post := false) hw1 (by simp; omega)
                                    simpa [List.append_assoc, wsG1] using hw2
                                  · intro fr hfr
                                    rcases List.mem_append.mp hfr with h1 | h2
                                    · exact hfs'Live fr h1
                                    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                                      rcases h2 with rfl | rfl
                                      · exact ⟨hcurLive, fun _ => ⟨hcur1, Or.inl ⟨a, hu1⟩⟩⟩
                                      · exact ⟨ha', fun h => by cases h⟩
                                have hJ := hJtag (capG, stkG,
                                    ((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64),
                                    0#64, ()) mG2 (by
                                  rw [wp_jump]
                                  exact hJcont (capG, stkG,
                                      ((top - (1 : BitVec 64)) + (1 : BitVec 64)) +
                                        (1 : BitVec 64), 0#64, ()) mG2 (by
                                    rw [wp_jump]; exact hNext))
                                clear hmG2 hws2 hJtag hJcont ih; sym => fsteps_nogrp
                          rw [hW1]; clear hJw hws1 hRa1 hJtag hJcont ih; sym => fsteps_nogrp
                        · have hW2 : wO = 2#32 := by
                            rw [hwO]; rcases ht23 with h | h <;> (rw [h]; rfl)
                          have hBin : ∃ a b, u = .max a b ∨ u = .imax a b := by
                            rcases ht23 with h2 | h3
                            · obtain ⟨_, _, a, b, hu⟩ := hT2 h2; exact ⟨a, b, Or.inl hu⟩
                            · obtain ⟨_, _, a, b, hu⟩ := hT3 h3; exact ⟨a, b, Or.inr hu⟩
                          obtain ⟨a, b, huBin⟩ := hBin
                          have hCh : ∃ ap' bp', LiveLevelIn H ap' a ∧ LiveLevelIn H bp' b ∧
                              (∃ Ra, (cell64 (cur + 8#64) ap' ⋆ Ra) mG1) ∧
                              (∃ Rb, (cell64 (cur + 16#64) bp' ⋆ Rb) mG1) := by
                            rcases huBin with hu | hu <;>
                              (rw [hu] at hcurLive; rcases hcurLive with ⟨ap', bp', hcM, ha', hb'⟩;
                               obtain ⟨Ra, hRa⟩ := liveCtor_field_cell64 hinvG1 hcM (i := 0)
                                 (by simp);
                               obtain ⟨Rb, hRb⟩ := liveCtor_field_cell64 hinvG1 hcM (i := 1)
                                 (by simp);
                               exact ⟨ap', bp', ha', hb', ⟨Ra, by simpa using hRa⟩,
                                 ⟨Rb, by simpa [show 8 + 1 * 8 = 16 by decide] using hRb⟩⟩)
                          obtain ⟨ap', bp', ha', hb', ⟨_, _⟩, ⟨Rb1, hRb1⟩⟩ := hCh
                          have ht2n : (((top - (1 : BitVec 64)) + (1 : BitVec 64)) +
                              (1 : BitVec 64)).toNat = fs'.length + 2 := by
                            rw [bv64_add_toNat_s (by rw [ht1n,
                              show ((1 : BitVec 64)).toNat = 1 from rfl]; omega), ht1n]; rfl
                          rw [hW2]; sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                            refine ⟨bp', Rb1, by
                              rw [show cur + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) =
                                cur + 16#64 by rw [BitVec.add_assoc]; rfl]; exact hRb1, ?_⟩
                            have hmF2 := sfArray64_focus_pair_bv (ws := wsG1)
                              (t := (top - (1 : BitVec 64)) + (1 : BitVec 64))
                              (idx := fs'.length + 1) ht1n (by omega) (by omega) (by omega)
                              (by fperm hws1)
                            clear hws1 hRb1; sym => fsteps_nogrp; ftactic =>
                              rename_i mG2 hmG2
                              let wsG2 := (wsG1.set (2 * (fs'.length + 1)) bp').set
                                (2 * (fs'.length + 1) + 1) 0#64
                              have hwl2 : wsG2.length = 2 * capG.toNat := by
                                simp only [wsG2, List.length_set, hwl1]
                              have hws2 := sfArray64_unfocus_pair_bv (ws := wsG1)
                                (by fperm hmG2 :
                                  (cell64 (stkG + (((top - (1 : BitVec 64)) + (1 : BitVec 64))
                                     <<< (1 : Nat)) * (8 : BitVec 64)) bp' ⋆
                                   cell64 (stkG + ((((top - (1 : BitVec 64)) + (1 : BitVec 64))
                                     <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)) 0#64 ⋆
                                   SfStkPairRest stkG wsG1 (fs'.length + 1) _) mG2)
                                ht1n (by omega) (by omega) (by omega)
                              clear hmG2
                              have hinvG2 := sfLvl_liveAt hFr hSub0 hV1 hsnG
                                (R := array64 stkG wsG2 ⋆
                                  region (stkG + BitVec.ofNat 64 (16 * capG.toNat))
                                    (sCapG - 16 * capG.toNat) ⋆
                                  lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆
                                  lkSlot24BufFoot vE1 vC1 vEs1 vAC1) (by fperm hws2)
                              obtain ⟨ap'', ha'', Ra2, hRa2⟩ : ∃ ap'', LiveLevelIn H ap'' a ∧
                                  ∃ Ra, (cell64 (cur + 8#64) ap'' ⋆ Ra) mG2 := by
                                rcases huBin with hu | hu <;>
                                  (rw [hu] at hcurLive;
                                   rcases hcurLive with ⟨ap'', _, hcM, ha'', _⟩;
                                   obtain ⟨Ra, hRa⟩ := liveCtor_field_cell64 hinvG2 hcM (i := 0)
                                     (by simp);
                                   exact ⟨ap'', ha'', Ra, by simpa using hRa⟩)
                              have hJ2 : _Jw (((top - (1 : BitVec 64)) + (1 : BitVec 64)) +
                                  (1 : BitVec 64), ()) mG2 := by
                                refine hJw _ mG2 ?_; clear hJw; sym => fsteps_nogrp; ftactic =>
                                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                                  refine ⟨ap'', Ra2, by simpa using hRa2, ?_⟩
                                  have hmF3 := sfArray64_focus_pair_bv (ws := wsG2)
                                    (t := ((top - (1 : BitVec 64)) + (1 : BitVec 64)) +
                                      (1 : BitVec 64)) (idx := fs'.length + 2) ht2n (by omega)
                                    (by omega) (by omega) (by fperm hws2)
                                  clear hws2 hRa2; sym => fsteps_nogrp; ftactic =>
                                    rename_i mG3 hmG3
                                    have hws3 := sfArray64_unfocus_pair_bv (ws := wsG2)
                                      (by fperm hmG3 :
                                        (cell64 (stkG + ((((top - (1 : BitVec 64)) +
                                           (1 : BitVec 64)) + (1 : BitVec 64)) <<< (1 : Nat)) *
                                           (8 : BitVec 64)) ap'' ⋆
                                         cell64 (stkG + (((((top - (1 : BitVec 64)) +
                                           (1 : BitVec 64)) + (1 : BitVec 64)) <<< (1 : Nat)) +
                                           (1 : BitVec 64)) * (8 : BitVec 64)) 0#64 ⋆
                                         SfStkPairRest stkG wsG2 (fs'.length + 2) _) mG3)
                                      ht2n (by omega) (by omega) (by omega)
                                    have hNext : L (capG, stkG,
                                        (((top - (1 : BitVec 64)) + (1 : BitVec 64)) +
                                          (1 : BitVec 64)) + (1 : BitVec 64), 0#64, ()) mG3 := by
                                      refine ih (fs' ++ [(cur, u, true), (bp', b, false),
                                        (ap'', a, false)], capG, stkG,
                                        (((top - (1 : BitVec 64)) + (1 : BitVec 64)) +
                                          (1 : BitVec 64)) + (1 : BitVec 64), 0#64) mG3 ?_
                                        ⟨rgG, sCapG, (wsG2.set (2 * (fs'.length + 2)) ap'').set
                                          (2 * (fs'.length + 2) + 1) 0#64, vE1, vC1, vL1, vEs1,
                                          vAC1, hrgG, hskG, hcPosG, hcLeG, by simp [hwl2], hsLeG,
                                          hsFitG,
                                          by rw [bv64_add_toNat_s (by rw [ht2n,
                                              show ((1 : BitVec 64)).toNat = 1 from rfl]; omega),
                                            ht2n]; simp,
                                          by simp; omega, ?_, ?_, hsnG, hV1, by fperm hws3⟩
                                      · dsimp only
                                        rw [ite_eq_left rfl, lkStkMeasure_append,
                                          lkStkMeasure_append]
                                        rcases huBin with hu | hu <;>
                                          (simp only [lkStkMeasure, hu, lkLevelTreeSize,
                                            ↓reduceIte, Bool.false_eq_true]; omega)
                                      · have hw1 := lkStkWordsOk_push (p := cur) (u := u)
                                          (post := true) hwsOkG (by omega)
                                        have hw2 := lkStkWordsOk_push (p := bp') (u := b)
                                          (post := false) hw1 (by simp; omega)
                                        have hw3 := lkStkWordsOk_push (p := ap'') (u := a)
                                          (post := false) hw2 (by simp; omega)
                                        simpa [List.append_assoc, wsG1, wsG2] using hw3
                                      · intro fr hfr
                                        rcases List.mem_append.mp hfr with h1 | h2
                                        · exact hfs'Live fr h1
                                        · simp only [List.mem_cons, List.not_mem_nil,
                                            or_false] at h2
                                          rcases h2 with rfl | rfl | rfl
                                          · exact ⟨hcurLive, fun _ => ⟨hcur1, huBin.elim
                                              (fun h => Or.inr (Or.inl ⟨a, b, h⟩))
                                              (fun h => Or.inr (Or.inr ⟨a, b, h⟩))⟩⟩
                                          · exact ⟨hb', fun h => by cases h⟩
                                          · exact ⟨ha'', fun h => by cases h⟩
                                    have hJ := hJtag (capG, stkG,
                                        (((top - (1 : BitVec 64)) + (1 : BitVec 64)) +
                                          (1 : BitVec 64)) + (1 : BitVec 64), 0#64, ()) mG3 (by
                                      rw [wp_jump]
                                      exact hJcont (capG, stkG,
                                          (((top - (1 : BitVec 64)) + (1 : BitVec 64)) +
                                            (1 : BitVec 64)) + (1 : BitVec 64), 0#64, ()) mG3 (by
                                        rw [wp_jump]; exact hNext))
                                    clear hmG3 hws3 hJtag hJcont ih; sym => fsteps_nogrp
                              clear hJw hws2 hRa2 hJtag hJcont ih; sym => fsteps_nogrp
                    obtain ⟨hGA0, hGA1, hncNat, hN1, hN2F, hN2T⟩ :=
                      sfLvl_grow_arith (by omega) hcapLe htopSub hfs'Le
                    by_cases hGrow : fs'.length + 3 ≤ cap.toNat
                    · have hNoGrow := hGA0 hGrow
                      have hJ := hPush cap stk rg1 sCap ws m1 (sf_geom_trans hgeom hg1) hstk
                        hcapPos hcapLe hGrow hwsLen hsCapLe hsCapFit hwsOk' hsn1 (by fperm hm1)
                      clear hJgrow; sym => fsteps_nogrp; ftactic => exact hJ
                    · have hDoGrow := hGA1 hGrow
                      by_cases hNcapOk : 2 * cap.toNat ≤ 0x01000000
                      · have hN2 := hN2F hNcapOk; sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
                          refine sfArray64_realloc_step hstk (by omega) (by rw [hncNat]; omega)
                            (by rw [hncNat]; omega) hwsLen hsCapLe hsCapFit hsn1 (by fperm hm1)
                            fun np mR1 hresR => ?_
                          rcases hresR with ⟨rfl, hmR1⟩ |
                              ⟨rg2, newCap, ws', hg2, hnp0, hncLe, hncFit, hnpNone, hws'Len, htake,
                                hmR1⟩
                          · have hJ := hFail 2#64 rg1 vE1 vC1 vL1 vEs1 vAC1 mR1 (by decide)
                              (sf_geom_trans hgeom hg1) hsn1 hV1 (by fperm hmR1)
                            clear hJgrow hJtag hJcont ih hmR1 hm1 hmL
                            sym => fsteps_nogrp; ftactic => exact hJ
                          · have hJ := hPush (cap <<< (1 : Nat)) np rg2 newCap ws' mR1
                              (sf_geom_trans (sf_geom_trans hgeom hg1) hg2) hnp0
                              (by rw [hncNat]; omega) (by rw [hncNat]; omega)
                              (by rw [hncNat]; omega) hws'Len hncLe hncFit
                              (lkStkWordsOk_of_take hwsOk' hwsLen (by rw [hws'Len, hncNat]; omega)
                                htake) hnpNone (by fperm hmR1)
                            clear hJgrow; sym => fsteps_nogrp; ftactic => exact hJ
                      · have hN2 := hN2T hNcapOk
                        have hJ := hFail 2#64 rg1 vE1 vC1 vL1 vEs1 vAC1 m1 (by decide)
                          (sf_geom_trans hgeom hg1) hsn1 hV1 (by fperm hm1)
                        clear hJgrow hJtag hJcont ih hm1 hmL; sym => fsteps_nogrp; ftactic =>
                          exact hJ
          clear hJms
          rcases ht123 with ht1 | ht2 | ht3
          · rw [ht1] at hT32; have hJ := hRunMs 24#64 (by rw [ht1]; rfl)
            sym => fsteps_nogrp; ftactic => exact hJ
          · rw [ht2] at hT32; have hJ := hRunMs 32#64 (by rw [ht2]; rfl)
            sym => fsteps_nogrp; ftactic => exact hJ
          · rw [ht3] at hT32; have hJ := hRunMs 32#64 (by rw [ht3]; rfl)
            sym => fsteps_nogrp; ftactic => exact hJ
      clear hJwo
      rcases ht123 with ht1 | ht2 | ht3
      · rw [ht1] at hT32; have hJ := hRunWo 1#32 (by rw [ht1]; rfl)
        sym => fsteps_nogrp; ftactic => exact hJ
      · rw [ht2] at hT32; have hJ := hRunWo 2#32 (by rw [ht2]; rfl)
        sym => fsteps_nogrp; ftactic => exact hJ
      · rw [ht3] at hT32; have hJ := hRunWo 2#32 (by rw [ht3]; rfl)
        sym => fsteps_nogrp; ftactic => exact hJ
  clear hJ123
  rcases ht123 with ht1 | ht2 | ht3
  · rw [ht1] at hT32; sym => fsteps_nogrp
  · rw [ht2] at hT32; sym => fsteps_nogrp
  · rw [ht3] at hT32; sym => fsteps_nogrp

private theorem sfLvl_tag4_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {rt pool vis l cap stk top cur : BitVec 64} {u : LkLevel}
    {regs0 regs : List RegionEntry} {liveBase : AllocMap} {Extra : Mem 64 → Prop} {mR mL : Mem 64}
    {sCap visAC : Nat} {ws : List (BitVec 64)} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {hdr : LeanObjHdr}
    {np : BitVec 64} {Rn Rd : Mem 64 → Prop}
    {Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]}
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hgeom : SameRegionsGeom regs0 regs)
    (hstkNone : sfHmapLive visE visAC liveBase stk = none)
    (hVOk : SfVisOk liveBase visE visCap visLen visEs visAC)
    (hmL : (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
      array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
      lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
      Extra ⋆ Eq mR) mL)
    (hRn : (cell64 (cur + 8#64) np ⋆ Rn) mL)
    (hRd : (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
      cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) u.data ⋆ Rd) mL)
    (hFail : ∀ (r' : BitVec 64) (regsF : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mF : Mem 64),
        r' ≠ 0#64 → SameRegionsGeom regs0 regsF →
        sfHmapLive vE' vAC' liveBase stk = none → SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt regsF (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
         array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         Extra ⋆ Eq mR) mF →
        Jbrk (cap, stk, top - (1 : BitVec 64), r', ()) mF)
    (hPopJtag : ∀ (regsC : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mC : Mem 64),
        SameRegionsGeom regs0 regsC →
        sfHmapLive vE' vAC' liveBase stk = none → SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt regsC (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
         array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         Extra ⋆ Eq mR) mC →
        Jtag (cap, stk, top - (1 : BitVec 64), 0#64, ()) mC) :
    wp Γ Q X (sfLvlTag4Expr rt pool vis l Jbrk L Jcont Jtag cap stk top cur hdr.toWord) mL := by
  dsimp only [sfLvlTag4Expr, sfLvlTagSplitExpr, sfLvlIterExpr, kTS, kFS, kL0S,
    kLetS, kLoadS, kCallS, kJnzTS, kJnzES, kGrpB0S, kGrpES, kSkipStoreS, kSkipLoadS,
    lk_level_check_with_vis_body, Blocks.get]
  apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
  refine ⟨hdr, u.data, Rd, hRd, ?_⟩; clear hRd Rd
  by_cases hmv : ((u.data >>> (32 : Nat)) &&& 1#64) ≠ 0#64
  · have hJ := hFail 4#64 regs visE visCap visLen visEs visAC mL (by decide) hgeom hstkNone hVOk hmL
    sym => fsteps_nogrp; ftactic => exact hJ
  · have hmv0 : ((u.data >>> (32 : Nat)) &&& 1#64) = 0#64 := Decidable.of_not_not hmv
    by_cases hhp : ((u.data >>> (33 : Nat)) &&& 1#64) = 0#64
    · have hJ := hFail 6#64 regs visE visCap visLen visEs visAC mL (by decide) hgeom hstkNone hVOk
        hmL
      sym => fsteps_nogrp; ftactic => exact hJ
    · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ⟨np, Rn, by simpa using hRn, ?_⟩; clear hRn Rn
        by_cases hnpBad : np = 0#64 ∨ np = 2#64 ∨ np = 4#64 ∨ np = 6#64
        · have hJ := hFail 6#64 regs visE visCap visLen visEs visAC mL (by decide) hgeom hstkNone
            hVOk hmL
          rcases hnpBad with rfl | rfl | rfl | rfl <;>
            (sym => fsteps_nogrp; ftactic => exact hJ)
        · have hn0 : np ≠ 0#64 := fun h => hnpBad (.inl h)
          have hn2 : np ≠ 2#64 := fun h => hnpBad (.inr (.inl h))
          have hn4 : np ≠ 4#64 := fun h => hnpBad (.inr (.inr (.inl h)))
          have hn6 : np ≠ 6#64 := fun h => hnpBad (.inr (.inr (.inr h)))
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Jins, ⟨⟩⟩ ⟨hJins, _⟩
            have hRunIns : _Jins (0#64, ()) mL := by
              refine hJins (0#64, ()) mL ?_; clear hJins
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
                refine sfLvl_vis_insert_stk hVOk hstkNone (by fperm hmL)
                  fun ok1 rg1 vE1 vC1 vL1 vEs1 vAC1 m1 hg1 hV1 hsn1 hm1 => ?_
                by_cases hok1 : ok1 = 0#64
                · subst hok1
                  have hJ := hFail 2#64 rg1 vE1 vC1 vL1 vEs1 vAC1 m1 (by decide)
                    (sf_geom_trans hgeom hg1) hsn1 hV1 (by fperm hm1)
                  sym => fsteps_nogrp; ftactic => exact hJ
                · have hJ := hPopJtag rg1 vE1 vC1 vL1 vEs1 vAC1 m1
                    (sf_geom_trans hgeom hg1) hsn1 hV1 (by fperm hm1)
                  sym => fsteps_nogrp; ftactic => exact hJ
            clear hJins; sym => fsteps_nogrp

private theorem sfLvl_post_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {rt pool vis l cap stk top cur : BitVec 64} {H : LkHeapMap} {u : LkLevel}
    {regs0 regs : List RegionEntry} {live0 liveBase : AllocMap} {Extra : Mem 64 → Prop}
    {mR mL : Mem 64} {sCap visAC : Nat} {ws : List (BitVec 64)} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {Jbrk L Jcont : Cont [i64, i64, i64, i64]}
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hFr : SfLiveHeapInFrame rt H live0 mR)
    (hSub0 : ∀ p c, live0 p = some c → liveBase p = some c)
    (hgeom : SameRegionsGeom regs0 regs)
    (hcurLive : LiveLevelIn H cur u) (hcur1 : cur ≠ 1#64)
    (hComp : (∃ a, u = .succ a) ∨ (∃ a b, u = .max a b) ∨ (∃ a b, u = .imax a b))
    (hstkNone : sfHmapLive visE visAC liveBase stk = none)
    (hVOk : SfVisOk liveBase visE visCap visLen visEs visAC)
    (hmL : (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
      array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
      lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
      Extra ⋆ Eq mR) mL)
    (hFail : ∀ (r' : BitVec 64) (regsF : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mF : Mem 64),
        r' ≠ 0#64 → SameRegionsGeom regs0 regsF →
        sfHmapLive vE' vAC' liveBase stk = none → SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt regsF (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
         array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         Extra ⋆ Eq mR) mF →
        Jbrk (cap, stk, top - (1 : BitVec 64), r', ()) mF)
    (hPopJcont : ∀ (regsC : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mC : Mem 64),
        SameRegionsGeom regs0 regsC →
        sfHmapLive vE' vAC' liveBase stk = none → SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt regsC (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
         array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         Extra ⋆ Eq mR) mC →
        Jcont (cap, stk, top - (1 : BitVec 64), 0#64, ()) mC) :
    wp Γ Q X (sfLvlPostTrueExpr rt pool vis l Jbrk L Jcont cap stk top cur) mL := by
  dsimp only [sfLvlPostTrueExpr, sfLvlIterExpr, kTS, kFS, kL0S,
    kLetS, kLoadS, kCallS, kJnzTS, kJnzES, kGrpB0S, kGrpES, kSkipStoreS, kSkipLoadS,
    lk_level_check_with_vis_body, Blocks.get]
  have hinvL := sfLvl_liveAt hFr hSub0 hVOk hstkNone (R := array64 stk ws ⋆
    region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
    lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC)
    (by fperm hmL)
  obtain ⟨_, hcurns, hdr, Rh, hmH, hT1, hT2, hT3, hT4, hTags⟩ :=
    liveLevel_props_s hinvL hcurLive hcur1
  have hPostInfo : ∃ (Rd Ra : Mem 64 → Prop) (ap : BitVec 64),
      (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
        cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) u.data ⋆ Rd) mL ∧
      (cell64 (cur + 8#64) ap ⋆ Ra) mL ∧
      (hdr.tag = 1#8 ∨
       ((hdr.tag = 2#8 ∨ hdr.tag = 3#8) ∧ ∃ bp Rb, (cell64 (cur + 16#64) bp ⋆ Rb) mL)) := by
    rcases hTags with ht1 | ht2 | ht3 | ht4 | ht5
    · obtain ⟨_, _, _, ap, _, _, ⟨Ra, hRa⟩, ⟨Rd, hRd⟩⟩ := hT1 ht1
      exact ⟨Rd, Ra, ap, hRd, hRa, Or.inl ht1⟩
    · obtain ⟨_, _, _, _, ap, bp, _, _, _, ⟨Ra, hRa⟩, ⟨Rb, hRb⟩, ⟨Rd, hRd⟩⟩ := hT2 ht2
      exact ⟨Rd, Ra, ap, hRd, hRa, Or.inr ⟨Or.inl ht2, bp, Rb, hRb⟩⟩
    · obtain ⟨_, _, _, _, ap, bp, _, _, _, ⟨Ra, hRa⟩, ⟨Rb, hRb⟩, ⟨Rd, hRd⟩⟩ := hT3 ht3
      exact ⟨Rd, Ra, ap, hRd, hRa, Or.inr ⟨Or.inr ht3, bp, Rb, hRb⟩⟩
    · obtain ⟨_, _, _, _, hu4, _⟩ := hT4 ht4
      rcases hComp with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> (rw [hu4] at h; cases h)
    · rcases hComp with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · rcases hcurLive with ⟨_, hc, _⟩
        obtain ⟨h', _, ht', _, _, hmC⟩ := liveCtor_sep hinvL hc
        rw [← leanObjHdr_atPtr_eq_s hmH (h2 := h') (by fperm hmC), ht5] at ht'; cases ht'
      · rcases hcurLive with ⟨_, _, hc, _⟩
        obtain ⟨h', _, ht', _, _, hmC⟩ := liveCtor_sep hinvL hc
        rw [← leanObjHdr_atPtr_eq_s hmH (h2 := h') (by fperm hmC), ht5] at ht'; cases ht'
      · rcases hcurLive with ⟨_, _, hc, _⟩
        obtain ⟨h', _, ht', _, _, hmC⟩ := liveCtor_sep hinvL hc
        rw [← leanObjHdr_atPtr_eq_s hmH (h2 := h') (by fperm hmC), ht5] at ht'; cases ht'
  obtain ⟨Rd, Ra, ap, hRd, hRa, hPostCases⟩ := hPostInfo
  clear hinvL hT1 hT2 hT3 hT4 hTags hComp
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
  rw [ite_eq_right (by simp [hcurns])]; refine ⟨hdr, Rh, hmH, ?_⟩; clear hmH Rh hcurns
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
    refine ⟨hdr, u.data, Rd, hRd, ?_⟩; clear hRd Rd
    by_cases hmv : ((u.data >>> (32 : Nat)) &&& 1#64) ≠ 0#64
    · have hJ := hFail 4#64 regs visE visCap visLen visEs visAC mL (by decide) hgeom hstkNone hVOk
        hmL
      sym => fsteps_nogrp; ftactic => exact hJ
    · have hmv0 : ((u.data >>> (32 : Nat)) &&& 1#64) = 0#64 := Decidable.of_not_not hmv
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ⟨ap, Ra, by simpa using hRa, ?_⟩; clear hRa Ra
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jch0, ⟨⟩⟩ ⟨hJch0, _⟩
          have hAfterCh0 : ∀ (expHp0 : BitVec 32), _Jch0 (0#64, expHp0, ()) mL := by
            intro expHp0; refine hJch0 (0#64, expHp0, ()) mL ?_; clear hJch0
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_Jch1, ⟨⟩⟩ ⟨hJch1, _⟩
              have hAfterCh1 : ∀ (expHp : BitVec 32), _Jch1 (0#64, expHp, ()) mL := by
                intro expHp; refine hJch1 (0#64, expHp, ()) mL ?_; clear hJch1
                by_cases hHpEq : ((u.data >>> (33 : Nat)) &&& 1#64).setWidth 32 ≠ expHp
                · have hJ := hFail 6#64 regs visE visCap visLen visEs visAC mL (by decide) hgeom
                    hstkNone hVOk hmL
                  sym => fsteps_nogrp; ftactic => exact hJ
                · have hHpEq0 : ((u.data >>> (33 : Nat)) &&& 1#64).setWidth 32 = expHp :=
                    Decidable.of_not_not hHpEq
                  sym => fsteps_nogrp; ftactic =>
                    rintro ⟨_Jbval, ⟨⟩⟩ ⟨hJbval, _⟩
                    have hInsBval : ∀ bv : BitVec 64, _Jbval (bv, ()) mL := by
                      intro bv; refine hJbval (bv, ()) mL ?_; clear hJbval
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
                        refine sfLvl_vis_insert_stk hVOk hstkNone (by fperm hmL)
                          fun ok1 rg1 vE1 vC1 vL1 vEs1 vAC1 m1 hg1 hV1 hsn1 hm1 => ?_
                        by_cases hok1 : ok1 = 0#64
                        · subst hok1
                          have hJ := hFail 2#64 rg1 vE1 vC1 vL1 vEs1 vAC1 m1 (by decide)
                            (sf_geom_trans hgeom hg1) hsn1 hV1 (by fperm hm1)
                          sym => fsteps_nogrp; ftactic => exact hJ
                        · have hJ := hPopJcont rg1 vE1 vC1 vL1 vEs1 vAC1 m1
                            (sf_geom_trans hgeom hg1) hsn1 hV1 (by fperm hm1)
                          sym => fsteps_nogrp; ftactic => exact hJ
                    by_cases he0 : expHp ≠ 0#32
                    · have hJ := hInsBval 0x8000000000000002#64
                      clear hJbval; sym => fsteps_nogrp; ftactic => exact hJ
                    · have he0' : expHp = 0#32 := Decidable.of_not_not he0; subst he0'
                      have hJ := hInsBval 0x8000000000000001#64
                      clear hJbval; sym => fsteps_nogrp; ftactic => exact hJ
              clear hJch1; sym => fsteps_nogrp; ftactic =>
                rintro ⟨_J23, ⟨⟩⟩ ⟨hJ23, _⟩
                rcases hPostCases with ht1 | ⟨ht23, bp, Rb, hRb⟩
                · have ht1_32 : hdr.tag.setWidth 32 = 1#32 := by rw [ht1]; rfl
                  have hJ := hAfterCh1 expHp0
                  clear hJ23; sym => fsteps_nogrp; ftactic => exact hJ
                · have hDo23 : _J23 () mL := by
                    refine hJ23 () mL ?_; clear hJ23
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                      refine ⟨bp, Rb, by
                        rw [show cur + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = cur + 16#64 by
                          rw [BitVec.add_assoc]; rfl]; exact hRb, ?_⟩; clear hRb Rb
                      sym => fsteps_nogrp; ftactic =>
                        rintro ⟨_Jch1b, ⟨⟩⟩ ⟨hJch1b, _⟩
                        have hAfter1b : ∀ ep, _Jch1b (0#64, ep, ()) mL :=
                          fun ep => hJch1b (0#64, ep, ()) mL (hAfterCh1 ep)
                        clear hJch1b
                        by_cases hbp1 : bp = 1#64
                        · subst hbp1; have hJ := hAfter1b expHp0
                          sym => fsteps_nogrp; ftactic => exact hJ
                        · sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
                            refine sfVis_getOr_step hVOk (by fperm hmL) fun v1 => ?_
                            by_cases hv1Blk : (v1 >>> (62 : Nat)) = 2#64
                            · have hv1Nz : v1 ≠ 0#64 := fun h => by rw [h] at hv1Blk; cases hv1Blk
                              sym => fsteps_nogrp; ftactic =>
                                rintro ⟨_Jhp1, ⟨⟩⟩ ⟨hJhp1, _⟩
                                by_cases hBhp : (v1 &&& 3#64) = 2#64
                                · have hJ := hJhp1 (1#32, ()) mL (hAfter1b 1#32)
                                  clear hJhp1; sym => fsteps_nogrp; ftactic => exact hJ
                                · have hJ := hJhp1 (expHp0, ()) mL (hAfter1b expHp0)
                                  clear hJhp1; sym => fsteps_nogrp; ftactic => exact hJ
                            · have hJ := hFail 6#64 regs visE visCap visLen visEs visAC mL
                                (by decide) hgeom hstkNone hVOk hmL
                              sym => fsteps_nogrp; ftactic => exact hJ
                  clear hJ23
                  rcases ht23 with ht2 | ht3
                  · have ht2_32 : hdr.tag.setWidth 32 = 2#32 := by rw [ht2]; rfl
                    sym => fsteps_nogrp
                  · have ht3_32 : hdr.tag.setWidth 32 = 3#32 := by rw [ht3]; rfl
                    sym => fsteps_nogrp
          clear hJch0
          by_cases hap1 : ap = 1#64
          · subst hap1; have hJ := hAfterCh0 0#32
            sym => fsteps_nogrp; ftactic => exact hJ
          · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
              refine sfVis_getOr_step hVOk (by fperm hmL) fun v0 => ?_
              by_cases hv0Blk : (v0 >>> (62 : Nat)) = 2#64
              · have hv0Nz : v0 ≠ 0#64 := fun h => by rw [h] at hv0Blk; cases hv0Blk
                sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_Jhp0, ⟨⟩⟩ ⟨hJhp0, _⟩
                  by_cases hAhp : (v0 &&& 3#64) = 2#64
                  · have hJ := hJhp0 (1#32, ()) mL (hAfterCh0 1#32)
                    clear hJhp0; sym => fsteps_nogrp; ftactic => exact hJ
                  · have hJ := hJhp0 (0#32, ()) mL (hAfterCh0 0#32)
                    clear hJhp0; sym => fsteps_nogrp; ftactic => exact hJ
              · have hJ := hFail 6#64 regs visE visCap visLen visEs visAC mL (by decide) hgeom
                  hstkNone hVOk hmL
                sym => fsteps_nogrp; ftactic => exact hJ

public theorem lk_level_check_with_vis_gen0_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec) :
    ∀ xs m Q X, sfLevelCheckWithVis0Spec xs m Q X →
      Func.wp Γ lk_level_check_with_vis.body xs m Q X := by
  dsimp [lk_level_check_with_vis]
  rintro ⟨rt, pool, vis, l, lpsP, ⟨⟩⟩ m0 Q X
    ⟨rfl, hrt0, hvis0, H, uE, regs0, live0, liveBase, visE0, visCap0, visLen0, visEs0, visAC0,
      Extra, mR, hFr, hSub0, huE, hVOk0, hm0, hQ⟩
  unfold Func.wp lk_level_check_with_vis_body
  by_cases hl1 : l = 1#64
  · subst hl1; have hq := hQ 0#64 regs0 visE0 visCap0 visLen0 visEs0 visAC0 m0
      (SameRegionsGeom.refl _) hVOk0 hm0
    clear hQ; sym => fsteps
  · have hinv0 : LkLiveHeapInv rt H m0 :=
      sfLiveHeapInFrame_to_inv hFr (fun p c hp => sfHmapLive_sub (visAC := visAC0) hVOk0.1 p c
        (hSub0 p c hp))
        (Extra := lkHmapHdrMem vis visE0 visCap0 visLen0 0#64 ⋆
          lkSlot24BufFoot visE0 visCap0 visEs0 visAC0 ⋆ Extra) (by fperm hm0)
    obtain ⟨hl0, hlns, _⟩ := liveLevel_props_s hinv0 huE hl1
    have hand0 := (isTaggedScalar_false_iff_and1_eq l).mp hlns
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
      refine sfVis_getOr_step hVOk0 (by fperm hm0) fun c0 => ?_
      by_cases hc0z : c0 ≠ 0#64
      · by_cases hblk : (c0 >>> (62 : Nat)) = 2#64
        · have hq := hQ 0#64 regs0 visE0 visCap0 visLen0 visEs0 visAC0 m0
            (SameRegionsGeom.refl _) hVOk0 hm0
          clear hQ; sym => fsteps
        · have hq := hQ 6#64 regs0 visE0 visCap0 visLen0 visEs0 visAC0 m0
            (SameRegionsGeom.refl _) hVOk0 hm0
          clear hQ; sym => fsteps
      · have hc0Eq : c0 = 0#64 := Decidable.of_not_not hc0z
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
          refine ⟨regs0, sfHmapLive visE0 visAC0 liveBase,
            lkHmapHdrMem vis visE0 visCap0 visLen0 0#64 ⋆
              lkSlot24BufFoot visE0 visCap0 visEs0 visAC0 ⋆ Extra ⋆ Eq mR,
            by fperm hm0, fun stk0 m1 hresM => ?_⟩
          rcases hresM with ⟨rfl, _, hm1⟩ |
              ⟨regs1, sCap0, hgeom1, hstk0, _, hleS0, _, _, _, hfitS0, hnoneS0, hm1⟩
          · have hq := hQ 2#64 regs0 visE0 visCap0 visLen0 visEs0 visAC0 m1
              (SameRegionsGeom.refl _) hVOk0 (by fperm hm1)
            clear hQ; sym => fsteps
          · have hs256 : 256 ≤ sCap0 := by change 256 ≤ sCap0 at hleS0; exact hleS0
            have hsp0 := FullWpBadHdr.sf_region_split (a := stk0) (n₁ := 256) (n₂ := sCap0 - 256)
              (m := m1)
              (R := MultiHeapInv rt regs1 (AllocMap.insert (sfHmapLive visE0 visAC0 liveBase)
                stk0 sCap0) ⋆ lkHmapHdrMem vis visE0 visCap0 visLen0 0#64 ⋆
                lkSlot24BufFoot visE0 visCap0 visEs0 visAC0 ⋆ Extra ⋆ Eq mR)
              (by omega) (by rw [show 256 + (sCap0 - 256) = sCap0 by omega]; fperm hm1)
            obtain ⟨ws0, hws0Len, hm1a⟩ := sf_region_split_u64s (n := 32) (base := stk0) (m := m1)
              (R := region (stk0 + 256#64) (sCap0 - 256) ⋆
                MultiHeapInv rt regs1 (AllocMap.insert (sfHmapLive visE0 visAC0 liveBase)
                  stk0 sCap0) ⋆ lkHmapHdrMem vis visE0 visCap0 visLen0 0#64 ⋆
                lkSlot24BufFoot visE0 visCap0 visEs0 visAC0 ⋆ Extra ⋆ Eq mR)
              (by decide) (by fperm hsp0)
            have hfoc0 := sfArray64_focus_pair_bv (stk := stk0) (t := 0#64) (idx := 0) (ws := ws0)
              rfl (by decide) (by omega) (by omega) (by fperm hm1a)
            simp only [show (0#64 : BitVec 64) <<< (1 : Nat) = 0#64 by decide] at hfoc0
            clear hm1a hsp0 hm1
            sym => fsteps_nogrp; ftactic =>
              rename_i m2 hm2
              have hm2a :=
                sfArray64_unfocus_pair_bv (stk := stk0) (t := 0#64) (v0 := l) (v1 := 0#64)
                (ws := ws0) (idx := 0)
                (by simp only [show (0#64 : BitVec 64) <<< (1 : Nat) = 0#64 by decide]; fperm hm2)
                rfl (by decide) (by omega) (by omega)
              rintro ⟨_Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩
              refine wp_while_record_mem (ts := [i64, i64, i64, i64])
                (α := List (BitVec 64 × LkLevel × Bool) × BitVec 64 × BitVec 64 × BitVec 64 ×
                  BitVec 64)
                (fun s => (s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2, ()))
                (fun s => if s.2.2.2.2 = 0#64 then lkStkMeasure s.1 + 1 else 0)
                (SfLvlLoopInv rt vis H regs0 liveBase Extra mR)
                (fun _L hL0 => hL0 ([(l, uE, false)], 16#64, stk0, 1#64, 0#64) m2
                  ⟨regs1, sCap0, (ws0.set 0 l).set 1 0#64, visE0, visCap0, visLen0, visEs0, visAC0,
                    hgeom1, hstk0, by decide, by decide, by simp [hws0Len], by simpa using hs256,
                    by omega, rfl, by simp,
                    ⟨by simp [hws0Len], fun i hi => by
                      have hi0 : i = 0 := by simp at hi; omega
                      subst hi0; simp [List.getElem_set_ne, List.getElem_set_self]⟩,
                    fun fr hfr => by
                      simp only [List.mem_singleton] at hfr; subst hfr
                      exact ⟨huE, fun h => by cases h⟩,
                    hnoneS0, hVOk0, by fperm hm2a⟩)
                fun _L st mL hInv ih => ?_
              rcases st with ⟨fs, cap, stk, top, res⟩
              rcases hInv with ⟨regs, sCap, ws, visE, visCap, visLen, visEs, visAC,
                hgeom, hstk, hcapPos, hcapLe, hwsLen, hsCapLe, hsCapFit, htopLen, hfsLe, hwsOk,
                hfsLive, hstkNone, hVOk, hmL⟩
              dsimp only [Blocks.get] at hJbrk ⊢
              by_cases hLoop : top ≠ 0#64 ∧ res = 0#64
              · rcases hLoop with ⟨htop0, rfl⟩
                have hgt : BitVec.ult 0#64 top = true := by
                  unfold BitVec.ult; change decide (0 < top.toNat) = true
                  exact decide_eq_true (Nat.pos_of_ne_zero fun h => htop0 (BitVec.eq_of_toNat_eq h))
                have hfsNe : fs ≠ [] := fun h => by
                  rw [h] at htopLen; exact htop0 (BitVec.eq_of_toNat_eq htopLen)
                obtain ⟨fs', ⟨cur, u, post⟩, rfl⟩ := list_exists_snoc_s hfsNe
                have htopSub : (top - (1 : BitVec 64)).toNat = fs'.length := by
                  rw [bv64_sub1_toNat_s (by rw [htopLen, List.length_append]; simp), htopLen,
                    List.length_append]; simp
                have hfs'Lt : fs'.length < cap.toNat := by
                  rw [List.length_append] at hfsLe; simp at hfsLe; omega
                have hfs'Le : fs'.length ≤ cap.toNat := Nat.le_of_lt hfs'Lt
                have hfoc := sfArray64_focus_pair_bv (stk := stk) (t := top - (1 : BitVec 64))
                  (idx := fs'.length) (ws := ws) htopSub (by omega) (by omega) (by omega)
                  (by fperm hmL)
                obtain ⟨_, hgetCur, hgetPost, hwsOk'⟩ := lkStkWordsOk_pop hwsOk
                rw [hgetCur, hgetPost] at hfoc; dsimp only at hfoc
                have hcurLive : LiveLevelIn H cur u := (hfsLive (cur, u, post) (by simp)).1
                have hcurComp : post = true → cur ≠ 1#64 ∧
                    ((∃ a, u = .succ a) ∨ (∃ a b, u = .max a b) ∨ (∃ a b, u = .imax a b)) :=
                  (hfsLive (cur, u, post) (by simp)).2
                have hfs'Live : ∀ fr ∈ fs', LiveLevelIn H fr.1 fr.2.1 ∧
                    (fr.2.2 = true → fr.1 ≠ 1#64 ∧
                      ((∃ a, fr.2.1 = .succ a) ∨ (∃ a b, fr.2.1 = .max a b) ∨
                       (∃ a b, fr.2.1 = .imax a b))) :=
                  fun fr hfr => hfsLive fr (List.mem_append_left _ hfr)
                have hFail : ∀ (r' : BitVec 64) (regsF : List RegionEntry)
                    (vE' vC' vL' : BitVec 64) (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64))
                    (vAC' : Nat) (mF : Mem 64),
                    r' ≠ 0#64 → SameRegionsGeom regs0 regsF →
                    sfHmapLive vE' vAC' liveBase stk = none →
                    SfVisOk liveBase vE' vC' vL' vEs' vAC' →
                    (MultiHeapInv rt regsF
                       (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
                     array64 stk ws ⋆
                     region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
                     lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆
                     lkSlot24BufFoot vE' vC' vEs' vAC' ⋆ Extra ⋆ Eq mR) mF →
                    _Jbrk (cap, stk, top - (1 : BitVec 64), r', ()) mF :=
                  fun r' rgF vE' vC' vL' vEs' vAC' mF _ hgF hsnF hVF hmF =>
                    hJbrk _ mF (sfLvl_break_wp hFree hgF hstk hcapLe hwsLen hsCapLe hsCapFit hsnF
                      hVF hmF hQ)
                have hPopCont : ∀ (regsC : List RegionEntry) (vE' vC' vL' : BitVec 64)
                    (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mC : Mem 64),
                    SameRegionsGeom regs0 regsC →
                    sfHmapLive vE' vAC' liveBase stk = none →
                    SfVisOk liveBase vE' vC' vL' vEs' vAC' →
                    (MultiHeapInv rt regsC
                       (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
                     array64 stk ws ⋆
                     region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
                     lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆
                     lkSlot24BufFoot vE' vC' vEs' vAC' ⋆ Extra ⋆ Eq mR) mC →
                    _L (cap, stk, top - (1 : BitVec 64), 0#64, ()) mC := fun rgC vE' vC' vL' vEs'
                      vAC' mC hgC hsnC hVC hmC => by
                  refine ih (fs', cap, stk, top - (1 : BitVec 64), 0#64) mC ?_
                    ⟨rgC, sCap, ws, vE', vC', vL', vEs', vAC', hgC, hstk, hcapPos, hcapLe, hwsLen,
                      hsCapLe, hsCapFit, htopSub, hfs'Le, hwsOk', hfs'Live, hsnC, hVC, hmC⟩
                  dsimp only; rw [ite_eq_left rfl, ite_eq_left rfl, lkStkMeasure_append]
                  cases post <;> simp only [lkStkMeasure, ↓reduceIte, Bool.false_eq_true] <;> omega
                have hPack := And.intro trivial hmL; clear hmL
                sym => fsteps_nogrp; ftactic =>
                  have hmL := hPack.2; clear hPack hfoc
                  rintro ⟨_Jcont, ⟨⟩⟩ ⟨hJcont, _⟩
                  cases post with
                  | false =>
                    by_cases hcur1 : cur = 1#64
                    · subst hcur1
                      have hJ := hPopCont regs visE visCap visLen visEs visAC mL hgeom hstkNone
                        hVOk hmL
                      clear hJcont ih; sym => fsteps_nogrp; ftactic => exact hJ
                    · have hinvL := sfLvl_liveAt hFr hSub0 hVOk hstkNone (R := array64 stk ws ⋆
                        region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
                        lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
                        lkSlot24BufFoot visE visCap visEs visAC) (by fperm hmL)
                      obtain ⟨hcur0, hcurns, hdr, Rh, hmH, hT1, hT2, hT3, hT4, hTags⟩ :=
                        liveLevel_props_s hinvL hcurLive hcur1
                      have hcurAnd := (isTaggedScalar_false_iff_and1_eq cur).mp hcurns
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
                        refine sfVis_getOr_step hVOk (by fperm hmL) fun cv => ?_
                        by_cases hcv0 : cv ≠ 0#64
                        · by_cases hblk : (cv >>> (62 : Nat)) = 2#64
                          · have hJ := hPopCont regs visE visCap visLen visEs visAC mL hgeom
                              hstkNone hVOk hmL
                            clear hJcont ih; sym => fsteps_nogrp; ftactic => exact hJ
                          · have hJ := hFail 6#64 regs visE visCap visLen visEs visAC mL
                              (by decide) hgeom hstkNone hVOk hmL
                            clear hJbrk hJcont ih; sym => fsteps_nogrp; ftactic => exact hJ
                        · have hcvEq : cv = 0#64 := Decidable.of_not_not hcv0
                          have hF := leanObjHdr_toWord_fields_s hdr
                          have hmHdrW : (cell64 cur hdr.toWord ⋆ Rh) mL := hmH
                          have hPack2 := And.intro trivial hmL; clear hmL
                          have hTags' : (hdr.tag = 1#8 ∨ hdr.tag = 2#8 ∨ hdr.tag = 3#8) ∨
                              hdr.tag = 4#8 ∨ hdr.tag = 5#8 := by
                            rcases hTags with h | h | h | h | h
                            · exact Or.inl (Or.inl h)
                            · exact Or.inl (Or.inr (Or.inl h))
                            · exact Or.inl (Or.inr (Or.inr h))
                            · exact Or.inr (Or.inl h)
                            · exact Or.inr (Or.inr h)
                          rcases hTags' with ht123 | ht4 | ht5
                          · obtain ⟨hT32, hNe5, hNe4, _, _, _⟩ :=
                              sfLvl_tag123_arith ht123
                                ⟨fun h => let ⟨a, b, _⟩ := hT1 h; ⟨a, b⟩,
                                 fun h => let ⟨a, b, _⟩ := hT2 h; ⟨a, b⟩,
                                 fun h => let ⟨a, b, _⟩ := hT3 h; ⟨a, b⟩⟩
                            sym => fsteps_nogrp; ftactic =>
                              have hmL := hPack2.2; clear hPack2 hmHdrW hmH Rh
                              rintro ⟨_Jtag, ⟨⟩⟩ ⟨hJtag, _⟩
                              sym => fsteps_nogrp; ftactic =>
                                have hSub := sfLvl_tag123_wp (pool := pool) (l := l) (hdr := hdr)
                                  hRealloc hIns hGet hFr hSub0 hgeom hstk hcapPos hcapLe hwsLen
                                  hsCapLe hsCapFit htopSub hfs'Le hwsOk' hcurLive hcur1 hfs'Live
                                  hstkNone hVOk hmL ht123
                                  (fun h => let ⟨a, b, c, _, d, _⟩ := hT1 h; ⟨a, b, c, d⟩)
                                  (fun h => let ⟨a, b, c, d, _, _, e, _⟩ := hT2 h; ⟨a, b, c, d, e⟩)
                                  (fun h => let ⟨a, b, c, d, _, _, e, _⟩ := hT3 h; ⟨a, b, c, d, e⟩)
                                  hFail hJtag hJcont (fun st' ml' hlt => ih st' ml' (by
                                    dsimp only; rw [ite_eq_left rfl]; exact hlt))
                                dsimp only [sfLvlTag123Expr, sfLvlTagSplitExpr, sfLvlIterExpr,
                                  kTS, kFS, kL0S, kLetS, kLoadS, kCallS, kJnzTS, kJnzES, kGrpB0S,
                                  kGrpES, kSkipStoreS, kSkipLoadS, lk_level_check_with_vis_body,
                                  Blocks.get] at hSub
                                exact hSub
                          · obtain ⟨ho4, hcs4, nm, np, hu4, _, ⟨Rn, hRn⟩, ⟨Rd, hRd⟩⟩ := hT4 ht4
                            have hT32 : (hdr.toWord >>> (56 : Nat)).setWidth 32 = 4#32 := by
                              rw [hF.1, ht4]; rfl
                            have hOth32 : ((hdr.toWord >>> (48 : Nat)) &&& 255#64).setWidth 32 =
                                1#32 := by rw [hF.2.1, ho4]; rfl
                            have hCs24 : ((hdr.toWord >>> (32 : Nat)) &&& 65535#64).ult 24#64 =
                                false := by
                              rw [hF.2.2]; unfold BitVec.ult
                              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt
                                (by have := hdr.csSz.isLt; omega)]
                              change decide (hdr.csSz.toNat < 24) = false
                              exact decide_eq_false (by omega)
                            sym => fsteps_nogrp; ftactic =>
                              have hmL := hPack2.2; clear hPack2 hmHdrW hmH Rh
                              rintro ⟨_Jtag, ⟨⟩⟩ ⟨hJtag, _⟩
                              sym => fsteps_nogrp; ftactic =>
                                have hSub := sfLvl_tag4_wp (Q := Q) (X := X) (pool := pool)
                                  (l := l) (hdr := hdr) (Jbrk := _Jbrk) (L := _L)
                                  (Jcont := _Jcont) (Jtag := _Jtag)
                                  hIns hGet hData hgeom hstkNone hVOk hmL hRn hRd hFail
                                  (fun rgC vE' vC' vL' vEs' vAC' mC hgC hsnC hVC hmC =>
                                    hJtag (cap, stk, top - (1 : BitVec 64), 0#64, ()) mC (by
                                      rw [wp_jump]
                                      exact hJcont (cap, stk, top - (1 : BitVec 64), 0#64, ()) mC
                                        (by
                                          rw [wp_jump]
                                          exact hPopCont rgC vE' vC' vL' vEs' vAC' mC hgC hsnC hVC
                                            hmC)))
                                dsimp only [sfLvlTag4Expr, sfLvlTagSplitExpr, sfLvlIterExpr,
                                  kTS, kFS, kL0S, kLetS, kLoadS, kCallS, kJnzTS, kJnzES, kGrpB0S,
                                  kGrpES, kSkipStoreS, kSkipLoadS, lk_level_check_with_vis_body,
                                  Blocks.get] at hSub
                                exact hSub
                          · have hmL := hPack2.2; clear hPack2
                            have hT32 : (hdr.toWord >>> (56 : Nat)).setWidth 32 = 5#32 := by
                              rw [hF.1, ht5]; rfl
                            have hJ := hFail 4#64 regs visE visCap visLen visEs visAC mL
                              (by decide) hgeom hstkNone hVOk hmL
                            clear hJbrk hJcont ih hmL; sym => fsteps_nogrp; ftactic => exact hJ
                  | true =>
                    obtain ⟨hcur1, hComp⟩ := hcurComp rfl
                    sym => fsteps_nogrp; ftactic =>
                      have hSub := sfLvl_post_wp (Q := Q) (X := X) (pool := pool) (l := l)
                        (Jbrk := _Jbrk) (L := _L) (Jcont := _Jcont) hGetOr hIns hTag hGet
                        hData hFr hSub0 hgeom hcurLive hcur1 hComp hstkNone hVOk hmL hFail
                        (fun rgC vE' vC' vL' vEs' vAC' mC hgC hsnC hVC hmC =>
                          hJcont (cap, stk, top - (1 : BitVec 64), 0#64, ()) mC (by
                            rw [wp_jump]
                            exact hPopCont rgC vE' vC' vL' vEs' vAC' mC hgC hsnC hVC hmC))
                      dsimp only [sfLvlPostTrueExpr, sfLvlIterExpr, kTS, kFS, kL0S, kLetS, kLoadS,
                        kCallS, kJnzTS, kJnzES, kGrpB0S, kGrpES, kSkipStoreS, kSkipLoadS,
                        lk_level_check_with_vis_body, Blocks.get] at hSub
                      exact hSub
              · have hEx : BitVec.ult 0#64 top = false ∨ res ≠ 0#64 := by
                  by_cases hr : res = 0#64
                  · left; have ht0 : top = 0#64 := Classical.byContradiction fun h => hLoop ⟨h, hr⟩
                    subst ht0; rfl
                  · right; exact hr
                have hBr := hJbrk (cap, stk, top, res, ()) mL
                  (sfLvl_break_wp hFree hgeom hstk hcapLe hwsLen hsCapLe hsCapFit hstkNone hVOk
                    hmL hQ)
                rcases hEx with h | h
                · clear hJbrk ih; sym => fsteps_nogrp
                · clear hJbrk ih; sym => fsteps_nogrp

public theorem sfCanonΓL1_has_level_check_with_vis_gen0 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_check_with_vis" sfLevelCheckWithVis0Spec := by
  have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sub_filt_s (fun f =>
      f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" || f.name == "c0_mheap_realloc") rfl
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get, lk_expr_data] lkObj_fns :=
    list_sub_filt_s (fun f =>
      f.name == "lk_obj_tag" || f.name == "lk_ctor_get" || f.name == "lk_expr_data") rfl
  have hNm : List.Sublist [lk_name_eq] lkName_fns :=
    list_sub_filt_s (fun f => f.name == "lk_name_eq") rfl
  have hLv : List.Sublist [lk_list_head, lk_list_tail] lkLevel_fns :=
    list_sub_filt_s (fun f => f.name == "lk_list_head" || f.name == "lk_list_tail") rfl
  have hHm : List.Sublist [lk_hmap_get_or, lk_hmap_insert] lkHashMap_fns :=
    list_sub_filt_s (fun f => f.name == "lk_hmap_get_or" || f.name == "lk_hmap_insert") rfl
  have hCore : List.Sublist
      [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get, lk_expr_data,
       lk_name_eq, lk_list_head, lk_list_tail, lk_hmap_get_or, lk_hmap_insert]
      Core.Abstract.lkCoreFullMod.fns := by
    simpa using lkCore_sub_of_parts hMh hObj hNm hLv (List.nil_sublist _) hHm (List.nil_sublist _)
  have hRt : List.Sublist [lk_level_check_with_vis] lkSfEnvLocalRt_fns :=
    list_sub_filt_s (fun f => f.name == "lk_level_check_with_vis") rfl
  have hPre : List.Sublist
      [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get, lk_expr_data,
       lk_name_eq, lk_list_head, lk_list_tail, lk_hmap_get_or, lk_hmap_insert]
      (Core.Abstract.lkCoreFullMod.fns ++ Env.Decl.lkDecl_fns ++ lkSfEnvLocalCore_fns) :=
    (hCore.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
  have hSub : List.Sublist
      ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get, lk_expr_data,
        lk_name_eq, lk_list_head, lk_list_tail, lk_hmap_get_or, lk_hmap_insert] ++
       [lk_level_check_with_vis]) lkSfRtCoreEnv_fns := by
    dsimp only [lkSfRtCoreEnv_fns]
    exact (hPre.append hRt).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _))))))))))
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
      lk_expr_data, lk_name_eq, lk_list_head, lk_list_tail, lk_hmap_get_or, lk_hmap_insert])
    (f := lk_level_check_with_vis) hSub (by t_kernel_rfl) lk_level_check_with_vis_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_level_check_with_vis_gen0_wp _
      (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hnd) (sfCanonΓL1_has_mheap_realloc ro hnd)
      (FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd) (sfCanonΓL1_has_hmap_get_or ro hnd)
      (sfCanonΓL1_has_hmap_insert_sem ro hnd) (FullWpL1Check.sfCanonΓL1_has_obj_tag ro hnd)
      (FullWpL1Check.sfCanonΓL1_has_ctor_get ro hnd) (sfCanonΓL1_has_expr_data ro hnd) xs m Q _ hs)

#assert_std3 sfHmapLive
#assert_std3 SfVisOk
#assert_std3 SfLiveHeapInFrame
#assert_std3 sfLiveHeapInFrame_of_inv
#assert_std3 sfLiveHeapInFrame_to_inv
#assert_std3 sfHmapLive_sub
#assert_std3 sfHmapLive_insert_comm
#assert_std3 sfVis_getOr_step
#assert_std3 sfVis_insert_step
#assert_std3 sfVis_destroy_step
#assert_std3 SfStkPairRest
#assert_std3 sfArray64_focus_pair_bv
#assert_std3 sfArray64_unfocus_pair_bv
#assert_std3 sfArray64_realloc_step
#assert_std3 sfArray64_realloc8_step
#assert_std3 sfCanonΓL1_has_hmap_insert_sem
#assert_std3 sfLevelCheckWithVis0Spec
#assert_std3 lk_level_check_with_vis_gen0_wp
#assert_std3 sfCanonΓL1_has_level_check_with_vis_gen0

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpStruct