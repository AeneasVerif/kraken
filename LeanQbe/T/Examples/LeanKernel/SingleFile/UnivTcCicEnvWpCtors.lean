/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.Replace
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Generalized Stealing `Core`/`Env` Constructor WPs over `lkDecExtCoreSpec`
(`SingleFile/UnivTcCicEnvWpCtors`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`, `#assert_std3` on 100% of public declarations) companion to
`SingleFile/UnivTcCicEnvWpZoneEx` proving real compiled FrameCalc WPs for ALL `10` stealing
`Core`/`Env` constructors over `lkDecExtCoreSpec` (supporting freeing fresh `rc = 1` temporaries
on OOM even with live cache buffers `ext : AllocMap` in `LkTwoZoneExtInv`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicEnvWpCtors leaked arch imports: {arch.toList}"

private theorem bv64_off0 (p : BitVec 64) :
    p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
  rw [show ((0 : BitVec 32).setWidth 64 <<< 3) = 0#64 by decide, BitVec.add_zero]

private theorem bv64_off1 (p : BitVec 64) :
    p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_u8 (p : BitVec 64) :
    p + 8#64 + (8 : BitVec 32).setWidth 64 = p + 16#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_u16 (p : BitVec 64) :
    p + 8#64 + (16 : BitVec 32).setWidth 64 = p + 24#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem lkMkAsciiStrU64Spec_mono' {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkMkAsciiStrU64Spec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkMkAsciiStrU64Spec xs m Q2 X2 := by
  rcases xs with ⟨rt, len, w, ⟨⟩⟩
  rcases h with ⟨hlen, regs, live, rm, R, hm, hOom, hQ⟩
  exact ⟨hlen, regs, live, rm, R, hm,
    fun m1 ho hm1 => himp _ _ (hOom m1 ho hm1),
    fun p m1 hp => himp _ _ (hQ p m1 hp)⟩

public section

/-! ## 3. All `10` Stealing `Core`/`Env` Ctors over `lkDecExtCoreSpec` (`[P0-1]`, `[P0-6]`) -/

@[expose] def lkLitMkExtSpec (tag : Nat) : Spec [i64, i64] [i64] :=
  fun (rt, v, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 16 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecExtCoreSpec (rt, v, ()) m1 (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          16 ≤ cap ∧ cap = allocCap 16 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 1 0) ⋆
           cell64 (p + 8#64) v ⋆ region (p + 16#64) (cap - 16) ⋆ R) m') → Q (p, ()) m')

theorem lkLitMkExtSpec_mono {tag : Nat} {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkLitMkExtSpec tag xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkLitMkExtSpec tag xs m Q2 X2 := by
  rcases xs with ⟨rt, v, ⟨⟩⟩; rcases h with ⟨regs, live, rm, R, hm, hOom, hQ⟩
  exact ⟨regs, live, rm, R, hm,
    fun m1 ho hm1 => lkDecExtCoreSpec_mono (hOom m1 ho hm1) fun _ m2 h2 => himp _ _ h2,
    fun p m' hp => himp _ _ (hQ p m' hp)⟩

theorem lk_lit_mk_nat_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkLitMkExtSpec 0 xs m Q X → Func.wp Γ lk_lit_mk_nat.body xs m Q X := by
  dsimp [lk_lit_mk_nat]; rintro ⟨rt, n, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_lit_mk_nat_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, _, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hQ2 => by clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 0) ⋆ array64 (p + 8#64) [1#64] ⋆
      region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
    simp only [array64, sep_emp] at hm1
    let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 0) ⋆ region (p + 16#64) (cap - 16) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, FKeep, by
        rw [bv64_off0]
        dsimp only [FKeep]; framecalc using hm1, fun m2 hm2 => ?_⟩
      rw [bv64_off0] at hm2
      sym => fsteps; tactic =>
        exact ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone,
          by dsimp only [FKeep] at hm2; fperm hm2⟩

@[expose] def lkExprMkLitExtSpec : Spec [i64, i64] [i64] :=
  fun (rt, lit, ()) m Q _ =>
    ∃ (lh : BitVec 64) (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (R : Mem 64 → Prop),
      lkLitHashAt lit lh m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 24 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecExtCoreSpec (rt, lit, ()) m1 (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          24 ≤ cap ∧ cap = allocCap 24 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 9 1 8) ⋆
           cell64 (p + 8#64) lit ⋆ cell64 (p + 16#64) (lkExprLitData lh) ⋆
           region (p + 24#64) (cap - 24) ⋆ R) m') → Q (p, ()) m')

theorem lkExprMkLitExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprMkLitExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMkLitExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, lit, ⟨⟩⟩; rcases h with ⟨lh, regs, live, rm, R, hAt, hm, hOom, hQ⟩
  exact ⟨lh, regs, live, rm, R, hAt, hm,
    fun m1 ho hm1 => lkDecExtCoreSpec_mono (hOom m1 ho hm1) fun _ m2 h2 => himp _ _ h2,
    fun p m' hp => himp _ _ (hQ p m' hp)⟩

theorem lk_expr_mk_lit_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hLitH : Γ.Has "lk_lit_hash" lkLitHashSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkLitExtSpec xs m Q X → Func.wp Γ lk_expr_mk_lit.body xs m Q X := by
  dsimp [lk_expr_mk_lit]; rintro ⟨rt, lit, ⟨⟩⟩ m Q X ⟨lh, regs, live, rm, R, hLAt, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_lit_body
  apply wp_call_of_spec; apply hLitH; dsimp only [vals, Arg.val, lkLitHashSpec]
  refine ⟨lh, hLAt, ?_⟩
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
    rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
    refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
    rcases hres with ⟨rfl, hoom, hm1⟩ |
        ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
    · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hQ2 => by clear hQ; sym => fsteps
    · have hcap_ge : 24 ≤ cap := hal_le
      let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
      change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 9 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆
        region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
      obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 16)
        (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 9 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆ R)
        (by omega) (by omega) (by fperm hm1)
      simp only [array64, sep_emp] at hm2
      let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 9 1 8) ⋆ region (p + 24#64) (cap - 24) ⋆ R
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, cell64 (p + 16#64) wd ⋆ FKeep, by
          rw [bv64_off0]
          dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
        rw [bv64_off0] at hm3
        apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
        refine ⟨wd, cell64 (p + 8#64) lit ⋆ FKeep, by
          rw [bv64_u8]; framecalc using hm3, fun m3 hm4 => ?_⟩
        rw [bv64_u8] at hm4
        sym => fsteps; tactic =>
          exact ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone,
            by dsimp only [FKeep] at hm4; fperm hm4⟩

@[expose] def lkNameMkStrExtSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, pre, s, ()) m Q _ =>
    ∃ (preH : BitVec 64) (bs : List UInt8)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkNameHashAt pre preH m ∧ lkStringMemAt s bs m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 32 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecExtCoreSpec (rt, pre, ()) m1
          (fun _ m2 => lkDecExtCoreSpec (rt, s, ()) m2
            (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          32 ≤ cap ∧ cap = allocCap 32 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
           cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s ⋆
           cell64 (p + 24#64) (lkMixHash preH (lkHashStrBytes bs 11#64)) ⋆
           region (p + 32#64) (cap - 32) ⋆ R) m') → Q (p, ()) m')

theorem lkNameMkStrExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkNameMkStrExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkNameMkStrExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, pre, s, ⟨⟩⟩; rcases h with ⟨preH, bs, regs, live, rm, R, hN, hS, hm, hOom, hQ⟩
  exact ⟨preH, bs, regs, live, rm, R, hN, hS, hm,
    fun m1 ho hm1 => lkDecExtCoreSpec_mono (hOom m1 ho hm1) fun _ m2 h2 =>
      lkDecExtCoreSpec_mono h2 fun _ m3 h3 => himp _ _ h3,
    fun p m' hp => himp _ _ (hQ p m' hp)⟩

theorem lk_name_mk_str_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hSH : Γ.Has "lk_string_hash" lkStringHashSpec) :
    ∀ xs m Q X, lkNameMkStrExtSpec xs m Q X → Func.wp Γ lk_name_mk_str.body xs m Q X := by
  dsimp [lk_name_mk_str]
  rintro ⟨rt, pre, s, ⟨⟩⟩ m Q X ⟨preH, bs, regs, live, rm, R, hNAt, hSAt, hm, hOom, hQ⟩
  unfold Func.wp lk_name_mk_str_body
  apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
  refine lkNameHashSpec_of_at hNAt ?_
  apply wp_call_of_spec; apply hSH; dsimp only [vals, Arg.val, lkStringHashSpec]
  refine ⟨bs, hSAt, ?_⟩
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hdec2 => ?_
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono hdec2 fun _ m3 hQ3 => by clear hQ; sym => fsteps
  · have hcap_ge : 32 ≤ cap := hal_le
    let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
      region (p + 24#64) (cap - 24) ⋆ R) m1 at hm1
    obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24)
      (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆ R)
      (by omega) (by omega) (by fperm hm1)
    simp only [array64, sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide]
      at hm2
    let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆ region (p + 32#64) (cap - 32) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) wd ⋆ FKeep, by
        rw [bv64_off0]
        dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
      rw [bv64_off0] at hm3
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, cell64 (p + 8#64) pre ⋆ cell64 (p + 24#64) wd ⋆ FKeep, by
        rw [bv64_off1]; framecalc using hm3, fun m3 hm4 => ?_⟩
      rw [bv64_off1] at hm4
      apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
      refine ⟨wd, cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s ⋆ FKeep, by
        rw [bv64_u16]; framecalc using hm4, fun m4 hm5 => ?_⟩
      rw [bv64_u16] at hm5
      sym => fsteps; tactic =>
        exact ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone,
          by dsimp only [FKeep] at hm5; fperm hm5⟩

@[expose] def lkExprMkConstExtSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nm, us, ()) m Q _ =>
    ∃ (nh : BitVec 64) (ds : List (BitVec 64))
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkNameHashAt nm nh m ∧ lkLevelListMemAt us ds m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 32 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecExtCoreSpec (rt, nm, ()) m1
          (fun _ m2 => lkDecExtCoreSpec (rt, us, ()) m2
            (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          32 ≤ cap ∧ cap = allocCap 32 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 2 8) ⋆
           cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) us ⋆
           cell64 (p + 24#64) (lkExprConstData nh ds) ⋆
           region (p + 32#64) (cap - 32) ⋆ R) m') → Q (p, ()) m')

theorem lkExprMkConstExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprMkConstExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMkConstExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, nm, us, ⟨⟩⟩; rcases h with ⟨nh, ds, regs, live, rm, R, hN, hU, hm, hOom, hQ⟩
  exact ⟨nh, ds, regs, live, rm, R, hN, hU, hm,
    fun m1 ho hm1 => lkDecExtCoreSpec_mono (hOom m1 ho hm1) fun _ m2 h2 =>
      lkDecExtCoreSpec_mono h2 fun _ m3 h3 => himp _ _ h3,
    fun p m' hp => himp _ _ (hQ p m' hp)⟩

theorem lk_expr_mk_const_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hLLH : Γ.Has "lk_list_level_hash" lkListLevelHashSpec)
    (hLLF : Γ.Has "lk_list_level_flags" lkListLevelFlagsSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkConstExtSpec xs m Q X → Func.wp Γ lk_expr_mk_const.body xs m Q X := by
  dsimp [lk_expr_mk_const]
  rintro ⟨rt, nm, us, ⟨⟩⟩ m Q X ⟨nh, ds, regs, live, rm, R, hNAt, hUAt, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_const_body
  apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
  refine lkNameHashSpec_of_at hNAt ?_
  apply wp_call_of_spec; apply hLLH; dsimp only [vals, Arg.val, lkListLevelHashSpec]
  refine ⟨ds, hUAt, ?_⟩
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hLLF; dsimp only [vals, Arg.val, lkListLevelFlagsSpec]
    refine ⟨ds, hUAt, ?_⟩
    apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
    rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
    refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
    rcases hres with ⟨rfl, hoom, hm1⟩ |
        ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
    · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hdec2 => ?_
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecExtCoreSpec_mono hdec2 fun _ m3 hQ3 => by clear hQ; sym => fsteps
    · have hcap_ge : 32 ≤ cap := hal_le
      let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
      change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 2 8) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
        region (p + 24#64) (cap - 24) ⋆ R) m1 at hm1
      obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24)
        (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 2 8) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆ R)
        (by omega) (by omega) (by fperm hm1)
      simp only [array64, sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide]
        at hm2
      let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 2 8) ⋆ region (p + 32#64) (cap - 32) ⋆ R
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) wd ⋆ FKeep, by
          rw [bv64_off0]
          dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
        rw [bv64_off0] at hm3
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, cell64 (p + 8#64) nm ⋆ cell64 (p + 24#64) wd ⋆ FKeep, by
          rw [bv64_off1]; framecalc using hm3, fun m3 hm4 => ?_⟩
        rw [bv64_off1] at hm4
        apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
        refine ⟨wd, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) us ⋆ FKeep, by
          rw [bv64_u16]; framecalc using hm4, fun m4 hm5 => ?_⟩
        rw [bv64_u16] at hm5
        sym => fsteps; tactic =>
          exact ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone,
            by dsimp only [FKeep] at hm5; fperm hm5⟩

@[expose] def lkExprMkAppExtSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, fn, arg, ()) m Q _ =>
    ∃ (fHdr aHdr : LeanObjHdr) (fData aData : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkExprObjDataAt fn fHdr fData m ∧ lkExprObjDataAt arg aHdr aData m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 32 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecExtCoreSpec (rt, fn, ()) m1
          (fun _ m2 => lkDecExtCoreSpec (rt, arg, ()) m2
            (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          32 ≤ cap ∧ cap = allocCap 32 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 5 2 8) ⋆
           cell64 (p + 8#64) fn ⋆ cell64 (p + 16#64) arg ⋆
           cell64 (p + 24#64) (lkExprMkAppData fData aData) ⋆
           region (p + 32#64) (cap - 32) ⋆ R) m') → Q (p, ()) m')

theorem lkExprMkAppExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprMkAppExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMkAppExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, fn, arg, ⟨⟩⟩
  rcases h with ⟨fH, aH, fD, aD, regs, live, rm, R, hf, ha, hm, hOom, hQ⟩
  exact ⟨fH, aH, fD, aD, regs, live, rm, R, hf, ha, hm,
    fun m1 ho hm1 => lkDecExtCoreSpec_mono (hOom m1 ho hm1) fun _ m2 h2 =>
      lkDecExtCoreSpec_mono h2 fun _ m3 h3 => himp _ _ h3,
    fun p m' hp => himp _ _ (hQ p m' hp)⟩

theorem lk_expr_mk_app_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hAppData : Γ.Has "lk_expr_mk_app_data" lkExprMkAppDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkExprMkAppExtSpec xs m Q X → Func.wp Γ lk_expr_mk_app.body xs m Q X := by
  dsimp [lk_expr_mk_app]; rintro ⟨rt, fn, arg, ⟨⟩⟩ m Q X
    ⟨fHdr, aHdr, fData, aData, regs, live, rm, R, hfAt, haAt, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_app_body
  obtain ⟨Ff, hmF⟩ := hfAt; obtain ⟨Fa, hmA⟩ := haAt
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
    refine ⟨fHdr, fData, Ff, hmF, ?_⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
      refine ⟨aHdr, aData, Fa, hmA, ?_⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hAppData; dsimp only [vals, Arg.val, lkExprMkAppDataSpec]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
          rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
          refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
          rcases hres with ⟨rfl, hoom, hm1⟩ |
              ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
          · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hdec2 => ?_
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                refine lkDecExtCoreSpec_mono hdec2 fun _ m3 hQ3 => by clear hQ; sym => fsteps
          · have hcap_ge : 32 ≤ cap := hal_le
            let rm' : LkRtMeta :=
              { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
            change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 5 2 8) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
              region (p + 24#64) (cap - 24) ⋆ R) m1 at hm1
            obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24)
              (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 5 2 8) ⋆
                array64 (p + 8#64) [1#64, 1#64] ⋆ R)
              (by omega) (by omega) (by fperm hm1)
            simp only [array64, sep_emp, BitVec.add_assoc,
              show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm2
            let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 5 2 8) ⋆ region (p + 32#64) (cap - 32) ⋆ R
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
              refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) wd ⋆ FKeep, by
                rw [bv64_off0]
                dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
              rw [bv64_off0]
                at hm3
              apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
              refine ⟨1#64, cell64 (p + 8#64) fn ⋆ cell64 (p + 24#64) wd ⋆ FKeep, by
                rw [bv64_off1]
                framecalc using hm3, fun m3 hm4 => ?_⟩
              rw [bv64_off1] at hm4
              apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
              refine ⟨wd, cell64 (p + 8#64) fn ⋆ cell64 (p + 16#64) arg ⋆ FKeep, by
                rw [bv64_u16]; framecalc using hm4, fun m4 hm5 => ?_⟩
              rw [bv64_u16] at hm5
              sym => fsteps; tactic =>
                exact ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone,
                  by dsimp only [FKeep] at hm5; fperm hm5⟩

@[expose] def lkListConsExtSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, hd, tl, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 24 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecExtCoreSpec (rt, hd, ()) m1
          (fun _ m2 => lkDecExtCoreSpec (rt, tl, ()) m2
            (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          24 ≤ cap ∧ cap = allocCap 24 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆
           cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) tl ⋆
           region (p + 24#64) (cap - 24) ⋆ R) m') → Q (p, ()) m')

theorem lkListConsExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkListConsExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkListConsExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, hd, tl, ⟨⟩⟩; rcases h with ⟨regs, live, rm, R, hm, hOom, hQ⟩
  exact ⟨regs, live, rm, R, hm,
    fun m1 ho hm1 => lkDecExtCoreSpec_mono (hOom m1 ho hm1) fun _ m2 h2 =>
      lkDecExtCoreSpec_mono h2 fun _ m3 h3 => himp _ _ h3,
    fun p m' hp => himp _ _ (hQ p m' hp)⟩

theorem lk_list_cons_ext_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkListConsExtSpec xs m Q X → Func.wp Γ lk_list_cons.body xs m Q X := by
  dsimp [lk_list_cons]; rintro ⟨rt, hd, tl, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_list_cons_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
    rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
    refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
    rcases hres with ⟨rfl, hoom, hm1⟩ |
        ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, _, hnone, hm1⟩
    · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hdec2 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecExtCoreSpec_mono hdec2 fun _ m3 hQ3 => by clear hQ; sym => fsteps
    · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
      change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
        region (p + 24#64) (cap - 24) ⋆ R) m1 at hm1
      simp only [array64, sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide]
        at hm1
      let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆ region (p + 24#64) (cap - 24) ⋆ R
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ FKeep, by
          rw [bv64_off0]
          dsimp only [FKeep]; framecalc using hm1, fun m2 hm2 => ?_⟩
        rw [bv64_off0] at hm2
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, cell64 (p + 8#64) hd ⋆ FKeep, by
          rw [bv64_off1]; framecalc using hm2, fun m3 hm3 => ?_⟩
        rw [bv64_off1] at hm3
        sym => fsteps; tactic =>
          exact ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone,
            by dsimp only [FKeep] at hm3; fperm hm3⟩

@[expose] def lkMkConstStr1ExtSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, len, w, us, ()) m Q _ =>
    lkCps lkMkAsciiStrU64Spec (rt, len, w, ()) (fun (s, ()) m1 =>
      if s = 0#64 then lkCps lkDecExtCoreSpec (rt, us, ()) (fun _ m2 => Q (0#64, ()) m2) m1
      else lkCps lkNameMkStrExtSpec (rt, 1#64, s, ()) (fun (nm, ()) m2 =>
        if nm = 0#64 then lkCps lkDecExtCoreSpec (rt, us, ()) (fun _ m3 => Q (0#64, ()) m3) m2
        else lkCps lkExprMkConstExtSpec (rt, nm, us, ()) Q m2) m1) m

theorem lkMkConstStr1ExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkMkConstStr1ExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkMkConstStr1ExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, len, w, us, ⟨⟩⟩; dsimp only [lkMkConstStr1ExtSpec, lkCps] at h ⊢
  refine lkMkAsciiStrU64Spec_mono' h fun (s, ()) m1 h1 => ?_; dsimp only [lkCps] at h1 ⊢
  by_cases hs : s = 0#64
  · rw [ite_eq_left hs] at h1 ⊢; exact lkDecExtCoreSpec_mono h1 fun _ m2 h2 => himp _ _ h2
  · rw [ite_eq_right hs] at h1 ⊢
    refine lkNameMkStrExtSpec_mono h1 fun (nm, ()) m2 h2 => ?_; dsimp only [lkCps] at h2 ⊢
    by_cases hnm : nm = 0#64
    · rw [ite_eq_left hnm] at h2 ⊢; exact lkDecExtCoreSpec_mono h2 fun _ m3 h3 => himp _ _ h3
    · rw [ite_eq_right hnm] at h2 ⊢; exact lkExprMkConstExtSpec_mono h2 himp

theorem lk_mk_const_str1_ext_wp (Γ : Env)
    (hAsc : Γ.Has "lk_mk_ascii_str_u64" lkMkAsciiStrU64Spec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAnon : Γ.Has "lk_name_anon" lkNameAnonSpec)
    (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrExtSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstExtSpec) :
    ∀ xs m Q X, lkMkConstStr1ExtSpec xs m Q X → Func.wp Γ lk_mk_const_str1.body xs m Q X := by
  dsimp [lk_mk_const_str1]; rintro ⟨rt, len, w, us, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_mk_const_str1_body; dsimp only [lkMkConstStr1ExtSpec] at hspec
  apply wp_call_of_spec; apply hAsc; dsimp only [vals, Arg.val]
  refine lkMkAsciiStrU64Spec_mono' hspec fun (s, ()) _ h1 => ?_; dsimp only at h1
  by_cases hs : s = 0#64
  · rw [ite_eq_left hs] at h1; subst hs
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      exact lkDecExtCoreSpec_mono h1 fun _ _ h => by sym => fsteps
  · rw [ite_eq_right hs] at h1
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hAnon; dsimp only [vals, Arg.val, lkNameAnonSpec]
      apply wp_call_of_spec; apply hMkStr; dsimp only [vals, Arg.val]
      refine lkNameMkStrExtSpec_mono h1 fun (nm, ()) _ h2 => ?_; dsimp only at h2
      by_cases hnm : nm = 0#64
      · rw [ite_eq_left hnm] at h2; subst hnm
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          exact lkDecExtCoreSpec_mono h2 fun _ _ h => by sym => fsteps
      · rw [ite_eq_right hnm] at h2
        sym => fsteps_nogrp; ftactic => apply wp_call_of_spec; apply hMkConst; exact h2

@[expose] def lkMkConstStr2ExtSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, l1, w1, l2, w2, us, ()) m Q _ =>
    lkCps lkMkAsciiStrU64Spec (rt, l1, w1, ()) (fun (s1, ()) m1 =>
      if s1 = 0#64 then lkCps lkDecExtCoreSpec (rt, us, ()) (fun _ m2 => Q (0#64, ()) m2) m1
      else lkCps lkNameMkStrExtSpec (rt, 1#64, s1, ()) (fun (n1, ()) m2 =>
        if n1 = 0#64 then lkCps lkDecExtCoreSpec (rt, us, ()) (fun _ m3 => Q (0#64, ()) m3) m2
        else lkCps lkMkAsciiStrU64Spec (rt, l2, w2, ()) (fun (s2, ()) m3 =>
          if s2 = 0#64 then
            lkCps lkDecExtCoreSpec (rt, n1, ()) (fun _ =>
              lkCps lkDecExtCoreSpec (rt, us, ()) (fun _ m5 => Q (0#64, ()) m5)) m3
          else lkCps lkNameMkStrExtSpec (rt, n1, s2, ()) (fun (n2, ()) m4 =>
            if n2 = 0#64 then lkCps lkDecExtCoreSpec (rt, us, ()) (fun _ m5 => Q (0#64, ()) m5) m4
            else lkCps lkExprMkConstExtSpec (rt, n2, us, ()) Q m4) m3) m2) m1) m

theorem lkMkConstStr2ExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkMkConstStr2ExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkMkConstStr2ExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, l1, w1, l2, w2, us, ⟨⟩⟩; dsimp only [lkMkConstStr2ExtSpec, lkCps] at h ⊢
  refine lkMkAsciiStrU64Spec_mono' h fun (s1, ()) m1 h1 => ?_; dsimp only [lkCps] at h1 ⊢
  by_cases hs1 : s1 = 0#64
  · rw [ite_eq_left hs1] at h1 ⊢; exact lkDecExtCoreSpec_mono h1 fun _ m2 h2 => himp _ _ h2
  · rw [ite_eq_right hs1] at h1 ⊢
    refine lkNameMkStrExtSpec_mono h1 fun (n1, ()) m2 h2 => ?_; dsimp only [lkCps] at h2 ⊢
    by_cases hn1 : n1 = 0#64
    · rw [ite_eq_left hn1] at h2 ⊢; exact lkDecExtCoreSpec_mono h2 fun _ m3 h3 => himp _ _ h3
    · rw [ite_eq_right hn1] at h2 ⊢
      refine lkMkAsciiStrU64Spec_mono' h2 fun (s2, ()) m3 h3 => ?_; dsimp only [lkCps] at h3 ⊢
      by_cases hs2 : s2 = 0#64
      · rw [ite_eq_left hs2] at h3 ⊢
        exact lkDecExtCoreSpec_mono h3 fun _ m4 h4 =>
          lkDecExtCoreSpec_mono h4 fun _ m5 h5 => himp _ _ h5
      · rw [ite_eq_right hs2] at h3 ⊢
        refine lkNameMkStrExtSpec_mono h3 fun (n2, ()) m4 h4 => ?_; dsimp only [lkCps] at h4 ⊢
        by_cases hn2 : n2 = 0#64
        · rw [ite_eq_left hn2] at h4 ⊢; exact lkDecExtCoreSpec_mono h4 fun _ m5 h5 => himp _ _ h5
        · rw [ite_eq_right hn2] at h4 ⊢; exact lkExprMkConstExtSpec_mono h4 himp

theorem lk_mk_const_str2_ext_wp (Γ : Env)
    (hAsc : Γ.Has "lk_mk_ascii_str_u64" lkMkAsciiStrU64Spec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAnon : Γ.Has "lk_name_anon" lkNameAnonSpec)
    (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrExtSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstExtSpec) :
    ∀ xs m Q X, lkMkConstStr2ExtSpec xs m Q X → Func.wp Γ lk_mk_const_str2.body xs m Q X := by
  dsimp [lk_mk_const_str2]; rintro ⟨rt, l1, w1, l2, w2, us, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_mk_const_str2_body; dsimp only [lkMkConstStr2ExtSpec] at hspec
  apply wp_call_of_spec; apply hAsc; dsimp only [vals, Arg.val]
  refine lkMkAsciiStrU64Spec_mono' hspec fun (s1, ()) _ h1 => ?_; dsimp only at h1
  by_cases hs1 : s1 = 0#64
  · rw [ite_eq_left hs1] at h1; subst hs1
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      exact lkDecExtCoreSpec_mono h1 fun _ _ h => by sym => fsteps
  · rw [ite_eq_right hs1] at h1
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hAnon; dsimp only [vals, Arg.val, lkNameAnonSpec]
      apply wp_call_of_spec; apply hMkStr; dsimp only [vals, Arg.val]
      refine lkNameMkStrExtSpec_mono h1 fun (n1, ()) _ h2 => ?_; dsimp only at h2
      by_cases hn1 : n1 = 0#64
      · rw [ite_eq_left hn1] at h2; subst hn1
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          exact lkDecExtCoreSpec_mono h2 fun _ _ h => by sym => fsteps
      · rw [ite_eq_right hn1] at h2
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hAsc; dsimp only [vals, Arg.val]
          refine lkMkAsciiStrU64Spec_mono' h2 fun (s2, ()) _ h3 => ?_; dsimp only at h3
          by_cases hs2 : s2 = 0#64
          · rw [ite_eq_left hs2] at h3; subst hs2
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecExtCoreSpec_mono h3 fun _ _ h4 => ?_
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              exact lkDecExtCoreSpec_mono h4 fun _ _ h => by sym => fsteps
          · rw [ite_eq_right hs2] at h3
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hMkStr; dsimp only [vals, Arg.val]
              refine lkNameMkStrExtSpec_mono h3 fun (n2, ()) _ h4 => ?_; dsimp only at h4
              by_cases hn2 : n2 = 0#64
              · rw [ite_eq_left hn2] at h4; subst hn2
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                  exact lkDecExtCoreSpec_mono h4 fun _ _ h => by sym => fsteps
              · rw [ite_eq_right hn2] at h4
                sym => fsteps_nogrp; ftactic => apply wp_call_of_spec; apply hMkConst; exact h4

@[expose] def lkLevelMkSuccExtSpec : Spec [i64, i64] [i64] :=
  fun (rt, u, ()) m Q _ =>
    ∃ (ud : BitVec 64), lkLevelDataAt u ud m ∧
      if lkLevelMaxDepth < lkLvlDataDepth ud + 1 then
        lkDecExtCoreSpec (rt, u, ()) m (fun _ m1 => Q (0#64, ()) m1) (fun _ _ _ _ => False)
      else
        ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
          (∀ m1, MultiMayOom regs 24 →
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
            lkDecExtCoreSpec (rt, u, ()) m1
              (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)) ∧
          (∀ p m',
            (∃ (regs' : List RegionEntry) (cap : Nat),
              SameRegionsGeom regs regs' ∧
              p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
              24 ≤ cap ∧ cap = allocCap 24 ∧ live p = none ∧
              (MultiHeapInv rt regs' (live.insert p cap) ⋆
               lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
               LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 8) ⋆
               cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) (lkLevelSuccData ud) ⋆
               region (p + 24#64) (cap - 24) ⋆ R) m') → Q (p, ()) m')

theorem lk_level_mk_succ_ext_wp (Γ : Env)
    (hLD : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkLevelMkSuccExtSpec xs m Q X → Func.wp Γ lk_level_mk_succ.body xs m Q X := by
  dsimp [lk_level_mk_succ]; rintro ⟨rt, u, ⟨⟩⟩ m Q X ⟨ud, hAt, hbr⟩
  unfold Func.wp lk_level_mk_succ_body
  have hlt24 : (ud >>> (40 : Nat)).toNat < 2 ^ 24 := by
    rw [BitVec.toNat_ushiftRight]; have := ud.isLt; omega
  have hdp_tn : ((ud >>> (40 : BitVec 64)) + 1#64).toNat = lkLvlDataDepth ud + 1 := by
    unfold lkLvlDataDepth
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by change (ud >>> (40 : Nat)).toNat + 1 < 2 ^ 64; omega)]; rfl
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
    refine lkLevelDataSpec_of_at hAt ?_
    by_cases hgt : lkLevelMaxDepth < lkLvlDataDepth ud + 1
    · rw [ite_eq_left hgt] at hbr
      have hult : (0xFFFFFF#64 : BitVec 64).ult ((ud >>> (40 : BitVec 64)) + 1#64) = true := by
        unfold BitVec.ult; unfold lkLevelMaxDepth at hgt
        exact decide_eq_true (by rw [hdp_tn]; change 16777215 < _; omega)
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        exact lkDecExtCoreSpec_mono hbr fun _ _ _ => by sym => fsteps
    · rw [ite_eq_right hgt] at hbr; rcases hbr with ⟨regs, live, rm, R, hm, hOom, hQ⟩
      have hult : (0xFFFFFF#64 : BitVec 64).ult ((ud >>> (40 : BitVec 64)) + 1#64) = false := by
        unfold BitVec.ult; unfold lkLevelMaxDepth at hgt
        exact decide_eq_false (by rw [hdp_tn]; change ¬ (16777215 < _); omega)
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkLevelMkDataSpec]
          have hbit : ∀ s : Nat, ((((ud >>> s) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) =
              (((ud >>> s) &&& 1#64) == 1#64) := fun s => by
            have h01 : ((ud >>> s) &&& 1#64) = 0#64 ∨ ((ud >>> s) &&& 1#64) = 1#64 := by
              have hlt : ((ud >>> s) &&& 1#64).toNat < 2 := by
                rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl]
                exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)
              rcases (show ((ud >>> s) &&& 1#64).toNat = 0 ∨ ((ud >>> s) &&& 1#64).toNat = 1 by
                omega) with h0 | h1
              · left; exact BitVec.eq_of_toNat_eq h0
              · right; exact BitVec.eq_of_toNat_eq h1
            rcases h01 with h | h <;> rw [h] <;> rfl
          have hdata_eq :
              lkLevelMkData (lkMixHash 2243#64 (ud &&& 0xFFFFFFFF#64))
                ((ud >>> (40 : BitVec 64)) + 1#64).toNat
                ((((ud >>> (32 : BitVec 64)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32)
                ((((ud >>> (33 : BitVec 64)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) =
              lkLevelSuccData ud := by
            unfold lkLevelSuccData lkLvlDataHash lkLvlDataHasMVar lkLvlDataHasParam
            rw [hdp_tn, show ud >>> (32 : BitVec 64) = ud >>> (32 : Nat) from rfl,
              show ud >>> (33 : BitVec 64) = ud >>> (33 : Nat) from rfl]
            simp only [hbit]
          apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
          rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
          refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
          rcases hres with ⟨rfl, hoom, hm1⟩ |
              ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
          · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ _ _ => by
                clear hQ; sym => fsteps
          · have hcap_ge : 24 ≤ cap := hal_le
            let rm' : LkRtMeta :=
              { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
            change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆
              region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
            obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 16)
              (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆ R)
              (by omega) (by omega) (by fperm hm1)
            simp only [array64, sep_emp] at hm2
            let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 8) ⋆ region (p + 24#64) (cap - 24) ⋆ R
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
              refine ⟨1#64, cell64 (p + 16#64) wd ⋆ FKeep, by
                rw [bv64_off0]
                dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
              rw [bv64_off0]
                at hm3
              apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
              refine ⟨wd, cell64 (p + 8#64) u ⋆ FKeep, by
                rw [bv64_u8]; framecalc using hm3, fun m3 hm4 => ?_⟩
              rw [bv64_u8] at hm4
              sym => fsteps; tactic =>
                exact ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone,
                  by rw [← hdata_eq]; dsimp only [FKeep] at hm4; fperm hm4⟩

@[expose] def lkExprMkSortExtSpec : Spec [i64, i64] [i64] :=
  fun (rt, u, ()) m Q _ =>
    ∃ (ud : BitVec 64) (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (R : Mem 64 → Prop),
      lkLevelDataAt u ud m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 24 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecExtCoreSpec (rt, u, ()) m1 (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          24 ≤ cap ∧ cap = allocCap 24 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 1 8) ⋆
           cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) (lkExprSortData ud) ⋆
           region (p + 24#64) (cap - 24) ⋆ R) m') → Q (p, ()) m')

theorem lk_expr_mk_sort_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hLH : Γ.Has "lk_level_hash" lkLevelHashSpec)
    (hHM : Γ.Has "lk_level_has_mvar" lkLevelHasMVarSpec)
    (hHP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkSortExtSpec xs m Q X → Func.wp Γ lk_expr_mk_sort.body xs m Q X := by
  dsimp [lk_expr_mk_sort]; rintro ⟨rt, u, ⟨⟩⟩ m Q X ⟨ud, regs, live, rm, R, huAt, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_sort_body
  generalize hmvDef : lkLvlDataHasMVar ud = mv
  generalize hpmDef : lkLvlDataHasParam ud = pm
  let fl1 : BitVec 32 := if mv then 4#32 else 0#32
  let fl2 : BitVec 32 := if pm then fl1 ||| 8#32 else fl1
  apply wp_call_of_spec; apply hLH; dsimp only [vals, Arg.val, lkLevelHashSpec]
  refine lkLevelDataSpec_of_at huAt ?_
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
      (fun v m1 => v = fl1 ∧ m = m1) ?_ ?_
    · rintro _J1 v1 _ ⟨hv1, rfl⟩
      refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
        (fun v m2 => v = fl2 ∧ m = m2) ?_ ?_
      · rintro _J2 v2 _ ⟨hv2, rfl⟩
        apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
        apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
        rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
        refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
        rcases hres with ⟨rfl, hoom, hm1⟩ |
            ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
        · sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ _ _ => by clear hQ; sym => fsteps
        · have hcap_ge : 24 ≤ cap := hal_le
          let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
          change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
            LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆
            region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
          obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 16)
            (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆ R)
            (by omega) (by omega) (by fperm hm1)
          simp only [array64, sep_emp] at hm2
          let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
            LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 1 8) ⋆ region (p + 24#64) (cap - 24) ⋆ R
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, cell64 (p + 16#64) wd ⋆ FKeep, by
              rw [bv64_off0]
              dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
            rw [bv64_off0] at hm3
            apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
            refine ⟨wd, cell64 (p + 8#64) u ⋆ FKeep, by
              rw [bv64_u8]; framecalc using hm3, fun m3 hm4 => ?_⟩
            rw [bv64_u8] at hm4
            have hdata : lkExprMkDataFlags ((lkMixHash 11 (lkLvlDataHash ud)).setWidth 32)
                0 0 v2 = lkExprSortData ud := by
              unfold lkExprSortData; rw [hv2]; dsimp only [fl2, fl1]; rw [← hmvDef, ← hpmDef]
              cases lkLvlDataHasMVar ud <;> cases lkLvlDataHasParam ud <;> rfl
            sym => fsteps; tactic =>
              exact ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone,
                by
                  have hm4' : (cell64 (p + 16#64) (lkExprSortData ud) ⋆
                      (cell64 (p + 8#64) u ⋆ FKeep)) m3 := by
                    rw [← hdata]; exact hm4
                  dsimp only [FKeep] at hm4'; fperm hm4'⟩
      · intro J2 hJ2; apply wp_call_of_spec; apply hHP
        dsimp only [vals, Arg.val, lkLevelHasParamSpec]
        refine lkLevelDataSpec_of_at huAt ?_; rw [hpmDef]; cases pm
        · sym => fsteps; tactic => exact ⟨hv1, rfl⟩
        · sym => fsteps; tactic => exact ⟨by rw [hv1]; rfl, rfl⟩
    · intro J1 hJ1; apply wp_call_of_spec; apply hHM; dsimp only [vals, Arg.val, lkLevelHasMVarSpec]
      refine lkLevelDataSpec_of_at huAt ?_; rw [hmvDef]; cases mv
      · sym => fsteps; tactic => exact ⟨rfl, rfl⟩
      · sym => fsteps; tactic => exact ⟨rfl, rfl⟩


end

/-! ## 2. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkLitMkExtSpec
#assert_std3 lkLitMkExtSpec_mono
#assert_std3 lk_lit_mk_nat_ext_wp
#assert_std3 lkExprMkLitExtSpec
#assert_std3 lkExprMkLitExtSpec_mono
#assert_std3 lk_expr_mk_lit_ext_wp
#assert_std3 lkNameMkStrExtSpec
#assert_std3 lkNameMkStrExtSpec_mono
#assert_std3 lk_name_mk_str_ext_wp
#assert_std3 lkExprMkConstExtSpec
#assert_std3 lkExprMkConstExtSpec_mono
#assert_std3 lk_expr_mk_const_ext_wp
#assert_std3 lkExprMkAppExtSpec
#assert_std3 lkExprMkAppExtSpec_mono
#assert_std3 lk_expr_mk_app_ext_wp
#assert_std3 lkListConsExtSpec
#assert_std3 lkListConsExtSpec_mono
#assert_std3 lk_list_cons_ext_wp
#assert_std3 lkMkConstStr1ExtSpec
#assert_std3 lkMkConstStr1ExtSpec_mono
#assert_std3 lk_mk_const_str1_ext_wp
#assert_std3 lkMkConstStr2ExtSpec
#assert_std3 lkMkConstStr2ExtSpec_mono
#assert_std3 lk_mk_const_str2_ext_wp
#assert_std3 lkLevelMkSuccExtSpec
#assert_std3 lk_level_mk_succ_ext_wp
#assert_std3 lkExprMkSortExtSpec
#assert_std3 lk_expr_mk_sort_ext_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
