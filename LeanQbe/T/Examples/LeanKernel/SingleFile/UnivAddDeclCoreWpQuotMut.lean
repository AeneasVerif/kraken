/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotDrop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotCheck
public import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridgeCore
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Phase-B Mutation Helpers for `QuotHeapFaithful` (`UnivAddDeclCoreWpQuotMut`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) discharge of
`DeclCicBridgeCore.QuotHeapFaithful` on `univAddDeclDen`:

1. Read-only `cinfo`/`list` accessors, `lk_env_find_rt`, `lk_quot_check_fresh`, and `lk_expr_eqv`
   on `UnivEnvAt`.
2. `univEnvAt_leanCheckEqType_step`: walks `lkLeanCheckEqTypeSpec` establishing
   `lkQuotCheckEqTypePure lkenv = true` and dropping `expEq`, `expR`, `nmEq` via
   `univEnvAt_drop_temp_step`.
3. `univEnvAt_addConst_inc_step`, `univEnvAt_markQuotInit_step`, `univEnvAt_isEntryClean_step`,
   `univEnvAt_markQuotClean4_step`, and `univEnvAt_quotRbUnwind_step`.
4. `univAddDeclDen_quotHeapFaithful`: discharges both `quot_flag_faithful` and
   `quot_install_faithful` for `univAddDeclDen`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotMut

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpMut
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotPin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotDrop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBuild
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotAst
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotCheck

/-! ## 0. Architecture Guard (`0` ISA Imports) -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let mods := env.header.moduleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !bad.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWpQuotMut leaked forbidden ISA imports: {bad.toList}"


/-! ## 3. Phase B Mutations (`addConst` w/ `LkHeapLeInc`, `markQuotInit`, `clean4`, `rbUnwind`) -/

private theorem sep_here_q {P : Mem 64 → Prop} {m : Mem 64} (h : P m) : ∃ F, (P ⋆ F) m :=
  ⟨emp, by rwa [sep_emp]⟩

private theorem sep_in_l_q {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, A m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, hA, _⟩ := sep_iff.mp h
  obtain ⟨F, hF⟩ := k hA
  have t : ((P ⋆ F) ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hd, hF, rfl⟩
  rw [sep_assoc] at t; exact ⟨F ⋆ Eq m2, t⟩

private theorem sep_in_r_q {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, B m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m :=
  sep_in_l_q (sep_comm A B ▸ h) k

local syntax "sep_pick " ident : tactic
local macro_rules
  | `(tactic| sep_pick $h) =>
    `(tactic| first
      | exact sep_here_q $h
      | (refine sep_in_r_q $h fun $h => ?_; sep_pick $h)
      | (refine sep_in_l_q $h fun $h => ?_; sep_pick $h))

private theorem lkEnvRehashSpec_mono_q : SpecMono lkEnvRehashSpec := by
  rintro ⟨mh, env, nc, ⟨⟩⟩ m Q1 Q2 _ _ ⟨oe, oc, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩ hi
  refine ⟨oe, oc, len, tombs, qi, tl, ver, upEnv, upGen, R, ?_⟩
  by_cases hbad : nc = 0#64 ∨ (nc &&& (nc - 1#64)) ≠ 0#64 ∨
      0x04000000 < nc.toNat ∨ nc.toNat ≤ len.toNat
  · rw [ite_eq_left hbad] at hbr ⊢; exact ⟨hbr.1, hi _ _ hbr.2⟩
  · rw [ite_eq_right hbad] at hbr ⊢
    rcases hbr with ⟨regs, live, oldSlots, oldAlloc, hOk, hm, hOom, hPost⟩
    exact ⟨regs, live, oldSlots, oldAlloc, hOk, hm,
      fun m1 h1 h2 => hi _ _ (hOom m1 h1 h2),
      fun ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 h8 =>
        hi _ _ (hPost ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 h8)⟩

private theorem lkEnvInsertPhase2Spec_mono_q {env cinfo name h es cap len tombs ver upEnv upGen :
    BitVec 64} {qi tl : BitVec 32} {slots : List LkEnvSlot} {R : Mem 64 → Prop} {m : Mem 64}
    {Q1 Q2 : Post [i32]}
    (h1 : lkEnvInsertPhase2Spec env cinfo name h es cap len tombs qi tl ver upEnv upGen slots R m
      Q1)
    (hi : ∀ r m', Q1 r m' → Q2 r m') :
    lkEnvInsertPhase2Spec env cinfo name h es cap len tombs qi tl ver upEnv upGen slots R m Q2 := by
  rcases h1 with ⟨hc, hp, hl, hs, hm, hbr⟩
  refine ⟨hc, hp, hl, hs, hm, ?_⟩
  cases hfi : lkEnvFindInsertSlot slots (cap - 1#64) (h &&& (cap - 1#64)) cap cap cap.toNat with
  | none => rw [hfi] at hbr; exact hi _ _ hbr
  | some p =>
    rcases p with ⟨dst, rt_⟩; rw [hfi] at hbr; dsimp only at hbr ⊢
    intro m0 hm0
    exact lkIncSpec_mono _ _ _ _ _ _ (hbr m0 hm0) fun _ _ h2 =>
      lkIncSpec_mono _ _ _ _ _ _ h2 fun _ _ ⟨R2, hm2, hk3⟩ =>
        ⟨R2, hm2, fun m3 hm3 => hi _ _ (hk3 m3 hm3)⟩

private theorem univEnvAt_false_rehash_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr newCap : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {H : LkHeapMap} {m : Mem 64} {Q : Post [i64]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H m)
    (hReh : lkEnvRehashSpec (rt, envPtr, newCap, ()) m Q (fun _ _ _ _ => False)) :
    lkEnvRehashSpec (rt, envPtr, newCap, ()) m
      (fun (ok, ()) m1 => Q (ok, ()) m1 ∧
        (ok ≠ 0#64 → ∃ H', LkHeapLeInc H H' ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H' m1))
      (fun _ _ _ _ => False) := by
  have hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta := hEnv.1
  have hSf : sfOpsDenEnvFramedWf rt addrs opsPtr H (fun _ => True) ExtFrame KeepMeta false m
      envPtr lkenv := by
    rcases hEnv with ⟨_, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
      hKm, hsep, _⟩
    exact ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
      LkHeapLeOn.refl _ H, hKm, hsep, fun h => absurd h (by decide)⟩
  have hStep := lkEnvRehashSpec_sfOps_step hKmF hSf hReh
  -- Tighten `R` in `hStep` to preserve every object header in `H` across rehash (`LkHeapLeInc`)!
  rcases hStep with ⟨oe, oldCap, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩
  by_cases hbad : newCap = 0#64 ∨ (newCap &&& (newCap - 1#64)) ≠ 0#64 ∨
      0x04000000 < newCap.toNat ∨ newCap.toNat ≤ len.toNat
  · rw [ite_eq_left hbad] at hbr
    refine ⟨oe, oldCap, len, tombs, qi, tl, ver, upEnv, upGen, R, ?_⟩
    rw [ite_eq_left hbad]; exact ⟨hbr.1, hbr.2.1, fun h => absurd rfl h⟩
  rw [ite_eq_right hbad] at hbr
  rcases hbr with ⟨regs, live, oldSlots, oldAlloc, hOk, hm, hOom, hPost⟩
  -- Show `lkHeapObjsMem H addrsH` sits inside `Eq mR` (disjoint from `MultiHeapInv ⋆ lkEnvFullMem ⋆
  -- oldMemR`)!
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
  have hHdrInR : ∀ p o, H p = some o → ∃ Rh, (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ Rh) mR := by
    rcases hEnv with ⟨_, errBuf0, pad0, F0, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, slots0,
      _, hsep0, _⟩
    have h1' : (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0)) m := by
      have e : (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0) =
        (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0)) := by ac_rfl
      exact e ▸ hsep0
    obtain ⟨mS0, mRest0, huS0, hdS0, hS0, hRest0⟩ := sep_iff.mp h1'
    rcases hS0 with ⟨regs0, live0, rm0, addrsH0, hnd0, hdom0, _, _, _, _, hsl0, hc0, hcne0,
      _, _, _, _, _, hmS0⟩
    have hmem0 : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
        LkDelStackIdleMem rm0 live0) ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0)) m := by
      have t : (((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
          LkDelStackIdleMem rm0 live0) ⋆
          (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
           (if cap0 = 0#64 then emp
            else lkEnvSlots es0 slots0 ⋆
                 region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                   (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0)) m :=
        sep_iff.mpr ⟨mS0, mRest0, huS0, hdS0, hmS0, hRest0⟩
      have e : (((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
          LkDelStackIdleMem rm0 live0) ⋆
          (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
           (if cap0 = 0#64 then emp
            else lkEnvSlots es0 slots0 ⋆
                 region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                   (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0)) =
        ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
          LkDelStackIdleMem rm0 live0) ⋆
          (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
           (if cap0 = 0#64 then emp
            else lkEnvSlots es0 slots0 ⋆
                 region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                   (allocCap (cap0.toNat * 32) - cap0.toNat * 32))) ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0)) := by ac_rfl
      exact e ▸ t
    have hDet : oe = es0 ∧ oldCap = cap0 ∧ len = len0 ∧ tombs = tomb0 ∧ qi = qi0 ∧ tl = tl0 ∧
        ver = ver0 ∧ upEnv = 0#64 ∧ upGen = upGen0 := by
      have h1 : ∃ F1, (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver upEnv upGen ⋆ F1) m := by
        sep_pick hmR
      have h2 : ∃ F2, (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m :=
        by
        sep_pick hmem0
      obtain ⟨F1, hf1⟩ := h1; obtain ⟨F2, hf2⟩ := h2; exact lkEnvFullMem_det_p hf1 hf2
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hDet
    let Ptail0 := lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆ LkDelStackIdleMem rm0 live0 ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0
    have hM0 : (MultiHeapInv rt regs0 live0 ⋆
        (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆
         (if oldCap = 0#64 then emp
          else lkEnvSlots oe slots0 ⋆
               region (oe + BitVec.ofNat 64 (oldCap.toNat * 32))
                 (allocCap (oldCap.toNat * 32) - oldCap.toNat * 32)) ⋆ Ptail0)) m := by
      have e : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
          LkDelStackIdleMem rm0 live0) ⋆
          (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆
           (if oldCap = 0#64 then emp
            else lkEnvSlots oe slots0 ⋆
                 region (oe + BitVec.ofNat 64 (oldCap.toNat * 32))
                   (allocCap (oldCap.toNat * 32) - oldCap.toNat * 32))) ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0)) =
        (MultiHeapInv rt regs0 live0 ⋆
          (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆
           (if oldCap = 0#64 then emp
            else lkEnvSlots oe slots0 ⋆
                 region (oe + BitVec.ofNat 64 (oldCap.toNat * 32))
                   (allocCap (oldCap.toNat * 32) - oldCap.toNat * 32)) ⋆ Ptail0)) := by
        dsimp only [Ptail0]; ac_rfl
      exact e ▸ hmem0
    have hMR : (MultiHeapInv rt regs live ⋆
        (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆
         (if oe = 0#64 then emp
          else lkEnvSlots oe oldSlots ⋆
               region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32)) ⋆
         Eq mR)) m := by
      have e : (MultiHeapInv rt regs live ⋆
          lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆
          (if oe = 0#64 then emp
           else lkEnvSlots oe oldSlots ⋆
                region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32)) ⋆
          Eq mR) =
        (MultiHeapInv rt regs live ⋆
          (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆
           (if oe = 0#64 then emp
            else lkEnvSlots oe oldSlots ⋆
                 region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32)) ⋆
           Eq mR)) := by ac_rfl
      exact e ▸ hmR
    obtain ⟨mA0, hmA0, hPA0⟩ := sep_tighten_r hM0
    obtain ⟨mAR, hmAR, hPAR⟩ := sep_tighten_r hMR
    obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split hmAR hmA0
    obtain ⟨mB0, hmB0, hPB0⟩ := sep_tighten_r (by simpa only [sep_assoc] using hPA0)
    obtain ⟨mBR, hmBR, hPBR⟩ := sep_tighten_r (by simpa only [sep_assoc] using hPAR)
    have rflB : mB0 = mBR := sep_fixedDom_cancel
      (hasFixedDom_lkEnvFullMem _ _ _ _ _ _ _ _ _ _)
      (hasFixedDom_lkEnvFullMem _ _ _ _ _ _ _ _ _ _) hmB0 hmBR
    subst rflB
    have hoeIff : oe = 0#64 ↔ oldCap = 0#64 :=
      ⟨fun h => Classical.byContradiction fun hneC => (hcne0 hneC).1 h, fun h => (hc0 h).1⟩
    have hPtailR : Ptail0 mR := by
      by_cases hoe0 : oe = 0#64
      · have hcap0 : oldCap = 0#64 := hoeIff.mp hoe0
        rw [ite_eq_left hcap0, emp_sep] at hPB0; rw [ite_eq_left hoe0, emp_sep] at hPBR
        subst hPBR; exact hPB0
      · have hcapNe : oldCap ≠ 0#64 := fun h => hoe0 (hoeIff.mpr h)
        have hok1 := hOk.resolve_left hoe0
        have hAllocEq : oldAlloc = allocCap (oldCap.toNat * 32) :=
          Option.some.inj (hok1.2.2.2.2.symm.trans (hcne0 hcapNe).2.2.2.2.2)
        rw [ite_eq_right hcapNe] at hPB0; rw [ite_eq_right hoe0, hAllocEq] at hPBR
        have hS1 : (lkEnvSlots oe slots0 ⋆
            (region (oe + BitVec.ofNat 64 (oldCap.toNat * 32))
              (allocCap (oldCap.toNat * 32) - oldCap.toNat * 32) ⋆ Ptail0)) mB0 := by
          have e : ((lkEnvSlots oe slots0 ⋆
              region (oe + BitVec.ofNat 64 (oldCap.toNat * 32))
                (allocCap (oldCap.toNat * 32) - oldCap.toNat * 32)) ⋆ Ptail0) =
            (lkEnvSlots oe slots0 ⋆
              (region (oe + BitVec.ofNat 64 (oldCap.toNat * 32))
                (allocCap (oldCap.toNat * 32) - oldCap.toNat * 32) ⋆ Ptail0)) := by ac_rfl
          exact e ▸ hPB0
        have hS2 : (lkEnvSlots oe oldSlots ⋆
            (region (oe + BitVec.ofNat 64 (oldCap.toNat * 32))
              (allocCap (oldCap.toNat * 32) - oldCap.toNat * 32) ⋆ Eq mR)) mB0 := by
          have e : ((lkEnvSlots oe oldSlots ⋆
              region (oe + BitVec.ofNat 64 (oldCap.toNat * 32))
                (allocCap (oldCap.toNat * 32) - oldCap.toNat * 32)) ⋆ Eq mR) =
            (lkEnvSlots oe oldSlots ⋆
              (region (oe + BitVec.ofNat 64 (oldCap.toNat * 32))
                (allocCap (oldCap.toNat * 32) - oldCap.toNat * 32) ⋆ Eq mR)) := by ac_rfl
          exact e ▸ hPBR
        have hSlEq : oldSlots = slots0 := lkEnvSlots_det_p (hok1.1.trans hsl0.symm) hS2 hS1
        rw [hSlEq] at hPBR
        obtain ⟨mP0, hmP0, hP0⟩ := sep_tighten_r hPB0
        have hD0 := hasFixedDom_sep (hasFixedDom_lkEnvSlots oe slots0)
          (hasFixedDom_region (oe + BitVec.ofNat 64 (oldCap.toNat * 32))
            (allocCap (oldCap.toNat * 32) - oldCap.toNat * 32))
        have rflP : mP0 = mR := sep_fixedDom_cancel hD0 hD0 hmP0 hPBR
        exact rflP ▸ hP0
    have hObjsR : (lkHeapObjsMem H addrsH0 ⋆
        (lkRtMetaMem rt rm0 ⋆ LkDelStackIdleMem rm0 live ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0)) mR := by
      have e : Ptail0 = (lkHeapObjsMem H addrsH0 ⋆
          (lkRtMetaMem rt rm0 ⋆ LkDelStackIdleMem rm0 live ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0)) := by
        dsimp only [Ptail0]; ac_rfl
      exact e ▸ hPtailR
    intro p o hp
    obtain ⟨mO, mRo, huO, hdO, hO, _⟩ := sep_iff.mp hObjsR
    have hsp := lkHeapObjsMem_split_elem hp hnd0 ((hdom0 p).mp ⟨o, hp⟩) hO
    dsimp only [LkHeapObj.atPtr] at hsp
    have t : ((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ o.pay.atPtr p o.cap ⋆
        lkHeapObjsMem (H.erase p) (addrsH0.erase p)) ⋆ Eq mRo) mR :=
      sep_iff.mpr ⟨mO, mRo, huO, hdO, hsp, rfl⟩
    have e : ((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ o.pay.atPtr p o.cap ⋆
        lkHeapObjsMem (H.erase p) (addrsH0.erase p)) ⋆ Eq mRo) =
      (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
        (o.pay.atPtr p o.cap ⋆ lkHeapObjsMem (H.erase p) (addrsH0.erase p) ⋆ Eq mRo)) := by ac_rfl
    exact ⟨_, e ▸ t⟩
  have hWeakR : ∀ {P : Mem 64 → Prop} {m1 : Mem 64}, (P ⋆ Eq mR) m1 → (P ⋆ R) m1 := by
    intro P m1 h1; obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp h1
    exact sep_iff.mpr ⟨ma, mR, hu, hd, ha, hR⟩
  refine ⟨oe, oldCap, len, tombs, qi, tl, ver, upEnv, upGen, Eq mR, ?_⟩
  rw [ite_eq_right hbad]
  refine ⟨regs, live, oldSlots, oldAlloc, hOk, hmR,
    fun m1 hoom hm1 => ⟨(hOom m1 hoom (hWeakR hm1)).1, fun h => absurd rfl h⟩,
    fun ne regs' newAlloc m1 hgeom hne0 hneAl hnaLe hnaAc hnaFit hneNone hm1 => ?_⟩
  obtain ⟨hq, hres⟩ := hPost ne regs' newAlloc m1 hgeom hne0 hneAl hnaLe hnaAc hnaFit hneNone
    (hWeakR hm1)
  refine ⟨hq, fun hok => ?_⟩
  rcases hres hok with ⟨H1, errBuf1, pad1, F1, es1, cap1, len1, tomb1, ver1, upGen1, qi1, tl1,
    slots1, hLe1, hKm1, hsep1, _⟩
  have hEnv1 : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H1 m1 :=
    ⟨hKmF, errBuf1, pad1, F1, es1, cap1, len1, tomb1, ver1, upGen1, qi1, tl1, slots1,
      hKm1, hsep1, fun hc => Bool.noConfusion hc⟩
  have hLeAll : H ⊆_heap H1 := fun p o _ hp => hLe1 p o (TwoZoneReach.root trivial) hp
  refine ⟨H1, ⟨hLeAll, fun p o hp hnl => ?_⟩, hEnv1⟩
  obtain ⟨o1, ho1, _⟩ := hLeAll p o trivial hp
  obtain ⟨Rh, hRh⟩ := hHdrInR p o hp
  have hHdrM1 : ∃ R1, (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ R1) m1 := by
    obtain ⟨ma, _, hu, hd, _, rfl⟩ := sep_iff.mp hm1
    have t : (Eq ma ⋆ (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ Rh)) m1 :=
      sep_iff.mpr ⟨ma, mR, hu, hd, rfl, hRh⟩
    have e : (Eq ma ⋆ (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ Rh)) =
      (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ (Eq ma ⋆ Rh)) := by ac_rfl
    exact ⟨_, e ▸ t⟩
  obtain ⟨Fo1, ho1Sep⟩ := lkLiveHeapInv_obj_sep (univEnvAt_to_liveHeapInv hEnv1) ho1
  dsimp only [LkHeapObj.atPtr] at ho1Sep; rw [sep_assoc] at ho1Sep
  have hHdrEq : o1.hdr = o.hdr := upHdrAt_det ⟨_, ho1Sep⟩ hHdrM1
  exact ⟨o1, ho1, hHdrEq ▸ hnl⟩

private theorem isSing_sep_q {A B : Mem 64 → Prop}
    (hA : ∀ a b, A a → A b → a = b) (hB : ∀ a b, B a → B b → a = b) :
    ∀ a b, (A ⋆ B) a → (A ⋆ B) b → a = b := by
  intro a b ha hb
  obtain ⟨a1, a2, hua, _, ha1, ha2⟩ := sep_iff.mp ha
  obtain ⟨b1, b2, hub, _, hb1, hb2⟩ := sep_iff.mp hb
  rw [← hua, ← hub, hA a1 b1 ha1 hb1, hB a2 b2 ha2 hb2]

private theorem isSing_emp_q : ∀ a b, (emp : Mem 64 → Prop) a → emp b → a = b :=
  fun _ _ ha hb => (emp_iff.mp ha).trans (emp_iff.mp hb).symm

private theorem isSing_cell_q {t : Ty} {p : BitVec 64} {v : Val t} :
    ∀ a b, cell (t := t) p v a → cell (t := t) p v b → a = b :=
  fun _ _ ha hb => by unfold cell at ha hb; exact ha.symm.trans hb

private theorem isSing_cell64_q {p v : BitVec 64} :
    ∀ a b, cell64 p v a → cell64 p v b → a = b :=
  fun _ _ ha hb => by unfold cell64 at ha hb; exact ha.symm.trans hb

private theorem isSing_lkEnvFullMem {p es cap len tombs : BitVec 64} {qi tl : BitVec 32}
    {ver upEnv upGen : BitVec 64} :
    ∀ a b, lkEnvFullMem p es cap len tombs qi tl ver upEnv upGen a →
      lkEnvFullMem p es cap len tombs qi tl ver upEnv upGen b → a = b := by
  dsimp only [lkEnvFullMem, lkEnvStructMem]
  repeat (first | apply isSing_sep_q | exact isSing_cell64_q | exact isSing_cell_q)

private theorem isSing_lkEnvSlots {es : BitVec 64} {slots : List LkEnvSlot} :
    ∀ a b, lkEnvSlots es slots a → lkEnvSlots es slots b → a = b := by
  induction slots generalizing es with
  | nil => exact isSing_emp_q
  | cons s rest ih =>
    dsimp only [lkEnvSlots, LkEnvSlot.atPtr]
    repeat (first | apply isSing_sep_q | exact isSing_cell64_q | exact ih)

private theorem lkEnvCountUsed_lt_of_nonused_q :
    ∀ {xs : List LkEnvSlot} {i : Nat} (hi : i < xs.length),
      ((xs[i]'hi).state &&& 3#64) ≠ 1#64 → lkEnvCountUsed xs < xs.length
  | [], _, hi, _ => by cases hi
  | x :: xs, 0, _, hne => by
    simp only [List.getElem_cons_zero] at hne
    simp only [lkEnvCountUsed, List.countP_cons, beq_iff_eq, hne, ↓reduceIte, List.length_cons]
    have hle := List.countP_le_length
      (p := fun s : LkEnvSlot => (s.state &&& 3#64) == 1#64) (l := xs)
    omega
  | x :: xs, k + 1, hi, hne => by
    simp only [List.getElem_cons_succ] at hne
    have ih := lkEnvCountUsed_lt_of_nonused_q (Nat.lt_of_succ_lt_succ hi) hne
    simp only [lkEnvCountUsed, List.countP_cons, List.length_cons] at ih ⊢
    split <;> omega

public theorem univEnvAt_unpack_mem {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap} {m : Mem 64}
    (h : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m) :
    KeepMetaOnFrame rt ExtFrame KeepMeta ∧
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrsH : List (BitVec 64))
      (errBuf pad : BitVec 32) (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32)
      (slots : List LkEnvSlot) (F : Mem 64 → Prop),
      KeepMeta m ∧
      addrsH.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrsH) ∧
      (∀ p o, H p = some o →
        p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
        o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧
        (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
          mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)) ∧
      envPtr ≠ 0#64 ∧ ((qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ tl.toNat = lkenv.trustLevel ∧
      slots.length = cap.toNat ∧
      (cap = 0#64 → es = 0#64 ∧ len = 0#64) ∧
      (cap ≠ 0#64 → es ≠ 0#64 ∧ (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
        cap.toNat * 32 ≤ allocCap (cap.toNat * 32) ∧ allocCap (cap.toNat * 32) ≤ 2 ^ 64 ∧
        live es = some (allocCap (cap.toNat * 32))) ∧
      lkEnvCountUsed slots = len.toNat ∧ LkEnvProbeWf slots ∧
      (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
        ∃ (nm : LkName) (ci : LkConstInfo),
          LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
      (∀ nm ci, lkenv.find? nm = some ci →
        ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
          LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci) ∧
      (∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64) ∧
      ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live) ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ ExtFrame ⋆ F) m := by
  rcases h with ⟨hKmF, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hKm, hsep, _⟩
  have h1 : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m := by
    have e : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) =
      (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
    exact e ▸ hsep
  obtain ⟨mS, mR, huS, hdS, hS, hR⟩ := sep_iff.mp h1
  rcases hS with ⟨regs, live, rm, addrsH, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne,
    hcnt, hpwf, hsnd, hcmp, hunu, hmS⟩
  refine ⟨hKmF, regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl,
    slots, F, hKm, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp, hunu, ?_⟩
  have t : (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      LkDelStackIdleMem rm live) ⋆
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m :=
    sep_iff.mpr ⟨mS, mR, huS, hdS, hmS, hR⟩
  have e : (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      LkDelStackIdleMem rm live) ⋆
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
    ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      LkDelStackIdleMem rm live) ⋆
     lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
       addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
     (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap = 0#64 then emp
       else lkEnvSlots es slots ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32))
              (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ ExtFrame ⋆ F) := by ac_rfl
  exact e ▸ t

private theorem univEnvAt_pack_false {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {H : LkHeapMap} {m : Mem 64}
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {addrsH : List (BitVec 64)}
    {errBuf pad : BitVec 32} {es cap len tomb ver upGen : BitVec 64} {qi tl : BitVec 32}
    {slots : List LkEnvSlot} {F : Mem 64 → Prop}
    (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta) (hKm : KeepMeta m)
    (hnd : addrsH.Nodup) (hdom : ∀ p, (∃ o, H p = some o) ↔ p ∈ addrsH)
    (hwf : ∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap))
    (hne : envPtr ≠ 0#64) (hqi : ((qi &&& 1#32) != 0#32) = lkenv.quotInit)
    (htl : tl.toNat = lkenv.trustLevel) (hsl : slots.length = cap.toNat)
    (hc0 : cap = 0#64 → es = 0#64 ∧ len = 0#64)
    (hcne : cap ≠ 0#64 → es ≠ 0#64 ∧ (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
      cap.toNat * 32 ≤ allocCap (cap.toNat * 32) ∧ allocCap (cap.toNat * 32) ≤ 2 ^ 64 ∧
      live es = some (allocCap (cap.toNat * 32)))
    (hcnt : lkEnvCountUsed slots = len.toNat) (hpwf : LkEnvProbeWf slots)
    (hsnd : ∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hcmp : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hunu : ∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64)
    (hm : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live) ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ ExtFrame ⋆ F) m) :
    UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H m := by
  have h1 : (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      LkDelStackIdleMem rm live ⋆
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m := by
    have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live) ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ ExtFrame ⋆ F) =
      (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
    exact e ▸ hm
  have h2 := sep_mono (P' :=
    SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots)
    (fun _ hc => ⟨regs, live, rm, addrsH, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne,
      hcnt, hpwf, hsnd, hcmp, hunu, hc⟩) h1
  have e2 : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
    (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) := by ac_rfl
  exact ⟨hKmF, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hKm, e2 ▸ h2, fun hc => Bool.noConfusion hc⟩

private theorem keepMeta_of_eq_rest_q {rt : BitVec 64} {ExtFrame KeepMeta P1 P2 : Mem 64 → Prop}
    {regs : List RegionEntry} {live : AllocMap} {mR mOrig mNew mA1 mA2 : Mem 64}
    (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta) (hKmO : KeepMeta mOrig)
    (hO : (Eq mA1 ⋆ Eq mR) mOrig) (hN : (Eq mA2 ⋆ Eq mR) mNew)
    (hR : (MultiHeapInv rt regs live ⋆ ExtFrame ⋆ P1) mR) : KeepMeta mNew := by
  have _ := P2
  obtain ⟨mMF, mTail, huMT, hdMT, hMF, _⟩ := sep_iff.mp hR
  obtain ⟨mMH, mExt, huME, hdME, hMH, hExt⟩ := sep_iff.mp hMF
  have pack : ∀ {mx mA : Mem 64}, (Eq mA ⋆ Eq mR) mx →
      (MultiHeapInv rt regs live ⋆ Eq mExt ⋆ (Eq mTail ⋆ Eq mA)) mx := by
    intro mx mA hA
    obtain ⟨_, _, huA, hdA, rfl, rfl⟩ := sep_iff.mp hA
    have t : (Eq mA ⋆ ((MultiHeapInv rt regs live ⋆ Eq mExt) ⋆ Eq mTail)) mx :=
      sep_iff.mpr ⟨mA, mR, huA, hdA, rfl,
        sep_iff.mpr ⟨mMF, mTail, huMT, hdMT, sep_iff.mpr ⟨mMH, mExt, huME, hdME, hMH, rfl⟩, rfl⟩⟩
    have e : (Eq mA ⋆ ((MultiHeapInv rt regs live ⋆ Eq mExt) ⋆ Eq mTail)) =
      (MultiHeapInv rt regs live ⋆ Eq mExt ⋆ (Eq mTail ⋆ Eq mA)) := by ac_rfl
    exact e ▸ t
  exact hKmF.same_live hExt (pack hO) (pack hN) hKmO

private theorem univEnvAt_insertPhase2_inc_step {rt envPtr declPtr name : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {H : LkHeapMap}
    {ci : LkConstInfo} {es cap len tombs : BitVec 64} {qi tl : BitVec 32}
    {ver upGen : BitVec 64} {slots : List LkEnvSlot} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H m)
    (hCi : LiveCInfoIn H declPtr ci) (hNm : LiveNameIn H name ci.name)
    (hFresh : lkenv.find? ci.name = none)
    (hP2 : lkEnvInsertPhase2Spec envPtr declPtr name ci.name.hash es cap len tombs qi tl
      ver 0#64 upGen slots R m Q) :
    ∃ R' : Mem 64 → Prop,
      lkEnvInsertPhase2Spec envPtr declPtr name ci.name.hash es cap len tombs qi tl ver
        0#64 upGen slots R' m
        (fun (rc, ()) m' => Q (rc, ()) m' ∧
          (rc = 0#32 → ∃ H' lkenv',
            LkHeapLeInc H H' ∧
            (∀ eo, H' declPtr = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
            UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv' false H' m' ∧
            lkenv.addConst ci = some lkenv')) := by
  rcases hP2 with ⟨hcap0, hpow, hclt, hsl, hmE, hbr⟩
  have hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta := hEnv.1
  let RestInv : LkHeapMap → (Mem 64 → Prop) → Mem 64 → Prop := fun Hx Rx mx =>
    Rx mx ∧ ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (addrsH : List (BitVec 64)) (errBuf pad : BitVec 32) (F : Mem 64 → Prop) (mOrig : Mem 64),
      KeepMeta mOrig ∧ (∃ mPre, (Eq mPre ⋆ Eq mx) mOrig) ∧
      addrsH.Nodup ∧ (∀ p, (∃ o, Hx p = some o) ↔ p ∈ addrsH) ∧
      (∀ p o, Hx p = some o →
        p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
        o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
        LkObjCsSzWf o ∧ (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
          mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)) ∧
      cap.toNat * 32 ≤ allocCap (cap.toNat * 32) ∧ allocCap (cap.toNat * 32) ≤ 2 ^ 64 ∧
      live es = some (allocCap (cap.toNat * 32)) ∧
      (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
        ∃ (nm : LkName) (c0 : LkConstInfo), LiveNameIn Hx ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn Hx ent.cinfo c0 ∧ c0.name = nm ∧ lkenv.find? nm = some c0) ∧
      (∀ nm c0, lkenv.find? nm = some c0 →
        ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧ LiveNameIn Hx ent.name nm ∧
          ent.hash = nm.hash ∧ LiveCInfoIn Hx ent.cinfo c0) ∧
      (∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64) ∧
      ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem Hx addrsH ⋆
        LkDelStackIdleMem rm live) ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       region (es + BitVec.ofNat 64 (cap.toNat * 32)) (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆
       ExtFrame ⋆ F) mx
  have hSplitInv : ∀ {Hx : LkHeapMap} {Rx : Mem 64 → Prop} {tombs' : BitVec 64} {mx : Mem 64},
      UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false Hx mx →
      ((lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots) ⋆ Rx) mx →
      ((lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots) ⋆
        RestInv Hx Rx) mx := by
    intro Hx Rx tombs' mx hEx hRx
    obtain ⟨_, regs, live, rm, addrsH, errBuf, pad, es0, cap0, len0, tomb0, ver0, upGen0,
      qi0, tl0, slots0, F, hKmX, hnd, hdom, hwf, _, _, _, hsl0, _, hcne0, _, _, hsnd0, hcmp0,
      hun0, hmem0⟩ := univEnvAt_unpack_mem hEx
    have h2 : ∃ F2, (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) mx := by
      sep_pick hmem0
    obtain ⟨F2, hf2⟩ := h2
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩ :=
      lkEnvFullMem_det_p (by rwa [sep_assoc] at hRx) hf2
    rw [ite_eq_right hcap0] at hmem0
    have hS0 : ∃ F0, (lkEnvSlots es slots0 ⋆ F0) mx := by sep_pick hmem0
    obtain ⟨F0, hf0⟩ := hS0
    have hSl : slots = slots0 := lkEnvSlots_det_p (hsl.trans hsl0.symm)
      ((by ac_rfl : ((lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
          lkEnvSlots es slots) ⋆ Rx) =
        (lkEnvSlots es slots ⋆
          (lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆ Rx))) ▸ hRx) hf0
    subst hSl
    have hA : ((lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots) ⋆
        ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem Hx addrsH ⋆
          LkDelStackIdleMem rm live) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
         region (es + BitVec.ofNat 64 (cap.toNat * 32))
           (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆ ExtFrame ⋆ F)) mx := by
      have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem Hx addrsH ⋆
          LkDelStackIdleMem rm live) ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
          (lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
           (lkEnvSlots es slots ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32))
              (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ ExtFrame ⋆ F) =
        ((lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots) ⋆
          ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem Hx addrsH ⋆
            LkDelStackIdleMem rm live) ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32))
             (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆ ExtFrame ⋆ F)) := by ac_rfl
      exact e ▸ hmem0
    obtain ⟨m1, m2, hu1, hd1, h1, h2_⟩ := sep_iff.mp hA
    obtain ⟨m1', m2', hu2, hd2, h1', h2'⟩ := sep_iff.mp hRx
    have hEq1 : m1 = m1' := isSing_sep_q isSing_lkEnvFullMem isSing_lkEnvSlots m1 m1' h1 h1'
    subst hEq1
    have hEq2 : m2 = m2' := by
      have hD :=
        hasFixedDom_sep (hasFixedDom_lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen)
        (hasFixedDom_lkEnvSlots es slots)
      exact sep_fixedDom_cancel hD hD (sep_iff.mpr ⟨m1, m2, hu1, hd1, h1, rfl⟩)
        (sep_iff.mpr ⟨m1, m2', hu2, hd2, h1', rfl⟩)
    subst hEq2
    exact sep_iff.mpr ⟨m1, m2, hu1, hd1, h1, h2', regs, live, rm, addrsH, errBuf, pad, F, mx,
      hKmX, ⟨m1, sep_iff.mpr ⟨m1, m2, hu1, hd1, rfl, rfl⟩⟩, hnd, hdom, hwf,
      (hcne0 hcap0).2.2.2.1, (hcne0 hcap0).2.2.2.2.1, (hcne0 hcap0).2.2.2.2.2,
      hsnd0, hcmp0, hun0, h2_⟩
  have hWeak : ∀ {P : Mem 64 → Prop} {Hx : LkHeapMap} {Rx : Mem 64 → Prop} {mx : Mem 64},
      (P ⋆ RestInv Hx Rx) mx → (P ⋆ Rx) mx := fun hx => by
    obtain ⟨ma, mb, hu, hd, ha, hb⟩ := sep_iff.mp hx; exact sep_iff.mpr ⟨ma, mb, hu, hd, ha, hb.1⟩
  have hEnvSave := hEnv
  obtain ⟨_, _, _, _, _, _, _, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, slots0, _,
    _, _, _, _, hne, hqi, htl, hsl0, _, hcne0, hcnt, hpwf, _, _, _, hmem0⟩ :=
    univEnvAt_unpack_mem hEnv
  have hDet0 : es = es0 ∧ cap = cap0 ∧ len = len0 ∧ tombs = tomb0 ∧ qi = qi0 ∧ tl = tl0 ∧
      ver = ver0 ∧ (0#64 : BitVec 64) = 0#64 ∧ upGen = upGen0 := by
    have h2 : ∃ F2, (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
      sep_pick hmem0
    obtain ⟨F2, hf2⟩ := h2; exact lkEnvFullMem_det_p (by rwa [sep_assoc] at hmE) hf2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩ := hDet0
  have hSl0 : slots = slots0 := by
    rw [ite_eq_right hcap0] at hmem0
    have hS0 : ∃ F0, (lkEnvSlots es slots0 ⋆ F0) m := by sep_pick hmem0
    obtain ⟨F0, hf0⟩ := hS0
    exact lkEnvSlots_det_p (hsl.trans hsl0.symm)
      ((by ac_rfl : ((lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆
          lkEnvSlots es slots) ⋆ R) =
        (lkEnvSlots es slots ⋆
          (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆ R))) ▸ hmE) hf0
  subst hSl0
  have hes0 : es ≠ 0#64 := (hcne0 hcap0).1
  refine ⟨RestInv H R, hcap0, hpow, hclt, hsl, hSplitInv hEnvSave hmE, ?_⟩
  cases hfi : lkEnvFindInsertSlot slots (cap - 1#64) (ci.name.hash &&& (cap - 1#64)) cap cap
      cap.toNat with
  | none => rw [hfi] at hbr; dsimp only at hbr ⊢; exact ⟨hbr, fun h => absurd h (by decide)⟩
  | some p =>
    rcases p with ⟨dst, reusedTomb⟩
    rw [hfi] at hbr; dsimp only at hbr ⊢
    let tombs' := if reusedTomb then tombs - 1#64 else tombs
    intro m0 hm0
    have h1 := hbr m0 (hWeak hm0)
    have hEnv0 : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H m0 := by
      obtain ⟨mES, mR0, hu0, hd0, hES, _, regs0, live0, rm0, addrsH0, errBuf0, pad0, F0, mOrig,
        hKmO, ⟨mPre, hOrig⟩, hnd0, hdom0, hwf0, haLe0, haFit0, hlvE0, hsnd0, hcmp0, hun0, hP0⟩ :=
        sep_iff.mp hm0
      have hKm0 := keepMeta_of_eq_rest_q (P2 := emp) hKmF hKmO hOrig
        (sep_iff.mpr ⟨mES, mR0, hu0, hd0, rfl, rfl⟩)
        (by have e : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
                LkDelStackIdleMem rm0 live0) ⋆
               lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
                 addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆ ExtFrame ⋆ F0) =
              (MultiHeapInv rt regs0 live0 ⋆ ExtFrame ⋆
                (lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆ LkDelStackIdleMem rm0 live0 ⋆
                 lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
                   addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32))
                   (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆ F0)) := by ac_rfl
            exact e ▸ hP0)
      have hmem0' : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
          LkDelStackIdleMem rm0 live0) ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆
          (lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32))
                   (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ ExtFrame ⋆ F0) m0 := by
        rw [ite_eq_right hcap0]
        have t : ((lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
            lkEnvSlots es slots) ⋆
            ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
              LkDelStackIdleMem rm0 live0) ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆ ExtFrame ⋆ F0)) m0 :=
          sep_iff.mpr ⟨mES, mR0, hu0, hd0, hES, hP0⟩
        have e : ((lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
            lkEnvSlots es slots) ⋆
            ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
              LkDelStackIdleMem rm0 live0) ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆ ExtFrame ⋆ F0)) =
          ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
            LkDelStackIdleMem rm0 live0) ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆
           (lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
            (lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ ExtFrame ⋆ F0) := by ac_rfl
        exact e ▸ t
      exact univEnvAt_pack_false hKmF hKm0 hnd0 hdom0 hwf0 hne hqi htl hsl
        (fun hz => absurd hz hcap0) (fun _ => ⟨hes0, hpow, hclt, haLe0, haFit0, hlvE0⟩)
        hcnt hpwf hsnd0 hcmp0 hun0 hmem0'
    refine lkIncSpec_mono _ _ _ _ _ _
      (univEnvAt_inc_step_full hEnv0 (liveNameIn_in_heap_or_scalar_q hNm) h1) ?_
    rintro ⟨⟩ m1 ⟨h2, hLog1, _, hEnv1, _⟩
    let H1 := H.incAtN name 1
    have hCi1 : LiveCInfoIn H1 declPtr ci := liveCInfoIn_mono hLog1.1.1 hCi
    have hNm1 : LiveNameIn H1 name ci.name := liveNameIn_mono hLog1.1.1 hNm
    have hCiIn : declPtr = 0#64 ∨ isTaggedScalar declPtr = true ∨ ∃ eo, H1 declPtr = some eo := by
      cases ci <;> rcases hCi1 with ⟨_, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _⟩ <;>
        first | exact Or.inr (Or.inr ⟨eo, heo⟩) | cases hp
    refine lkIncSpec_mono _ _ _ _ _ _ (univEnvAt_inc_step_full hEnv1 hCiIn h2) ?_
    rintro ⟨⟩ m2 ⟨⟨R2, hm2R, hk3⟩, hLog2, hNL2, hEnv2, _⟩
    let H2 := H1.incAtN declPtr 1
    have hLe02 : LkHeapLeInc H H2 := hLog1.1.trans hLog2.1
    have hCi2 : LiveCInfoIn H2 declPtr ci := liveCInfoIn_mono hLog2.1.1 hCi1
    have hNm2 : LiveNameIn H2 name ci.name := liveNameIn_mono hLog2.1.1 hNm1
    have hNLci : ∀ eo, H2 declPtr = some eo → lkRcIsLastRef eo.hdr.rc = false := fun eo heo => by
      rcases hCiIn with h0 | hsc | ⟨e1, he1⟩
      · exact absurd h0 (lkLiveHeapInv_wf (univEnvAt_to_liveHeapInv hEnv2) declPtr eo heo).1
      · rw [(lkLiveHeapInv_wf (univEnvAt_to_liveHeapInv hEnv2) declPtr eo heo).2] at hsc; cases hsc
      · obtain ⟨e2, he2, hnl2⟩ := hNL2 e1 he1
        change H2 declPtr = some e2 at he2; rw [heo] at he2; injection he2 with he; exact he ▸ hnl2
    refine ⟨RestInv H2 R2, hSplitInv hEnv2 hm2R,
      fun m3 hm3 => ⟨hk3 m3 (hWeak hm3), fun _ => ?_⟩⟩
    obtain ⟨hdst, hdstNe, hsl', hcnt', hpwf', hmemIff⟩ :=
      lkEnvFindInsertSlot_set_props hcap0 hpow hsl hpwf hfi (name := name) (cinfo := declPtr)
    have hltCap : len.toNat < cap.toNat := by
      rw [← hcnt, ← hsl]; exact lkEnvCountUsed_lt_of_nonused_q hdst hdstNe
    have hlenSucc : (len + 1#64).toNat = len.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hcF : lkenv.contains ci.name = false := by unfold LkEnv.contains; simp [hFresh]
    let lkenv' : LkEnv :=
      { constants := (ci.name, ci) :: lkenv.constants
        quotInit := lkenv.quotInit
        trustLevel := lkenv.trustLevel }
    have hAddEq : lkenv.addConst ci = some lkenv' := by unfold LkEnv.addConst; simp [hcF, lkenv']
    refine ⟨H2, lkenv', hLe02, hNLci, ?_, hAddEq⟩
    obtain ⟨mES, mR3, hu3, hd3, hES, _, regs3, live3, rm3, addrsH3, errBuf3, pad3, F3, mOrig3,
      hKmO3, ⟨mPre3, hOrig3⟩, hnd3, hdom3, hwf3, haLe3, haFit3, hlvE3, hsnd3, hcmp3, hun3, hP3⟩ :=
      sep_iff.mp hm3
    have hKm3 := keepMeta_of_eq_rest_q (P2 := emp) hKmF hKmO3 hOrig3
      (sep_iff.mpr ⟨mES, mR3, hu3, hd3, rfl, rfl⟩)
      (by have e : ((MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆ lkHeapObjsMem H2 addrsH3 ⋆
              LkDelStackIdleMem rm3 live3) ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆ ExtFrame ⋆ F3) =
            (MultiHeapInv rt regs3 live3 ⋆ ExtFrame ⋆
              (lkRtMetaMem rt rm3 ⋆ lkHeapObjsMem H2 addrsH3 ⋆ LkDelStackIdleMem rm3 live3 ⋆
               lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
                 addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆ F3)) := by ac_rfl
          exact e ▸ hP3)
    let slots' := slots.set dst.toNat ⟨name, ci.name.hash, declPtr, 1#64⟩
    have hmem3' : ((MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆ lkHeapObjsMem H2 addrsH3 ⋆
        LkDelStackIdleMem rm3 live3) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆
        (lkEnvFullMem envPtr es cap (len + 1#64) tombs' qi tl (ver + 1#64) 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots' ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ ExtFrame ⋆ F3) m3 := by
      rw [ite_eq_right hcap0]
      have t : ((lkEnvFullMem envPtr es cap (len + 1#64) tombs' qi tl (ver + 1#64) 0#64 upGen ⋆
          lkEnvSlots es slots') ⋆
          ((MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆ lkHeapObjsMem H2 addrsH3 ⋆
            LkDelStackIdleMem rm3 live3) ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32))
             (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆ ExtFrame ⋆ F3)) m3 :=
        sep_iff.mpr ⟨mES, mR3, hu3, hd3, hES, hP3⟩
      have e : ((lkEnvFullMem envPtr es cap (len + 1#64) tombs' qi tl (ver + 1#64) 0#64 upGen ⋆
          lkEnvSlots es slots') ⋆
          ((MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆ lkHeapObjsMem H2 addrsH3 ⋆
            LkDelStackIdleMem rm3 live3) ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32))
             (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆ ExtFrame ⋆ F3)) =
        ((MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆ lkHeapObjsMem H2 addrsH3 ⋆
          LkDelStackIdleMem rm3 live3) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆
         (lkEnvFullMem envPtr es cap (len + 1#64) tombs' qi tl (ver + 1#64) 0#64 upGen ⋆
          (lkEnvSlots es slots' ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32))
             (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ ExtFrame ⋆ F3) := by ac_rfl
      exact e ▸ t
    refine univEnvAt_pack_false hKmF hKm3 hnd3 hdom3 hwf3 hne hqi htl (hsl'.trans hsl)
      (fun hz => absurd hz hcap0) (fun _ => ⟨hes0, hpow, hclt, haLe3, haFit3, hlvE3⟩)
      (by rw [hlenSucc, ← hcnt]; exact hcnt') hpwf' ?_ ?_ ?_ hmem3'
    · intro ent hent hst
      rcases (hmemIff ent).mp ⟨hent, hst⟩ with rfl | ⟨hOld, hOldU⟩
      · exact ⟨ci.name, ci, hNm2, rfl, hCi2, rfl, by unfold LkEnv.find?; simp [lkenv']⟩
      · obtain ⟨nm, c0, hnm, hh, hci0, hcnm, hf⟩ := hsnd3 ent hOld hOldU
        have hneNm : ci.name ≠ nm := fun he => by subst he; rw [hFresh] at hf; cases hf
        exact ⟨nm, c0, hnm, hh, hci0, hcnm, by
          unfold LkEnv.find? at hf ⊢; simp only [lkenv', List.find?_cons,
            beq_eq_false_iff_ne.mpr hneNm]; exact hf⟩
    · intro nm c0 hf
      unfold LkEnv.find? at hf; dsimp only [lkenv'] at hf
      by_cases hEq : ci.name = nm
      · subst hEq; simp only [List.find?_cons, beq_self_eq_true, Option.map_some,
          Option.some.injEq] at hf; subst hf
        have h1u : ((⟨name, ci.name.hash, declPtr, 1#64⟩ : LkEnvSlot).state &&& 3#64) = 1#64 :=
          show (1#64 &&& 3#64) = 1#64 from by decide
        have hIn := (hmemIff ⟨name, ci.name.hash, declPtr, 1#64⟩).mpr (Or.inl rfl)
        exact ⟨⟨name, ci.name.hash, declPtr, 1#64⟩, hIn.1, h1u, hNm2, rfl, hCi2⟩
      · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf
        obtain ⟨ent, hent, hst, hnm, hh, hci0⟩ := hcmp3 nm c0 hf
        have hIn := (hmemIff ent).mpr (Or.inr ⟨hent, hst⟩)
        exact ⟨ent, hIn.1, hIn.2, hnm, hh, hci0⟩
    · intro ent hent hneU
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hent
      have hj' : j < slots.length := hsl' ▸ hj
      by_cases hjd : j = dst.toNat
      · subst hjd; rw [List.getElem_set_self] at hneU
        exact absurd (show (1#64 &&& 3#64) = 1#64 from by decide) hneU
      · rw [List.getElem_set_ne (Ne.symm hjd)] at hneU ⊢
        exact hun3 (slots[j]'hj') (List.getElem_mem hj') hneU

private theorem univEnvAt_addConst_inc_step {rt pool envPtr declPtr : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {H : LkHeapMap}
    {ci : LkConstInfo} {m : Mem 64} {Q : Post [i32]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H m)
    (hCi : LiveCInfoIn H declPtr ci) (hFresh : lkenv.find? ci.name = none)
    (hIns : lkEnvInsertCoreSpec (rt, pool, envPtr, declPtr, 0#32, ()) m Q
      (fun _ _ _ _ => False)) :
    lkEnvInsertCoreSpec (rt, pool, envPtr, declPtr, 0#32, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧
        (rc = 0#32 → ∃ H' lkenv',
          LkHeapLeInc H H' ∧
          (∀ eo, H' declPtr = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv' false H' m' ∧
          lkenv.addConst ci = some lkenv'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkEnvInsertCoreSpec] at hIns ⊢
  by_cases hbad : declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left hbad] at hIns ⊢; exact ⟨hIns, fun h => absurd h (by decide)⟩
  rw [ite_eq_right hbad] at hIns ⊢
  have hns : isTaggedScalar declPtr = false := Bool.eq_false_iff.mpr fun h => hbad (Or.inr h)
  dsimp only [lkCinfoKindSpec, lkObjTagSpec] at hIns ⊢
  rw [hns] at hIns ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hIns ⊢
  rcases hIns with ⟨hdr, Rh, hmh, h0⟩; refine ⟨hdr, Rh, hmh, ?_⟩
  by_cases hk : 7 < (hdr.tag.setWidth 32).toNat
  · rw [ite_eq_left hk] at h0 ⊢; exact ⟨h0, fun h => absurd h (by decide)⟩
  rw [ite_eq_right hk] at h0 ⊢
  dsimp only [lkCinfoCValFieldSpec] at h0 ⊢
  rcases h0 with ⟨vp, cv, name, R1, R2, R3, hm1, hm2, hm3, h1⟩
  refine ⟨vp, cv, name, R1, R2, R3, hm1, hm2, hm3, ?_⟩
  by_cases hn0 : name = 0#64
  · rw [ite_eq_left hn0] at h1 ⊢; exact ⟨h1, fun h => absurd h (by decide)⟩
  rw [ite_eq_right hn0] at h1 ⊢
  have hInv := univEnvAt_to_liveHeapInv hEnv
  have hNm : LiveNameIn H name ci.name := by
    obtain ⟨np, _, _, hc, hnp, _, _⟩ := liveCInfoIn_extract_cval hInv hCi hm1 hm2
    have hEq : name = np := liveCtor_field_det hInv hc (idx := 0) (by simp) hm3
    exact hEq ▸ hnp
  rcases h1 with ⟨qnm, es, cap, len, tombs, qi, tl, ver, upEnv, upGen, slots, R, hqnm, hmEnv, hbr⟩
  have hqEq : ci.name = qnm := liveNameIn_eq_of_upNameAt hInv hNm hqnm
  subst hqEq
  have hUp0 : upEnv = 0#64 := by
    obtain ⟨_, _, _, _, _, _, _, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, hmem0⟩ := univEnvAt_unpack_mem hEnv
    have h2 : ∃ F2, (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
      sep_pick hmem0
    obtain ⟨F2, hf2⟩ := h2
    exact (lkEnvFullMem_det_p (by rwa [sep_assoc] at hmEnv) hf2).2.2.2.2.2.2.2.1
  subst hUp0
  have hAfterLocal : ∀ {R0 : Mem 64 → Prop},
      (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆
       (if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆ R0) m →
      lkEnvInsertAfterLocalSpec rt envPtr declPtr name ci.name.hash 0#32
        es cap len tombs qi tl ver 0#64 upGen slots R0 m Q →
      ∃ R1 : Mem 64 → Prop,
        (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆
         (if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆ R1) m ∧
        lkEnvInsertAfterLocalSpec rt envPtr declPtr name ci.name.hash 0#32
          es cap len tombs qi tl ver 0#64 upGen slots R1 m
          (fun (rc, ()) m' => Q (rc, ()) m' ∧
            (rc = 0#32 → ∃ H' lkenv', LkHeapLeInc H H' ∧
              (∀ eo, H' declPtr = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
              UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv' false H' m' ∧
              lkenv.addConst ci = some lkenv')) := by
    intro R0 hmE0 hAL
    have hnoUp : ¬ ((0#32 : BitVec 32) = 0#32 ∧ (0#64 : BitVec 64) ≠ 0#64) := fun hx => hx.2 rfl
    dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec] at hAL
    rw [ite_eq_right hnoUp] at hAL
    by_cases hc0 : cap = 0#64
    · rw [ite_eq_left hc0] at hAL
      refine ⟨R0, hmE0, ?_⟩
      dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec]
      rw [ite_eq_right hnoUp, ite_eq_left hc0]
      refine lkEnvRehashSpec_mono_q _ _ _ _ _ _ (univEnvAt_false_rehash_step hEnv hAL) ?_
      rintro ⟨ok, ⟨⟩⟩ mR ⟨hbrR, hEnvR⟩
      by_cases hok0 : ok = 0#64
      · rw [ite_eq_left hok0] at hbrR ⊢; exact ⟨hbrR, fun h => absurd h (by decide)⟩
      rw [ite_eq_right hok0] at hbrR ⊢
      obtain ⟨Hr, hLeR, hEr⟩ := hEnvR hok0
      rcases hbrR with ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, up1, gen1, slots1, R1, hWrap⟩
      dsimp only [lkEnvInsertSlotWrap] at hWrap; rw [ite_eq_left rfl] at hWrap
      have hUp1 : up1 = 0#64 := by
        obtain ⟨_, _, _, _, _, _, _, esR, capR, lenR, tombR, verR, upGenR, qiR, tlR, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, hmemR⟩ := univEnvAt_unpack_mem hEr
        have h2 : ∃ F2,
            (lkEnvFullMem envPtr esR capR lenR tombR qiR tlR verR 0#64 upGenR ⋆ F2) mR := by
          sep_pick hmemR
        obtain ⟨F2, hf2⟩ := h2; have hmW := hWrap.2.2.2.2.1
        exact (lkEnvFullMem_det_p (by rwa [sep_assoc] at hmW) hf2).2.2.2.2.2.2.2.1
      subst hUp1
      obtain ⟨R1', hP2'⟩ := univEnvAt_insertPhase2_inc_step hEr
        (liveCInfoIn_mono hLeR.1 hCi) (liveNameIn_mono hLeR.1 hNm) hFresh hWrap
      refine ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, 0#64, gen1, slots1, R1', ?_⟩
      dsimp only [lkEnvInsertSlotWrap]; rw [ite_eq_left rfl]
      exact lkEnvInsertPhase2Spec_mono_q hP2' fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩ =>
        ⟨hq, fun hrc => let ⟨H', lke', hLe', hNL', hE', hA'⟩ := hres hrc
          ⟨H', lke', hLeR.trans hLe', hNL', hE', hA'⟩⟩
    rw [ite_eq_right hc0] at hAL
    by_cases hgrow : (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = true
    · rw [ite_eq_left hgrow] at hAL
      refine ⟨R0, hmE0, ?_⟩
      dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec]
      rw [ite_eq_right hnoUp, ite_eq_right hc0, ite_eq_left hgrow]
      refine lkEnvRehashSpec_mono_q _ _ _ _ _ _ (univEnvAt_false_rehash_step hEnv hAL) ?_
      rintro ⟨ok, ⟨⟩⟩ mR ⟨hbrR, hEnvR⟩
      by_cases hok0 : ok = 0#64
      · rw [ite_eq_left hok0] at hbrR ⊢; exact ⟨hbrR, fun h => absurd h (by decide)⟩
      rw [ite_eq_right hok0] at hbrR ⊢
      obtain ⟨Hr, hLeR, hEr⟩ := hEnvR hok0
      rcases hbrR with ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, up1, gen1, slots1, R1, hWrap⟩
      dsimp only [lkEnvInsertSlotWrap] at hWrap; rw [ite_eq_left rfl] at hWrap
      have hUp1 : up1 = 0#64 := by
        obtain ⟨_, _, _, _, _, _, _, esR, capR, lenR, tombR, verR, upGenR, qiR, tlR, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, hmemR⟩ := univEnvAt_unpack_mem hEr
        have h2 : ∃ F2,
            (lkEnvFullMem envPtr esR capR lenR tombR qiR tlR verR 0#64 upGenR ⋆ F2) mR := by
          sep_pick hmemR
        obtain ⟨F2, hf2⟩ := h2; have hmW := hWrap.2.2.2.2.1
        exact (lkEnvFullMem_det_p (by rwa [sep_assoc] at hmW) hf2).2.2.2.2.2.2.2.1
      subst hUp1
      obtain ⟨R1', hP2'⟩ := univEnvAt_insertPhase2_inc_step hEr
        (liveCInfoIn_mono hLeR.1 hCi) (liveNameIn_mono hLeR.1 hNm) hFresh hWrap
      refine ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, 0#64, gen1, slots1, R1', ?_⟩
      dsimp only [lkEnvInsertSlotWrap]; rw [ite_eq_left rfl]
      exact lkEnvInsertPhase2Spec_mono_q hP2' fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩ =>
        ⟨hq, fun hrc => let ⟨H', lke', hLe', hNL', hE', hA'⟩ := hres hrc
          ⟨H', lke', hLeR.trans hLe', hNL', hE', hA'⟩⟩
    rw [ite_eq_right hgrow] at hAL
    dsimp only [lkEnvInsertSlotWrap] at hAL; rw [ite_eq_left rfl] at hAL
    obtain ⟨R1', hP2'⟩ := univEnvAt_insertPhase2_inc_step hEnv hCi hNm hFresh hAL
    have hesNe : es ≠ 0#64 := by
      obtain ⟨_, _, _, _, _, _, _, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, _, _, _, _, _,
        _, _, _, _, _, _, hcne0, _, _, _, _, _, hmem0⟩ := univEnvAt_unpack_mem hEnv
      have h2 : ∃ F2,
          (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
        sep_pick hmem0
      obtain ⟨F2, hf2⟩ := h2
      have hDet := lkEnvFullMem_det_p (by rwa [sep_assoc] at hmE0) hf2
      rw [hDet.1]; exact (hcne0 (hDet.2.1 ▸ hc0)).1
    refine ⟨R1', by rw [ite_eq_left ⟨hc0, hesNe⟩]; exact hP2'.2.2.2.2.1, ?_⟩
    dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec, lkEnvInsertSlotWrap]
    rw [ite_eq_right hnoUp, ite_eq_right hc0, ite_eq_right hgrow, ite_eq_left rfl]; exact hP2'
  by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hloc] at hbr
    rcases hbr with ⟨kns, hpow, hclt, hsl, hmeta, hres⟩
    cases hfs : lkEnvFindSlot slots kns ci.name.hash ci.name (cap - 1#64)
        (ci.name.hash &&& (cap - 1#64)) cap.toNat with
    | some j =>
      rw [hfs] at hres; dsimp only at hres
      refine ⟨ci.name, es, cap, len, tombs, qi, tl, ver, 0#64, upGen, slots, R, hqnm, hmEnv, ?_⟩
      rw [ite_eq_left hloc]; refine ⟨kns, hpow, hclt, hsl, hmeta, ?_⟩
      rw [hfs]; dsimp only; exact ⟨hres, fun h => absurd h (by decide)⟩
    | none =>
      rw [hfs] at hres; dsimp only at hres
      obtain ⟨R1, hm1', hAL'⟩ := hAfterLocal hmEnv hres
      refine ⟨ci.name, es, cap, len, tombs, qi, tl, ver, 0#64, upGen, slots, R1, hqnm, hm1', ?_⟩
      rw [ite_eq_left hloc]; refine ⟨kns, hpow, hclt, hsl, hmeta, ?_⟩
      rw [hfs]; dsimp only; exact hAL'
  · rw [ite_eq_right hloc] at hbr
    obtain ⟨R1, hm1', hAL'⟩ := hAfterLocal hmEnv hbr
    refine ⟨ci.name, es, cap, len, tombs, qi, tl, ver, 0#64, upGen, slots, R1, hqnm, hm1', ?_⟩
    rw [ite_eq_right hloc]; exact hAL'

public section

theorem univEnvAt_quotAddConstExp_step {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt pool envPtr ciPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop} {lkenv : LkEnv} {H : LkHeapMap}
    {ci : LkConstInfo} {m : Mem 64} {Q : Post [.bool, i32]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H m)
    (hCi : LiveCInfoIn H ciPtr ci) (hFresh : lkenv.find? ci.name = none)
    (hSpec : lkQuotAddConstExpSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      (rt, pool, envPtr, ciPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotAddConstExpSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      (rt, pool, envPtr, ciPtr, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
        (ok = true → ∃ H' lkenv', LkHeapLeInc H H' ∧
          (∀ eo, H' ciPtr = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv' false H' m' ∧
          lkenv.addConst ci = some lkenv'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotAddConstExpSpec, lkCps] at hSpec ⊢
  obtain ⟨Q0, hCore0, hQ0⟩ := hSpec
  obtain ⟨Q1, hIns, hQ1⟩ := lkFullLayer3Base_unwrap_add_const hCore0
  have hStep := univEnvAt_addConst_inc_step hEnv hCi hFresh hIns
  refine ⟨_, lkFullLayer3Base_enter_add_const hStep, fun ⟨rc, ⟨⟩⟩ m' ⟨hq1, hRes⟩ => ?_⟩
  have hbr := hQ0 (rc, ()) m' (hQ1 (rc, ()) m' hq1)
  dsimp only at hbr ⊢
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at hbr ⊢; exact ⟨hbr, fun h => Bool.noConfusion h⟩
  · rw [ite_eq_right hrc] at hbr ⊢; exact ⟨hbr, fun _ => hRes (Classical.not_not.mp hrc)⟩

theorem univEnvAt_markQuotInit_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop} {lkenv : LkEnv}
    {H : LkHeapMap} {m : Mem 64} {Q : Post []}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H m)
    (hSpec : lkEnvMarkQuotInitSpec (envPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkEnvMarkQuotInitSpec (envPtr, ()) m
      (fun () m' => Q () m' ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta
          { lkenv with quotInit := true } false H m')
      (fun _ _ _ _ => False) := by
  rcases hSpec with ⟨oldQi, ver, R, hm, hk⟩
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
  refine ⟨oldQi, ver, Eq mR, hmR, fun m' hm' => ?_⟩
  have hQ' : Q () m' := by
    obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp hm'
    exact hk m' (sep_iff.mpr ⟨ma, mR, hu, hd, ha, hR⟩)
  refine ⟨hQ', ?_⟩
  obtain ⟨hKmF, regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver0, upGen, qi0, tl,
    slots, F, hKm, hnd, hdom, hwf, hne, hqi0, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp, hun0,
    hmem⟩ := univEnvAt_unpack_mem hEnv
  let Pout := (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      LkDelStackIdleMem rm live) ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
    cell64 envPtr es ⋆ cell64 (envPtr + 8#64) cap ⋆ cell64 (envPtr + 16#64) len ⋆
    cell64 (envPtr + 24#64) tomb ⋆ cell (t := i32) (envPtr + 36#64) tl ⋆
    cell64 (envPtr + 48#64) 0#64 ⋆ cell64 (envPtr + 56#64) upGen ⋆
    (if cap = 0#64 then emp
     else lkEnvSlots es slots ⋆
          region (es + BitVec.ofNat 64 (cap.toNat * 32))
            (allocCap (cap.toNat * 32) - cap.toNat * 32)) ⋆ ExtFrame ⋆ F
  have h1 : ((cell (t := i32) (envPtr + 32#64) qi0 ⋆ cell64 (envPtr + 40#64) ver0) ⋆ Pout) m := by
    dsimp only [lkEnvFullMem, lkEnvStructMem] at hmem
    have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
          LkDelStackIdleMem rm live) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (((cell64 envPtr es ⋆ cell64 (envPtr + 8#64) cap ⋆ cell64 (envPtr + 16#64) len ⋆
           cell64 (envPtr + 24#64) tomb ⋆ cell (t := i32) (envPtr + 32#64) qi0 ⋆
           cell (t := i32) (envPtr + 36#64) tl) ⋆ cell64 (envPtr + 40#64) ver0 ⋆
          cell64 (envPtr + 48#64) 0#64 ⋆ cell64 (envPtr + 56#64) upGen) ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ ExtFrame ⋆ F) =
      ((cell (t := i32) (envPtr + 32#64) qi0 ⋆ cell64 (envPtr + 40#64) ver0) ⋆ Pout) := by
      dsimp only [Pout]; ac_rfl
    exact e ▸ hmem
  have hQiEq : oldQi = qi0 := by
    have l1 := loadVal_cell (t := i32) (by decide) (by rwa [sep_assoc] at hmR)
    have l2 := loadVal_cell (t := i32) (by decide) (by rwa [sep_assoc] at h1)
    rw [l1] at l2; exact Option.some.inj l2
  have hVerEq : ver = ver0 := upCell64_det
    ⟨_, (by ac_rfl :
      (cell (t := i32) (envPtr + 32#64) oldQi ⋆ cell64 (envPtr + 40#64) ver ⋆ Eq mR) =
      (cell64 (envPtr + 40#64) ver ⋆ (cell (t := i32) (envPtr + 32#64) oldQi ⋆ Eq mR))) ▸ hmR⟩
    ⟨_, (by ac_rfl :
      ((cell (t := i32) (envPtr + 32#64) qi0 ⋆ cell64 (envPtr + 40#64) ver0) ⋆ Pout) =
      (cell64 (envPtr + 40#64) ver0 ⋆ (cell (t := i32) (envPtr + 32#64) qi0 ⋆ Pout))) ▸ h1⟩
  subst hQiEq hVerEq
  have hPoutR : Pout mR ∧ (∃ m1, (Eq m1 ⋆ Eq mR) m) ∧ (∃ m2, (Eq m2 ⋆ Eq mR) m') := by
    obtain ⟨m1, m2, hu1, hd1, hA1, hB1⟩ := sep_iff.mp h1
    obtain ⟨m1', _, hu2, hd2, hA2, rfl⟩ := sep_iff.mp hmR
    have hEq1 : m1 = m1' := isSing_sep_q isSing_cell_q isSing_cell64_q m1 m1' hA1 hA2
    subst hEq1
    have hD := hasFixedDom_sep (hasFixedDom_cell (t := i32) (envPtr + 32#64) oldQi)
      (hasFixedDom_cell64 (envPtr + 40#64) ver)
    have hEq2 : m2 = mR := sep_fixedDom_cancel hD hD
      (sep_iff.mpr ⟨m1, m2, hu1, hd1, hA1, rfl⟩) (sep_iff.mpr ⟨m1, mR, hu2, hd2, hA2, rfl⟩)
    subst hEq2
    obtain ⟨mA', _, hu', hd', _, rfl⟩ := sep_iff.mp hm'
    exact ⟨hB1, ⟨m1, sep_iff.mpr ⟨m1, m2, hu1, hd1, rfl, rfl⟩⟩,
      ⟨mA', sep_iff.mpr ⟨mA', m2, hu', hd', rfl, rfl⟩⟩⟩
  obtain ⟨hPoutM, ⟨m1, hOrig1⟩, ⟨m2, hNew2⟩⟩ := hPoutR
  have hKm' : KeepMeta m' := keepMeta_of_eq_rest_q (P2 := emp) hKmF hKm hOrig1 hNew2
    (by have e : Pout = (MultiHeapInv rt regs live ⋆ ExtFrame ⋆
          (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm live ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
           cell64 envPtr es ⋆ cell64 (envPtr + 8#64) cap ⋆ cell64 (envPtr + 16#64) len ⋆
           cell64 (envPtr + 24#64) tomb ⋆ cell (t := i32) (envPtr + 36#64) tl ⋆
           cell64 (envPtr + 48#64) 0#64 ⋆ cell64 (envPtr + 56#64) upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32))
                   (allocCap (cap.toNat * 32) - cap.toNat * 32)) ⋆ F)) := by
          dsimp only [Pout]; ac_rfl
        exact e ▸ hPoutM)
  have h2' : ((cell (t := i32) (envPtr + 32#64) (oldQi ||| 1#32) ⋆
      cell64 (envPtr + 40#64) (ver + 1#64)) ⋆ Pout) m' := by
    obtain ⟨mA', _, hu', hd', hA', rfl⟩ := sep_iff.mp hm'
    exact sep_iff.mpr ⟨mA', mR, hu', hd', hA', hPoutM⟩
  have hmem' : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      LkDelStackIdleMem rm live) ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      (lkEnvFullMem envPtr es cap len tomb (oldQi ||| 1#32) tl (ver + 1#64) 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ ExtFrame ⋆ F) m' := by
    dsimp only [lkEnvFullMem, lkEnvStructMem]
    have e : ((cell (t := i32) (envPtr + 32#64) (oldQi ||| 1#32) ⋆
        cell64 (envPtr + 40#64) (ver + 1#64)) ⋆ Pout) =
      ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
          LkDelStackIdleMem rm live) ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       (((cell64 envPtr es ⋆ cell64 (envPtr + 8#64) cap ⋆ cell64 (envPtr + 16#64) len ⋆
          cell64 (envPtr + 24#64) tomb ⋆ cell (t := i32) (envPtr + 32#64) (oldQi ||| 1#32) ⋆
          cell (t := i32) (envPtr + 36#64) tl) ⋆ cell64 (envPtr + 40#64) (ver + 1#64) ⋆
         cell64 (envPtr + 48#64) 0#64 ⋆ cell64 (envPtr + 56#64) upGen) ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ ExtFrame ⋆ F) := by
      dsimp only [Pout]; ac_rfl
    exact e ▸ h2'
  have hQiT : (((oldQi ||| 1#32) &&& 1#32) != 0#32) = true := by
    have h1 : (oldQi ||| 1#32) &&& 1#32 = 1#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      cases i with
      | zero => simp
      | succ j =>
        have h0 : (1#32 : BitVec 32).getLsbD (j + 1) = false :=
          (by decide : ∀ t : Fin 31, (1#32 : BitVec 32).getLsbD (t.val + 1) = false) ⟨j, by omega⟩
        simp [BitVec.getLsbD_and, h0]
    rw [h1]; decide
  exact univEnvAt_pack_false hKmF hKm' hnd hdom hwf hne hQiT htl hsl hc0 hcne hcnt hpwf
    hsnd hcmp hun0 hmem'

theorem univEnvAt_isEntryClean_step {pool envPtr nm : BitVec 64} {m : Mem 64}
    {Q : Post [i32]} (h : lkEnvIsEntryCleanSpec (pool, envPtr, nm, ()) m Q (fun _ _ _ _ => False)) :
    lkEnvIsEntryCleanSpec (pool, envPtr, nm, ()) m (fun r m' => Q r m' ∧ m' = m)
      (fun _ _ _ _ => False) := by
  dsimp only [lkEnvIsEntryCleanSpec, scCps, lkEnvCleanValidSpec] at h ⊢
  by_cases he : envPtr = 0#64
  · rw [ite_eq_left he] at h ⊢; rw [ite_eq_left rfl] at h ⊢; exact ⟨h, rfl⟩
  rw [ite_eq_right he] at h ⊢
  rcases h with ⟨up, Ru, hmu, hbr⟩; refine ⟨up, Ru, hmu, ?_⟩
  by_cases hup : up ≠ 0#64
  · rw [ite_eq_left hup] at hbr ⊢; rw [ite_eq_left rfl] at hbr ⊢; exact ⟨hbr, rfl⟩
  rw [ite_eq_right hup] at hbr ⊢
  rcases hbr with ⟨qi, Rq, hmq, hbr2⟩; refine ⟨qi, Rq, hmq, ?_⟩
  by_cases hcv : (if (qi &&& 0x100#32) ≠ 0#32 then (1#32 : BitVec 32) else 0#32) = 0#32
  · rw [ite_eq_left hcv] at hbr2 ⊢; exact ⟨hbr2, rfl⟩
  rw [ite_eq_right hcv] at hbr2 ⊢
  dsimp only [lkEnvFindEntryStateSpec] at hbr2 ⊢
  by_cases h0 : envPtr = 0#64 ∨ nm = 0#64
  · rw [ite_eq_left h0] at hbr2 ⊢; exact ⟨hbr2, rfl⟩
  rw [ite_eq_right h0] at hbr2 ⊢
  rcases hbr2 with ⟨up2, Ru2, hmu2, hbr3⟩; refine ⟨up2, Ru2, hmu2, ?_⟩
  by_cases hup2 : up2 ≠ 0#64
  · rw [ite_eq_left hup2] at hbr3 ⊢; exact ⟨hbr3, rfl⟩
  rw [ite_eq_right hup2] at hbr3 ⊢
  rcases hbr3 with ⟨es, cap, R1, hm1, hbr4⟩; refine ⟨es, cap, R1, hm1, ?_⟩
  by_cases hce : cap = 0#64 ∨ es = 0#64
  · rw [ite_eq_left hce] at hbr4 ⊢; exact ⟨hbr4, rfl⟩
  rw [ite_eq_right hce] at hbr4 ⊢
  rcases hbr4 with ⟨slots, kns, qnm, Rs, hpow, hclt, hsl, hms, hqnm, hmeta, hres⟩
  refine ⟨slots, kns, qnm, Rs, hpow, hclt, hsl, hms, hqnm, hmeta, ?_⟩
  cases hfs : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64))
      cap.toNat <;> rw [hfs] at hres <;> exact ⟨hres, rfl⟩

theorem univEnvAt_setEntryClean_false_step {rt pool envPtr nm : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {H : LkHeapMap} {m : Mem 64} {Q : Post [i32]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H m)
    (hSet : lkEnvSetEntryCleanSpec (pool, envPtr, nm, ()) m Q (fun _ _ _ _ => False)) :
    lkEnvSetEntryCleanSpec (pool, envPtr, nm, ()) m
      (fun r m' => Q r m' ∧ UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H m')
      (fun _ _ _ _ => False) := by
  dsimp only [lkEnvSetEntryCleanSpec, scCps, lkEnvCleanValidSpec] at hSet ⊢
  by_cases h0 : envPtr = 0#64
  · rw [ite_eq_left h0] at hSet ⊢; rw [ite_eq_left (Or.inl rfl)] at hSet ⊢; exact ⟨hSet, hEnv⟩
  rw [ite_eq_right h0] at hSet ⊢
  rcases hSet with ⟨upEnv, Ru, hmu, hbr⟩; refine ⟨upEnv, Ru, hmu, ?_⟩
  by_cases hup : upEnv ≠ 0#64
  · rw [ite_eq_left hup] at hbr ⊢; rw [ite_eq_left (Or.inl rfl)] at hbr ⊢; exact ⟨hbr, hEnv⟩
  rw [ite_eq_right hup] at hbr ⊢
  rcases hbr with ⟨qi, Rq, hmq, hbr2⟩; refine ⟨qi, Rq, hmq, ?_⟩
  by_cases hcv : (if (qi &&& 0x100#32) ≠ 0#32 then (1#32 : BitVec 32) else 0#32) = 0#32 ∨
      nm = 0#64
  · rw [ite_eq_left hcv] at hbr2 ⊢; exact ⟨hbr2, hEnv⟩
  rw [ite_eq_right hcv] at hbr2 ⊢
  rcases hbr2 with ⟨es, cap, R1, hm1, hbr3⟩; refine ⟨es, cap, R1, hm1, ?_⟩
  by_cases hce : cap = 0#64 ∨ es = 0#64
  · rw [ite_eq_left hce] at hbr3 ⊢; exact ⟨hbr3, hEnv⟩
  rw [ite_eq_right hce] at hbr3 ⊢
  have ⟨hcapNe, hesNe⟩ := not_or.mp hce
  rcases hbr3 with ⟨slots, kns, qnm, Rs, hpow, hclt, hsl, hms, hqnm, hmeta, hres⟩
  obtain ⟨mRs, hmsT, hRs⟩ := sep_tighten_r hms
  refine ⟨slots, kns, qnm, Eq mRs, hpow, hclt, hsl, hmsT, hqnm, hmeta, ?_⟩
  cases hfs : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64))
      cap.toNat with
  | none => rw [hfs] at hres; dsimp only at hres ⊢; exact ⟨hres, hEnv⟩
  | some j =>
    rw [hfs] at hres; dsimp only at hres ⊢
    intro m2 hm2
    have hQ2 : Q (1#32, ()) m2 := by
      obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp hm2
      exact hres m2 (sep_iff.mpr ⟨ma, mRs, hu, hd, ha, hRs⟩)
    refine ⟨hQ2, ?_⟩
    obtain ⟨hKmF, regs, live, rm, addrsH, errBuf, pad, es0, cap0, len0, tomb0, ver0, upGen0,
      qi0, tl0, slots0, F, hKm, hnd, hdom, hwf, hne, hqi, htl, hsl0, hc0, hcne, hcnt0, hpwf0,
      hsnd0, hcmp0, hun0, hmem0⟩ := univEnvAt_unpack_mem hEnv
    have hEC : es = es0 ∧ cap = cap0 := by
      have hEF : ∃ F0,
          (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F0) m := by
        sep_pick hmem0
      obtain ⟨F0, hF0⟩ := hEF; dsimp only [lkEnvFullMem, lkEnvStructMem] at hF0
      exact ⟨upCell64_det (by sep_pick hm1) (by sep_pick hF0),
        upCell64_det (by sep_pick hm1) (by sep_pick hF0)⟩
    obtain ⟨rfl, rfl⟩ := hEC
    rw [ite_eq_right hcapNe] at hmem0
    have hSlEq : slots = slots0 := by
      have hS0 : ∃ F0, (lkEnvSlots es slots0 ⋆ F0) m := by sep_pick hmem0
      obtain ⟨F0, hF0⟩ := hS0
      exact lkEnvSlots_det_p (hsl.trans hsl0.symm) hmsT hF0
    subst hSlEq
    let Prest := (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live) ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      lkEnvFullMem envPtr es cap len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
      region (es + BitVec.ofNat 64 (cap.toNat * 32))
        (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆ ExtFrame ⋆ F
    have hM0 : (lkEnvSlots es slots ⋆ Prest) m := by
      have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
            LkDelStackIdleMem rm live) ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
          (lkEnvFullMem envPtr es cap len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
           (lkEnvSlots es slots ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32))
              (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ ExtFrame ⋆ F) =
        (lkEnvSlots es slots ⋆ Prest) := by dsimp only [Prest]; ac_rfl
      exact e ▸ hmem0
    obtain ⟨mP0, hmP0, hP0⟩ := sep_tighten_r hM0
    have rflP : mP0 = mRs := lkEnvSlots_det_split rfl hmP0 hmsT
    subst rflP
    obtain ⟨mA0, _, huA0, hdA0, _, rfl⟩ := sep_iff.mp hmsT
    obtain ⟨mA2, _, huA2, hdA2, hA2, rfl⟩ := sep_iff.mp hm2
    have hKm2 : KeepMeta m2 := keepMeta_of_eq_rest_q (P2 := emp) hKmF hKm
      (sep_iff.mpr ⟨mA0, mP0, huA0, hdA0, rfl, rfl⟩)
      (sep_iff.mpr ⟨mA2, mP0, huA2, hdA2, rfl, rfl⟩)
      (by have e : Prest = (MultiHeapInv rt regs live ⋆ ExtFrame ⋆
            (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm live ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
             lkEnvFullMem envPtr es cap len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆ F)) := by
            dsimp only [Prest]; ac_rfl
          exact e ▸ hP0)
    obtain ⟨hj, _, _, _⟩ := lkEnvFindSlot_some_props hfs
    obtain ⟨hsl', hcnt', hpwf', hElem⟩ := lkEnvSetEntryClean_preserves_slots_wf hj hpwf0
    let s := slots[j]!
    let slots' := slots.set j { s with state := s.state ||| 0x0000000100000000#64 }
    have hmem2 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr es cap len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots' ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ ExtFrame ⋆ F) m2 := by
      rw [ite_eq_right hcapNe]
      have t : (lkEnvSlots es slots' ⋆ Prest) m2 := sep_iff.mpr ⟨mA2, mP0, huA2, hdA2, hA2, hP0⟩
      have e : (lkEnvSlots es slots' ⋆ Prest) =
        ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
            LkDelStackIdleMem rm live) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
         (lkEnvFullMem envPtr es cap len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
          (lkEnvSlots es slots' ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32))
             (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ ExtFrame ⋆ F) := by
        dsimp only [Prest]; ac_rfl
      exact e ▸ t
    refine univEnvAt_pack_false hKmF hKm2 hnd hdom hwf hne hqi htl (hsl'.trans hsl) hc0 hcne
      (hcnt'.trans hcnt0) hpwf' ?_ ?_ ?_ hmem2
    · intro ent hent hst
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hent
      have hi0 : i < slots.length := hsl' ▸ hi
      obtain ⟨hnEq, hhEq, hcEq, hstEq⟩ := hElem i hi0
      obtain ⟨nm0, ci0, hnm0, hh0, hci0, hcnm0, hf0⟩ :=
        hsnd0 (slots[i]'hi0) (List.getElem_mem hi0) (hstEq.symm.trans hst)
      exact ⟨nm0, ci0, hnEq ▸ hnm0, hhEq ▸ hh0, hcEq ▸ hci0, hcnm0, hf0⟩
    · intro nm0 ci0 hf0
      obtain ⟨ent, hent, hst, hnm0, hh0, hci0⟩ := hcmp0 nm0 ci0 hf0
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hent
      have hi' : i < slots'.length := hsl'.symm ▸ hi
      obtain ⟨hnEq, hhEq, hcEq, hstEq⟩ := hElem i hi
      exact ⟨slots'[i]'hi', List.getElem_mem hi', hstEq.trans hst,
        hnEq.symm ▸ hnm0, hhEq.symm ▸ hh0, hcEq.symm ▸ hci0⟩
    · intro ent hent hneU
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hent
      have hi0 : i < slots.length := hsl' ▸ hi
      obtain ⟨hnEq, _, _, hstEq⟩ := hElem i hi0
      rw [hnEq]; exact hun0 (slots[i]'hi0) (List.getElem_mem hi0) (fun h => hneU (hstEq.trans h))

theorem univEnvAt_markQuotClean4_step {rt pool envPtr n1 n2 n3 n4 : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {H : LkHeapMap} {m : Mem 64} {Q : Post []}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H m)
    (hSpec : lkEnvMarkQuotClean4Spec (pool, envPtr, n1, n2, n3, n4, ()) m Q
      (fun _ _ _ _ => False)) :
    lkEnvMarkQuotClean4Spec (pool, envPtr, n1, n2, n3, n4, ()) m
      (fun () m' => Q () m' ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H m')
      (fun _ _ _ _ => False) := by
  dsimp only [lkEnvMarkQuotClean4Spec, scCps] at hSpec ⊢
  refine lkEnvSetEntryCleanSpec_mono _ _ _ _ _ _ (univEnvAt_setEntryClean_false_step hEnv hSpec)
    fun _ _ ⟨h1, hE1⟩ =>
  lkEnvSetEntryCleanSpec_mono _ _ _ _ _ _ (univEnvAt_setEntryClean_false_step hE1 h1)
    fun _ _ ⟨h2, hE2⟩ =>
  lkEnvSetEntryCleanSpec_mono _ _ _ _ _ _ (univEnvAt_setEntryClean_false_step hE2 h2)
    fun _ _ ⟨h3, hE3⟩ =>
  lkEnvSetEntryCleanSpec_mono _ _ _ _ _ _ (univEnvAt_setEntryClean_false_step hE3 h3)
    fun _ _ ⟨hq, hE4⟩ => ⟨hq, hE4⟩

theorem univEnvAt_decList_nonLast_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {eqQ : Bool} :
    ∀ {os : List (BitVec 64)} {H : LkHeapMap} {m : Mem 64} {Q : Post []},
      os.Nodup →
      (∀ x ∈ os, ∃ eo, H x = some eo ∧ lkRcIsLastRef eo.hdr.rc = false) →
      UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m →
      lkDecList rt os Q m →
      lkDecList rt os
        (fun () m' => Q () m' ∧ ∃ H', (H ⊆_heap H') ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m') m
  | [], H, _, _, _, _, hEnv, hQ => ⟨hQ, H, LkHeapLe.refl H, hEnv⟩
  | x :: xs, H, m, Q, hnd, hall, hEnv, hDec => by
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨eo, heo, hnl⟩ := hall x List.mem_cons_self
    dsimp only [lkDecList] at hDec ⊢
    refine lkCps_mono lkDecCoreSpec_mono (univEnvAt_dec_nonLastRef_step heo hnl hEnv hDec) ?_
    rintro ⟨_, ⟨⟩⟩ m1 ⟨h1, hLe1, hEnv1⟩
    have hall1 :
        ∀ y ∈ xs, ∃ ey, (H.decSharedAt x) y = some ey ∧ lkRcIsLastRef ey.hdr.rc = false := by
      intro y hy
      have hne : y ≠ x := fun he => hnd'.1 (he ▸ hy)
      obtain ⟨ey, hey, hnly⟩ := hall y (List.mem_cons_of_mem _ hy)
      exact ⟨ey, by unfold LkHeapMap.decSharedAt; rw [heo]; simp [LkHeapMap.insert, hne, hey], hnly⟩
    exact lkDecList_mono rt xs (univEnvAt_decList_nonLast_step hnd'.2 hall1 hEnv1 h1)
      fun m' ⟨hq, H', hLe2, hEnv'⟩ => ⟨hq, H', hLe1.trans hLe2, hEnv'⟩

theorem univEnvAt_quotRbUnwind0_step {rt pool envPtr : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {eqQ : Bool} {os : List (BitVec 64)} {H : LkHeapMap}
    {m : Mem 64} {Q : Post []}
    (hnd : os.Nodup)
    (hall : ∀ x ∈ os, ∃ eo, H x = some eo ∧ lkRcIsLastRef eo.hdr.rc = false)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hRb : lkQuotRbUnwind rt pool envPtr 0#64 0#64 0#64 os Q m) :
    lkQuotRbUnwind rt pool envPtr 0#64 0#64 0#64 os
      (fun () m' => Q () m' ∧ ∃ H', (H ⊆_heap H') ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m') m := by
  dsimp only [lkQuotRbUnwind, lkCps, lkEnvEraseSpec] at hRb ⊢
  rw [ite_eq_left (Or.inr rfl)] at hRb ⊢
  rw [ite_eq_left (Or.inr rfl)] at hRb ⊢
  rw [ite_eq_left (Or.inr rfl)] at hRb ⊢
  exact univEnvAt_decList_nonLast_step hnd hall hEnv hRb

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 univEnvAt_unpack_mem
#assert_std3 univEnvAt_quotAddConstExp_step
#assert_std3 univEnvAt_markQuotInit_step
#assert_std3 univEnvAt_isEntryClean_step
#assert_std3 univEnvAt_setEntryClean_false_step
#assert_std3 univEnvAt_markQuotClean4_step
#assert_std3 univEnvAt_decList_nonLast_step
#assert_std3 univEnvAt_quotRbUnwind0_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotMut
