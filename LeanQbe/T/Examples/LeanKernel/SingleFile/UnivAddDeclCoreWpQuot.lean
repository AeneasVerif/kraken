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
# Full `QuotHeapFaithful` Discharge on `UnivHeapDen` (`UnivAddDeclCoreWpQuot`)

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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuot

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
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
    throwError "SingleFile.UnivAddDeclCoreWpQuot leaked forbidden ISA imports: {bad.toList}"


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

private theorem univEnvAt_false_rehash_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr newCap : BitVec 64} {lkenv : LkEnv} {H : LkHeapMap} {m : Mem 64}
    {Q : Post [i64]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr lkenv false H m)
    (hReh : lkEnvRehashSpec (rt, envPtr, newCap, ()) m Q (fun _ _ _ _ => False)) :
    lkEnvRehashSpec (rt, envPtr, newCap, ()) m
      (fun (ok, ()) m1 => Q (ok, ()) m1 ∧
        (ok ≠ 0#64 → UnivEnvAt rt addrs opsPtr envPtr lkenv false H m1))
      (fun _ _ _ _ => False) := by
  have hCore : univAddDeclDenEnvCore rt addrs opsPtr (Eq H) false m envPtr lkenv :=
    univEnvAt_iff_denEnvCore_false.mpr ⟨H, rfl, hEnv⟩
  have hStep := lkEnvRehashSpec_denEnvCore_step hCore hReh
  refine lkEnvRehashSpec_mono_q _ _ _ _ _ _ hStep fun ⟨ok, ⟨⟩⟩ m1 ⟨hq, hres⟩ =>
    ⟨hq, fun hok => let ⟨H1, hEq, hE1⟩ := univEnvAt_iff_denEnvCore_false.mp (hres hok); hEq ▸ hE1⟩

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

private theorem univEnvAt_insertPhase2_inc_step {rt envPtr declPtr name : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64} {lkenv : LkEnv} {H : LkHeapMap}
    {ci : LkConstInfo} {es cap len tombs : BitVec 64} {qi tl : BitVec 32}
    {ver upGen : BitVec 64} {slots : List LkEnvSlot} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr lkenv false H m)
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
            UnivEnvAt rt addrs opsPtr envPtr lkenv' false H' m' ∧
            lkenv.addConst ci = some lkenv')) := by
  rcases hP2 with ⟨hcap0, hpow, hclt, hsl, hmE, hbr⟩
  have hDet : ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (addrsH : List (BitVec 64)) (errBuf pad : BitVec 32) (entAlloc : Nat) (F : Mem 64 → Prop),
      (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots ⋆
        ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
         region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32) ⋆ F)) m := by
    rcases hEnv with ⟨regs, live, rm, addrsH, errBuf, pad, es0, cap0, len0, tomb0, ver0, upGen0,
      qi0, tl0, slots0, entAlloc, F, _, _, _, _, _, _, hsl0, _, _, _, _, _, _, _, _, _, _, _, _,
      hmem0⟩
    have h2 : ∃ F2, (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
      sep_pick hmem0
    obtain ⟨F2, hf2⟩ := h2
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩ :=
      lkEnvFullMem_det_p (by rwa [sep_assoc] at hmE) hf2
    rw [ite_eq_right hcap0] at hmem0
    have hS0 : ∃ F0, (lkEnvSlots es slots0 ⋆ F0) m := by sep_pick hmem0
    obtain ⟨F0, hf0⟩ := hS0
    have hSl : slots = slots0 := lkEnvSlots_det_p (hsl.trans hsl0.symm)
      ((by ac_rfl : ((lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆
          lkEnvSlots es slots) ⋆ R) =
        (lkEnvSlots es slots ⋆
          (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆ R))) ▸ hmE) hf0
    subst hSl
    refine ⟨regs, live, rm, addrsH, errBuf, pad, entAlloc, F, ?_⟩
    have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆
         (lkEnvSlots es slots ⋆
          region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F) =
      (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots ⋆
        ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
         region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32) ⋆ F)) := by
      ac_rfl
    exact e ▸ hmem0
  let RestInv : LkHeapMap → (Mem 64 → Prop) → Mem 64 → Prop := fun Hx Rx mx =>
    Rx mx ∧ ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (addrsH : List (BitVec 64)) (errBuf pad : BitVec 32) (entAlloc : Nat) (F : Mem 64 → Prop),
      addrsH.Nodup ∧ (∀ p, (∃ o, Hx p = some o) ↔ p ∈ addrsH) ∧
      (∀ p o, Hx p = some o →
        p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
        o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
        LkObjCsSzWf o ∧ (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
          mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)) ∧
      cap.toNat * 32 ≤ entAlloc ∧ entAlloc ≤ 2 ^ 64 ∧
      (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
        ∃ (nm : LkName) (c0 : LkConstInfo), LiveNameIn Hx ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn Hx ent.cinfo c0 ∧ c0.name = nm ∧ lkenv.find? nm = some c0) ∧
      (∀ nm c0, lkenv.find? nm = some c0 →
        ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧ LiveNameIn Hx ent.name nm ∧
          ent.hash = nm.hash ∧ LiveCInfoIn Hx ent.cinfo c0) ∧
      (∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64) ∧
      IntervalNotInLive live opsPtr 56 ∧ IntervalNotInLive live envPtr 64 ∧
      (0 < rm.delCap → ∃ dcap, live rm.delStack = some dcap) ∧
      (IntervalNotInLive live es entAlloc ∨
        (live es = some entAlloc ∧ (0 < rm.delCap → es ≠ rm.delStack))) ∧
      ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem Hx addrsH) ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32) ⋆ F) mx
  have hSplitInv : ∀ {Hx : LkHeapMap} {Rx : Mem 64 → Prop} {tombs' : BitVec 64} {mx : Mem 64},
      UnivEnvAt rt addrs opsPtr envPtr lkenv false Hx mx →
      ((lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots) ⋆ Rx) mx →
      ((lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots) ⋆
        RestInv Hx Rx) mx := by
    intro Hx Rx tombs' mx hEx hRx
    rcases hEx with ⟨regs, live, rm, addrsH, errBuf, pad, es0, cap0, len0, tomb0, ver0, upGen0,
      qi0, tl0, slots0, entAlloc, F, hnd, hdom, hwf, _, _, _, hsl0, _, hcne0, _, _, hsnd0, hcmp0,
      hun0, hopsNi, henvNi, hdelL, hentNi, _, hmem0⟩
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
        ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem Hx addrsH) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
         region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32) ⋆ F)) mx := by
      have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem Hx addrsH) ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
          (lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
           (lkEnvSlots es slots ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F) =
        ((lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots) ⋆
          ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem Hx addrsH) ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32) ⋆ F)) := by
        ac_rfl
      exact e ▸ hmem0
    obtain ⟨m1, m2, hu1, hd1, h1, h2_⟩ := sep_iff.mp hA
    obtain ⟨m1', m2', hu2, hd2, h1', h2'⟩ := sep_iff.mp hRx
    have hEq1 : m1 = m1' := isSing_sep_q isSing_lkEnvFullMem isSing_lkEnvSlots m1 m1' h1 h1'
    subst hEq1
    have hEq2 : m2 = m2' := by
      apply Std.ExtHashMap.ext_getElem?; intro k
      by_cases hk : k ∈ m1
      · have h2n : m2[k]? = none := Std.ExtHashMap.getElem?_eq_none fun h =>
          (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
            (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk, h⟩)
        have h2n' : m2'[k]? = none := Std.ExtHashMap.getElem?_eq_none fun h =>
          (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd2 k)
            (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk, h⟩)
        rw [h2n, h2n']
      · have h1n : m1[k]? = none := Std.ExtHashMap.getElem?_eq_none hk
        have e1 : mx[k]? = m2[k]? := by
          rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, h1n]
          cases m2[k]? <;> rfl
        have e2 : mx[k]? = m2'[k]? := by
          rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, h1n]
          cases m2'[k]? <;> rfl
        exact e1.symm.trans e2
    subst hEq2
    exact sep_iff.mpr ⟨m1, m2, hu1, hd1, h1, h2', regs, live, rm, addrsH, errBuf, pad, entAlloc, F,
      hnd, hdom, hwf, (hcne0 hcap0).2.2.2.1, (hcne0 hcap0).2.2.2.2, hsnd0, hcmp0, hun0,
      hopsNi, henvNi, hdelL, hentNi hcap0, h2_⟩
  have hWeak : ∀ {P : Mem 64 → Prop} {Hx : LkHeapMap} {Rx : Mem 64 → Prop} {mx : Mem 64},
      (P ⋆ RestInv Hx Rx) mx → (P ⋆ Rx) mx := fun hx => by
    obtain ⟨ma, mb, hu, hd, ha, hb⟩ := sep_iff.mp hx; exact sep_iff.mpr ⟨ma, mb, hu, hd, ha, hb.1⟩
  have hEnvSave := hEnv
  rcases hEnv with ⟨_, _, _, _, _, _, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, slots0, _, _,
    _, _, _, hne, hqi, htl, hsl0, _, hcne0, hcnt, hpwf, _, _, _, _, _, _, _, _, hmem0⟩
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
    have hEnv0 : UnivEnvAt rt addrs opsPtr envPtr lkenv false H m0 := by
      obtain ⟨mES, mR0, hu0, hd0, hES, _, regs0, live0, rm0, addrsH0, errBuf0, pad0, entAlloc0, F0,
        hnd0, hdom0, hwf0, haLe0, haFit0, hsnd0, hcmp0, hun0, hopsNi0, henvNi0, hdelL0, hentNi0,
        hP0⟩ := sep_iff.mp hm0
      have hmem0' : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0) ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆
          (lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc0 - cap.toNat * 32))) ⋆
          F0) m0 := by
        rw [ite_eq_right hcap0]
        have t : ((lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
            lkEnvSlots es slots) ⋆
            ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0) ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc0 - cap.toNat * 32) ⋆ F0))
            m0 := sep_iff.mpr ⟨mES, mR0, hu0, hd0, hES, hP0⟩
        have e : ((lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
            lkEnvSlots es slots) ⋆
            ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0) ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc0 - cap.toNat * 32) ⋆ F0)) =
          ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0) ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆
           (lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
            (lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc0 - cap.toNat * 32))) ⋆
           F0) := by ac_rfl
        exact e ▸ t
      exact ⟨regs0, live0, rm0, addrsH0, errBuf0, pad0, es, cap, len, tombs', ver, upGen, qi, tl,
        slots, entAlloc0, F0, hnd0, hdom0, hwf0, hne, hqi, htl, hsl, fun hz => absurd hz hcap0,
        fun _ => ⟨hes0, hpow, hclt, haLe0, haFit0⟩, hcnt, hpwf, hsnd0, hcmp0, hun0, hopsNi0,
        henvNi0, hdelL0, fun _ => hentNi0, fun hc => Bool.noConfusion hc, hmem0'⟩
    refine lkIncSpec_mono _ _ _ _ _ _
      (univEnvAt_inc_step_full hEnv0 (liveNameIn_in_heap_or_scalar_q hNm) h1) ?_
    rintro ⟨⟩ m1 ⟨h2, hLog1, _, hEnv1, _⟩
    let H1 := H.incAtN name 1
    have hCi1 : LiveCInfoIn H1 declPtr ci := liveCInfoIn_mono hLog1.1.1.1 hCi
    have hNm1 : LiveNameIn H1 name ci.name := liveNameIn_mono hLog1.1.1.1 hNm
    have hCiIn : declPtr = 0#64 ∨ isTaggedScalar declPtr = true ∨ ∃ eo, H1 declPtr = some eo := by
      cases ci <;> rcases hCi1 with ⟨_, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _⟩ <;>
        first | exact Or.inr (Or.inr ⟨eo, heo⟩) | cases hp
    refine lkIncSpec_mono _ _ _ _ _ _ (univEnvAt_inc_step_full hEnv1 hCiIn h2) ?_
    rintro ⟨⟩ m2 ⟨⟨R2, hm2R, hk3⟩, hLog2, hNL2, hEnv2, _⟩
    let H2 := H1.incAtN declPtr 1
    have hLe02 : LkHeapLeInc H H2 := hLog1.1.trans hLog2.1
    have hCi2 : LiveCInfoIn H2 declPtr ci := liveCInfoIn_mono hLog2.1.1.1 hCi1
    have hNm2 : LiveNameIn H2 name ci.name := liveNameIn_mono hLog2.1.1.1 hNm1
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
    obtain ⟨mES, mR3, hu3, hd3, hES, _, regs3, live3, rm3, addrsH3, errBuf3, pad3, entAlloc3, F3,
      hnd3, hdom3, hwf3, haLe3, haFit3, hsnd3, hcmp3, hun3, hopsNi3, henvNi3, hdelL3, hentNi3,
      hP3⟩ := sep_iff.mp hm3
    let slots' := slots.set dst.toNat ⟨name, ci.name.hash, declPtr, 1#64⟩
    have hmem3' : ((MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆ lkHeapObjsMem H2 addrsH3) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆
        (lkEnvFullMem envPtr es cap (len + 1#64) tombs' qi tl (ver + 1#64) 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots' ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc3 - cap.toNat * 32))) ⋆
        F3) m3 := by
      rw [ite_eq_right hcap0]
      have t : ((lkEnvFullMem envPtr es cap (len + 1#64) tombs' qi tl (ver + 1#64) 0#64 upGen ⋆
          lkEnvSlots es slots') ⋆
          ((MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆ lkHeapObjsMem H2 addrsH3) ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc3 - cap.toNat * 32) ⋆ F3))
          m3 := sep_iff.mpr ⟨mES, mR3, hu3, hd3, hES, hP3⟩
      have e : ((lkEnvFullMem envPtr es cap (len + 1#64) tombs' qi tl (ver + 1#64) 0#64 upGen ⋆
          lkEnvSlots es slots') ⋆
          ((MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆ lkHeapObjsMem H2 addrsH3) ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc3 - cap.toNat * 32) ⋆ F3)) =
        ((MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆ lkHeapObjsMem H2 addrsH3) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆
         (lkEnvFullMem envPtr es cap (len + 1#64) tombs' qi tl (ver + 1#64) 0#64 upGen ⋆
          (lkEnvSlots es slots' ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc3 - cap.toNat * 32))) ⋆
         F3) := by ac_rfl
      exact e ▸ t
    refine ⟨regs3, live3, rm3, addrsH3, errBuf3, pad3, es, cap, len + 1#64, tombs', ver + 1#64,
      upGen, qi, tl, slots', entAlloc3, F3, hnd3, hdom3, hwf3, hne, hqi, htl, hsl'.trans hsl,
      fun hz => absurd hz hcap0, fun _ => ⟨hes0, hpow, hclt, haLe3, haFit3⟩,
      by rw [hlenSucc, ← hcnt]; exact hcnt', hpwf', ?_, ?_, ?_, hopsNi3, henvNi3, hdelL3,
      fun _ => hentNi3, fun hc => Bool.noConfusion hc, hmem3'⟩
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
      · subst hjd; dsimp only [slots'] at hneU; rw [List.getElem_set_self] at hneU
        exact absurd (show (1#64 &&& 3#64) = 1#64 from by decide) hneU
      · dsimp only [slots'] at hneU ⊢; rw [List.getElem_set_ne (Ne.symm hjd)] at hneU ⊢
        exact hun3 (slots[j]'hj') (List.getElem_mem hj') hneU


private theorem univEnvAt_addConst_inc_step {rt pool envPtr declPtr : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64} {lkenv : LkEnv} {H : LkHeapMap}
    {ci : LkConstInfo} {m : Mem 64} {Q : Post [i32]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr lkenv false H m)
    (hCi : LiveCInfoIn H declPtr ci) (hFresh : lkenv.find? ci.name = none)
    (hIns : lkEnvInsertCoreSpec (rt, pool, envPtr, declPtr, 0#32, ()) m Q
      (fun _ _ _ _ => False)) :
    lkEnvInsertCoreSpec (rt, pool, envPtr, declPtr, 0#32, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧
        (rc = 0#32 → ∃ H' lkenv',
          LkHeapLeInc H H' ∧
          (∀ eo, H' declPtr = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
          UnivEnvAt rt addrs opsPtr envPtr lkenv' false H' m' ∧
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
    rcases hEnv with ⟨_, _, _, _, _, _, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem0⟩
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
              UnivEnvAt rt addrs opsPtr envPtr lkenv' false H' m' ∧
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
      rcases hbrR with ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, up1, gen1, slots1, R1, hWrap⟩
      dsimp only [lkEnvInsertSlotWrap] at hWrap; rw [ite_eq_left rfl] at hWrap
      have hUp1 : up1 = 0#64 := by
        rcases hEnvR hok0 with ⟨_, _, _, _, _, _, esR, capR, lenR, tombR, verR, upGenR, qiR, tlR,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmemR⟩
        have h2 : ∃ F2,
            (lkEnvFullMem envPtr esR capR lenR tombR qiR tlR verR 0#64 upGenR ⋆ F2) mR :=
          by sep_pick hmemR
        obtain ⟨F2, hf2⟩ := h2
        have hmW := hWrap.2.2.2.2.1
        exact (lkEnvFullMem_det_p (by rwa [sep_assoc] at hmW) hf2).2.2.2.2.2.2.2.1
      subst hUp1
      obtain ⟨R1', hP2'⟩ := univEnvAt_insertPhase2_inc_step (hEnvR hok0) hCi hNm hFresh hWrap
      refine ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, 0#64, gen1, slots1, R1', ?_⟩
      dsimp only [lkEnvInsertSlotWrap]; rw [ite_eq_left rfl]; exact hP2'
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
      rcases hbrR with ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, up1, gen1, slots1, R1, hWrap⟩
      dsimp only [lkEnvInsertSlotWrap] at hWrap; rw [ite_eq_left rfl] at hWrap
      have hUp1 : up1 = 0#64 := by
        rcases hEnvR hok0 with ⟨_, _, _, _, _, _, esR, capR, lenR, tombR, verR, upGenR, qiR, tlR,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmemR⟩
        have h2 : ∃ F2,
            (lkEnvFullMem envPtr esR capR lenR tombR qiR tlR verR 0#64 upGenR ⋆ F2) mR :=
          by sep_pick hmemR
        obtain ⟨F2, hf2⟩ := h2
        have hmW := hWrap.2.2.2.2.1
        exact (lkEnvFullMem_det_p (by rwa [sep_assoc] at hmW) hf2).2.2.2.2.2.2.2.1
      subst hUp1
      obtain ⟨R1', hP2'⟩ := univEnvAt_insertPhase2_inc_step (hEnvR hok0) hCi hNm hFresh hWrap
      refine ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, 0#64, gen1, slots1, R1', ?_⟩
      dsimp only [lkEnvInsertSlotWrap]; rw [ite_eq_left rfl]; exact hP2'
    rw [ite_eq_right hgrow] at hAL
    dsimp only [lkEnvInsertSlotWrap] at hAL; rw [ite_eq_left rfl] at hAL
    obtain ⟨R1', hP2'⟩ := univEnvAt_insertPhase2_inc_step hEnv hCi hNm hFresh hAL
    have hesNe : es ≠ 0#64 := by
      rcases hEnv with ⟨_, _, _, _, _, _, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, _, _, _,
        _, _, _, _, _, _, _, _, hcne0, _, _, _, _, _, _, _, _, _, _, hmem0⟩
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

private theorem univEnvAt_quotAddConstExp_step {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt pool envPtr ciPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr : BitVec 64} {lkenv : LkEnv} {H : LkHeapMap} {ci : LkConstInfo}
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr lkenv false H m)
    (hCi : LiveCInfoIn H ciPtr ci) (hFresh : lkenv.find? ci.name = none)
    (hSpec : lkQuotAddConstExpSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      (rt, pool, envPtr, ciPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotAddConstExpSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      (rt, pool, envPtr, ciPtr, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
        (ok = true → ∃ H' lkenv', LkHeapLeInc H H' ∧
          (∀ eo, H' ciPtr = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
          UnivEnvAt rt addrs opsPtr envPtr lkenv' false H' m' ∧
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

private theorem univEnvAt_markQuotInit_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {lkenv : LkEnv} {H : LkHeapMap} {m : Mem 64} {Q : Post []}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr lkenv false H m)
    (hSpec : lkEnvMarkQuotInitSpec (envPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkEnvMarkQuotInitSpec (envPtr, ()) m
      (fun () m' => Q () m' ∧
        UnivEnvAt rt addrs opsPtr envPtr { lkenv with quotInit := true } false H m')
      (fun _ _ _ _ => False) := by
  rcases hSpec with ⟨oldQi, ver, R, hm, hk⟩
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
  refine ⟨oldQi, ver, Eq mR, hmR, fun m' hm' => ?_⟩
  have hQ' : Q () m' := by
    obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp hm'
    exact hk m' (sep_iff.mpr ⟨ma, mR, hu, hd, ha, hR⟩)
  refine ⟨hQ', ?_⟩
  rcases hEnv with ⟨regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver0, upGen, qi0, tl,
    slots, entAlloc, F, hnd, hdom, hwf, hne, hqi0, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp,
    hun0, hopsNi, henvNi, hdelL, hentNi, _, hmem⟩
  -- Rewrite `envPtr + 32` and `envPtr + 40` cleanly via `sep_eq_replace`!
  let Pout := (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
    cell64 envPtr es ⋆ cell64 (envPtr + 8#64) cap ⋆ cell64 (envPtr + 16#64) len ⋆
    cell64 (envPtr + 24#64) tomb ⋆ cell (t := i32) (envPtr + 36#64) tl ⋆
    cell64 (envPtr + 48#64) 0#64 ⋆ cell64 (envPtr + 56#64) upGen ⋆
    (if cap = 0#64 then emp
     else lkEnvSlots es slots ⋆
          region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32)) ⋆ F
  have h1 : ((cell (t := i32) (envPtr + 32#64) qi0 ⋆ cell64 (envPtr + 40#64) ver0) ⋆ Pout) m := by
    dsimp only [lkEnvFullMem, lkEnvStructMem] at hmem
    have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (((cell64 envPtr es ⋆ cell64 (envPtr + 8#64) cap ⋆ cell64 (envPtr + 16#64) len ⋆
           cell64 (envPtr + 24#64) tomb ⋆ cell (t := i32) (envPtr + 32#64) qi0 ⋆
           cell (t := i32) (envPtr + 36#64) tl) ⋆ cell64 (envPtr + 40#64) ver0 ⋆
          cell64 (envPtr + 48#64) 0#64 ⋆ cell64 (envPtr + 56#64) upGen) ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F) =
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
  have h2' : ((cell (t := i32) (envPtr + 32#64) (oldQi ||| 1#32) ⋆
      cell64 (envPtr + 40#64) (ver + 1#64)) ⋆ Pout) m' := by
    obtain ⟨m1, m2, hu1, hd1, hA1, hB1⟩ := sep_iff.mp h1
    obtain ⟨m1', _, hu2, hd2, hA2, rfl⟩ := sep_iff.mp hmR
    have hSing : ∀ a b, (cell (t := i32) (envPtr + 32#64) oldQi ⋆
        cell64 (envPtr + 40#64) ver) a →
        (cell (t := i32) (envPtr + 32#64) oldQi ⋆ cell64 (envPtr + 40#64) ver) b → a = b := by
      intro a b ha hb
      obtain ⟨a1, a2, hua, _, ha1, ha2⟩ := sep_iff.mp ha
      obtain ⟨b1, b2, hub, _, hb1, hb2⟩ := sep_iff.mp hb
      have he1 : a1 = b1 := ha1.symm.trans hb1
      have he2 : a2 = b2 := ha2.symm.trans hb2
      rw [← hua, ← hub, he1, he2]
    have hEq1 : m1 = m1' := hSing m1 m1' hA1 hA2
    subst hEq1
    have hEq2 : m2 = mR := by
      apply Std.ExtHashMap.ext_getElem?; intro k
      by_cases hk : k ∈ m1
      · have h2n : m2[k]? = none := Std.ExtHashMap.getElem?_eq_none fun h =>
          (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
            (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk, h⟩)
        have hRn : mR[k]? = none := Std.ExtHashMap.getElem?_eq_none fun h =>
          (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd2 k)
            (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk, h⟩)
        rw [h2n, hRn]
      · have h1n : m1[k]? = none := Std.ExtHashMap.getElem?_eq_none hk
        have e1 : m[k]? = m2[k]? := by
          rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, h1n]
          cases m2[k]? <;> rfl
        have e2 : m[k]? = mR[k]? := by
          rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, h1n]
          cases mR[k]? <;> rfl
        exact e1.symm.trans e2
    subst hEq2
    obtain ⟨mA', _, hu', hd', hA', rfl⟩ := sep_iff.mp hm'
    exact sep_iff.mpr ⟨mA', m2, hu', hd', hA', hB1⟩
  have hmem' : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      (lkEnvFullMem envPtr es cap len tomb (oldQi ||| 1#32) tl (ver + 1#64) 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (entAlloc - cap.toNat * 32))) ⋆ F) m' := by
    dsimp only [lkEnvFullMem, lkEnvStructMem]
    have e : ((cell (t := i32) (envPtr + 32#64) (oldQi ||| 1#32) ⋆
        cell64 (envPtr + 40#64) (ver + 1#64)) ⋆ Pout) =
      ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       (((cell64 envPtr es ⋆ cell64 (envPtr + 8#64) cap ⋆ cell64 (envPtr + 16#64) len ⋆
          cell64 (envPtr + 24#64) tomb ⋆ cell (t := i32) (envPtr + 32#64) (oldQi ||| 1#32) ⋆
          cell (t := i32) (envPtr + 36#64) tl) ⋆ cell64 (envPtr + 40#64) (ver + 1#64) ⋆
         cell64 (envPtr + 48#64) 0#64 ⋆ cell64 (envPtr + 56#64) upGen) ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (entAlloc - cap.toNat * 32))) ⋆ F) := by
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
  exact ⟨regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver + 1#64, upGen,
    oldQi ||| 1#32, tl, slots, entAlloc, F, hnd, hdom, hwf, hne, hQiT, htl, hsl, hc0, hcne, hcnt,
    hpwf, hsnd, hcmp, hun0, hopsNi, henvNi, hdelL, hentNi, fun hc => Bool.noConfusion hc, hmem'⟩

private theorem univEnvAt_isEntryClean_step {pool envPtr nm : BitVec 64} {m : Mem 64}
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

private theorem univEnvAt_setEntryClean_false_step {rt pool envPtr nm : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64} {lkenv : LkEnv} {H : LkHeapMap}
    {m : Mem 64} {Q : Post [i32]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr lkenv false H m)
    (hSet : lkEnvSetEntryCleanSpec (pool, envPtr, nm, ()) m Q (fun _ _ _ _ => False)) :
    lkEnvSetEntryCleanSpec (pool, envPtr, nm, ()) m
      (fun r m' => Q r m' ∧ UnivEnvAt rt addrs opsPtr envPtr lkenv false H m')
      (fun _ _ _ _ => False) := by
  have hCore : univAddDeclDenEnvCore rt addrs opsPtr (Eq H) false m envPtr lkenv :=
    univEnvAt_iff_denEnvCore_false.mpr ⟨H, rfl, hEnv⟩
  have hStep := univAddDeclDen_setEntryCleanCore_step hCore hSet
  refine lkEnvSetEntryCleanSpec_mono _ _ _ _ _ _ hStep fun r m' ⟨hq, hc'⟩ =>
    ⟨hq, let ⟨H', hEq, hE'⟩ := univEnvAt_iff_denEnvCore_false.mp hc'; hEq ▸ hE'⟩

private theorem univEnvAt_markQuotClean4_step {rt pool envPtr n1 n2 n3 n4 : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64} {lkenv : LkEnv} {H : LkHeapMap}
    {m : Mem 64} {Q : Post []}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr lkenv false H m)
    (hSpec : lkEnvMarkQuotClean4Spec (pool, envPtr, n1, n2, n3, n4, ()) m Q
      (fun _ _ _ _ => False)) :
    lkEnvMarkQuotClean4Spec (pool, envPtr, n1, n2, n3, n4, ()) m
      (fun () m' => Q () m' ∧ UnivEnvAt rt addrs opsPtr envPtr lkenv false H m')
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

private theorem univEnvAt_decList_nonLast_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {lkenv : LkEnv} {eqQ : Bool} :
    ∀ {os : List (BitVec 64)} {H : LkHeapMap} {m : Mem 64} {Q : Post []},
      os.Nodup →
      (∀ x ∈ os, ∃ eo, H x = some eo ∧ lkRcIsLastRef eo.hdr.rc = false) →
      UnivEnvAt rt addrs opsPtr envPtr lkenv eqQ H m →
      lkDecList rt os Q m →
      lkDecList rt os
        (fun () m' => Q () m' ∧ ∃ H', LkHeapLeSticky H H' ∧
          UnivEnvAt rt addrs opsPtr envPtr lkenv eqQ H' m') m
  | [], H, _, _, _, _, hEnv, hQ => ⟨hQ, H, LkHeapLeSticky.refl H, hEnv⟩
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

private theorem univEnvAt_quotRbUnwind0_step {rt pool envPtr : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64} {lkenv : LkEnv} {eqQ : Bool}
    {os : List (BitVec 64)} {H : LkHeapMap} {m : Mem 64} {Q : Post []}
    (hnd : os.Nodup)
    (hall : ∀ x ∈ os, ∃ eo, H x = some eo ∧ lkRcIsLastRef eo.hdr.rc = false)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr lkenv eqQ H m)
    (hRb : lkQuotRbUnwind rt pool envPtr 0#64 0#64 0#64 os Q m) :
    lkQuotRbUnwind rt pool envPtr 0#64 0#64 0#64 os
      (fun () m' => Q () m' ∧ ∃ H', LkHeapLeSticky H H' ∧
        UnivEnvAt rt addrs opsPtr envPtr lkenv eqQ H' m') m := by
  dsimp only [lkQuotRbUnwind, lkCps, lkEnvEraseSpec] at hRb ⊢
  rw [ite_eq_left (Or.inr rfl)] at hRb ⊢
  rw [ite_eq_left (Or.inr rfl)] at hRb ⊢
  rw [ite_eq_left (Or.inr rfl)] at hRb ⊢
  exact univEnvAt_decList_nonLast_step hnd hall hEnv hRb

/-! ## 4. Main `QuotHeapFaithful` Theorem on `univAddDeclDen` -/

private theorem lkQuotMkNameExpSpec_mono_q : SpecMono lkQuotMkNameExpSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkQuotMkNameSpec_mono_q h fun ⟨nm, ⟨⟩⟩ m' h1 => by
    dsimp only at h1 ⊢; by_cases hz : nm = 0#64
    · rw [ite_eq_left hz] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hz] at h1 ⊢; exact hi _ _ h1

private theorem lkQuotCheckFreshSpec_mono_q : SpecMono lkQuotCheckFreshSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkEnvContainsSpec_mono h fun ⟨c, ⟨⟩⟩ m' h1 => by
    dsimp only at h1 ⊢; by_cases hc : c ≠ 0#32
    · rw [ite_eq_left hc] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hc] at h1 ⊢; exact hi _ _ h1

private theorem lkQuotMkLpsUVSpec_mono_q : SpecMono lkQuotMkLpsUVSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkIncSpec_mono h fun _ _ h1 =>
    lkCps_mono lkListConsSpec_mono_q h1 fun ⟨tl, ⟨⟩⟩ m' h2 => by
      dsimp only at h2 ⊢; by_cases ht : tl = 0#64
      · rw [ite_eq_left ht] at h2 ⊢; exact hi _ _ h2
      · rw [ite_eq_right ht] at h2 ⊢
        exact lkCps_mono lkIncSpec_mono h2 fun _ _ h3 => lkCps_mono lkListConsSpec_mono_q h3 hi

private theorem lkQuotMkTypeSpec_mono_q : SpecMono lkQuotMkTypeSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkLevelMkOneSpec_mono_q h fun ⟨one, ⟨⟩⟩ _ h1 => by
    dsimp only at h1 ⊢; by_cases h0 : one = 0#64
    · rw [ite_eq_left h0] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right h0] at h1 ⊢
      refine lkCps_mono lkIncSpec_mono h1 fun _ _ h2 =>
        lkCps_mono lkLevelMkMaxRawSpec_mono_q h2 fun ⟨mx, ⟨⟩⟩ _ h3 => ?_
      dsimp only at h3 ⊢; by_cases hm : mx = 0#64
      · rw [ite_eq_left hm] at h3 ⊢; exact hi _ _ h3
      · rw [ite_eq_right hm] at h3 ⊢
        exact lkCps_mono lkExprMkSortSpec_mono_q h3 fun _ _ h4 =>
          lkCps_mono lkQuotMkRelTySpec_mono_q h4 fun _ _ h5 =>
            lkCps_mono lkQuotMkForallSpec_mono_q h5 fun _ _ h6 =>
              lkCps_mono lkIncSpec_mono h6 fun _ _ h7 =>
                lkCps_mono lkExprMkSortSpec_mono_q h7 fun _ _ h8 =>
                  lkCps_mono lkQuotMkForallSpec_mono_q h8 hi

private theorem lkQuotMkMkTypeSpec_mono_q : SpecMono lkQuotMkMkTypeSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkQuotMkConst1Spec_mono_q h fun _ _ h1 =>
    lkCps_mono lkExprMkBVarSpec_mono_q h1 fun _ _ h2 =>
      lkCps_mono lkExprMkBVarSpec_mono_q h2 fun _ _ h3 =>
        lkCps_mono lkQuotMkApp2Spec_mono_q h3 fun _ _ h4 =>
          lkCps_mono lkExprMkBVarSpec_mono_q h4 fun _ _ h5 =>
            lkCps_mono lkQuotMkForallSpec_mono_q h5 fun _ _ h6 =>
              lkCps_mono lkQuotMkRelTySpec_mono_q h6 fun _ _ h7 =>
                lkCps_mono lkQuotMkForallSpec_mono_q h7 fun _ _ h8 =>
                  lkCps_mono lkIncSpec_mono h8 fun _ _ h9 =>
                    lkCps_mono lkExprMkSortSpec_mono_q h9 fun _ _ h10 =>
                      lkCps_mono lkQuotMkForallSpec_mono_q h10 hi

private theorem lkQuotMkLiftTypeSpec_mono_q : SpecMono lkQuotMkLiftTypeSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkQuotMkConst1Spec_mono_q h fun _ _ h1 =>
    lkCps_mono lkExprMkBVarSpec_mono_q h1 fun _ _ h2 =>
      lkCps_mono lkExprMkBVarSpec_mono_q h2 fun _ _ h3 =>
        lkCps_mono lkQuotMkApp2Spec_mono_q h3 fun _ _ h4 =>
          lkCps_mono lkExprMkBVarSpec_mono_q h4 fun _ _ h5 =>
            lkCps_mono lkQuotMkForallSpec_mono_q h5 fun _ _ h6 =>
              lkCps_mono lkQuotMkLiftSanitySpec_mono_q h6 fun _ _ h7 =>
                lkCps_mono lkQuotMkForallSpec_mono_q h7 fun _ _ h8 =>
                  lkCps_mono lkExprMkBVarSpec_mono_q h8 fun _ _ h9 =>
                    lkCps_mono lkExprMkBVarSpec_mono_q h9 fun _ _ h10 =>
                      lkCps_mono lkQuotMkForallSpec_mono_q h10 fun _ _ h11 =>
                        lkCps_mono lkQuotMkForallSpec_mono_q h11 fun _ _ h12 =>
                          lkCps_mono lkIncSpec_mono h12 fun _ _ h13 =>
                            lkCps_mono lkExprMkSortSpec_mono_q h13 fun _ _ h14 =>
                              lkCps_mono lkQuotMkForallSpec_mono_q h14 fun _ _ h15 =>
                                lkCps_mono lkQuotMkRelTySpec_mono_q h15 fun _ _ h16 =>
                                  lkCps_mono lkQuotMkForallSpec_mono_q h16 fun _ _ h17 =>
                                    lkCps_mono lkIncSpec_mono h17 fun _ _ h18 =>
                                      lkCps_mono lkExprMkSortSpec_mono_q h18 fun _ _ h19 =>
                                        lkCps_mono lkQuotMkForallSpec_mono_q h19 hi

private theorem lkQuotMkIndTypeSpec_mono_q : SpecMono lkQuotMkIndTypeSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkExprMkBVarSpec_mono_q h fun _ _ h1 =>
    lkCps_mono lkExprMkBVarSpec_mono_q h1 fun _ _ h2 =>
      lkCps_mono lkQuotMkAppSpec_mono_q h2 fun _ _ h3 =>
        lkCps_mono lkQuotMkConst1Spec_mono_q h3 fun _ _ h4 =>
          lkCps_mono lkExprMkBVarSpec_mono_q h4 fun _ _ h5 =>
            lkCps_mono lkExprMkBVarSpec_mono_q h5 fun _ _ h6 =>
              lkCps_mono lkQuotMkApp2Spec_mono_q h6 fun _ _ h7 =>
                lkCps_mono lkQuotMkForallSpec_mono_q h7 fun _ _ h8 =>
                  lkCps_mono lkQuotMkConst1Spec_mono_q h8 fun _ _ h9 =>
                    lkCps_mono lkExprMkBVarSpec_mono_q h9 fun _ _ h10 =>
                      lkCps_mono lkExprMkBVarSpec_mono_q h10 fun _ _ h11 =>
                        lkCps_mono lkExprMkBVarSpec_mono_q h11 fun _ _ h12 =>
                          lkCps_mono lkQuotMkApp3Spec_mono_q h12 fun _ _ h13 =>
                            lkCps_mono lkExprMkBVarSpec_mono_q h13 fun _ _ h14 =>
                              lkCps_mono lkQuotMkAppSpec_mono_q h14 fun _ _ h15 =>
                                lkCps_mono lkExprMkBVarSpec_mono_q h15 fun _ _ h16 =>
                                  lkCps_mono lkQuotMkForallSpec_mono_q h16 fun _ _ h17 =>
                                    lkCps_mono lkQuotMkForallSpec_mono_q h17 fun _ _ h18 =>
                                      lkCps_mono lkQuotMkConst1Spec_mono_q h18 fun _ _ h19 =>
                                        lkCps_mono lkExprMkBVarSpec_mono_q h19 fun _ _ h20 =>
                                          lkCps_mono lkExprMkBVarSpec_mono_q h20 fun _ _ h21 =>
                                            lkCps_mono lkQuotMkApp2Spec_mono_q h21 fun _ _ h22 =>
                                              lkCps_mono lkExprMkSortSpec_mono_q h22 fun _ _ h23 =>
    lkCps_mono lkQuotMkForallSpec_mono_q h23 fun _ _ h24 =>
    lkCps_mono lkQuotMkForallSpec_mono_q h24 fun _ _ h25 =>
    lkCps_mono lkQuotMkRelTySpec_mono_q h25 fun _ _ h26 =>
    lkCps_mono lkQuotMkForallSpec_mono_q h26 fun _ _ h27 =>
    lkCps_mono lkIncSpec_mono h27 fun _ _ h28 =>
    lkCps_mono lkExprMkSortSpec_mono_q h28 fun _ _ h29 =>
    lkCps_mono lkQuotMkForallSpec_mono_q h29 hi

private theorem lkQuotMkCinfoExpSpec_mono_q : SpecMono lkQuotMkCinfoExpSpec := by
  rintro ⟨rt, nm, lps, ty, kind, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkQuotMkCinfoExpSpec, lkQuotMkCinfoSpec, lkCvalMkSpec, lkQuotValMkSpec,
    lkWrap1Spec, lkCps] at h ⊢
  by_cases ht : ty = 0#64
  · rw [ite_eq_left ht] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right ht] at h ⊢
    refine lkCps_mono lkIncSpec_mono h fun _ _ h1 =>
      lkCps_mono lkIncSpec_mono h1 fun _ _ h2 => by
        dsimp only [lkCps, lkCvalMkSpec] at h2 ⊢
        refine lkMkCtorSpecCore_mono h2 fun ⟨cv, ⟨⟩⟩ _ h3 => ?_
        dsimp only at h3 ⊢; by_cases hcv : cv = 0#64
        · rw [ite_eq_left hcv] at h3 ⊢; exact hi _ _ h3
        · rw [ite_eq_right hcv] at h3 ⊢
          refine lkMkCtorSpecCore_mono h3 fun ⟨qv, ⟨⟩⟩ _ h4 => ?_
          dsimp only at h4 ⊢; by_cases hqv : qv = 0#64
          · rw [ite_eq_left hqv] at h4 ⊢; exact hi _ _ h4
          · rw [ite_eq_right hqv] at h4 ⊢
            exact lkMkCtorSpecCore_mono h4 fun ⟨ci, ⟨⟩⟩ _ h5 => by
              dsimp only at h5 ⊢; by_cases hci : ci = 0#64
              · rw [ite_eq_left hci] at h5 ⊢; exact hi _ _ h5
              · rw [ite_eq_right hci] at h5 ⊢; exact hi _ _ h5

private theorem lkQuotAddConstExpSpec_mono_q {S_add : Spec [i64, i64, i64, i64] [i32]}
    (hM : SpecMono S_add) : SpecMono (lkQuotAddConstExpSpec S_add) :=
  fun _ _ _ _ _ _ h hi => lkCps_mono hM h fun ⟨rc, ⟨⟩⟩ m' h1 => by
    dsimp only at h1 ⊢; by_cases hr : rc ≠ 0#32
    · rw [ite_eq_left hr] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hr] at h1 ⊢; exact hi _ _ h1

private theorem lkEnvMarkQuotInitSpec_mono_q : SpecMono lkEnvMarkQuotInitSpec :=
  fun _ _ _ _ _ _ ⟨o, v, R, hm, hk⟩ hi => ⟨o, v, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩

private theorem lkQuotRbUnwind_mono_q {rt pool env n2 n1 n0 : BitVec 64} {os : List (BitVec 64)}
    {m : Mem 64} {Q1 Q2 : Post []} (h : lkQuotRbUnwind rt pool env n2 n1 n0 os Q1 m)
    (hi : ∀ m', Q1 () m' → Q2 () m') : lkQuotRbUnwind rt pool env n2 n1 n0 os Q2 m := by
  have hEM : SpecMono lkEnvEraseSpec := by
    rintro ⟨rt_, pool_, env_, nm_, ⟨⟩⟩ m0 Q1_ Q2_ _ _ h_ hi_
    dsimp only [lkEnvEraseSpec] at h_ ⊢
    by_cases hb : env_ = 0#64 ∨ nm_ = 0#64
    · rw [ite_eq_left hb] at h_ ⊢; exact hi_ _ _ h_
    rw [ite_eq_right hb] at h_ ⊢
    rcases h_ with ⟨es, cap, len, tombs, qi, tl, ver, up, gen, R, hbr⟩
    refine ⟨es, cap, len, tombs, qi, tl, ver, up, gen, R, ?_⟩
    by_cases hc : cap = 0#64 ∨ es = 0#64
    · rw [ite_eq_left hc] at hbr ⊢; exact ⟨hbr.1, hi_ _ _ hbr.2⟩
    rw [ite_eq_right hc] at hbr ⊢
    rcases hbr with ⟨slots, kns, qnm, hpow, hclt, hsl, hms, hqn, hme, hres⟩
    refine ⟨slots, kns, qnm, hpow, hclt, hsl, hms, hqn, hme, ?_⟩
    cases hfs : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64))
        cap.toNat with
    | none => rw [hfs] at hres; exact hi_ _ _ hres
    | some j =>
      rw [hfs] at hres; dsimp only at hres ⊢; intro m1 hm1
      exact lkDecCoreSpec_mono _ _ _ _ _ _ (hres m1 hm1) fun _ _ h2 =>
        lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ _ hq => hi_ _ _ hq
  exact lkCps_mono hEM h fun _ _ h1 => lkCps_mono hEM h1 fun _ _ h2 =>
    lkCps_mono hEM h2 fun _ _ h3 => lkDecList_mono rt os h3 hi

private theorem lkLeanCheckEqTypeSpec_mono_q {S_eqv : Spec [i64, i64, i64, i64] [i32]}
    {S_find : Spec [i64, i64, i64, i64] [i64]} (hEqv : SpecMono S_eqv) (hFind : SpecMono S_find) :
    SpecMono (lkLeanCheckEqTypeSpec S_eqv S_find) := by
  rintro ⟨rt, pool, env, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkLeanCheckEqTypeSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢
  refine lkCps_mono lkQuotMkNameExpSpec_mono_q h fun ⟨ok, nmEq, err, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢; by_cases hok : (!ok) = true
  · rw [ite_eq_left hok] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hok] at h1 ⊢
  refine lkCps_mono hFind h1 fun ⟨eqInfo, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢; by_cases he0 : eqInfo = 0#64
  · rw [ite_eq_left he0] at h2 ⊢; exact lkDecList_mono rt _ h2 fun _ hq => hi _ _ hq
  rw [ite_eq_right he0] at h2 ⊢
  have hIK : SpecMono (lkCinfoIsKindSpec 5#32) := by
    rintro ⟨p, ⟨⟩⟩ m0 Q1_ Q2_ _ _ h_ hi_
    dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec, lkObjTagSpec] at h_ ⊢
    by_cases hs : isTaggedScalar p = true
    · rw [ite_eq_left hs] at h_ ⊢; exact hi_ _ _ h_
    · rw [ite_eq_right hs] at h_ ⊢; rcases h_ with ⟨hd, R, hm, hq⟩; exact ⟨hd, R, hm, hi_ _ _ hq⟩
  have hCV : ∀ idx, SpecMono (lkCinfoCValFieldSpec idx) := fun _ _ _ _ _ _ _ ⟨a, b, c, R1, R2, R3,
    h1_, h2_, h3_, hq⟩ hi_ => ⟨a, b, c, R1, R2, R3, h1_, h2_, h3_, hi_ _ _ hq⟩
  have hFG : ∀ idx, SpecMono (lkFieldGetSpec idx) := fun _ _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi_ =>
    ⟨v, R, hm, hi_ _ _ hq⟩
  have hExp1 : SpecMono lkQuotMkExpectedEqTypeSpec := fun _ _ _ _ _ _ h_ hi_ =>
    lkCps_mono lkIncSpec_mono h_ fun _ _ ha =>
      lkCps_mono (fun _ _ _ _ _ _ ⟨nh, r, l, rm, R, hA, hm_, hO, hK⟩ hj =>
        ⟨nh, r, l, rm, R, hA, hm_, fun m_ ho hm_ => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m_ ho hm_)
          fun _ _ hq => hj _ _ hq, fun _ _ hp => hj _ _ (hK _ _ hp)⟩) ha fun ⟨u, ⟨⟩⟩ _ hb => by
        dsimp only at hb ⊢; by_cases hu : u = 0#64
        · rw [ite_eq_left hu] at hb ⊢; exact hi_ _ _ hb
        · rw [ite_eq_right hu] at hb ⊢
          exact lkCps_mono lkExprMkSortSpec_mono_q hb fun _ _ hc =>
            lkCps_mono lkQuotMkRelTySpec_mono_q hc fun _ _ hd =>
              lkCps_mono lkQuotMkForallSpec_mono_q hd hi_
  have hExp2 : SpecMono lkQuotMkExpectedEqReflTypeSpec := fun _ _ _ _ _ _ h_ hi_ =>
    lkCps_mono lkIncSpec_mono h_ fun _ _ ha =>
      lkCps_mono (fun _ _ _ _ _ _ ⟨nh, r, l, rm, R, hA, hm_, hO, hK⟩ hj =>
        ⟨nh, r, l, rm, R, hA, hm_, fun m_ ho hm_ => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m_ ho hm_)
          fun _ _ hq => hj _ _ hq, fun _ _ hp => hj _ _ (hK _ _ hp)⟩) ha fun ⟨u, ⟨⟩⟩ _ hb => by
        dsimp only at hb ⊢; by_cases hu : u = 0#64
        · rw [ite_eq_left hu] at hb ⊢; exact hi_ _ _ hb
        · rw [ite_eq_right hu] at hb ⊢
          exact lkCps_mono lkQuotMkConst1Spec_mono_q hb fun _ _ hc =>
            lkCps_mono lkExprMkBVarSpec_mono_q hc fun _ _ hd =>
              lkCps_mono lkExprMkBVarSpec_mono_q hd fun _ _ he =>
                lkCps_mono lkExprMkBVarSpec_mono_q he fun _ _ hf =>
                  lkCps_mono lkQuotMkApp3Spec_mono_q hf fun _ _ hg =>
                    lkCps_mono lkExprMkBVarSpec_mono_q hg fun _ _ hh =>
                      lkCps_mono lkQuotMkForallSpec_mono_q hh fun _ _ hj =>
                        lkCps_mono lkExprMkSortSpec_mono_q hj fun _ _ hk =>
                          lkCps_mono lkQuotMkForallSpec_mono_q hk hi_
  refine lkCps_mono hIK h2 fun ⟨isInd, ⟨⟩⟩ m3 h3 => ?_
  dsimp only at h3 ⊢; by_cases hi0 : isInd = 0#32
  · rw [ite_eq_left hi0] at h3 ⊢; exact lkDecList_mono rt _ h3 fun _ hq => hi _ _ hq
  rw [ite_eq_right hi0] at h3 ⊢
  refine lkCps_mono (hCV 1) h3 fun ⟨eqLps, ⟨⟩⟩ _ h4 =>
    lkCps_mono lkListLengthSpec_mono h4 fun ⟨nLps, ⟨⟩⟩ m4 h5 => ?_
  dsimp only at h5 ⊢; by_cases hn1 : nLps ≠ 1#64
  · rw [ite_eq_left hn1] at h5 ⊢; exact lkDecList_mono rt _ h5 fun _ hq => hi _ _ hq
  rw [ite_eq_right hn1] at h5 ⊢
  refine lkCps_mono (hFG 0) h5 fun ⟨eqVal, ⟨⟩⟩ _ h6 =>
    lkCps_mono (hFG 4) h6 fun ⟨eqCtors, ⟨⟩⟩ _ h7 =>
      lkCps_mono lkListLengthSpec_mono h7 fun ⟨nCt, ⟨⟩⟩ m5 h8 => ?_
  dsimp only at h8 ⊢; by_cases hnc : nCt ≠ 1#64
  · rw [ite_eq_left hnc] at h8 ⊢; exact lkDecList_mono rt _ h8 fun _ hq => hi _ _ hq
  rw [ite_eq_right hnc] at h8 ⊢
  refine lkCps_mono lkListHeadSpec_mono h8 fun ⟨uEq, ⟨⟩⟩ _ h9 =>
    lkCps_mono hExp1 h9 fun ⟨expEq, ⟨⟩⟩ m6 h10 => ?_
  dsimp only at h10 ⊢; by_cases hex0 : expEq = 0#64
  · rw [ite_eq_left hex0] at h10 ⊢; exact lkDecList_mono rt _ h10 fun _ hq => hi _ _ hq
  rw [ite_eq_right hex0] at h10 ⊢
  refine lkCps_mono (hCV 2) h10 fun ⟨eqTy, ⟨⟩⟩ _ h11 =>
    lkCps_mono hEqv h11 fun ⟨eq1, ⟨⟩⟩ m7 h12 => ?_
  dsimp only at h12 ⊢; by_cases h1_2 : eq1 = 2#32
  · rw [ite_eq_left h1_2] at h12 ⊢; exact lkDecList_mono rt _ h12 fun _ hq => hi _ _ hq
  rw [ite_eq_right h1_2] at h12 ⊢; by_cases h1_1 : eq1 ≠ 1#32
  · rw [ite_eq_left h1_1] at h12 ⊢; exact lkDecList_mono rt _ h12 fun _ hq => hi _ _ hq
  rw [ite_eq_right h1_1] at h12 ⊢
  refine lkDecList_mono rt [expEq] h12 fun _ h13 =>
    lkCps_mono lkListHeadSpec_mono h13 fun ⟨reflNm, ⟨⟩⟩ _ h14 =>
      lkCps_mono hFind h14 fun ⟨rInfo, ⟨⟩⟩ m8 h15 => ?_
  dsimp only at h15 ⊢; by_cases hr0 : rInfo = 0#64
  · rw [ite_eq_left hr0] at h15 ⊢; exact lkDecList_mono rt _ h15 fun _ hq => hi _ _ hq
  rw [ite_eq_right hr0] at h15 ⊢
  refine lkCps_mono (hCV 1) h15 fun ⟨rLps, ⟨⟩⟩ _ h16 =>
    lkCps_mono lkListLengthSpec_mono h16 fun ⟨nRL, ⟨⟩⟩ m9 h17 => ?_
  dsimp only at h17 ⊢; by_cases hnr : nRL ≠ 1#64
  · rw [ite_eq_left hnr] at h17 ⊢; exact lkDecList_mono rt _ h17 fun _ hq => hi _ _ hq
  rw [ite_eq_right hnr] at h17 ⊢
  refine lkCps_mono lkListHeadSpec_mono h17 fun ⟨uRefl, ⟨⟩⟩ _ h18 =>
    lkCps_mono hExp2 h18 fun ⟨expR, ⟨⟩⟩ m10 h19 => ?_
  dsimp only at h19 ⊢; by_cases her0 : expR = 0#64
  · rw [ite_eq_left her0] at h19 ⊢; exact lkDecList_mono rt _ h19 fun _ hq => hi _ _ hq
  rw [ite_eq_right her0] at h19 ⊢
  refine lkCps_mono (hCV 2) h19 fun ⟨rTy, ⟨⟩⟩ _ h20 =>
    lkCps_mono hEqv h20 fun ⟨eq2, ⟨⟩⟩ m11 h21 => ?_
  dsimp only at h21 ⊢; by_cases h2_2 : eq2 = 2#32
  · rw [ite_eq_left h2_2] at h21 ⊢; exact lkDecList_mono rt _ h21 fun _ hq => hi _ _ hq
  rw [ite_eq_right h2_2] at h21 ⊢; by_cases h2_1 : eq2 ≠ 1#32
  · rw [ite_eq_left h2_1] at h21 ⊢; exact lkDecList_mono rt _ h21 fun _ hq => hi _ _ hq
  rw [ite_eq_right h2_1] at h21 ⊢
  exact lkDecList_mono rt _ h21 fun _ hq => hi _ _ hq

private theorem quot_str_name_eqs :
    LkName.str .anonymous (lkQuotPackedBytes (0x00040004746F7551#64 >>> 48).toNat
      (0x00040004746F7551#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "Quot" ∧
    LkName.str (lkStrName1 "Quot") (lkQuotPackedBytes (0x0002000200006B6D#64 >>> 48).toNat
      (0x0002000200006B6D#64 &&& 0xFFFFFFFF#64)) = lkStrName2 "Quot" "mk" ∧
    LkName.str (lkStrName1 "Quot") (lkQuotPackedBytes (0x000400047466696C#64 >>> 48).toNat
      (0x000400047466696C#64 &&& 0xFFFFFFFF#64)) = lkStrName2 "Quot" "lift" ∧
    LkName.str (lkStrName1 "Quot") (lkQuotPackedBytes (0x0003000300646E69#64 >>> 48).toNat
      (0x0003000300646E69#64 &&& 0xFFFFFFFF#64)) = lkStrName2 "Quot" "ind" ∧
    LkName.str .anonymous (lkQuotPackedBytes (0x0002000200007145#64 >>> 48).toNat
      (0x0002000200007145#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "Eq" ∧
    LkName.str .anonymous (lkQuotPackedBytes (0x0001000100000075#64 >>> 48).toNat
      (0x0001000100000075#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "u" ∧
    LkName.str .anonymous (lkQuotPackedBytes (0x0001000100000076#64 >>> 48).toNat
      (0x0001000100000076#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "v" := by
  unfold lkStrName2 lkStrName1
  exact ⟨congrArg _ (packed_bytes_toUTF8 _ _ rfl), congrArg _ (packed_bytes_toUTF8 _ _ rfl),
    congrArg _ (packed_bytes_toUTF8 _ _ rfl), congrArg _ (packed_bytes_toUTF8 _ _ rfl),
    congrArg _ (packed_bytes_toUTF8 _ _ rfl), congrArg _ (packed_bytes_toUTF8 _ _ rfl),
    congrArg _ (packed_bytes_toUTF8 _ _ rfl)⟩

private theorem quot_names_ne :
    lkStrName1 "Quot" ≠ lkStrName2 "Quot" "mk" ∧
    lkStrName1 "Quot" ≠ lkStrName2 "Quot" "lift" ∧
    lkStrName1 "Quot" ≠ lkStrName2 "Quot" "ind" ∧
    lkStrName2 "Quot" "mk" ≠ lkStrName2 "Quot" "lift" ∧
    lkStrName2 "Quot" "mk" ≠ lkStrName2 "Quot" "ind" ∧
    lkStrName2 "Quot" "lift" ≠ lkStrName2 "Quot" "ind" := by
  have h1 : ∀ a b c : String, lkStrName1 c ≠ lkStrName2 a b := fun a b c he => by
    unfold lkStrName1 lkStrName2 at he; injection he with hp _; cases hp
  have hmk : "mk".toUTF8.toList =
      lkQuotPackedBytes (0x0002000200006B6D#64 >>> 48).toNat
        (0x0002000200006B6D#64 &&& 0xFFFFFFFF#64) :=
    (packed_bytes_toUTF8 0x0002000200006B6D#64 "mk" rfl).symm
  have hlift : "lift".toUTF8.toList =
      lkQuotPackedBytes (0x000400047466696C#64 >>> 48).toNat
        (0x000400047466696C#64 &&& 0xFFFFFFFF#64) :=
    (packed_bytes_toUTF8 0x000400047466696C#64 "lift" rfl).symm
  have hind : "ind".toUTF8.toList =
      lkQuotPackedBytes (0x0003000300646E69#64 >>> 48).toNat
        (0x0003000300646E69#64 &&& 0xFFFFFFFF#64) :=
    (packed_bytes_toUTF8 0x0003000300646E69#64 "ind" rfl).symm
  refine ⟨h1 _ _ _, h1 _ _ _, h1 _ _ _, fun he => ?_, fun he => ?_, fun he => ?_⟩
  · unfold lkStrName2 at he; injection he with _ hs; rw [hmk, hlift] at hs
    exact absurd hs (by decide)
  · unfold lkStrName2 at he; injection he with _ hs; rw [hmk, hind] at hs
    exact absurd hs (by decide)
  · unfold lkStrName2 at he; injection he with _ hs; rw [hlift, hind] at hs
    exact absurd hs (by decide)

private theorem lkEnvAddQuot_phase2 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr : BitVec 64} {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64}
    {pinned : LkHeapMap → Prop} {lkenv : LkEnv}
    {nmQ nmMk nmL nmI nmEq nmU nmV lvlU lvlV lpsU lpsUV : BitVec 64}
    {H0 H14 : LkHeapMap} {m14 : Mem 64} {Q : Post [i32]}
    (hMono : StickyMonoPred pinned) (hPin0 : pinned H0) (hLe0_14 : LkHeapLeSticky H0 H14)
    (hqif : lkenv.quotInit = false) (hChkPure : lkQuotCheckEqTypePure lkenv = true)
    (hFrQ : lkenv.contains (lkStrName1 "Quot") = false)
    (hFrMk : lkenv.contains (lkStrName2 "Quot" "mk") = false)
    (hFrL : lkenv.contains (lkStrName2 "Quot" "lift") = false)
    (hFrI : lkenv.contains (lkStrName2 "Quot" "ind") = false)
    (hNd14 : ([lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ] :
      List (BitVec 64)).Nodup)
    (hIn14 : ∀ x ∈ ([lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ] :
      List (BitVec 64)), ∃ o, H14 x = some o)
    (hNL_V14 : ∃ o, H14 nmV = some o ∧ lkRcIsLastRef o.hdr.rc = false)
    (hNL_U14 : ∃ o, H14 nmU = some o ∧ lkRcIsLastRef o.hdr.rc = false)
    (hNL_Q14 : ∃ o, H14 nmQ = some o ∧ lkRcIsLastRef o.hdr.rc = false)
    (hLvU14 : LiveLevelIn H14 lvlU (.param (lkStrName1 "u")))
    (hLvV14 : LiveLevelIn H14 lvlV (.param (lkStrName1 "v")))
    (hLpsU14 : LiveLpsIn H14 lpsU [lkStrName1 "u"])
    (hLpsUV14 : LiveLpsIn H14 lpsUV [lkStrName1 "u", lkStrName1 "v"])
    (hNmQ14 : LiveNameIn H14 nmQ (lkStrName1 "Quot"))
    (hNmMk14 : LiveNameIn H14 nmMk (lkStrName2 "Quot" "mk"))
    (hNmL14 : LiveNameIn H14 nmL (lkStrName2 "Quot" "lift"))
    (hNmI14 : LiveNameIn H14 nmI (lkStrName2 "Quot" "ind"))
    (hNmEq14 : LiveNameIn H14 nmEq (lkStrName1 "Eq"))
    (hE14 : UnivEnvAt rt addrs opsPtr envPtr lkenv false H14 m14)
    (h18 :
      let pre11 := [lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ]
      let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
        lkDecList rt os (fun () m'' => Q (e, ()) m'') m'
      let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32)
          (m' : Mem 64) : Prop :=
        lkQuotRbUnwind rt pool envPtr n2 n1 n0 os (fun () m'' => Q (e, ()) m'') m'
      let addS := lkQuotAddConstExpSpec
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      lkCps lkQuotMkTypeSpec (rt, lvlU, ()) (fun (tQ, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ()) (decErr pre11) fun ciQ =>
      lkCps lkQuotMkMkTypeSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
        (decErr (ciQ :: pre11)) fun ciMk =>
      lkCps lkQuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
        (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
      lkCps lkQuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
        (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
      let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
      lkExpVoidCps addS (rt, pool, envPtr, ciQ, ()) (rbErr 0#64 0#64 0#64 all15)
      (lkExpVoidCps addS (rt, pool, envPtr, ciMk, ()) (rbErr 0#64 0#64 nmQ all15)
      (lkExpVoidCps addS (rt, pool, envPtr, ciL, ()) (rbErr 0#64 nmMk nmQ all15)
      (lkExpVoidCps addS (rt, pool, envPtr, ciI, ()) (rbErr nmL nmMk nmQ all15)
      (lkCps lkEnvMarkQuotInitSpec (envPtr, ()) (fun () =>
        lkCps lkEnvIsEntryCleanSpec (pool, envPtr, nmEq, ()) (fun (ec, ()) mC =>
          let kEnd := lkQuotRbUnwind rt pool envPtr 0#64 0#64 0#64 all15
            (fun () m' => Q (0#32, ()) m')
          if ec ≠ 0#32 then
            lkCps lkEnvMarkQuotClean4Spec (pool, envPtr, nmQ, nmMk, nmL, nmI, ())
              (fun () => kEnd) mC
          else kEnd mC)))))))))) m14) :
    let Qpost : Post [i32] := fun (rc, ()) m' => Q (rc, ()) m' ∧
      (rc = 0#32 → ∃ lkenv', univAddDeclDenEnv rt addrs opsPtr pinned m' envPtr lkenv' ∧
        lkEnvAddQuotPure lkenv = .ok lkenv')
    let pre11 := [lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ]
    let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
      lkDecList rt os (fun () m'' => Qpost (e, ()) m'') m'
    let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32)
        (m' : Mem 64) : Prop :=
      lkQuotRbUnwind rt pool envPtr n2 n1 n0 os (fun () m'' => Qpost (e, ()) m'') m'
    let addS := lkQuotAddConstExpSpec
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
    lkCps lkQuotMkTypeSpec (rt, lvlU, ()) (fun (tQ, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ()) (decErr pre11) fun ciQ =>
    lkCps lkQuotMkMkTypeSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
      (decErr (ciQ :: pre11)) fun ciMk =>
    lkCps lkQuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
      (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
    lkCps lkQuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
      (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
    let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
    lkExpVoidCps addS (rt, pool, envPtr, ciQ, ()) (rbErr 0#64 0#64 0#64 all15)
    (lkExpVoidCps addS (rt, pool, envPtr, ciMk, ()) (rbErr 0#64 0#64 nmQ all15)
    (lkExpVoidCps addS (rt, pool, envPtr, ciL, ()) (rbErr 0#64 nmMk nmQ all15)
    (lkExpVoidCps addS (rt, pool, envPtr, ciI, ()) (rbErr nmL nmMk nmQ all15)
    (lkCps lkEnvMarkQuotInitSpec (envPtr, ()) (fun () =>
      lkCps lkEnvIsEntryCleanSpec (pool, envPtr, nmEq, ()) (fun (ec, ()) mC =>
        let kEnd := lkQuotRbUnwind rt pool envPtr 0#64 0#64 0#64 all15
          (fun () m' => Qpost (0#32, ()) m')
        if ec ≠ 0#32 then
          lkCps lkEnvMarkQuotClean4Spec (pool, envPtr, nmQ, nmMk, nmL, nmI, ())
            (fun () => kEnd) mC
        else kEnd mC)))))))))) m14 := by
  dsimp only
  let Γb := lkFullLayer3Base Γext Ψ ro
  let S_add := cSpec Γb "lk_env_add_const" t4 [i32]
  let pre11 : List (BitVec 64) := [lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ]
  let Qpost : Post [i32] := fun (rc, ()) m' => Q (rc, ()) m' ∧
    (rc = 0#32 → ∃ lkenv', univAddDeclDenEnv rt addrs opsPtr pinned m' envPtr lkenv' ∧
      lkEnvAddQuotPure lkenv = .ok lkenv')
  have hErrQ : ∀ e mx, e ≠ 0#32 → Q (e, ()) mx → Qpost (e, ()) mx := fun _ _ he hq =>
    ⟨hq, fun h0 => absurd h0 he⟩
  have hDecErr : ∀ os e mx, e ≠ 0#32 → lkDecList rt os (fun () m' => Q (e, ()) m') mx →
      lkDecList rt os (fun () m' => Qpost (e, ()) m') mx := fun _ _ _ he h =>
    lkDecList_mono rt _ h fun _ hq => hErrQ _ _ he hq
  have hRbErr : ∀ n2 n1 n0 os e mx, e ≠ 0#32 →
      lkQuotRbUnwind rt pool envPtr n2 n1 n0 os (fun () m' => Q (e, ()) m') mx →
      lkQuotRbUnwind rt pool envPtr n2 n1 n0 os (fun () m' => Qpost (e, ()) m') mx :=
    fun _ _ _ _ _ _ he h => lkQuotRbUnwind_mono_q h fun _ hq => hErrQ _ _ he hq
  have hStepCinfo : ∀ {H : LkHeapMap} {nm lps ty : BitVec 64} {kind : BitVec 32}
      {nmVal : LkName} {lpsVal : List LkName} {tyVal : LkExpr} {kindVal : LkQuotKind}
      {mx : Mem 64} {kErr : BitVec 32 → Mem 64 → Prop} {kOk : BitVec 64 → Mem 64 → Prop}
      {kErr' : BitVec 32 → Mem 64 → Prop} {kOk' : BitVec 64 → Mem 64 → Prop},
      kind.toNat ≤ 3 →
      (kind.setWidth 8).toNat.toUInt8 = kindVal.toU8.toNat.toUInt8 →
      (ty ≠ 0#64 → ∃ H1, LkHeapLeInc H H1 ∧ LiveNameIn H1 nm nmVal ∧
        LiveLpsIn H1 lps lpsVal ∧ LiveExprIn H1 ty tyVal ∧
        UnivEnvAt rt addrs opsPtr envPtr lkenv false H1 mx) →
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nm, lps, ty, kind, ()) kErr kOk mx →
      (∀ e m', e ≠ 0#32 → kErr e m' → kErr' e m') →
      (∀ ci m' H', ci ≠ 0#64 → H ci = none → LkHeapLeInc H H' →
        (∀ eo, H' nm = some eo → lkRcIsLastRef eo.hdr.rc = false) →
        (∀ eo, H' lps = some eo → lkRcIsLastRef eo.hdr.rc = false) →
        LiveCInfoIn H' ci (.quotInfo ⟨⟨nmVal, lpsVal, tyVal⟩, kindVal⟩) →
        UnivEnvAt rt addrs opsPtr envPtr lkenv false H' m' → kOk ci m' → kOk' ci m') →
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nm, lps, ty, kind, ()) kErr' kOk' mx := by
    intro H nm lps ty kind nmVal lpsVal tyVal kindVal mx kErr kOk kErr' kOk'
      hkLe hkEq hTyPre hS hFE hFK
    dsimp only [lkExpValCps] at hS ⊢
    refine lkCps_mono lkQuotMkCinfoExpSpec_mono_q
      (univEnvAt_quotMkCinfoExp_step hkLe hkEq hTyPre (lkQuotMkCinfoExpSpec_err_ne0 hS)) ?_
    rintro ⟨ok, ci, e, ⟨⟩⟩ m' ⟨⟨hbr, hne⟩, hres⟩
    dsimp only at hbr ⊢; cases ok
    · rw [ite_eq_left rfl] at hbr ⊢; exact hFE e m' (hne rfl) hbr
    · rw [ite_eq_right (by decide : ¬ true = false)] at hbr ⊢
      obtain ⟨h0, H', hNone, hLe, hNLn, hNLl, hCi, hE'⟩ := hres rfl
      exact hFK ci m' H' h0 hNone hLe hNLn hNLl hCi hE' hbr
  have hStepAdd : ∀ {lke : LkEnv} {H : LkHeapMap} {ciPtr : BitVec 64} {ci : LkConstInfo}
      {mx : Mem 64} {kErr : BitVec 32 → Mem 64 → Prop} {kOk : Mem 64 → Prop}
      {kErr' : BitVec 32 → Mem 64 → Prop} {kOk' : Mem 64 → Prop},
      UnivEnvAt rt addrs opsPtr envPtr lke false H mx → LiveCInfoIn H ciPtr ci →
      lke.find? ci.name = none →
      lkExpVoidCps (lkQuotAddConstExpSpec S_add) (rt, pool, envPtr, ciPtr, ()) kErr kOk mx →
      (∀ e m', e ≠ 0#32 → kErr e m' → kErr' e m') →
      (∀ m' H' lke', LkHeapLeInc H H' →
        (∀ eo, H' ciPtr = some eo → lkRcIsLastRef eo.hdr.rc = false) →
        UnivEnvAt rt addrs opsPtr envPtr lke' false H' m' → lke.addConst ci = some lke' →
        kOk m' → kOk' m') →
      lkExpVoidCps (lkQuotAddConstExpSpec S_add) (rt, pool, envPtr, ciPtr, ()) kErr' kOk' mx := by
    intro lke H ciPtr ci mx kErr kOk kErr' kOk' hE hCi hFr hS hFE hFK
    dsimp only [lkExpVoidCps] at hS ⊢
    refine lkCps_mono (lkQuotAddConstExpSpec_mono_q (cSpec_mono Γb "lk_env_add_const" t4 [i32]))
      (univEnvAt_quotAddConstExp_step hE hCi hFr
        (lkQuotAddConstExpSpec_err_ne0 (cSpec_mono Γb "lk_env_add_const" t4 [i32]) hS)) ?_
    rintro ⟨ok, e, ⟨⟩⟩ m' ⟨⟨hbr, hne⟩, hres⟩
    dsimp only at hbr ⊢; cases ok
    · rw [ite_eq_left rfl] at hbr ⊢; exact hFE e m' (hne rfl) hbr
    · rw [ite_eq_right (by decide : ¬ true = false)] at hbr ⊢
      obtain ⟨H', lke', hLe, hNL, hE', hAdd⟩ := hres rfl
      exact hFK m' H' lke' hLe hNL hE' hAdd hbr
  have hCinfoOnZero : ∀ {nm lps : BitVec 64} {kind : BitVec 32} {mx : Mem 64}
      {kErr : BitVec 32 → Mem 64 → Prop} {kOk : BitVec 64 → Mem 64 → Prop}
      {kErr' : BitVec 32 → Mem 64 → Prop} {kOk' : BitVec 64 → Mem 64 → Prop},
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nm, lps, 0#64, kind, ()) kErr kOk mx →
      (∀ e m', e ≠ 0#32 → kErr e m' → kErr' e m') →
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nm, lps, 0#64, kind, ()) kErr' kOk' mx := by
    intro nm lps kind mx kErr kOk kErr' kOk' hS hFE
    dsimp only [lkExpValCps, lkQuotMkCinfoExpSpec, lkQuotMkCinfoSpec, lkCps] at hS ⊢
    rw [ite_eq_left rfl, ite_eq_left rfl] at hS ⊢
    rw [ite_eq_left rfl] at hS ⊢; exact hFE 15#32 mx (by decide) hS
  refine lkCps_mono lkQuotMkTypeSpec_mono_q (univEnvAt_quotMkType_step hE14 hLvU14 h18) ?_
  rintro ⟨tQ, ⟨⟩⟩ m15a ⟨h19a, hResQ⟩
  by_cases htQ0 : tQ = 0#64
  · subst htQ0; exact hCinfoOnZero h19a (hDecErr _)
  obtain ⟨H15a, hLe14_15a, hNL_lvU_15a, hLtQ, hE15a⟩ := hResQ htQ0
  refine hStepCinfo (H := H15a) (kindVal := .type) (by decide) (by decide)
    (fun _ => ⟨H15a, LkHeapLeInc.refl H15a, liveNameIn_mono hLe14_15a.1.1 hNmQ14,
      liveLpsIn_mono hLe14_15a.1.1 hLpsU14, hLtQ, hE15a⟩)
    h19a (hDecErr _) fun ciQ m15 H15 _ hN_ciQ_a hLe15a _ hNL_lpsU hCiQ15 hE15 h19 => ?_
  have hLe15 : LkHeapLeInc H14 H15 := hLe14_15a.trans hLe15a
  have hN_ciQ : H14 ciQ = none := h0_none_of_fresh hLe14_15a.1.1 hN_ciQ_a
  have hNd15 : (ciQ :: pre11).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn14 ciQ hm; (by rw [hN_ciQ] at ho; cases ho), hNd14⟩
  have hIn15 : ∀ x ∈ (ciQ :: pre11), ∃ o, H15 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · rcases hCiQ15 with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact ⟨o, ho⟩
      · cases hp
    · obtain ⟨o, ho⟩ := hIn14 x hx; obtain ⟨o', ho', _⟩ := hLe15.1.1 x o trivial ho
      exact ⟨o', ho'⟩
  refine lkCps_mono lkQuotMkMkTypeSpec_mono_q
    (univEnvAt_quotMkMkType_step hE15 (liveNameIn_mono hLe15.1.1 hNmQ14)
      (liveLevelIn_mono hLe15.1.1 hLvU14) h19) ?_
  rintro ⟨tMk, ⟨⟩⟩ m16a ⟨h20a, hResMk⟩
  by_cases htMk0 : tMk = 0#64
  · subst htMk0; exact hCinfoOnZero h20a (hDecErr _)
  obtain ⟨H16a, hLe15_16a, hLtMk, hE16a⟩ := hResMk htMk0
  refine hStepCinfo (H := H15) (kindVal := .ctor) (by decide) (by decide)
    (fun _ => ⟨H16a, hLe15_16a, liveNameIn_mono (hLe15.1.1.trans hLe15_16a.1.1) hNmMk14,
      liveLpsIn_mono (hLe15.1.1.trans hLe15_16a.1.1) hLpsU14, hLtMk, hE16a⟩)
    h20a (hDecErr _) fun ciMk m16 H16 _ hN_ciMk hLe16 hNL_nmMk _ hCiMk16 hE16 h20 => ?_
  have hNd16 : (ciMk :: ciQ :: pre11).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn15 ciMk hm; (by rw [hN_ciMk] at ho; cases ho), hNd15⟩
  have hIn16 : ∀ x ∈ (ciMk :: ciQ :: pre11), ∃ o, H16 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · rcases hCiMk16 with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact ⟨o, ho⟩
      · cases hp
    · obtain ⟨o, ho⟩ := hIn15 x hx; obtain ⟨o', ho', _⟩ := hLe16.1.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hLe14_16 : LkHeapLeInc H14 H16 := hLe15.trans hLe16
  refine lkCps_mono lkQuotMkLiftTypeSpec_mono_q
    (univEnvAt_quotMkLiftType_step hE16 (liveNameIn_mono hLe14_16.1.1 hNmEq14)
      (liveNameIn_mono hLe14_16.1.1 hNmQ14) (liveLevelIn_mono hLe14_16.1.1 hLvU14)
      (liveLevelIn_mono hLe14_16.1.1 hLvV14) h20) ?_
  rintro ⟨tL, ⟨⟩⟩ m17a ⟨h21a, hResL⟩
  by_cases htL0 : tL = 0#64
  · subst htL0; exact hCinfoOnZero h21a (hDecErr _)
  obtain ⟨H17a, hLe16_17a, hNL_eq_17a, hNL_lvV_17a, hLtL, hE17a⟩ := hResL htL0
  refine hStepCinfo (H := H17a) (kindVal := .lift) (by decide) (by decide)
    (fun _ => ⟨H17a, LkHeapLeInc.refl H17a,
      liveNameIn_mono (hLe14_16.1.1.trans hLe16_17a.1.1) hNmL14,
      liveLpsIn_mono (hLe14_16.1.1.trans hLe16_17a.1.1) hLpsUV14, hLtL, hE17a⟩)
    h21a (hDecErr _) fun ciL m17 H17 _ hN_ciL_a hLe17a hNL_nmL hNL_lpsUV hCiL17 hE17 h21 => ?_
  have hLe17 : LkHeapLeInc H16 H17 := hLe16_17a.trans hLe17a
  have hN_ciL : H16 ciL = none := h0_none_of_fresh hLe16_17a.1.1 hN_ciL_a
  have hNd17 : (ciL :: ciMk :: ciQ :: pre11).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn16 ciL hm; (by rw [hN_ciL] at ho; cases ho), hNd16⟩
  have hIn17 : ∀ x ∈ (ciL :: ciMk :: ciQ :: pre11), ∃ o, H17 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · rcases hCiL17 with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact ⟨o, ho⟩
      · cases hp
    · obtain ⟨o, ho⟩ := hIn16 x hx; obtain ⟨o', ho', _⟩ := hLe17.1.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hLe14_17 : LkHeapLeInc H14 H17 := hLe14_16.trans hLe17
  refine lkCps_mono lkQuotMkIndTypeSpec_mono_q
    (univEnvAt_quotMkIndType_step hE17 (liveNameIn_mono hLe14_17.1.1 hNmQ14)
      (liveNameIn_mono hLe14_17.1.1 hNmMk14) (liveLevelIn_mono hLe14_17.1.1 hLvU14) h21) ?_
  rintro ⟨tI, ⟨⟩⟩ m18a ⟨h22a, hResI⟩
  by_cases htI0 : tI = 0#64
  · subst htI0; exact hCinfoOnZero h22a (hDecErr _)
  obtain ⟨H18a, hLe17_18a, hLtI, hE18a⟩ := hResI htI0
  refine hStepCinfo (H := H17) (kindVal := .ind) (by decide) (by decide)
    (fun _ => ⟨H18a, hLe17_18a, liveNameIn_mono (hLe14_17.1.1.trans hLe17_18a.1.1) hNmI14,
      liveLpsIn_mono (hLe14_17.1.1.trans hLe17_18a.1.1) hLpsU14, hLtI, hE18a⟩)
    h22a (hDecErr _) fun ciI m18 H18 _ hN_ciI hLe18 hNL_nmI _ hCiI18 hE18 h22 => ?_
  let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
  have hNd18 : all15.Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn17 ciI hm; (by rw [hN_ciI] at ho; cases ho), hNd17⟩
  have hIn18 : ∀ x ∈ all15, ∃ o, H18 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · rcases hCiI18 with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact ⟨o, ho⟩
      · cases hp
    · obtain ⟨o, ho⟩ := hIn17 x hx; obtain ⟨o', ho', _⟩ := hLe18.1.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hFindNone : ∀ nm, lkenv.contains nm = false → lkenv.find? nm = none := fun nm hc => by
    unfold LkEnv.contains at hc; cases hf : lkenv.find? nm with
    | none => rfl | some _ => rw [hf] at hc; cases hc
  have hCiQ18 := liveCInfoIn_mono (hLe16.1.1.trans (hLe17.1.1.trans hLe18.1.1)) hCiQ15
  have hCiMk18 := liveCInfoIn_mono (hLe17.1.1.trans hLe18.1.1) hCiMk16
  have hCiL18 := liveCInfoIn_mono hLe18.1.1 hCiL17
  refine hStepAdd hE18 hCiQ18 (hFindNone _ hFrQ) h22 (hRbErr _ _ _ _)
    fun m19 H19 lke1 hLe19 hNL_ciQ hE19 hAdd1 h23 => ?_
  have hLke1Eq : lke1 = { lkenv with
      constants := (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants } := by
    unfold LkEnv.addConst at hAdd1
    dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hAdd1
    simp only [hFrQ, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd1
    exact hAdd1.symm
  have hFrMk1 : lke1.find? (lkStrName2 "Quot" "mk") = none := by
    rw [hLke1Eq]; unfold LkEnv.find?
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr quot_names_ne.1]
    exact hFindNone _ hFrMk
  refine hStepAdd hE19 (liveCInfoIn_mono hLe19.1.1 hCiMk18) hFrMk1 h23 (hRbErr _ _ _ _)
    fun m20 H20 lke2 hLe20 hNL_ciMk hE20 hAdd2 h24 => ?_
  have hLke2Eq : lke2 = { lkenv with
      constants := (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
        (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants } := by
    unfold LkEnv.addConst at hAdd2
    dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hAdd2
    have hcMk1 : lke1.contains (lkStrName2 "Quot" "mk") = false := by
      unfold LkEnv.contains; rw [hFrMk1]; rfl
    simp only [hcMk1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd2
    rw [← hAdd2, hLke1Eq]; rfl
  have hFrL2 : lke2.find? (lkStrName2 "Quot" "lift") = none := by
    rw [hLke2Eq]; unfold LkEnv.find?
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr quot_names_ne.2.2.2.1,
      beq_eq_false_iff_ne.mpr quot_names_ne.2.1]
    exact hFindNone _ hFrL
  refine hStepAdd hE20 (liveCInfoIn_mono (hLe19.1.1.trans hLe20.1.1) hCiL18) hFrL2 h24
    (hRbErr _ _ _ _) fun m21 H21 lke3 hLe21 hNL_ciL hE21 hAdd3 h25 => ?_
  have hLke3Eq : lke3 = { lkenv with
      constants := (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
        (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
        (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants } := by
    unfold LkEnv.addConst at hAdd3
    dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hAdd3
    have hcL2 : lke2.contains (lkStrName2 "Quot" "lift") = false := by
      unfold LkEnv.contains; rw [hFrL2]; rfl
    simp only [hcL2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd3
    rw [← hAdd3, hLke2Eq]; rfl
  have hFrI3 : lke3.find? (lkStrName2 "Quot" "ind") = none := by
    rw [hLke3Eq]; unfold LkEnv.find?
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr quot_names_ne.2.2.2.2.2,
      beq_eq_false_iff_ne.mpr quot_names_ne.2.2.2.2.1, beq_eq_false_iff_ne.mpr quot_names_ne.2.2.1]
    exact hFindNone _ hFrI
  refine hStepAdd hE21 (liveCInfoIn_mono (hLe19.1.1.trans (hLe20.1.1.trans hLe21.1.1)) hCiI18)
    hFrI3 h25 (hRbErr _ _ _ _) fun m22 H22 lke4 hLe22 hNL_ciI hE22 hAdd4 h26 => ?_
  have hLke4Eq : lke4 = { lkenv with
      constants := (lkStrName2 "Quot" "ind", .quotInfo lkQuotIndVal) ::
        (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
        (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
        (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants } := by
    unfold LkEnv.addConst at hAdd4
    dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hAdd4
    have hcI3 : lke3.contains (lkStrName2 "Quot" "ind") = false := by
      unfold LkEnv.contains; rw [hFrI3]; rfl
    simp only [hcI3, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd4
    rw [← hAdd4, hLke3Eq]; rfl
  refine lkCps_mono lkEnvMarkQuotInitSpec_mono_q (univEnvAt_markQuotInit_step hE22 h26) ?_
  rintro ⟨⟩ m23 ⟨h27, hE23⟩
  let lkenvFinal := { lke4 with quotInit := true }
  have hPureOk : lkEnvAddQuotPure lkenv = .ok lkenvFinal := by
    unfold lkEnvAddQuotPure; simp [hqif, hChkPure, hFrQ, hFrMk, hFrL, hFrI, lkenvFinal, hLke4Eq]
  have hLe18_22 : LkHeapLeInc H18 H22 := hLe19.trans (hLe20.trans (hLe21.trans hLe22))
  have hLe17_22 : LkHeapLeInc H17 H22 := hLe18.trans hLe18_22
  have hLe16_22 : LkHeapLeInc H16 H22 := hLe17.trans hLe17_22
  have hLe15_22 : LkHeapLeInc H15 H22 := hLe16.trans hLe16_22
  have hLe14_22 : LkHeapLeInc H14 H22 := hLe15.trans hLe15_22
  have hLe0_22 : LkHeapLeSticky H0 H22 := hLe0_14.trans hLe14_22.1
  have hAll22 : ∀ x ∈ all15, ∃ eo, H22 x = some eo ∧ lkRcIsLastRef eo.hdr.rc = false := by
    have ofNL : ∀ {Ha : LkHeapMap} {p : BitVec 64}, LkHeapLeInc Ha H22 →
        (∃ o, Ha p = some o) → (∀ eo, Ha p = some eo → lkRcIsLastRef eo.hdr.rc = false) →
        ∃ eo, H22 p = some eo ∧ lkRcIsLastRef eo.hdr.rc = false :=
      fun {Ha p} hle ⟨o, ho⟩ hnl => hle.2 p o ho (hnl o ho)
    intro x hx
    have hIn22 : ∀ y ∈ all15, ∃ o, H22 y = some o := fun y hy =>
      let ⟨o, ho⟩ := hIn18 y hy
      let ⟨o', ho', _⟩ := hLe18_22.1.1 y o trivial ho; ⟨o', ho'⟩
    simp only [all15, pre11, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
    · subst x; exact ofNL (LkHeapLeInc.refl H22) (hIn22 ciI (by simp [all15])) hNL_ciI
    · subst x; exact ofNL hLe22 (let ⟨o, ho⟩ := hIn18 ciL (by simp [all15])
        let ⟨o', ho', _⟩ := (hLe19.trans (hLe20.trans hLe21)).1.1 ciL o trivial ho
        ⟨o', ho'⟩) hNL_ciL
    · subst x; exact ofNL (hLe21.trans hLe22) (let ⟨o, ho⟩ := hIn18 ciMk (by simp [all15])
        let ⟨o', ho', _⟩ := (hLe19.trans hLe20).1.1 ciMk o trivial ho; ⟨o', ho'⟩) hNL_ciMk
    · subst x; exact ofNL (hLe20.trans (hLe21.trans hLe22))
        (let ⟨o, ho⟩ := hIn18 ciQ (by simp [all15])
         let ⟨o', ho', _⟩ := hLe19.1.1 ciQ o trivial ho; ⟨o', ho'⟩) hNL_ciQ
    · subst x; exact ofNL hLe17_22 (let ⟨o, ho⟩ := hIn17 lpsUV (by simp [pre11]); ⟨o, ho⟩)
        hNL_lpsUV
    · subst x; exact ofNL hLe15_22 (let ⟨o, ho⟩ := hIn15 lpsU (by simp [pre11]); ⟨o, ho⟩) hNL_lpsU
    · subst x; exact ofNL (hLe17a.trans hLe17_22)
        (let ⟨o, ho⟩ := hIn16 lvlV (by simp [pre11])
         let ⟨o', ho', _⟩ := hLe16_17a.1.1 lvlV o trivial ho; ⟨o', ho'⟩) hNL_lvV_17a
    · subst x; exact ofNL (hLe15a.trans hLe15_22)
        (let ⟨o, ho⟩ := hIn14 lvlU (by simp)
         let ⟨o', ho', _⟩ := hLe14_15a.1.1 lvlU o trivial ho; ⟨o', ho'⟩) hNL_lvU_15a
    · subst x; exact let ⟨o, ho, hnl⟩ := hNL_V14; hLe14_22.2 nmV o ho hnl
    · subst x; exact let ⟨o, ho, hnl⟩ := hNL_U14; hLe14_22.2 nmU o ho hnl
    · subst x; exact ofNL (hLe17a.trans hLe17_22)
        (let ⟨o, ho⟩ := hIn16 nmEq (by simp [pre11])
         let ⟨o', ho', _⟩ := hLe16_17a.1.1 nmEq o trivial ho; ⟨o', ho'⟩) hNL_eq_17a
    · subst x; exact ofNL hLe18_22 (let ⟨o, ho⟩ := hIn18 nmI (by simp [all15, pre11]); ⟨o, ho⟩)
        hNL_nmI
    · subst x; exact ofNL hLe17_22 (let ⟨o, ho⟩ := hIn17 nmL (by simp [pre11]); ⟨o, ho⟩) hNL_nmL
    · subst x; exact ofNL hLe16_22 (let ⟨o, ho⟩ := hIn16 nmMk (by simp [pre11]); ⟨o, ho⟩) hNL_nmMk
    · subst x; exact let ⟨o, ho, hnl⟩ := hNL_Q14; hLe14_22.2 nmQ o ho hnl
  have hFinish : ∀ mx, UnivEnvAt rt addrs opsPtr envPtr lkenvFinal false H22 mx →
      lkQuotRbUnwind rt pool envPtr 0#64 0#64 0#64 all15 (fun () m' => Q (0#32, ()) m') mx →
      lkQuotRbUnwind rt pool envPtr 0#64 0#64 0#64 all15 (fun () m' => Qpost (0#32, ()) m') mx := by
    intro mx hEmx hRb
    refine lkQuotRbUnwind_mono_q (univEnvAt_quotRbUnwind0_step hNd18 hAll22 hEmx hRb)
      fun m' ⟨hq, H_end, hLeEnd, hE_end⟩ => ⟨hq, fun _ => ⟨lkenvFinal, ?_, hPureOk⟩⟩
    exact denEnvCore_false_to_denEnv_of_quotInit rfl
      (univEnvAt_iff_denEnvCore_false.mpr
        ⟨H_end, hMono H0 H_end (hLe0_22.trans hLeEnd) hPin0, hE_end⟩)
  refine lkEnvIsEntryCleanSpec_mono _ _ _ _ _ _ (univEnvAt_isEntryClean_step h27) ?_
  rintro ⟨ec, ⟨⟩⟩ m24 ⟨h28, rfl⟩; dsimp only at h28 ⊢
  by_cases hec : ec ≠ 0#32
  · rw [ite_eq_left hec] at h28 ⊢
    refine lkEnvMarkQuotClean4Spec_mono _ _ _ _ _ _ (univEnvAt_markQuotClean4_step hE23 h28) ?_
    rintro ⟨⟩ m25 ⟨h29, hE25⟩; exact hFinish m25 hE25 h29
  · rw [ite_eq_right hec] at h28 ⊢; exact hFinish m24 hE23 h28

private theorem lkEnvAddQuot_phase1b {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr : BitVec 64} {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64}
    {pinned : LkHeapMap → Prop} {lkenv : LkEnv}
    {nmQ nmMk nmL nmI : BitVec 64} {H0 H4 : LkHeapMap} {m4 : Mem 64} {Q : Post [i32]}
    (hMono : StickyMonoPred pinned) (hPin0 : pinned H0) (hLe0_4 : LkHeapLeSticky H0 H4)
    (hqif : lkenv.quotInit = false) (hChkPure : lkQuotCheckEqTypePure lkenv = true)
    (hFrQ : lkenv.contains (lkStrName1 "Quot") = false)
    (hFrMk : lkenv.contains (lkStrName2 "Quot" "mk") = false)
    (hFrL : lkenv.contains (lkStrName2 "Quot" "lift") = false)
    (hFrI : lkenv.contains (lkStrName2 "Quot" "ind") = false)
    (hNd4 : ([nmI, nmL, nmMk, nmQ] : List (BitVec 64)).Nodup)
    (hIn4 : ∀ x ∈ ([nmI, nmL, nmMk, nmQ] : List (BitVec 64)), ∃ o, H4 x = some o)
    (hNL_Q4 : ∃ o, H4 nmQ = some o ∧ lkRcIsLastRef o.hdr.rc = false)
    (hNmQ4 : LiveNameIn H4 nmQ (lkStrName1 "Quot"))
    (hNmMk4 : LiveNameIn H4 nmMk (lkStrName2 "Quot" "mk"))
    (hNmL4 : LiveNameIn H4 nmL (lkStrName2 "Quot" "lift"))
    (hNmI4 : LiveNameIn H4 nmI (lkStrName2 "Quot" "ind"))
    (hE4 : UnivEnvAt rt addrs opsPtr envPtr lkenv false H4 m4)
    (h8 :
      let nms4 := [nmI, nmL, nmMk, nmQ]
      let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
        lkDecList rt os (fun () m'' => Q (e, ()) m'') m'
      let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32)
          (m' : Mem 64) : Prop :=
        lkQuotRbUnwind rt pool envPtr n2 n1 n0 os (fun () m'' => Q (e, ()) m'') m'
      let addS := lkQuotAddConstExpSpec
        (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      (lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x0002000200007145#64, ())
        (decErr nms4) fun nmEq =>
      lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x0001000100000075#64, ())
        (decErr (nmEq :: nms4)) fun nmU =>
      lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x0001000100000076#64, ())
        (decErr (nmU :: nmEq :: nms4)) fun nmV =>
      let nms7 := nmV :: nmU :: nmEq :: nms4
      lkCps lkIncSpec (nmU, ()) (fun () =>
      lkCps lkLevelMkParamSpec (rt, nmU, ()) (fun (lvlU, ()) m14 =>
      if lvlU = 0#64 then decErr nms7 15#32 m14
      else lkCps lkIncSpec (nmV, ()) (fun () =>
      lkCps lkLevelMkParamSpec (rt, nmV, ()) (fun (lvlV, ()) m15 =>
      if lvlV = 0#64 then decErr (lvlU :: nms7) 15#32 m15
      else lkCps lkIncSpec (nmU, ()) (fun () =>
      lkCps lkListConsSpec (rt, nmU, 1#64, ()) (fun (lpsU, ()) m16 =>
      if lpsU = 0#64 then decErr (lvlV :: lvlU :: nms7) 15#32 m16
      else lkCps lkQuotMkLpsUVSpec (rt, nmU, nmV, ()) (fun (lpsUV, ()) m17 =>
      let pre11 := lpsUV :: lpsU :: lvlV :: lvlU :: nms7
      if lpsUV = 0#64 then decErr (lpsU :: lvlV :: lvlU :: nms7) 15#32 m17
      else lkCps lkQuotMkTypeSpec (rt, lvlU, ()) (fun (tQ, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ()) (decErr pre11) fun ciQ =>
      lkCps lkQuotMkMkTypeSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
        (decErr (ciQ :: pre11)) fun ciMk =>
      lkCps lkQuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
        (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
      lkCps lkQuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
        (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
      let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
      lkExpVoidCps addS (rt, pool, envPtr, ciQ, ()) (rbErr 0#64 0#64 0#64 all15)
      (lkExpVoidCps addS (rt, pool, envPtr, ciMk, ()) (rbErr 0#64 0#64 nmQ all15)
      (lkExpVoidCps addS (rt, pool, envPtr, ciL, ()) (rbErr 0#64 nmMk nmQ all15)
      (lkExpVoidCps addS (rt, pool, envPtr, ciI, ()) (rbErr nmL nmMk nmQ all15)
      (lkCps lkEnvMarkQuotInitSpec (envPtr, ()) (fun () =>
        lkCps lkEnvIsEntryCleanSpec (pool, envPtr, nmEq, ()) (fun (ec, ()) mC =>
          let kEnd := lkQuotRbUnwind rt pool envPtr 0#64 0#64 0#64 all15
            (fun () m' => Q (0#32, ()) m')
          if ec ≠ 0#32 then
            lkCps lkEnvMarkQuotClean4Spec (pool, envPtr, nmQ, nmMk, nmL, nmI, ())
              (fun () => kEnd) mC
          else kEnd mC)))))))))) m17) m16)) m15)) m14))) m4) :
    let Qpost : Post [i32] := fun (rc, ()) m' => Q (rc, ()) m' ∧
      (rc = 0#32 → ∃ lkenv', univAddDeclDenEnv rt addrs opsPtr pinned m' envPtr lkenv' ∧
        lkEnvAddQuotPure lkenv = .ok lkenv')
    let nms4 := [nmI, nmL, nmMk, nmQ]
    let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
      lkDecList rt os (fun () m'' => Qpost (e, ()) m'') m'
    let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32)
        (m' : Mem 64) : Prop :=
      lkQuotRbUnwind rt pool envPtr n2 n1 n0 os (fun () m'' => Qpost (e, ()) m'') m'
    let addS := lkQuotAddConstExpSpec
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
    (lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x0002000200007145#64, ()) (decErr nms4) fun nmEq =>
    lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x0001000100000075#64, ())
      (decErr (nmEq :: nms4)) fun nmU =>
    lkExpValCps lkQuotMkNameExpSpec (rt, 1#64, 0x0001000100000076#64, ())
      (decErr (nmU :: nmEq :: nms4)) fun nmV =>
    let nms7 := nmV :: nmU :: nmEq :: nms4
    lkCps lkIncSpec (nmU, ()) (fun () =>
    lkCps lkLevelMkParamSpec (rt, nmU, ()) (fun (lvlU, ()) m14 =>
    if lvlU = 0#64 then decErr nms7 15#32 m14
    else lkCps lkIncSpec (nmV, ()) (fun () =>
    lkCps lkLevelMkParamSpec (rt, nmV, ()) (fun (lvlV, ()) m15 =>
    if lvlV = 0#64 then decErr (lvlU :: nms7) 15#32 m15
    else lkCps lkIncSpec (nmU, ()) (fun () =>
    lkCps lkListConsSpec (rt, nmU, 1#64, ()) (fun (lpsU, ()) m16 =>
    if lpsU = 0#64 then decErr (lvlV :: lvlU :: nms7) 15#32 m16
    else lkCps lkQuotMkLpsUVSpec (rt, nmU, nmV, ()) (fun (lpsUV, ()) m17 =>
    let pre11 := lpsUV :: lpsU :: lvlV :: lvlU :: nms7
    if lpsUV = 0#64 then decErr (lpsU :: lvlV :: lvlU :: nms7) 15#32 m17
    else lkCps lkQuotMkTypeSpec (rt, lvlU, ()) (fun (tQ, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ()) (decErr pre11) fun ciQ =>
    lkCps lkQuotMkMkTypeSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
      (decErr (ciQ :: pre11)) fun ciMk =>
    lkCps lkQuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
      (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
    lkCps lkQuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
      (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
    let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
    lkExpVoidCps addS (rt, pool, envPtr, ciQ, ()) (rbErr 0#64 0#64 0#64 all15)
    (lkExpVoidCps addS (rt, pool, envPtr, ciMk, ()) (rbErr 0#64 0#64 nmQ all15)
    (lkExpVoidCps addS (rt, pool, envPtr, ciL, ()) (rbErr 0#64 nmMk nmQ all15)
    (lkExpVoidCps addS (rt, pool, envPtr, ciI, ()) (rbErr nmL nmMk nmQ all15)
    (lkCps lkEnvMarkQuotInitSpec (envPtr, ()) (fun () =>
      lkCps lkEnvIsEntryCleanSpec (pool, envPtr, nmEq, ()) (fun (ec, ()) mC =>
        let kEnd := lkQuotRbUnwind rt pool envPtr 0#64 0#64 0#64 all15
          (fun () m' => Qpost (0#32, ()) m')
        if ec ≠ 0#32 then
          lkCps lkEnvMarkQuotClean4Spec (pool, envPtr, nmQ, nmMk, nmL, nmI, ())
            (fun () => kEnd) mC
        else kEnd mC)))))))))) m17) m16)) m15)) m14))) m4 := by
  dsimp only
  let Qpost : Post [i32] := fun (rc, ()) m' => Q (rc, ()) m' ∧
    (rc = 0#32 → ∃ lkenv', univAddDeclDenEnv rt addrs opsPtr pinned m' envPtr lkenv' ∧
      lkEnvAddQuotPure lkenv = .ok lkenv')
  have hDecErr : ∀ os e mx, e ≠ 0#32 → lkDecList rt os (fun () m' => Q (e, ()) m') mx →
      lkDecList rt os (fun () m' => Qpost (e, ()) m') mx := fun _ _ _ he h =>
    lkDecList_mono rt _ h fun _ hq => ⟨hq, fun h0 => absurd h0 he⟩
  have hStepNm : ∀ {H : LkHeapMap} {pre spec : BitVec 64} {preNm : LkName} {mx : Mem 64}
      {kErr : BitVec 32 → Mem 64 → Prop} {kOk : BitVec 64 → Mem 64 → Prop}
      {kErr' : BitVec 32 → Mem 64 → Prop} {kOk' : BitVec 64 → Mem 64 → Prop},
      (spec >>> 48).toNat ≤ 4 → UnivEnvAt rt addrs opsPtr envPtr lkenv false H mx →
      LiveNameIn H pre preNm →
      lkExpValCps lkQuotMkNameExpSpec (rt, pre, spec, ()) kErr kOk mx →
      (∀ e m', e ≠ 0#32 → kErr e m' → kErr' e m') →
      (∀ nm m' H', nm ≠ 0#64 → H nm = none → LkHeapLeInc H H' →
        (∀ eo, H pre = some eo → ∃ eo', H' pre = some eo' ∧ lkRcIsLastRef eo'.hdr.rc = false) →
        LiveNameIn H' nm (.str preNm (lkQuotPackedBytes (spec >>> 48).toNat
          (spec &&& 0xFFFFFFFF#64))) →
        UnivEnvAt rt addrs opsPtr envPtr lkenv false H' m' → kOk nm m' → kOk' nm m') →
      lkExpValCps lkQuotMkNameExpSpec (rt, pre, spec, ()) kErr' kOk' mx := by
    intro H pre spec preNm mx kErr kOk kErr' kOk' hbl hE hP hS hFE hFK
    dsimp only [lkExpValCps] at hS ⊢
    refine lkCps_mono lkQuotMkNameExpSpec_mono_q
      (univEnvAt_quotMkNameExp_step hbl hE hP (lkQuotMkNameExpSpec_err_ne0 hS)) ?_
    rintro ⟨ok, nm, e, ⟨⟩⟩ m' ⟨⟨hbr, hne⟩, hres⟩
    dsimp only at hbr ⊢; cases ok
    · rw [ite_eq_left rfl] at hbr ⊢; exact hFE e m' (hne rfl) hbr
    · rw [ite_eq_right (by decide : ¬ true = false)] at hbr ⊢
      obtain ⟨h0, H', _, _, _, _, hNone, _, _, _, _, _, hLog, hNL, hLive, hE', _⟩ := hres rfl
      exact hFK nm m' H' h0 hNone hLog.1 hNL hLive hE' hbr
  refine hStepNm (by decide) hE4 (preNm := .anonymous) rfl h8 (hDecErr _)
    fun nmEq m5 H5 _ hN_Eq hLe5 _ hNmEq5 hE5 h9 => ?_
  rw [quot_str_name_eqs.2.2.2.2.1] at hNmEq5
  have hNd5 : (nmEq :: [nmI, nmL, nmMk, nmQ]).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn4 nmEq hm; (by rw [hN_Eq] at ho; cases ho), hNd4⟩
  have hIn5 : ∀ x ∈ (nmEq :: [nmI, nmL, nmMk, nmQ]), ∃ o, H5 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact (liveNameIn_heap_of_nonSc_q hNmEq5
        (by rcases hNmEq5 with ⟨_, _, ⟨_, h, _⟩, _, _⟩; exact h)).2
    · obtain ⟨o, ho⟩ := hIn4 x hx; obtain ⟨o', ho', _⟩ := hLe5.1.1 x o trivial ho; exact ⟨o', ho'⟩
  refine hStepNm (by decide) hE5 (preNm := .anonymous) rfl h9 (hDecErr _)
    fun nmU m6 H6 _ hN_U hLe6 _ hNmU6 hE6 h10 => ?_
  rw [quot_str_name_eqs.2.2.2.2.2.1] at hNmU6
  have hNd6 : (nmU :: nmEq :: [nmI, nmL, nmMk, nmQ]).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn5 nmU hm; (by rw [hN_U] at ho; cases ho), hNd5⟩
  have hIn6 : ∀ x ∈ (nmU :: nmEq :: [nmI, nmL, nmMk, nmQ]), ∃ o, H6 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact (liveNameIn_heap_of_nonSc_q hNmU6
        (by rcases hNmU6 with ⟨_, _, ⟨_, h, _⟩, _, _⟩; exact h)).2
    · obtain ⟨o, ho⟩ := hIn5 x hx; obtain ⟨o', ho', _⟩ := hLe6.1.1 x o trivial ho; exact ⟨o', ho'⟩
  refine hStepNm (by decide) hE6 (preNm := .anonymous) rfl h10 (hDecErr _)
    fun nmV m7 H7 _ hN_V hLe7 _ hNmV7 hE7 h11 => ?_
  rw [quot_str_name_eqs.2.2.2.2.2.2] at hNmV7
  let nms7 := nmV :: nmU :: nmEq :: [nmI, nmL, nmMk, nmQ]
  have hNd7 : nms7.Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn6 nmV hm; (by rw [hN_V] at ho; cases ho), hNd6⟩
  have hIn7 : ∀ x ∈ nms7, ∃ o, H7 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact (liveNameIn_heap_of_nonSc_q hNmV7
        (by rcases hNmV7 with ⟨_, _, ⟨_, h, _⟩, _, _⟩; exact h)).2
    · obtain ⟨o, ho⟩ := hIn6 x hx; obtain ⟨o', ho', _⟩ := hLe7.1.1 x o trivial ho; exact ⟨o', ho'⟩
  have hNmU7 := liveNameIn_mono hLe7.1.1 hNmU6
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hE7 (liveNameIn_in_heap_or_scalar_q hNmU7) h11) ?_
  rintro ⟨⟩ m8 ⟨h12, hLog8, hNL_U, hE8, _⟩
  let H8 := H7.incAtN nmU 1
  have hNmU8 := liveNameIn_mono hLog8.1.1.1 hNmU7
  have hU_nl8 : ∃ o, H8 nmU = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho⟩ := hIn7 nmU (by simp [nms7]); hNL_U o ho
  refine lkCps_mono (fun _ _ _ _ _ _ ⟨nh, r, l, rm, R, hA, hm_, hO, hK⟩ hi =>
      ⟨nh, r, l, rm, R, hA, hm_, fun m_ ho hm_ => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m_ ho hm_)
        fun _ _ hq => hi _ _ hq, fun _ _ hp => hi _ _ (hK _ _ hp)⟩)
    (univEnvAt_levelMkParam_step hE8 hNmU8 h12) ?_
  rintro ⟨lvlU, ⟨⟩⟩ m9 ⟨h13, hRes9⟩; dsimp only at h13 ⊢
  by_cases hlu0 : lvlU = 0#64
  · rw [ite_eq_left hlu0] at h13 ⊢; exact hDecErr _ _ _ (by decide) h13
  rw [ite_eq_right hlu0] at h13 ⊢
  obtain ⟨o_lu, hN_lu, _, hLog9, hLvU9, hE9, _⟩ := hRes9 hlu0
  let H9 := H8.insert lvlU o_lu
  have hLe79 : LkHeapLeInc H7 H9 := hLog8.1.trans hLog9.1
  have hNd9 : (lvlU :: nms7).Nodup := List.nodup_cons.mpr ⟨fun hm => (by
    obtain ⟨o, ho⟩ := hIn7 lvlU hm; obtain ⟨_, h8, _⟩ := hLog8.1.1.1 lvlU o trivial ho
    rw [hN_lu] at h8; cases h8), hNd7⟩
  have hIn9 : ∀ x ∈ (lvlU :: nms7), ∃ o, H9 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨o_lu, by dsimp only [H9]; simp [LkHeapMap.insert]⟩
    · obtain ⟨o, ho⟩ := hIn7 x hx; obtain ⟨o', ho', _⟩ := hLe79.1.1 x o trivial ho; exact ⟨o', ho'⟩
  have hNmV9 := liveNameIn_mono hLe79.1.1 hNmV7
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hE9 (liveNameIn_in_heap_or_scalar_q hNmV9) h13) ?_
  rintro ⟨⟩ m10 ⟨h14, hLog10, hNL_V, hE10, _⟩
  let H10 := H9.incAtN nmV 1
  have hNmV10 := liveNameIn_mono hLog10.1.1.1 hNmV9
  have hV_nl10 : ∃ o, H10 nmV = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho⟩ := hIn9 nmV (by simp [nms7]); hNL_V o ho
  refine lkCps_mono (fun _ _ _ _ _ _ ⟨nh, r, l, rm, R, hA, hm_, hO, hK⟩ hi =>
      ⟨nh, r, l, rm, R, hA, hm_, fun m_ ho hm_ => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m_ ho hm_)
        fun _ _ hq => hi _ _ hq, fun _ _ hp => hi _ _ (hK _ _ hp)⟩)
    (univEnvAt_levelMkParam_step hE10 hNmV10 h14) ?_
  rintro ⟨lvlV, ⟨⟩⟩ m11 ⟨h15, hRes11⟩; dsimp only at h15 ⊢
  by_cases hlv0 : lvlV = 0#64
  · rw [ite_eq_left hlv0] at h15 ⊢; exact hDecErr _ _ _ (by decide) h15
  rw [ite_eq_right hlv0] at h15 ⊢
  obtain ⟨o_lv, hN_lv, _, hLog11, hLvV11, hE11, _⟩ := hRes11 hlv0
  let H11 := H10.insert lvlV o_lv
  have hLe9_11 : LkHeapLeInc H9 H11 := hLog10.1.trans hLog11.1
  have hNd11 : (lvlV :: lvlU :: nms7).Nodup := List.nodup_cons.mpr ⟨fun hm => (by
    obtain ⟨o, ho⟩ := hIn9 lvlV hm; obtain ⟨_, h10_, _⟩ := hLog10.1.1.1 lvlV o trivial ho
    rw [hN_lv] at h10_; cases h10_), hNd9⟩
  have hIn11 : ∀ x ∈ (lvlV :: lvlU :: nms7), ∃ o, H11 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨o_lv, by dsimp only [H11]; simp [LkHeapMap.insert]⟩
    · obtain ⟨o, ho⟩ := hIn9 x hx; obtain ⟨o', ho', _⟩ := hLe9_11.1.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hNmU11 := liveNameIn_mono (hLog9.1.1.1.trans hLe9_11.1.1) hNmU8
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hE11 (liveNameIn_in_heap_or_scalar_q hNmU11) h15) ?_
  rintro ⟨⟩ m12 ⟨h16, hLog12, _, hE12, _⟩
  let H12 := H11.incAtN nmU 1
  have hNmU12 := liveNameIn_mono hLog12.1.1.1 hNmU11
  refine lkCps_mono lkListConsSpec_mono_q
    (univEnvAt_listCons_step (R_el := fun H' x p => LiveNameIn H' p x)
      (fun hle h => liveNameIn_mono hle h) hE12 hNmU12 (as := []) rfl h16) ?_
  rintro ⟨lpsU, ⟨⟩⟩ m13 ⟨h17, hRes13⟩; dsimp only at h17 ⊢
  by_cases hlpu0 : lpsU = 0#64
  · rw [ite_eq_left hlpu0] at h17 ⊢; exact hDecErr _ _ _ (by decide) h17
  rw [ite_eq_right hlpu0] at h17 ⊢
  obtain ⟨o_lpu, hN_lpu, _, hLog13, hLpsU13, hE13, _⟩ := hRes13 hlpu0
  let H13 := H12.insert lpsU o_lpu
  have hLe11_13 : LkHeapLeInc H11 H13 := hLog12.1.trans hLog13.1
  have hNd13 : (lpsU :: lvlV :: lvlU :: nms7).Nodup := List.nodup_cons.mpr ⟨fun hm => (by
    obtain ⟨o, ho⟩ := hIn11 lpsU hm; obtain ⟨_, h12_, _⟩ := hLog12.1.1.1 lpsU o trivial ho
    rw [hN_lpu] at h12_; cases h12_), hNd11⟩
  have hIn13 : ∀ x ∈ (lpsU :: lvlV :: lvlU :: nms7), ∃ o, H13 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨o_lpu, by dsimp only [H13]; simp [LkHeapMap.insert]⟩
    · obtain ⟨o, ho⟩ := hIn11 x hx; obtain ⟨o', ho', _⟩ := hLe11_13.1.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hNmU13 := liveNameIn_mono hLog13.1.1.1 hNmU12
  have hNmV13 := liveNameIn_mono (hLog11.1.1.1.trans hLe11_13.1.1) hNmV10
  refine lkCps_mono lkQuotMkLpsUVSpec_mono_q (univEnvAt_quotMkLpsUV_step hE13 hNmU13 hNmV13 h17) ?_
  rintro ⟨lpsUV, ⟨⟩⟩ m14 ⟨h18, hRes14⟩; dsimp only at h18 ⊢
  let pre11 := lpsUV :: lpsU :: lvlV :: lvlU :: nms7
  by_cases hlpuv0 : lpsUV = 0#64
  · rw [ite_eq_left hlpuv0] at h18 ⊢; exact hDecErr _ _ _ (by decide) h18
  rw [ite_eq_right hlpuv0] at h18 ⊢
  obtain ⟨H14, hN_lpuv, hLe13_14, hLpsUV14, hE14⟩ := hRes14 hlpuv0
  have hN_lpuv' : H13 lpsUV = none := hN_lpuv
  have hNd14 : pre11.Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn13 lpsUV hm; (by rw [hN_lpuv'] at ho; cases ho), hNd13⟩
  have hIn14 : ∀ x ∈ pre11, ∃ o, H14 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · rcases hLpsUV14 with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
      · exact ⟨o, ho⟩
      · cases hp
    · obtain ⟨o, ho⟩ := hIn13 x hx; obtain ⟨o', ho', _⟩ := hLe13_14.1.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hLe4_14 : LkHeapLeInc H4 H14 :=
    hLe5.trans (hLe6.trans (hLe7.trans (hLe79.trans (hLe9_11.trans (hLe11_13.trans hLe13_14)))))
  have hLe9_14 : LkHeapLeInc H9 H14 := hLe9_11.trans (hLe11_13.trans hLe13_14)
  have hLe11_14 : LkHeapLeInc H11 H14 := hLe11_13.trans hLe13_14
  have hLvU14 := liveLevelIn_mono hLe9_14.1.1 hLvU9
  have hLvV14 := liveLevelIn_mono hLe11_14.1.1 hLvV11
  have hLpsU14 := liveLpsIn_mono hLe13_14.1.1 hLpsU13
  have hNmQ14 := liveNameIn_mono hLe4_14.1.1 hNmQ4
  have hNmMk14 := liveNameIn_mono hLe4_14.1.1 hNmMk4
  have hNmL14 := liveNameIn_mono hLe4_14.1.1 hNmL4
  have hNmI14 := liveNameIn_mono hLe4_14.1.1 hNmI4
  have hNmEq14 := liveNameIn_mono
    (hLe6.trans (hLe7.trans (hLe79.trans (hLe9_11.trans (hLe11_13.trans hLe13_14))))).1.1 hNmEq5
  have hLe0_14 : LkHeapLeSticky H0 H14 := hLe0_4.trans hLe4_14.1
  have hNL_V14 : ∃ o, H14 nmV = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho, hnl⟩ := hV_nl10; (hLog11.1.trans hLe11_14).2 nmV o ho hnl
  have hNL_U14 : ∃ o, H14 nmU = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho, hnl⟩ := hU_nl8; (hLog9.1.trans hLe9_14).2 nmU o ho hnl
  have hNL_Q14 : ∃ o, H14 nmQ = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho, hnl⟩ := hNL_Q4; hLe4_14.2 nmQ o ho hnl
  exact lkEnvAddQuot_phase2 hMono hPin0 hLe0_14 hqif hChkPure hFrQ hFrMk hFrL hFrI
    hNd14 hIn14 hNL_V14 hNL_U14 hNL_Q14 hLvU14 hLvV14 hLpsU14 hLpsUV14
    hNmQ14 hNmMk14 hNmL14 hNmI14 hNmEq14 hE14 h18

private theorem lkEnvAddQuot_ok_step {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr : BitVec 64} {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64}
    {pinned : LkHeapMap → Prop} {lkenv : LkEnv} {m : Mem 64} {Q : Post [i32]}
    (hExt : AddDeclCoreExtCompat Γext) (hMono : StickyMonoPred pinned)
    (hqif : lkenv.quotInit = false)
    (hEnvDen : univAddDeclDenEnv rt addrs opsPtr pinned m envPtr lkenv)
    (hSpec : lkEnvAddQuotSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_find_rt" t4 t1) (rt, pool, envPtr, ()) m Q
      (fun _ _ _ _ => False)) :
    lkEnvAddQuotSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_find_rt" t4 t1) (rt, pool, envPtr, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧
        (rc = 0#32 → ∃ lkenv',
          univAddDeclDenEnv rt addrs opsPtr pinned m' envPtr lkenv' ∧
          lkEnvAddQuotPure lkenv = .ok lkenv'))
      (fun _ _ _ _ => False) := by
  let Γb := lkFullLayer3Base Γext Ψ ro
  let Qpost : Post [i32] := fun (rc, ()) m' => Q (rc, ()) m' ∧
    (rc = 0#32 → ∃ lkenv', univAddDeclDenEnv rt addrs opsPtr pinned m' envPtr lkenv' ∧
      lkEnvAddQuotPure lkenv = .ok lkenv')
  have hErrQ : ∀ e mx, e ≠ 0#32 → Q (e, ()) mx → Qpost (e, ()) mx := fun _ _ he hq =>
    ⟨hq, fun h0 => absurd h0 he⟩
  have hDecErr : ∀ os e mx, e ≠ 0#32 → lkDecList rt os (fun () m' => Q (e, ()) m') mx →
      lkDecList rt os (fun () m' => Qpost (e, ()) m') mx := fun _ _ _ he h =>
    lkDecList_mono rt _ h fun _ hq => hErrQ _ _ he hq
  have hStepNm : ∀ {H : LkHeapMap} {pre spec : BitVec 64} {preNm : LkName} {mx : Mem 64}
      {kErr : BitVec 32 → Mem 64 → Prop} {kOk : BitVec 64 → Mem 64 → Prop}
      {kErr' : BitVec 32 → Mem 64 → Prop} {kOk' : BitVec 64 → Mem 64 → Prop},
      (spec >>> 48).toNat ≤ 4 → UnivEnvAt rt addrs opsPtr envPtr lkenv false H mx →
      LiveNameIn H pre preNm →
      lkExpValCps lkQuotMkNameExpSpec (rt, pre, spec, ()) kErr kOk mx →
      (∀ e m', e ≠ 0#32 → kErr e m' → kErr' e m') →
      (∀ nm m' H', nm ≠ 0#64 → H nm = none → LkHeapLeInc H H' →
        (∀ eo, H pre = some eo → ∃ eo', H' pre = some eo' ∧ lkRcIsLastRef eo'.hdr.rc = false) →
        LiveNameIn H' nm (.str preNm (lkQuotPackedBytes (spec >>> 48).toNat
          (spec &&& 0xFFFFFFFF#64))) →
        UnivEnvAt rt addrs opsPtr envPtr lkenv false H' m' → kOk nm m' → kOk' nm m') →
      lkExpValCps lkQuotMkNameExpSpec (rt, pre, spec, ()) kErr' kOk' mx := by
    intro H pre spec preNm mx kErr kOk kErr' kOk' hbl hE hP hS hFE hFK
    dsimp only [lkExpValCps] at hS ⊢
    refine lkCps_mono lkQuotMkNameExpSpec_mono_q
      (univEnvAt_quotMkNameExp_step hbl hE hP (lkQuotMkNameExpSpec_err_ne0 hS)) ?_
    rintro ⟨ok, nm, e, ⟨⟩⟩ m' ⟨⟨hbr, hne⟩, hres⟩
    dsimp only at hbr ⊢; cases ok
    · rw [ite_eq_left rfl] at hbr ⊢; exact hFE e m' (hne rfl) hbr
    · rw [ite_eq_right (by decide : ¬ true = false)] at hbr ⊢
      obtain ⟨h0, H', _, _, _, _, hNone, _, _, _, _, _, hLog, hNL, hLive, hE', _⟩ := hres rfl
      exact hFK nm m' H' h0 hNone hLog.1 hNL hLive hE' hbr
  have hStepFresh : ∀ {H : LkHeapMap} {nm : BitVec 64} {nmVal : LkName} {mx : Mem 64}
      {kErr : BitVec 32 → Mem 64 → Prop} {kOk : Mem 64 → Prop}
      {kErr' : BitVec 32 → Mem 64 → Prop} {kOk' : Mem 64 → Prop},
      UnivEnvAt rt addrs opsPtr envPtr lkenv false H mx → LiveNameIn H nm nmVal →
      lkExpVoidCps lkQuotCheckFreshSpec (rt, pool, envPtr, nm, ()) kErr kOk mx →
      (∀ e m', e ≠ 0#32 → kErr e m' → kErr' e m') →
      (lkenv.contains nmVal = false → kOk mx → kOk' mx) →
      lkExpVoidCps lkQuotCheckFreshSpec (rt, pool, envPtr, nm, ()) kErr' kOk' mx := by
    intro H nm nmVal mx kErr kOk kErr' kOk' hE hNm hS hFE hFK
    dsimp only [lkExpVoidCps] at hS ⊢
    refine lkCps_mono lkQuotCheckFreshSpec_mono_q
      (univEnvAt_quotCheckFresh_step hE hNm (lkQuotCheckFreshSpec_err_ne0 hS)) ?_
    rintro ⟨ok, e, ⟨⟩⟩ m' ⟨⟨hbr, hne⟩, hres⟩
    dsimp only at hbr ⊢; cases ok
    · rw [ite_eq_left rfl] at hbr ⊢; exact hFE e m' (hne rfl) hbr
    · rw [ite_eq_right (by decide : ¬ true = false)] at hbr ⊢
      obtain ⟨rfl, hcf⟩ := hres rfl; exact hFK hcf hbr
  obtain ⟨H0, hPin0, hEnv0⟩ := denEnv_to_univEnvAt_exact hqif hEnvDen
  unfold lkEnvAddQuotSpec lkLeanEnvAddQuotSpec at hSpec ⊢
  dsimp only [lkCps] at hSpec ⊢
  by_cases hbad : rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left hbad] at hSpec ⊢; exact hErrQ _ _ (by decide) hSpec
  rw [ite_eq_right hbad] at hSpec ⊢
  dsimp only [lkEnvIsQuotInitSpec] at hSpec ⊢
  rcases hSpec with ⟨q, up, Rq, hmq, hbrQ⟩
  have hQ0 : (q &&& 1#32) = 0#32 ∧ up = 0#64 := by
    rcases hEnv0 with ⟨_, _, _, _, _, _, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, _, _, _,
      _, _, _, _, hqi0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem0⟩
    have h2 : ∃ F2, (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
      sep_pick hmem0
    obtain ⟨F2, hf2⟩ := h2; dsimp only [lkEnvFullMem, lkEnvStructMem] at hf2
    have hqEq : q = qi0 := by
      have l1 := loadVal_cell (t := i32) (by decide) (by rwa [sep_assoc] at hmq)
      have h3 : ∃ F3, (cell (t := i32) (envPtr + 32#64) qi0 ⋆ F3) m := by sep_pick hf2
      obtain ⟨F3, hf3⟩ := h3
      have l2 := loadVal_cell (t := i32) (by decide) hf3
      rw [l1] at l2; exact Option.some.inj l2
    have huEq : up = 0#64 := upCell64_det (by sep_pick hmq) (by sep_pick hf2)
    subst hqEq huEq; rw [hqif] at hqi0; exact ⟨by simpa using hqi0, rfl⟩
  refine ⟨q, up, Rq, hmq, ?_⟩
  rw [ite_eq_right (Classical.not_not.mpr hQ0.1), ite_eq_left hQ0.2] at hbrQ ⊢
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)] at hbrQ ⊢
  dsimp only [lkExpVoidCps] at hbrQ ⊢
  refine lkCps_mono (lkLeanCheckEqTypeSpec_mono_q (cSpec_mono Γb "lk_expr_eqv" t4 [i32])
      (cSpec_mono Γb "lk_env_find_rt" t4 t1))
    (univEnvAt_leanCheckEqType_step hExt hEnv0 hbrQ) ?_
  rintro ⟨okChk, errChk, ⟨⟩⟩ mChk ⟨hChk, hErrChk, hResChk⟩; dsimp only at hChk ⊢
  cases okChk
  · rw [ite_eq_left rfl] at hChk ⊢; exact hErrQ _ _ (hErrChk rfl) hChk
  rw [ite_eq_right (by decide : ¬ true = false)] at hChk ⊢
  obtain ⟨Hc, hLe0c, hEnvC_, hChkPure⟩ := hResChk rfl
  have hEnvC : UnivEnvAt rt addrs opsPtr envPtr lkenv false Hc mChk := univEnvAt_drop_exact hEnvC_
  refine hStepNm (by decide) hEnvC (preNm := .anonymous) rfl hChk hErrQ
    fun nmQ m1 H1 _ hN_Q hLe1 _ hNmQ1 hE1 h1 => ?_
  rw [quot_str_name_eqs.1] at hNmQ1
  have hQ_in1 : ∃ o, H1 nmQ = some o := (liveNameIn_heap_of_nonSc_q hNmQ1 (by
    rcases hNmQ1 with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; exact hns)).2
  refine hStepNm (by decide) hE1 hNmQ1 h1 (hDecErr _)
    fun nmMk m2 H2 _ hN_Mk hLe2 hNL_Q hNmMk2 hE2 h2 => ?_
  rw [quot_str_name_eqs.2.1] at hNmMk2
  have hQ_nl2 : ∃ o, H2 nmQ = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho⟩ := hQ_in1; hNL_Q o ho
  have hMk_in2 : ∃ o, H2 nmMk = some o := (liveNameIn_heap_of_nonSc_q hNmMk2 (by
    rcases hNmMk2 with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; exact hns)).2
  have hNd2 : ([nmMk, nmQ] : List (BitVec 64)).Nodup := by
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
    have := List.mem_singleton.mp hm; obtain ⟨o, ho⟩ := hQ_in1; rw [← this, hN_Mk] at ho; cases ho
  have hNmQ2 := liveNameIn_mono hLe2.1.1 hNmQ1
  refine hStepNm (by decide) hE2 hNmQ2 h2 (hDecErr _)
    fun nmL m3 H3 _ hN_L hLe3 _ hNmL3 hE3 h3 => ?_
  rw [quot_str_name_eqs.2.2.1] at hNmL3
  have hL_in3 : ∃ o, H3 nmL = some o := (liveNameIn_heap_of_nonSc_q hNmL3 (by
    rcases hNmL3 with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; exact hns)).2
  have hIn2_3 : ∀ x ∈ ([nmMk, nmQ] : List (BitVec 64)), ∃ o, H2 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact hMk_in2
    · exact (List.mem_singleton.mp hx) ▸ let ⟨o, ho, _⟩ := hQ_nl2; ⟨o, ho⟩
  have hNd3 : ([nmL, nmMk, nmQ] : List (BitVec 64)).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn2_3 nmL hm; (by rw [hN_L] at ho; cases ho), hNd2⟩
  have hNmQ3 := liveNameIn_mono hLe3.1.1 hNmQ2
  refine hStepNm (by decide) hE3 hNmQ3 h3 (hDecErr _)
    fun nmI m4 H4 _ hN_I hLe4 _ hNmI4 hE4 h4 => ?_
  rw [quot_str_name_eqs.2.2.2.1] at hNmI4
  have hI_in4 : ∃ o, H4 nmI = some o := (liveNameIn_heap_of_nonSc_q hNmI4 (by
    rcases hNmI4 with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; exact hns)).2
  have hIn3 : ∀ x ∈ ([nmL, nmMk, nmQ] : List (BitVec 64)), ∃ o, H3 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact hL_in3
    · obtain ⟨o, ho⟩ := hIn2_3 x hx; obtain ⟨o', ho', _⟩ := hLe3.1.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hNd4 : ([nmI, nmL, nmMk, nmQ] : List (BitVec 64)).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn3 nmI hm; (by rw [hN_I] at ho; cases ho), hNd3⟩
  have hIn4 : ∀ x ∈ ([nmI, nmL, nmMk, nmQ] : List (BitVec 64)), ∃ o, H4 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact hI_in4
    · obtain ⟨o, ho⟩ := hIn3 x hx; obtain ⟨o', ho', _⟩ := hLe4.1.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hNmQ4 := liveNameIn_mono hLe4.1.1 hNmQ3
  have hNmMk4 := liveNameIn_mono (hLe3.1.1.trans hLe4.1.1) hNmMk2
  have hNmL4 := liveNameIn_mono hLe4.1.1 hNmL3
  have hLe0_4 : LkHeapLeSticky H0 H4 :=
    hLe0c.trans (hLe1.1.trans (hLe2.1.trans (hLe3.1.trans hLe4.1)))
  have hNL_Q4 : ∃ o, H4 nmQ = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho, hnl⟩ := hQ_nl2; (hLe3.trans hLe4).2 nmQ o ho hnl
  refine hStepFresh hE4 hNmQ4 h4 (hDecErr _) fun hFrQ h5 =>
    hStepFresh hE4 hNmMk4 h5 (hDecErr _) fun hFrMk h6 =>
    hStepFresh hE4 hNmL4 h6 (hDecErr _) fun hFrL h7 =>
    hStepFresh hE4 hNmI4 h7 (hDecErr _) fun hFrI h8 =>
      lkEnvAddQuot_phase1b hMono hPin0 hLe0_4 hqif hChkPure hFrQ hFrMk hFrL hFrI
        hNd4 hIn4 hNL_Q4 hNmQ4 hNmMk4 hNmL4 hNmI4 hE4 h8


public section

/-- Complete `QuotHeapFaithful` proof on `univAddDeclDen` (`quot_flag_faithful` +
`quot_install_faithful`), with `0` `sorry`, `0` `maxHeartbeats`, `<= std3`. -/
theorem univAddDeclDen_quotHeapFaithful {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv}
    {lps : List LkName} {pinned : LkHeapMap → Prop} {lkenv : LkEnv}
    (hExt : AddDeclCoreExtCompat Γext) (hMono : StickyMonoPred pinned) :
    QuotHeapFaithful (univAddDeclDen rt addrs opsPtr env lkenv lps pinned)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_find_rt" t4 t1)
      rt pool envPtr lkenv where
  quot_flag_faithful := fun {m} {Q} hEnv hQi => by
    dsimp only [lkEnvIsQuotInitSpec] at hQi ⊢
    rcases hQi with ⟨q, up, Rq, hmq, hbr⟩
    rcases hEnv with ⟨_, _, _, _, _, _, _, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, _, _, _,
      _, _, _, _, _, hqi0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem0⟩
    have h2 : ∃ F2, (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
      sep_pick hmem0
    obtain ⟨F2, hf2⟩ := h2; dsimp only [lkEnvFullMem, lkEnvStructMem] at hf2
    have hqEq : q = qi0 := by
      have l1 := loadVal_cell (t := i32) (by decide) (by rwa [sep_assoc] at hmq)
      have h3 : ∃ F3, (cell (t := i32) (envPtr + 32#64) qi0 ⋆ F3) m := by sep_pick hf2
      obtain ⟨F3, hf3⟩ := h3
      have l2 := loadVal_cell (t := i32) (by decide) hf3
      rw [l1] at l2; exact Option.some.inj l2
    have huEq : up = 0#64 := upCell64_det (by sep_pick hmq) (by sep_pick hf2)
    subst hqEq huEq
    refine ⟨q, 0#64, Rq, hmq, ?_⟩
    by_cases h1 : (q &&& 1#32) ≠ 0#32
    · rw [ite_eq_left h1] at hbr ⊢
      have hqt : lkenv.quotInit = true := by rw [← hqi0]; simp [h1]
      exact ⟨hbr, rfl, ⟨fun _ => hqt, fun _ => by decide⟩⟩
    · rw [ite_eq_right h1, ite_eq_left rfl] at hbr ⊢
      have hqf : lkenv.quotInit = false := by rw [← hqi0]; simp [Classical.not_not.mp h1]
      exact ⟨hbr, rfl, ⟨fun h => absurd rfl h, fun h => Bool.noConfusion (hqf.symm.trans h)⟩⟩
  quot_install_faithful hqif := fun hEnv hAddQ => lkEnvAddQuot_ok_step hExt hMono hqif hEnv hAddQ

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 univAddDeclDen_quotHeapFaithful
