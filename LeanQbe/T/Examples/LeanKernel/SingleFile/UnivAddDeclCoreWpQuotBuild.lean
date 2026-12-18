/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBase
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Quot AST Constructor WP Steps on `UnivEnvAt` (`UnivAddDeclCoreWpQuotBuild`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) AST-constructor stepping lemmas for
`SingleFile/UnivAddDeclCoreWpQuot.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBuild

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpMut
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBase

/-! ## 0. Architecture Guard (`0` ISA Imports) -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let mods := env.header.moduleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !bad.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWpQuotBuild leaked forbidden ISA imports: {bad.toList}"

/-! ## 1. `LkHeapLeInc`, `FreshAllocLog`, & Universal Ctor/String Alloc Helpers -/

public section

/-- Heap preservation (`H ⊆_heap H'`) that also preserves `lkRcIsLastRef = false`. -/
@[expose] def LkHeapLeInc (H H' : LkHeapMap) : Prop :=
  (H ⊆_heap H') ∧
  ∀ p o, H p = some o → lkRcIsLastRef o.hdr.rc = false →
    ∃ o', H' p = some o' ∧ lkRcIsLastRef o'.hdr.rc = false

theorem LkHeapLeInc.refl (H : LkHeapMap) : LkHeapLeInc H H :=
  ⟨LkHeapLe.refl H, fun _ o ho hnl => ⟨o, ho, hnl⟩⟩

theorem LkHeapLeInc.trans {H1 H2 H3 : LkHeapMap}
    (h12 : LkHeapLeInc H1 H2) (h23 : LkHeapLeInc H2 H3) : LkHeapLeInc H1 H3 :=
  ⟨h12.1.trans h23.1, fun p o h1 hnl =>
    let ⟨o2, h2, hnl2⟩ := h12.2 p o h1 hnl
    h23.2 p o2 h2 hnl2⟩

theorem lkHeapLeInc_of_insert_fresh {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    (hnone : H p = none) : LkHeapLeInc H (H.insert p o) := by
  refine ⟨fun q oq _ hq => ?_, fun q oq hq hnl => ?_⟩
  · have hne : q ≠ p := fun he => by rw [he, hnone] at hq; cases hq
    exact ⟨oq, by simp [LkHeapMap.insert, hne, hq], rfl, rfl, rfl, rfl⟩
  · have hne : q ≠ p := fun he => by rw [he, hnone] at hq; cases hq
    exact ⟨oq, by simp [LkHeapMap.insert, hne, hq], hnl⟩

theorem lkHeapLeInc_of_inc {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    (ho : H p = some o) (hrc : o.hdr.rc ≠ 0#32) : LkHeapLeInc H (H.incAtN p 1) := by
  refine ⟨by unfold LkHeapMap.incAtN; rw [ho]; exact lkHeapLe_of_inc ho,
    fun q oq hq hnl => ?_⟩
  by_cases hqp : q = p
  · subst hqp; rw [ho] at hq; injection hq with he; subst he
    refine ⟨{ o with hdr := lkIncRcN o.hdr 1 }, ?_, lkIncRcN_one_not_lastRef hrc⟩
    unfold LkHeapMap.incAtN; rw [ho]; simp [LkHeapMap.insert]
  · refine ⟨oq, ?_, hnl⟩
    unfold LkHeapMap.incAtN; rw [ho]; simp [LkHeapMap.insert, hqp, hq]

theorem lkHeapLeInc_inc_nonLast {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    (ho : H p = some o) (hrc : o.hdr.rc ≠ 0#32) :
    ∃ o', (H.incAtN p 1) p = some o' ∧ lkRcIsLastRef o'.hdr.rc = false :=
  ⟨{ o with hdr := lkIncRcN o.hdr 1 },
    by unfold LkHeapMap.incAtN; rw [ho]; simp [LkHeapMap.insert], lkIncRcN_one_not_lastRef hrc⟩

/-- Every object newly allocated between `H0` and `H1` only has non-scalar children that are either
newly allocated or recorded in `Ext x c`. -/
@[expose] def FreshAllocLog (H0 H1 : LkHeapMap) (Ext : BitVec 64 → BitVec 64 → Prop) : Prop :=
  LkHeapLeInc H0 H1 ∧
  ∀ x o, H0 x = none → H1 x = some o →
    ∀ c ∈ o.pay.children, c ≠ 0#64 → isTaggedScalar c = false →
      (H0 c = none ∧ ∃ oc, H1 c = some oc) ∨ Ext x c

theorem FreshAllocLog.refl (H : LkHeapMap) : FreshAllocLog H H (fun _ _ => False) :=
  ⟨LkHeapLeInc.refl H, fun _ _ hn hs => by rw [hn] at hs; cases hs⟩

theorem FreshAllocLog.mono {H0 H1 : LkHeapMap} {E1 E2 : BitVec 64 → BitVec 64 → Prop}
    (h : FreshAllocLog H0 H1 E1) (himp : ∀ x c, E1 x c → E2 x c) : FreshAllocLog H0 H1 E2 :=
  ⟨h.1, fun x o hn hs c hc hc0 hcns => (h.2 x o hn hs c hc hc0 hcns).elim Or.inl
    (fun he => Or.inr (himp x c he))⟩

theorem FreshAllocLog.trans {H0 H1 H2 : LkHeapMap} {E1 E2 : BitVec 64 → BitVec 64 → Prop}
    (h01 : FreshAllocLog H0 H1 E1) (h12 : FreshAllocLog H1 H2 E2) :
    FreshAllocLog H0 H2 (fun x c => E1 x c ∨ (H1 x = none ∧ E2 x c)) := by
  refine ⟨h01.1.trans h12.1, fun x o h0x h2x c hc hc0 hcns => ?_⟩
  cases h1x : H1 x with
  | some o1 =>
    obtain ⟨o2, h2x', hpay, _, _, _⟩ := h12.1.1 x o1 trivial h1x
    rw [h2x] at h2x'; injection h2x' with he; subst he
    rcases h01.2 x o1 h0x h1x c (hpay ▸ hc) hc0 hcns with ⟨h0c, oc, h1c⟩ | he1
    · obtain ⟨oc2, h2c, _⟩ := h12.1.1 c oc trivial h1c
      exact Or.inl ⟨h0c, oc2, h2c⟩
    · exact Or.inr (Or.inl he1)
  | none =>
    rcases h12.2 x o h1x h2x c hc hc0 hcns with ⟨h1c, oc, h2c⟩ | he2
    · have h0c : H0 c = none := by
        cases hc0' : H0 c with
        | none => rfl
        | some o0 =>
          obtain ⟨_, h1c', _⟩ := h01.1.1 c o0 trivial hc0'; rw [h1c] at h1c'; cases h1c'
      exact Or.inl ⟨h0c, oc, h2c⟩
    · exact Or.inr (Or.inr ⟨h1x, he2⟩)

theorem freshAllocLog_of_inc {H : LkHeapMap} {p : BitVec 64}
    (hIn : p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ eo, H p = some eo ∧ eo.hdr.rc ≠ 0#32)
    (hNone : p = 0#64 ∨ isTaggedScalar p = true → H p = none) :
    FreshAllocLog H (H.incAtN p 1) (fun _ _ => False) := by
  rcases hIn with h0 | hsc | ⟨eo, heo, hrc⟩
  · have hEq : H.incAtN p 1 = H := by unfold LkHeapMap.incAtN; rw [hNone (Or.inl h0)]
    rw [hEq]; exact FreshAllocLog.refl H
  · have hEq : H.incAtN p 1 = H := by unfold LkHeapMap.incAtN; rw [hNone (Or.inr hsc)]
    rw [hEq]; exact FreshAllocLog.refl H
  · refine ⟨lkHeapLeInc_of_inc heo hrc, fun x o hnx hsx => ?_⟩
    unfold LkHeapMap.incAtN at hsx; rw [heo] at hsx
    by_cases hxp : x = p
    · subst hxp; rw [hnx] at heo; cases heo
    · simp only [LkHeapMap.insert, hxp, ↓reduceIte] at hsx; rw [hnx] at hsx; cases hsx

theorem freshAllocLog_of_alloc {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    (hnone : H p = none) :
    FreshAllocLog H (H.insert p o)
      (fun x c => x = p ∧ c ∈ o.pay.children ∧ c ≠ 0#64 ∧ isTaggedScalar c = false) := by
  refine ⟨lkHeapLeInc_of_insert_fresh hnone, fun x ox hnx hsx c hc hc0 hcns => ?_⟩
  by_cases hxp : x = p
  · subst hxp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hsx; subst hsx
    exact Or.inr ⟨rfl, hc, hc0, hcns⟩
  · simp only [LkHeapMap.insert, hxp, ↓reduceIte] at hsx; rw [hnx] at hsx; cases hsx

theorem freshAllocLog_to_tempDagWf {H0 H1 : LkHeapMap}
    {Ext : BitVec 64 → BitVec 64 → Prop} {B : BitVec 64 → Prop} {parent : BitVec 64 → BitVec 64}
    (hLog : FreshAllocLog H0 H1 Ext)
    (hBIn0 : ∀ b, B b → b ≠ 0#64 ∧ isTaggedScalar b = false ∧ ∃ o, H0 b = some o)
    (hBNotLast : ∀ b, B b → ∃ o, H1 b = some o ∧ lkRcIsLastRef o.hdr.rc = false)
    (hExt : ∀ x c, Ext x c → B c ∧ x = parent c)
    (hCnt : ∀ b o, B b → H1 (parent b) = some o → o.pay.children.count b ≤ 1) :
    TempDagWf H1 (fun x => H0 x = none ∧ ∃ o, H1 x = some o) B parent := by
  refine ⟨fun x ⟨h0x, _⟩ hBx => ?_, fun x o ⟨h0x, _⟩ h1x c hc hc0 hcns => ?_,
    hBNotLast, fun b x o hBb ⟨h0x, _⟩ h1x hmb => ?_, hCnt⟩
  · obtain ⟨_, _, o0, ho0⟩ := hBIn0 x hBx; rw [h0x] at ho0; cases ho0
  · rcases hLog.2 x o h0x h1x c hc hc0 hcns with hD | he
    · exact Or.inl hD
    · exact Or.inr (hExt x c he).1
  · obtain ⟨hb0, hbns, o0, ho0⟩ := hBIn0 b hBb
    rcases hLog.2 x o h0x h1x b hmb hb0 hbns with ⟨h0b, _⟩ | he
    · rw [h0b] at ho0; cases ho0
    · exact (hExt x b he).2

/-- Enhanced `lkIncSpec` step on `UnivEnvAt` exposing `FreshAllocLog`, `NonLastRef` on `o`, and
universal `EnvSlotsIn` preservation. -/
theorem univEnvAt_inc_step_full {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr o : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {m : Mem 64} {Q : Post []}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hIn : o = 0#64 ∨ isTaggedScalar o = true ∨ ∃ eo, H o = some eo)
    (hInc : lkIncSpec (o, ()) m Q (fun _ _ _ _ => False)) :
    lkIncSpec (o, ()) m
      (fun () m' =>
        Q () m' ∧
        FreshAllocLog H (H.incAtN o 1) (fun _ _ => False) ∧
        (∀ eo, H o = some eo →
          ∃ eo', (H.incAtN o 1) o = some eo' ∧ lkRcIsLastRef eo'.hdr.rc = false) ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.incAtN o 1) m' ∧
        (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m'))
      (fun _ _ _ _ => False) := by
  have hInv := univEnvAt_to_liveHeapInv hEnv
  have hNoneTriv : o = 0#64 ∨ isTaggedScalar o = true → H o = none := fun htr => by
    cases hho : H o with
    | none => rfl
    | some eo =>
      have w := lkLiveHeapInv_wf hInv o eo hho
      rcases htr with rfl | hsc
      · exact absurd rfl w.1
      · rw [w.2] at hsc; cases hsc
  have hRcOf : ∀ eo, H o = some eo → eo.hdr.rc ≠ 0#32 := fun eo heo => by
    obtain ⟨_, hF0⟩ := hInv
    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hF0
    exact (hwf o eo heo).2.2.2.1
  have hLog : FreshAllocLog H (H.incAtN o 1) (fun _ _ => False) :=
    freshAllocLog_of_inc (hIn.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl)
      (fun ⟨eo, heo⟩ => Or.inr (Or.inr ⟨eo, heo, hRcOf eo heo⟩))) hNoneTriv
  have hNL : ∀ eo, H o = some eo →
      ∃ eo', (H.incAtN o 1) o = some eo' ∧ lkRcIsLastRef eo'.hdr.rc = false :=
    fun eo heo => lkHeapLeInc_inc_nonLast heo (hRcOf eo heo)
  have hStep := univEnvAt_inc_step hEnv hIn hInc
  dsimp only [lkIncSpec] at hStep ⊢
  by_cases htriv : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left htriv] at hStep ⊢
    exact ⟨hStep.1, hLog, hNL, hStep.2.2, fun _ h => h⟩
  · rw [ite_eq_right htriv] at hStep ⊢
    obtain ⟨eo, heo⟩ := (hIn.resolve_left (fun h => htriv (Or.inl h))).resolve_left
      (fun h => htriv (Or.inr h))
    rcases hStep with ⟨hdr, R, hm, hk⟩
    obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
    have hHdrEq : hdr = eo.hdr := by
      obtain ⟨Fo, hoSep⟩ := lkLiveHeapInv_obj_sep hInv heo
      dsimp only [LkHeapObj.atPtr] at hoSep; rw [sep_assoc] at hoSep
      exact upHdrAt_det ⟨R, hm⟩ ⟨_, hoSep⟩
    subst hHdrEq
    refine ⟨eo.hdr, Eq mR, hmR, fun m' hm' => ?_⟩
    have hRes := hk m' (by
      obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp hm'
      exact sep_iff.mpr ⟨ma, mR, hu, hd, ha, hR⟩)
    have hForm : lkIncRcN eo.hdr 1 = { eo.hdr with rc := (lkIncRcN eo.hdr 1).rc } := by
      unfold lkIncRcN; split
      · rfl
      · split
        · split <;> rfl
        · split
          · rfl
          · split <;> rfl
    exact ⟨hRes.1, hLog, hNL, hRes.2.2, fun H_ref hRef =>
      envSlotsIn_preserve_hdr heo hEnv hRef hmR (hForm ▸ hm')⟩

end

/-! ## 2. Byte / Cell Equalities, Read-Only `*At` Extraction, & Data-Word Equalities -/

private theorem cell64_eq_bytes_scalar64 (p v : BitVec 64) :
    cell64 p v = bytes p (scalarToBytes i64 v) := rfl

private theorem scalar64_len (v : BitVec 64) : (scalarToBytes i64 v).length = 8 :=
  scalarToBytes_length i64 v

private theorem bytes_nil_q (a : BitVec 64) : bytes a [] = emp := (eq_nil_At a).symm

private theorem bytes_append_q (a : BitVec 64) (xs ys : List UInt8)
    (h : xs.length + ys.length ≤ 2 ^ 64) :
    bytes a (xs ++ ys) = (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) :=
  Mem.At_append_sep xs ys a h

private theorem array64_one_q (p a : BitVec 64) : array64 p [a] = cell64 p a := by
  dsimp only [array64]; rw [sep_emp]

private theorem array64_two_q (p a b : BitVec 64) :
    array64 p [a, b] = (cell64 p a ⋆ cell64 (p + 8#64) b) := by
  dsimp only [array64]; rw [sep_emp]; rfl

private theorem array64_three_q (p a b c : BitVec 64) :
    array64 p [a, b, c] = (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) := by
  dsimp only [array64]
  rw [sep_emp, BitVec.add_assoc, show (8 : BitVec 64) + 8 = 16#64 from rfl,
    show (8 : BitVec 64) = 8#64 from rfl, ← sep_assoc]

private theorem lkTwoZoneCtor_mono_q {H1 H2 : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} (hle : H1 ⊆_heap H2)
    (h : LkTwoZoneCtor H1 LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H2 LkPersistMap.empty p tag objs sc := by
  rcases h with ⟨hp0, hpns, ⟨o, ho, ht, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨o', ho', hp', ht', ho2, _⟩ := hle p o trivial ho
    exact ⟨hp0, hpns, Or.inl ⟨o', ho', by rw [ht', ht], by rw [ho2, hoth], by rw [hp', hpay]⟩⟩
  · cases hp

private theorem lkListRealizes_mono_q {α : Type} {H1 H2 : LkHeapMap}
    {R_el : LkHeapMap → α → BitVec 64 → Prop}
    (hle : H1 ⊆_heap H2)
    (hMonoEl : ∀ {x p}, R_el H1 x p → R_el H2 x p) :
    ∀ {xs : List α} {p : BitVec 64},
      LkListRealizes H1 LkPersistMap.empty (R_el H1) xs p →
      LkListRealizes H2 LkPersistMap.empty (R_el H2) xs p
  | [], _, h => h
  | _ :: _, _, ⟨hp, tp, hc, hb, hr⟩ =>
    ⟨hp, tp, lkTwoZoneCtor_mono_q hle hc, hMonoEl hb, lkListRealizes_mono_q hle hMonoEl hr⟩

private theorem cell8_eq_bytes_u8 (p : BitVec 64) (b : BitVec 8) :
    cell (t := i8) p b = bytes p [b.toNat.toUInt8] := by
  unfold cell bytes; dsimp only [Ty.size, Ty.bytes, toBits, scalarToBytes]
  have h : ∀ x : BitVec 8, Int.toBytes 1 (BitVec.setWidth 8 x).toInt = [x.toNat.toUInt8] := by
    decide
  rw [h b]

private theorem allocCap_le_64 {al : Nat} (hle : al ≤ 64) : allocCap al ≤ 2 ^ 64 := by
  have h : ∀ n : Fin 65, allocCap n.val ≤ 2 ^ 64 := by decide
  exact h ⟨al, by omega⟩

private theorem univEnvAt_alloc_ctor {rt p : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {regs regs' : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {k : Nat}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8} {cap : Nat}
    {m m' mR : Mem 64}
    (htag : tag ≤ lkMaxCtorTag) (hobjs : objs.length ≤ 4) (hsc : sc.length ≤ 9)
    (hp0 : p ≠ 0#64) (hpns : isTaggedScalar p = false) (hpal : p.toNat % 16 = 0)
    (hcapGe : lkCtorAlignedSize objs.length sc.length ≤ cap)
    (hcapEq : cap = allocCap (lkCtorAlignedSize objs.length sc.length))
    (hfresh : live p = none)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := k } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag objs.length sc.length) ⋆
      array64 (p + 8#64) objs ⋆
      bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
      region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
        (cap - (8 + objs.length * 8 + sc.length)) ⋆ Eq mR) m') :
    let o : LkHeapObj :=
      { hdr := lkMkCtorHdr tag objs.length sc.length, cap := cap, pay := .ctor objs sc }
    H p = none ∧
    FreshAllocLog H (H.insert p o)
      (fun x c => x = p ∧ c ∈ objs ∧ c ≠ 0#64 ∧ isTaggedScalar c = false) ∧
    LkTwoZoneCtor (H.insert p o) LkPersistMap.empty p tag objs sc ∧
    UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.insert p o) m' ∧
    (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m') := by
  dsimp only
  let o : LkHeapObj :=
    { hdr := lkMkCtorHdr tag objs.length sc.length, cap := cap, pay := .ctor objs sc }
  have halLe64 : lkCtorAlignedSize objs.length sc.length ≤ 64 := by
    unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; omega
  have hcap64 : cap ≤ 2 ^ 64 := hcapEq ▸ allocCap_le_64 halLe64
  have hrawLe : 8 + objs.length * 8 + sc.length ≤ lkCtorAlignedSize objs.length sc.length := by
    unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; omega
  have hwfO : o.pay.Wf o.hdr o.cap := by
    dsimp only [o, LkObjPayload.Wf, lkMkCtorHdr]
    have htLt : tag < 256 := by unfold lkMaxCtorTag at htag; omega
    have hoLt : objs.length < 256 := by omega
    refine ⟨?_, ?_, ?_, by omega, hcap64⟩
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htLt]; exact htag
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoLt]
    · unfold lkMaxCtorNumObjs; omega
  have hcsO : LkObjCsSzWf o := lkObjCsSzWf_mkCtor (by omega) hcapGe
  have hmO : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mR) m' := by
    dsimp only [o, LkHeapObj.atPtr, LkObjPayload.atPtr]
    have e : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := k } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag objs.length sc.length) ⋆
        array64 (p + 8#64) objs ⋆
        bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
        region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
          (cap - (8 + objs.length * 8 + sc.length)) ⋆ Eq mR) =
      (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := k } ⋆
        (LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag objs.length sc.length) ⋆
         (array64 (p + 8#64) objs ⋆
          bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
          region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
            (cap - (8 + objs.length * 8 + sc.length)))) ⋆ Eq mR) := by ac_rfl
    exact e ▸ hm'
  obtain ⟨hHnone, _, hEnv'⟩ :=
    univEnvAt_alloc_obj hp0 hpns hpal
      (by simp [lkMkCtorHdr] : (lkMkCtorHdr tag objs.length sc.length).rc ≠ 0#32)
      hwfO hcsO rfl hfresh hEnv hm hmO
  have hCtor : LkTwoZoneCtor (H.insert p o) LkPersistMap.empty p tag objs sc := by
    refine ⟨hp0, hpns, Or.inl ⟨o, by simp [LkHeapMap.insert], ?_, ?_, rfl⟩⟩
    · dsimp only [o, lkMkCtorHdr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxCtorTag at htag; omega)]
    · dsimp only [o, lkMkCtorHdr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hHnone, freshAllocLog_of_alloc hHnone, hCtor, hEnv',
    fun H_ref hRef => envSlotsIn_preserve_alloc hEnv hRef hm hmO⟩

private theorem univEnvAt_alloc_string {rt s : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {regs regs' : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {k : Nat}
    {bs : List UInt8} {ulen : BitVec 64} {cap : Nat} {m m' mR : Mem 64}
    (hlen : bs.length ≤ 4)
    (hs0 : s ≠ 0#64) (hsns : isTaggedScalar s = false) (hsal : s.toNat % 16 = 0)
    (hcapGe : 32 + (bs.length + 1) ≤ cap) (hcapEq : cap = allocCap (32 + (bs.length + 1)))
    (hfresh : live s = none)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' (live.insert s cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := k } ⋆
      LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
      cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
      cell64 (s + 16#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
      cell64 (s + 24#64) ulen ⋆
      bytes (s + 32#64) (bs ++ [0]) ⋆
      region (s + BitVec.ofNat 64 (32 + (bs.length + 1)))
        (cap - (32 + (bs.length + 1))) ⋆ Eq mR) m') :
    let o : LkHeapObj :=
      { hdr := lkMkStringHdr, cap := cap,
        pay := .string (bs.length + 1) (bs.length + 1) ulen.toNat (bs ++ [0]) }
    H s = none ∧
    FreshAllocLog H (H.insert s o) (fun _ _ => False) ∧
    LiveStrIn (H.insert s o) s bs ∧
    UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.insert s o) m' ∧
    (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m') := by
  dsimp only
  let o : LkHeapObj :=
    { hdr := lkMkStringHdr, cap := cap,
      pay := .string (bs.length + 1) (bs.length + 1) ulen.toNat (bs ++ [0]) }
  have hcap64 : cap ≤ 2 ^ 64 := hcapEq ▸ allocCap_le_64 (by omega)
  have hwfO : o.pay.Wf o.hdr o.cap := by
    dsimp only [o, LkObjPayload.Wf, lkMkStringHdr, lkTagString]
    exact ⟨rfl, by omega, Nat.le_refl _, by simp, hcapGe, hcap64⟩
  have hcsO : LkObjCsSzWf o := fun _ _ h => by cases h
  have hmO : (MultiHeapInv rt regs' (live.insert s o.cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr s ⋆ Eq mR) m' := by
    dsimp only [o, LkHeapObj.atPtr, LkObjPayload.atPtr]
    have hdl : (bs ++ [0]).length = bs.length + 1 := by simp
    rw [hdl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e : (MultiHeapInv rt regs' (live.insert s cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := k } ⋆
        LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
        cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
        cell64 (s + 16#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
        cell64 (s + 24#64) ulen ⋆
        bytes (s + 32#64) (bs ++ [0]) ⋆
        region (s + BitVec.ofNat 64 (32 + (bs.length + 1)))
          (cap - (32 + (bs.length + 1))) ⋆ Eq mR) =
      (MultiHeapInv rt regs' (live.insert s cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := k } ⋆
        (LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
         (cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
          cell64 (s + 16#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
          cell64 (s + 24#64) ulen ⋆
          bytes (s + 32#64) (bs ++ [0]) ⋆
          region (s + BitVec.ofNat 64 (32 + (bs.length + 1)))
            (cap - (32 + (bs.length + 1))))) ⋆ Eq mR) := by ac_rfl
    exact e ▸ hm'
  obtain ⟨hHnone, _, hEnv'⟩ :=
    univEnvAt_alloc_obj hs0 hsns hsal (by decide : lkMkStringHdr.rc ≠ 0#32)
      hwfO hcsO rfl hfresh hEnv hm hmO
  have hStr : LiveStrIn (H.insert s o) s bs :=
    ⟨hs0, hsns, by omega, Or.inl ⟨o, bs.length + 1, bs.length + 1, ulen.toNat,
      by simp [LkHeapMap.insert], rfl, rfl, rfl⟩⟩
  have hLog : FreshAllocLog H (H.insert s o) (fun _ _ => False) :=
    (freshAllocLog_of_alloc hHnone).mono fun _ _ ⟨_, hc, _, _⟩ => by cases hc
  exact ⟨hHnone, hLog, hStr, hEnv', fun H_ref hRef => envSlotsIn_preserve_alloc hEnv hRef hm hmO⟩

private theorem liveCtor_objDataAt {rt p d : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {tag : Nat} {objs : List (BitVec 64)} {tail : List UInt8}
    (hInv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs (scalarToBytes i64 d ++ tail))
    (hLen : objs.length < 256) (hTail : tail.length ≤ 16) :
    ∃ hdr : LeanObjHdr, lkExprObjDataAt p hdr d m := by
  rcases hc with ⟨_, _, ⟨o, ho, _, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨F, hSep⟩ := lkLiveHeapInv_obj_sep hInv ho
    dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay] at hSep
    dsimp only [LkObjPayload.atPtr] at hSep
    rw [bytes_append_q _ _ _ (by rw [scalar64_len]; omega)] at hSep
    have hOff : p + 8#64 + (o.hdr.other.setWidth 64 <<< 3) =
        p + BitVec.ofNat 64 (8 + objs.length * 8) := by
      have hoBv : o.hdr.other.setWidth 64 = BitVec.ofNat 64 objs.length := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, hoth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
      rw [hoBv, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [← cell64_eq_bytes_scalar64] at hSep
    refine ⟨o.hdr, array64 (p + 8#64) objs ⋆
      bytes (p + BitVec.ofNat 64 (8 + objs.length * 8) +
        BitVec.ofNat 64 (scalarToBytes i64 d).length) tail ⋆
      region (p + BitVec.ofNat 64 (8 + objs.length * 8 + (scalarToBytes i64 d ++ tail).length))
        (o.cap - (8 + objs.length * 8 + (scalarToBytes i64 d ++ tail).length)) ⋆ F, ?_⟩
    rw [hOff]
    have e : ((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
        (array64 (p + 8#64) objs ⋆
         (cell64 (p + BitVec.ofNat 64 (8 + objs.length * 8)) d ⋆
          bytes (p + BitVec.ofNat 64 (8 + objs.length * 8) +
            BitVec.ofNat 64 (scalarToBytes i64 d).length) tail) ⋆
         region (p + BitVec.ofNat 64 (8 + objs.length * 8 + (scalarToBytes i64 d ++ tail).length))
           (o.cap - (8 + objs.length * 8 + (scalarToBytes i64 d ++ tail).length)))) ⋆ F) =
      (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
        cell64 (p + BitVec.ofNat 64 (8 + objs.length * 8)) d ⋆
        (array64 (p + 8#64) objs ⋆
         bytes (p + BitVec.ofNat 64 (8 + objs.length * 8) +
           BitVec.ofNat 64 (scalarToBytes i64 d).length) tail ⋆
         region (p + BitVec.ofNat 64 (8 + objs.length * 8 + (scalarToBytes i64 d ++ tail).length))
           (o.cap - (8 + objs.length * 8 + (scalarToBytes i64 d ++ tail).length)) ⋆ F)) := by
      ac_rfl
    exact e ▸ hSep
  · cases hp

public section

theorem liveNameIn_hashAt {rt p : BitVec 64} {H : LkHeapMap} {m : Mem 64} {nm : LkName}
    (hInv : LkLiveHeapInv rt H m) (h : LiveNameIn H p nm) : lkNameHashAt p nm.hash m := by
  cases nm with
  | anonymous =>
    subst h; dsimp only [lkNameHashAt, LkName.hash]; rw [ite_eq_left (by decide)]
  | str pre s =>
    rcases h with ⟨pp, sp, hc, _, _⟩
    dsimp only [lkNameHashAt]; rw [ite_eq_right (by rw [hc.2.1]; decide)]
    obtain ⟨hdr, F, hm⟩ :=
      liveCtor_objDataAt hInv (tail := []) (by simpa using hc) (by simp) (by simp)
    rcases hc with ⟨_, _, ⟨o, ho, _, hoth, _⟩ | ⟨_, hp, _⟩⟩
    · have hHdr : hdr = o.hdr := by
        obtain ⟨Fo, hoSep⟩ := lkLiveHeapInv_obj_sep hInv ho
        dsimp only [LkHeapObj.atPtr] at hoSep; rw [sep_assoc] at hoSep
        exact upHdrAt_det ⟨_, by rwa [sep_assoc] at hm⟩ ⟨_, hoSep⟩
      subst hHdr
      have h24 : p + 8#64 + (o.hdr.other.setWidth 64 <<< 3) = p + 24#64 := by
        have ho2 : o.hdr.other = 2#8 := BitVec.eq_of_toNat_eq hoth
        rw [ho2, BitVec.add_assoc]; rfl
      rw [h24] at hm
      exact ⟨LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ F,
        (by ac_rfl : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell64 (p + 24#64) _ ⋆ F) =
          (cell64 (p + 24#64) _ ⋆ (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ F))) ▸ hm⟩
    · cases hp
  | num pre n =>
    rcases h with ⟨pp, np, hc, _, _⟩
    dsimp only [lkNameHashAt]; rw [ite_eq_right (by rw [hc.2.1]; decide)]
    obtain ⟨hdr, F, hm⟩ :=
      liveCtor_objDataAt hInv (tail := []) (by simpa using hc) (by simp) (by simp)
    rcases hc with ⟨_, _, ⟨o, ho, _, hoth, _⟩ | ⟨_, hp, _⟩⟩
    · have hHdr : hdr = o.hdr := by
        obtain ⟨Fo, hoSep⟩ := lkLiveHeapInv_obj_sep hInv ho
        dsimp only [LkHeapObj.atPtr] at hoSep; rw [sep_assoc] at hoSep
        exact upHdrAt_det ⟨_, by rwa [sep_assoc] at hm⟩ ⟨_, hoSep⟩
      subst hHdr
      have h24 : p + 8#64 + (o.hdr.other.setWidth 64 <<< 3) = p + 24#64 := by
        have ho2 : o.hdr.other = 2#8 := BitVec.eq_of_toNat_eq hoth
        rw [ho2, BitVec.add_assoc]; rfl
      rw [h24] at hm
      exact ⟨LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ F,
        (by ac_rfl : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell64 (p + 24#64) _ ⋆ F) =
          (cell64 (p + 24#64) _ ⋆ (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ F))) ▸ hm⟩
    · cases hp

theorem liveLevelIn_dataAt {rt u : BitVec 64} {H : LkHeapMap} {m : Mem 64} {lv : LkLevel}
    (hInv : LkLiveHeapInv rt H m) (h : LiveLevelIn H u lv) : lkLevelDataAt u lv.data m := by
  cases lv with
  | zero =>
    subst h; dsimp only [lkLevelDataAt, LkLevel.data]; rw [ite_eq_left (by decide)]; decide
  | succ u' =>
    rcases h with ⟨up, hc, _⟩; dsimp only [lkLevelDataAt]
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    exact liveCtor_objDataAt hInv (tail := []) (by simpa using hc) (by simp) (by simp)
  | max u' v' =>
    rcases h with ⟨up, vp, hc, _, _⟩; dsimp only [lkLevelDataAt]
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    exact liveCtor_objDataAt hInv (tail := []) (by simpa using hc) (by simp) (by simp)
  | imax u' v' =>
    rcases h with ⟨up, vp, hc, _, _⟩; dsimp only [lkLevelDataAt]
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    exact liveCtor_objDataAt hInv (tail := []) (by simpa using hc) (by simp) (by simp)
  | param n =>
    rcases h with ⟨np, hc, _⟩; dsimp only [lkLevelDataAt]
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    exact liveCtor_objDataAt hInv (tail := []) (by simpa using hc) (by simp) (by simp)
  | mvar n =>
    rcases h with ⟨np, hc, _⟩; dsimp only [lkLevelDataAt]
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    exact liveCtor_objDataAt hInv (tail := []) (by simpa using hc) (by simp) (by simp)

theorem liveLevelListIn_memAt {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64} :
    ∀ {us : List LkLevel} {p : BitVec 64},
      LkLiveHeapInv rt H m →
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us p →
      lkLevelListMemAt p (us.map LkLevel.data) m
  | [], p, _, h => by subst h; dsimp only [List.map, lkLevelListMemAt]; decide
  | u :: rest, p, hInv, h => by
    rcases h with ⟨hp, tp, hc, hu, hrest⟩
    dsimp only [List.map, lkLevelListMemAt]
    refine ⟨hc.2.1, hp, tp, ?_⟩
    rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hpp, _⟩⟩
    · obtain ⟨F, hSep⟩ := lkLiveHeapInv_obj_sep hInv ho
      dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay] at hSep
      dsimp only [LkObjPayload.atPtr, array64] at hSep
      rw [BitVec.add_assoc] at hSep
      refine ⟨LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ bytes (p + 24#64) [] ⋆
          region (p + 24#64) (o.cap - 24) ⋆ F, ?_,
        liveLevelIn_dataAt hInv hu, liveLevelListIn_memAt hInv hrest⟩
      simp only [sep_emp] at hSep
      have e : ((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
          ((cell64 (p + 8#64) hp ⋆ cell64 (p + 16#64) tp) ⋆
           bytes (p + 24#64) [] ⋆ region (p + 24#64) (o.cap - 24))) ⋆ F) =
        (cell64 (p + 8#64) hp ⋆ cell64 (p + 16#64) tp ⋆
          (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ bytes (p + 24#64) [] ⋆
           region (p + 24#64) (o.cap - 24) ⋆ F)) := by ac_rfl
      exact e ▸ hSep
    · cases hpp

theorem liveExprIn_objDataAt {rt p : BitVec 64} {H : LkHeapMap} {m : Mem 64} {e : LkExpr}
    (hInv : LkLiveHeapInv rt H m) (h : LiveExprIn H p e) :
    ∃ hdr : LeanObjHdr, lkExprObjDataAt p hdr e.data m := by
  cases e with
  | bvar _ =>
    rcases h with ⟨_, hc, _, _⟩
    exact liveCtor_objDataAt hInv (tail := []) (by simpa using hc) (by simp) (by simp)
  | fvar _ =>
    rcases h with ⟨_, hc, _⟩
    exact liveCtor_objDataAt hInv (tail := []) (by simpa using hc) (by simp) (by simp)
  | mvar _ =>
    rcases h with ⟨_, hc, _⟩
    exact liveCtor_objDataAt hInv (tail := []) (by simpa using hc) (by simp) (by simp)
  | sort _ =>
    rcases h with ⟨_, hc, _, _⟩
    exact liveCtor_objDataAt hInv (tail := []) (by simpa using hc) (by simp) (by simp)
  | const _ _ =>
    rcases h with ⟨_, _, hc, _, _, _⟩
    exact liveCtor_objDataAt hInv (tail := []) (by simpa using hc) (by simp) (by simp)
  | app _ _ =>
    rcases h with ⟨_, _, hc, _, _⟩
    exact liveCtor_objDataAt hInv (tail := []) (by simpa using hc) (by simp) (by simp)
  | lam _ _ _ _ =>
    rcases h with ⟨_, _, _, hc, _, _, _⟩
    exact liveCtor_objDataAt hInv hc (by simp) (by simp)
  | forallE _ _ _ _ =>
    rcases h with ⟨_, _, _, hc, _, _, _⟩
    exact liveCtor_objDataAt hInv hc (by simp) (by simp)
  | letE _ _ _ _ _ =>
    rcases h with ⟨_, _, _, _, hc, _, _, _, _⟩
    exact liveCtor_objDataAt hInv hc (by simp) (by simp)
  | lit _ =>
    rcases h with ⟨_, hc, _⟩
    exact liveCtor_objDataAt hInv (tail := []) (by simpa using hc) (by simp) (by simp)
  | mdata _ _ =>
    rcases h with ⟨_, _, hc, _, _⟩
    exact liveCtor_objDataAt hInv (tail := []) (by simpa using hc) (by simp) (by simp)
  | proj _ _ _ =>
    rcases h with ⟨_, _, _, hc, _, _, _⟩
    exact liveCtor_objDataAt hInv (tail := []) (by simpa using hc) (by simp) (by simp)

theorem lkLevelSuccData_eq (u : LkLevel) : lkLevelSuccData u.data = (LkLevel.succ u).data := rfl

theorem lkLevelBinData_max_eq (u v : LkLevel) :
    lkLevelBinData 2251#64 u.data v.data = (LkLevel.max u v).data := rfl

theorem lkExprSortData_eq (u : LkLevel) : lkExprSortData u.data = (LkExpr.sort u).data := by
  dsimp only [lkExprSortData, LkExpr.data, lkExprMkData, lkExprFlagsWord]
  cases lkLvlDataHasMVar u.data <;> cases lkLvlDataHasParam u.data <;> rfl

theorem lkExprConstData_eq (nm : LkName) (us : List LkLevel) :
    lkExprConstData nm.hash (us.map LkLevel.data) = (LkExpr.const nm us).data := by
  dsimp only [lkExprConstData, LkExpr.data, lkExprMkData]
  have hHash : ∀ (acc : BitVec 64) (ls : List LkLevel),
      lkLevelListHashAcc acc (ls.map LkLevel.data) =
      ls.foldl (fun a u => lkMixHash a (lkLvlDataHash u.data)) acc := by
    intro acc ls; induction ls generalizing acc with
    | nil => rfl
    | cons u rest ih => exact ih _
  have hFlags : ∀ (hm hp : Bool) (ls : List LkLevel),
      lkLevelListFlagsAcc (lkExprFlagsWord false false hm hp) (ls.map LkLevel.data) =
      lkExprFlagsWord false false (hm || ls.any fun u => lkLvlDataHasMVar u.data)
        (hp || ls.any fun u => lkLvlDataHasParam u.data) := by
    intro hm hp ls; induction ls generalizing hm hp with
    | nil => simp [lkLevelListFlagsAcc]
    | cons u rest ih =>
      dsimp only [List.map, lkLevelListFlagsAcc, List.any_cons]
      have hStep : (if lkLvlDataHasParam u.data then
          (if lkLvlDataHasMVar u.data then lkExprFlagsWord false false hm hp ||| 4#32
           else lkExprFlagsWord false false hm hp) ||| 8#32
          else if lkLvlDataHasMVar u.data then lkExprFlagsWord false false hm hp ||| 4#32
          else lkExprFlagsWord false false hm hp) =
        lkExprFlagsWord false false (hm || lkLvlDataHasMVar u.data)
          (hp || lkLvlDataHasParam u.data) := by
        unfold lkExprFlagsWord
        cases hm <;> cases hp <;> cases lkLvlDataHasMVar u.data <;>
          cases lkLvlDataHasParam u.data <;> rfl
      rw [hStep, ih]; simp [Bool.or_assoc]
  rw [hHash 7#64 us, show (0#32 : BitVec 32) = lkExprFlagsWord false false false false from rfl,
    hFlags false false us]; rfl

theorem lkExprBinderData_forall_eq (nm : LkName) (t b : LkExpr) (bi : LkBinderInfo) :
    lkExprBinderData 31#32 t.data b.data = (LkExpr.forallE nm t b bi).data := by
  dsimp only [lkExprBinderData, LkExpr.data, lkExprMkData]
  congr 1
  have hbit : ∀ (d : BitVec 64) (s : Nat),
      (((d >>> s) &&& 1#64) == 1#64) = d.getLsbD s := fun d s => by
    have heq : (d >>> s) &&& 1#64 = if d.getLsbD s then 1#64 else 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      cases j with
      | zero => cases hd : d.getLsbD s <;> simp [hd]
      | succ k =>
        have h0 : (1#64 : BitVec 64).getLsbD (k + 1) = false :=
          (by decide : ∀ t : Fin 63, (1#64 : BitVec 64).getLsbD (t.val + 1) = false) ⟨k, by omega⟩
        cases d.getLsbD s <;> simp [BitVec.getLsbD_and, h0]
    rw [heq]; cases d.getLsbD s <;> rfl
  unfold lkExprFlagsWord lkDataHasFVar lkDataHasExprMVar lkDataHasLevelMVar lkDataHasLevelParam
  rw [hbit t.data 40, hbit b.data 40, hbit t.data 41, hbit b.data 41,
      hbit t.data 42, hbit b.data 42, hbit t.data 43, hbit b.data 43]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h15 : ∀ k : Fin 32, (15#64 : BitVec 64).getLsbD k.val = decide (k.val < 4) := by decide
  have hf : ∀ (a b c d : Bool) (k : Fin 32),
      ((if a then (1#32 : BitVec 32) else 0#32) ||| (if b then 2#32 else 0#32) |||
       (if c then 4#32 else 0#32) ||| (if d then 8#32 else 0#32)).getLsbD k.val =
      match k.val with | 0 => a | 1 => b | 2 => c | 3 => d | _ => false := by decide
  rw [hf _ _ _ _ ⟨i, hi⟩, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
    BitVec.getLsbD_and, h15 ⟨i, hi⟩, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or]
  rcases i with _ | _ | _ | _ | k <;> simp

end

/-! ## 3. Read-Only Determinism & Primitive AST Constructor Steps on `UnivEnvAt` -/

private theorem lkNameHashAt_det {p h1 h2 : BitVec 64} {m : Mem 64}
    (hA : lkNameHashAt p h1 m) (hB : lkNameHashAt p h2 m) : h1 = h2 := by
  unfold lkNameHashAt at hA hB
  by_cases hs : isTaggedScalar p = true
  · rw [ite_eq_left hs] at hA hB; exact hA.trans hB.symm
  · rw [ite_eq_right hs] at hA hB; exact upCell64_det hA hB

private theorem lkExprObjDataAt_det {p d1 d2 : BitVec 64} {h1 h2 : LeanObjHdr} {m : Mem 64}
    (hA : lkExprObjDataAt p h1 d1 m) (hB : lkExprObjDataAt p h2 d2 m) : h1 = h2 ∧ d1 = d2 := by
  rcases hA with ⟨F1, hm1⟩; rcases hB with ⟨F2, hm2⟩
  have hH : h1 = h2 := upHdrAt_det ⟨_, by rwa [sep_assoc] at hm1⟩ ⟨_, by rwa [sep_assoc] at hm2⟩
  subst hH
  have hD : d1 = d2 := upCell64_det
    ⟨_, (by ac_rfl : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ cell64 _ d1 ⋆ F1) =
      (cell64 _ d1 ⋆ (LeanObjHdr.bytesRep.atPtr p h1 ⋆ F1))) ▸ hm1⟩
    ⟨_, (by ac_rfl : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ cell64 _ d2 ⋆ F2) =
      (cell64 _ d2 ⋆ (LeanObjHdr.bytesRep.atPtr p h1 ⋆ F2))) ▸ hm2⟩
  exact ⟨rfl, hD⟩

private theorem lkLevelDataAt_det {u d1 d2 : BitVec 64} {m : Mem 64}
    (hA : lkLevelDataAt u d1 m) (hB : lkLevelDataAt u d2 m) : d1 = d2 := by
  unfold lkLevelDataAt at hA hB
  by_cases hs : isTaggedScalar u = true
  · rw [ite_eq_left hs] at hA hB; exact hA.trans hB.symm
  · rw [ite_eq_right hs] at hA hB
    rcases hA with ⟨h1, hA'⟩; rcases hB with ⟨h2, hB'⟩
    exact (lkExprObjDataAt_det hA' hB').2

private theorem lkLevelListMemAt_det {m : Mem 64} :
    ∀ {p : BitVec 64} {ds1 ds2 : List (BitVec 64)},
      lkLevelListMemAt p ds1 m → lkLevelListMemAt p ds2 m → ds1 = ds2
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, h1, h2 => by
    dsimp only [lkLevelListMemAt] at h1 h2; rw [h1] at h2; cases h2.1
  | _, _ :: _, [], h1, h2 => by
    dsimp only [lkLevelListMemAt] at h1 h2; rw [h2] at h1; cases h1.1
  | p, d1 :: r1, d2 :: r2, h1, h2 => by
    rcases h1 with ⟨_, u1, t1, F1, hm1, hu1, hr1⟩
    rcases h2 with ⟨_, u2, t2, F2, hm2, hu2, hr2⟩
    have hU : u1 = u2 := upCell64_det ⟨_, by rwa [sep_assoc] at hm1⟩ ⟨_, by rwa [sep_assoc] at hm2⟩
    have hT : t1 = t2 := upCell64_det
      ⟨_, (by ac_rfl : (cell64 (p + 8#64) u1 ⋆ cell64 (p + 16#64) t1 ⋆ F1) =
        (cell64 (p + 16#64) t1 ⋆ (cell64 (p + 8#64) u1 ⋆ F1))) ▸ hm1⟩
      ⟨_, (by ac_rfl : (cell64 (p + 8#64) u2 ⋆ cell64 (p + 16#64) t2 ⋆ F2) =
        (cell64 (p + 16#64) t2 ⋆ (cell64 (p + 8#64) u2 ⋆ F2))) ▸ hm2⟩
    subst hU hT
    rw [lkLevelDataAt_det hu1 hu2, lkLevelListMemAt_det hr1 hr2]

private theorem lkStringMemAt_det {s : BitVec 64} {bs1 bs2 : List UInt8} {m : Mem 64}
    (h1 : lkStringMemAt s bs1 m) (h2 : lkStringMemAt s bs2 m) : bs1 = bs2 := by
  rcases h1 with ⟨hlt1, F1, hm1⟩; rcases h2 with ⟨hlt2, F2, hm2⟩
  have hSz : BitVec.ofNat 64 (bs1.length + 1) = BitVec.ofNat 64 (bs2.length + 1) :=
    upCell64_det ⟨_, by rwa [sep_assoc] at hm1⟩ ⟨_, by rwa [sep_assoc] at hm2⟩
  have hLen : bs1.length = bs2.length := by
    have ht := congrArg BitVec.toNat hSz
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1,
      Nat.mod_eq_of_lt hlt2] at ht
    omega
  apply List.ext_getElem hLen; intro i hi1 hi2
  have hB1 : (bytes (s + 32#64) bs1 ⋆ (cell64 (s + 8#64) _ ⋆ F1)) m :=
    (by ac_rfl : (cell64 (s + 8#64) _ ⋆ bytes (s + 32#64) bs1 ⋆ F1) =
      (bytes (s + 32#64) bs1 ⋆ (cell64 (s + 8#64) _ ⋆ F1))) ▸ hm1
  have hB2 : (bytes (s + 32#64) bs2 ⋆ (cell64 (s + 8#64) _ ⋆ F2)) m :=
    (by ac_rfl : (cell64 (s + 8#64) _ ⋆ bytes (s + 32#64) bs2 ⋆ F2) =
      (bytes (s + 32#64) bs2 ⋆ (cell64 (s + 8#64) _ ⋆ F2))) ▸ hm2
  obtain ⟨R1, hc1⟩ := bytes_get_cell hi1 (by omega) hB1
  obtain ⟨R2, hc2⟩ := bytes_get_cell hi2 (by omega) hB2
  have hEq : bs1[i] = bs2[i] := by
    have hLoad : ∀ {a : BitVec 64} {v : BitVec 8} {R : Mem 64 → Prop},
        (cell (t := i8) a v ⋆ R) m →
        m.loadInt a 1 = some (Int.ofBytes (Int.toBytes 1 (BitVec.setWidth 8 v).toInt)) := by
      intro a v R hm
      exact Mem.loadInt_sep _ a 1 R m hm (Int.toBytes_length _ _) (by decide)
    have hL1 := hLoad hc1
    have hL2 := hLoad hc2
    have hI := Option.some.inj (hL1.symm.trans hL2)
    have hBv : bs1[i].toBitVec = bs2[i].toBitVec := by
      have : ∀ x y : BitVec 8,
          Int.ofBytes (Int.toBytes 1 (BitVec.setWidth 8 x).toInt) =
          Int.ofBytes (Int.toBytes 1 (BitVec.setWidth 8 y).toInt) → x = y := by decide
      exact this _ _ hI
    exact UInt8.eq_of_toBitVec_eq hBv
  exact hEq

public section

theorem liveNameIn_in_heap_or_scalar_q {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ eo, H p = some eo := by
  cases nm with
  | anonymous => subst h; exact Or.inr (Or.inl (by decide))
  | str _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨eo, heo⟩)
    · cases hp
  | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨eo, heo⟩)
    · cases hp

theorem liveLevelIn_in_heap_or_scalar_q {H : LkHeapMap} {u : BitVec 64} {lv : LkLevel}
    (h : LiveLevelIn H u lv) : u = 0#64 ∨ isTaggedScalar u = true ∨ ∃ eo, H u = some eo := by
  cases lv with
  | zero => subst h; exact Or.inr (Or.inl (by decide))
  | succ _ =>
    rcases h with ⟨_, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨eo, heo⟩)
    · cases hp
  | max _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨eo, heo⟩)
    · cases hp
  | imax _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨eo, heo⟩)
    · cases hp
  | param _ =>
    rcases h with ⟨_, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨eo, heo⟩)
    · cases hp
  | mvar _ =>
    rcases h with ⟨_, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨eo, heo⟩)
    · cases hp

theorem liveLpsIn_in_heap_or_scalar_q {H : LkHeapMap} {p : BitVec 64} {lps : List LkName}
    (h : LiveLpsIn H p lps) : p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ eo, H p = some eo := by
  cases lps with
  | nil => subst h; exact Or.inr (Or.inl (by decide))
  | cons _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨eo, heo⟩)
    · cases hp

end

private theorem univEnvAt_nameMkStr_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr pre s : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {preNm : LkName} {bs : List UInt8} {m : Mem 64} {Q : Post [i64]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hPre : LiveNameIn H pre preNm) (hStr : LiveStrIn H s bs)
    (hSpec : lkNameMkStrSpec (rt, pre, s, ()) m Q (fun _ _ _ _ => False)) :
    lkNameMkStrSpec (rt, pre, s, ()) m
      (fun (nm, ()) m' =>
        Q (nm, ()) m' ∧
        (nm ≠ 0#64 → ∃ o : LkHeapObj,
          H nm = none ∧
          o.pay.children = [pre, s] ∧
          FreshAllocLog H (H.insert nm o)
            (fun x c => x = nm ∧ (c = pre ∨ c = s) ∧ c ≠ 0#64 ∧ isTaggedScalar c = false) ∧
          LiveNameIn (H.insert nm o) nm (.str preNm bs) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.insert nm o) m' ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m')))
      (fun _ _ _ _ => False) := by
  rcases hSpec with ⟨preH, bs0, regs, live, rm, R, hNAt, hSAt, hm, hOom, hOk⟩
  have hInv := univEnvAt_to_liveHeapInv hEnv
  have hPreH : preH = preNm.hash := lkNameHashAt_det hNAt (liveNameIn_hashAt hInv hPre)
  have hBs : bs0 = bs := lkStringMemAt_det hSAt (liveStrIn_to_lkStringMemAt hInv hStr)
  subst preH bs0
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
  refine ⟨preNm.hash, bs, regs, live, rm, Eq mR, hNAt, hSAt, hmR,
    fun m1 hoom hm1 => lkDecCoreSpec_mono _ _ _ _ _ _
      (hOom m1 hoom (by
        obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp hm1
        exact sep_iff.mpr ⟨ma, mR, hu, hd, ha, hR⟩))
      (fun _ m2 hd2 => lkDecCoreSpec_mono _ _ _ _ _ _ hd2 fun _ m3 hq =>
        ⟨hq, fun h => absurd rfl h⟩),
    fun p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh, hm'⟩ => ?_⟩
  have hQ' : Q (p, ()) m' := hOk p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh,
    by
      obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp hm'
      exact sep_iff.mpr ⟨ma, mR, hu, hd, ha, hR⟩⟩
  have hL : (scalarToBytes i64 (LkName.str preNm bs).hash).length = 8 := scalar64_len _
  have hmC : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 [pre, s].length
        (scalarToBytes i64 (LkName.str preNm bs).hash).length) ⋆
      array64 (p + 8#64) [pre, s] ⋆
      bytes (p + BitVec.ofNat 64 (8 + [pre, s].length * 8))
        (scalarToBytes i64 (LkName.str preNm bs).hash) ⋆
      region (p + BitVec.ofNat 64 (8 + [pre, s].length * 8 +
        (scalarToBytes i64 (LkName.str preNm bs).hash).length))
        (cap - (8 + [pre, s].length * 8 +
          (scalarToBytes i64 (LkName.str preNm bs).hash).length)) ⋆ Eq mR) m' := by
    rw [hL, show [pre, s].length = 2 from rfl, array64_two_q, BitVec.add_assoc,
      show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
      show (8 + 2 * 8 : Nat) = 24 from rfl, show (24 + 8 : Nat) = 32 from rfl,
      show BitVec.ofNat 64 24 = 24#64 from rfl, show BitVec.ofNat 64 32 = 32#64 from rfl,
      ← cell64_eq_bytes_scalar64]
    dsimp only [LkName.hash]
    exact (by ac_rfl : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
        cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s ⋆
        cell64 (p + 24#64) (lkMixHash preNm.hash (lkHashStrBytes bs 11#64)) ⋆
        region (p + 32#64) (cap - 32) ⋆ Eq mR) =
      (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
        (cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s) ⋆
        cell64 (p + 24#64) (lkMixHash preNm.hash (lkHashStrBytes bs 11#64)) ⋆
        region (p + 32#64) (cap - 32) ⋆ Eq mR)) ▸ hm'
  have hAl := univEnvAt_alloc_ctor (tag := 1) (objs := [pre, s])
    (sc := scalarToBytes i64 (LkName.str preNm bs).hash) (by unfold lkMaxCtorTag; decide)
    (by simp) (by rw [hL]; omega) hp0 hpns hpal
    (by rw [hL]; simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapGe)
    (by rw [hL]; simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapEq)
    hfresh hEnv hmR hmC
  obtain ⟨hHnone, hLog, hCtor, hEnv', hPres⟩ := hAl
  refine ⟨hQ', fun _ => ⟨_, hHnone, rfl, hLog.mono fun x c ⟨hx, hcm, hc0, hcns⟩ =>
    ⟨hx, by simpa using hcm, hc0, hcns⟩,
    ⟨pre, s, hCtor, liveNameIn_mono hLog.1.1 hPre, liveStrIn_mono hLog.1.1 hStr⟩,
    hEnv', hPres⟩⟩

public section

/-- `lkQuotMkNameSpec` step on `UnivEnvAt` for any `spec` with `blen ≤ 4`. -/
theorem univEnvAt_quotMkName_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr pre spec : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {preNm : LkName} {m : Mem 64} {Q : Post [i64]}
    (hblen : (spec >>> 48).toNat ≤ 4)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hPre : LiveNameIn H pre preNm)
    (hSpec : lkQuotMkNameSpec (rt, pre, spec, ()) m Q (fun _ _ _ _ => False)) :
    let bs := lkQuotPackedBytes (spec >>> 48).toNat (spec &&& 0xFFFFFFFF#64)
    lkQuotMkNameSpec (rt, pre, spec, ()) m
      (fun (nm, ()) m' =>
        Q (nm, ()) m' ∧
        (nm ≠ 0#64 → ∃ H' s o_s o_nm,
          H s = none ∧ H nm = none ∧ s ≠ nm ∧
          H' s = some o_s ∧ o_s.pay.children = [] ∧
          H' nm = some o_nm ∧ o_nm.pay.children = [pre, s] ∧
          FreshAllocLog H H' (fun x c => x = nm ∧ c = pre ∧ isTaggedScalar pre = false) ∧
          (∀ eo, H pre = some eo → ∃ eo', H' pre = some eo' ∧ lkRcIsLastRef eo'.hdr.rc = false) ∧
          LiveNameIn H' nm (.str preNm bs) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m' ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m')))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkNameSpec] at hSpec ⊢
  rw [ite_eq_right (by omega : ¬ 4 < (spec >>> 48).toNat)] at hSpec ⊢
  rcases hSpec with ⟨regs, live, rm, R, hm, hOom, hOk⟩
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
  let blen := spec >>> 48
  let ulen := (spec >>> 32) &&& 0xFFFF#64
  let rawB := spec &&& 0xFFFFFFFF#64
  let bs := lkQuotPackedBytes blen.toNat rawB
  have hBsLen : bs.length = blen.toNat := by simp [bs, lkQuotPackedBytes]
  have hBlenLe : blen.toNat ≤ 4 := hblen
  have hSzEq : blen + 1#64 = BitVec.ofNat 64 (bs.length + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [hBsLen, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hSzNat : (blen + 1#64).toNat = bs.length + 1 := by
    rw [hSzEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨regs, live, rm, Eq mR, hmR,
    fun m1 hoom hm1 => ⟨hOom m1 hoom (by
      obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp hm1
      exact sep_iff.mpr ⟨ma, mR, hu, hd, ha, hR⟩), fun h => absurd rfl h⟩,
    fun s m1 ⟨regs1, cap1, hgeom1, hs0, hsal, hsns, hcap1Ge, hcap1Eq, hfresh1, hm1⟩ => ?_⟩
  have hCont := hOk s m1 ⟨regs1, cap1, hgeom1, hs0, hsal, hsns, hcap1Ge, hcap1Eq, hfresh1,
    by
      obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp hm1
      exact sep_iff.mpr ⟨ma, mR, hu, hd, ha, hR⟩⟩
  have hm1S : (MultiHeapInv rt regs1 (live.insert s cap1) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
      cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
      cell64 (s + 16#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
      cell64 (s + 24#64) ulen ⋆
      bytes (s + 32#64) (bs ++ [0]) ⋆
      region (s + BitVec.ofNat 64 (32 + (bs.length + 1)))
        (cap1 - (32 + (bs.length + 1))) ⋆ Eq mR) m1 := by
    rw [← hSzEq, ← hSzNat]; exact hm1
  obtain ⟨hHsNone, hLog1, hStr1, hEnv1, hPres1⟩ := univEnvAt_alloc_string
    (by omega : bs.length ≤ 4) hs0 hsns hsal (hSzNat ▸ hcap1Ge) (hSzNat ▸ hcap1Eq)
    hfresh1 hEnv hmR hm1S
  let o_s : LkHeapObj :=
    { hdr := lkMkStringHdr, cap := cap1,
      pay := .string (bs.length + 1) (bs.length + 1) ulen.toNat (bs ++ [0]) }
  let H1 := H.insert s o_s
  have hPre1 : LiveNameIn H1 pre preNm := liveNameIn_mono hLog1.1.1 hPre
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hEnv1 (liveNameIn_in_heap_or_scalar_q hPre1) hCont) ?_
  rintro ⟨⟩ m2 ⟨hMkStr, hLog2, hNL2, hEnv2, hPres2⟩
  let H2 := H1.incAtN pre 1
  have hPre2 : LiveNameIn H2 pre preNm := liveNameIn_mono hLog2.1.1 hPre1
  have hStr2 : LiveStrIn H2 s bs := liveStrIn_mono hLog2.1.1 hStr1
  refine lkCps_mono (fun _ _ _ _ _ _ h hi => by
      rcases h with ⟨ph, bs', r', l', rm', R', h1, h2, hm_, hO, hK⟩
      exact ⟨ph, bs', r', l', rm', R', h1, h2, hm_,
        fun m_ ho hm_ => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m_ ho hm_)
          (fun _ _ hd => lkDecCoreSpec_mono _ _ _ _ _ _ hd fun _ _ hq => hi _ _ hq),
        fun _ _ hp => hi _ _ (hK _ _ hp)⟩)
    (univEnvAt_nameMkStr_step hEnv2 hPre2 hStr2 hMkStr) ?_
  rintro ⟨nm, ⟨⟩⟩ m3 ⟨hQ3, hRes3⟩
  refine ⟨hQ3, fun hnm0 => ?_⟩
  obtain ⟨o_nm, hH2NmNone, hNmCh, hLog3, hNmLive, hEnv3, hPres3⟩ := hRes3 hnm0
  let H3 := H2.insert nm o_nm
  have hH12 : FreshAllocLog H H2 (fun _ _ => False) :=
    (hLog1.trans hLog2).mono fun _ _ h => by rcases h with hf | ⟨_, hf⟩ <;> exact hf
  have hHnmNone : H nm = none := by
    cases h0 : H nm with
    | none => rfl
    | some o0 =>
      obtain ⟨_, h2, _⟩ := hH12.1.1 nm o0 trivial h0
      change H2 nm = none at hH2NmNone; rw [hH2NmNone] at h2; cases h2
  have hsInH2 : ∃ o_s2, H2 s = some o_s2 ∧ o_s2.pay.children = [] := by
    have h1s : H1 s = some o_s := by simp [H1, LkHeapMap.insert]
    obtain ⟨o2, h2s, hpay, _, _, _⟩ := hLog2.1.1 s o_s trivial h1s
    exact ⟨o2, h2s, by rw [hpay]; rfl⟩
  obtain ⟨o_s2, hH2s, hOs2Ch⟩ := hsInH2
  have hsNeNm : s ≠ nm := fun he => by
    change H2 nm = none at hH2NmNone; rw [he, hH2NmNone] at hH2s; cases hH2s
  have hLogAll : FreshAllocLog H H3 (fun x c => x = nm ∧ c = pre ∧ isTaggedScalar pre = false) := by
    refine ⟨hH12.1.trans hLog3.1, fun x o h0x h3x c hc hc0 hcns => ?_⟩
    by_cases hxnm : x = nm
    · subst hxnm
      have hoEq : o = o_nm := Option.some.inj (by simpa [H3, LkHeapMap.insert] using h3x.symm)
      subst hoEq; rw [hNmCh] at hc
      rcases List.mem_cons.mp hc with rfl | hcs
      · exact Or.inr ⟨rfl, rfl, hcns⟩
      · have hcsEq : c = s := List.mem_singleton.mp hcs
        subst hcsEq
        exact Or.inl ⟨hHsNone, o_s2, by simp [H3, LkHeapMap.insert, hsNeNm, hH2s]⟩
    · simp only [H3, LkHeapMap.insert, hxnm, ↓reduceIte] at h3x
      rcases hH12.2 x o h0x h3x c hc hc0 hcns with ⟨h0c, oc, h2c⟩ | hf
      · obtain ⟨oc3, h3c, _⟩ := hLog3.1.1 c oc trivial h2c
        exact Or.inl ⟨h0c, oc3, h3c⟩
      · exact False.elim hf
  refine ⟨H3, s, o_s2, o_nm, hHsNone, hHnmNone, hsNeNm,
    by simp [H3, LkHeapMap.insert, hsNeNm, hH2s], hOs2Ch,
    by simp [H3, LkHeapMap.insert], hNmCh, hLogAll, fun eo heo => ?_,
    hNmLive, hEnv3, fun H_ref hRef => hPres3 H_ref (hPres2 H_ref (hPres1 H_ref hRef))⟩
  have hnePre : pre ≠ s := fun he => by rw [he, hHsNone] at heo; cases heo
  have hH1pre : H1 pre = some eo := by simp [H1, LkHeapMap.insert, hnePre, heo]
  obtain ⟨eo2, hH2pre, hNLpre⟩ := hNL2 eo hH1pre
  exact hLog3.1.2 pre eo2 hH2pre hNLpre

/-- `lkQuotMkNameExpSpec` step on `UnivEnvAt`. -/
theorem univEnvAt_quotMkNameExp_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr pre spec : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {preNm : LkName} {m : Mem 64} {Q : Post [.bool, i64, i32]}
    (hblen : (spec >>> 48).toNat ≤ 4)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hPre : LiveNameIn H pre preNm)
    (hSpec : lkQuotMkNameExpSpec (rt, pre, spec, ()) m Q (fun _ _ _ _ => False)) :
    let bs := lkQuotPackedBytes (spec >>> 48).toNat (spec &&& 0xFFFFFFFF#64)
    lkQuotMkNameExpSpec (rt, pre, spec, ()) m
      (fun (ok, nm, err, ()) m' =>
        Q (ok, nm, err, ()) m' ∧
        (ok = true → nm ≠ 0#64 ∧ ∃ H' s o_s o_nm,
          H s = none ∧ H nm = none ∧ s ≠ nm ∧
          H' s = some o_s ∧ o_s.pay.children = [] ∧
          H' nm = some o_nm ∧ o_nm.pay.children = [pre, s] ∧
          FreshAllocLog H H' (fun x c => x = nm ∧ c = pre ∧ isTaggedScalar pre = false) ∧
          (∀ eo, H pre = some eo → ∃ eo', H' pre = some eo' ∧ lkRcIsLastRef eo'.hdr.rc = false) ∧
          LiveNameIn H' nm (.str preNm bs) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m' ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m')))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkNameExpSpec] at hSpec ⊢
  refine lkCps_mono (fun ⟨_, _, sp, ⟨⟩⟩ _ _ _ _ _ h hi => by
      dsimp only [lkQuotMkNameSpec] at h ⊢
      by_cases hb : 4 < (sp >>> 48).toNat
      · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
      · rw [ite_eq_right hb] at h ⊢; rcases h with ⟨r, l, rm, R, hm, hO, hK⟩
        exact ⟨r, l, rm, R, hm, fun m1 ho hm1 => hi _ _ (hO m1 ho hm1),
          fun s m1 hs => lkCps_mono lkIncSpec_mono (hK s m1 hs) fun ⟨⟩ m2 h2 =>
            lkCps_mono (fun _ _ _ _ _ _ h_ hi_ => by
              rcases h_ with ⟨ph, bs', r', l', rm', R', h1, h2, hm_, hO_, hK_⟩
              exact ⟨ph, bs', r', l', rm', R', h1, h2, hm_,
                fun m_ ho_ hm_ => lkDecCoreSpec_mono _ _ _ _ _ _ (hO_ m_ ho_ hm_)
                  (fun _ _ hd => lkDecCoreSpec_mono _ _ _ _ _ _ hd fun _ _ hq => hi_ _ _ hq),
                fun _ _ hp => hi_ _ _ (hK_ _ _ hp)⟩) h2 hi⟩)
    (univEnvAt_quotMkName_step hblen hEnv hPre hSpec) ?_
  rintro ⟨nm, ⟨⟩⟩ m' ⟨hbr, hRes⟩
  dsimp only at hbr ⊢
  by_cases h0 : nm = 0#64
  · rw [ite_eq_left h0] at hbr ⊢; exact ⟨hbr, fun h => Bool.noConfusion h⟩
  · rw [ite_eq_right h0] at hbr ⊢; exact ⟨hbr, fun _ => ⟨h0, hRes h0⟩⟩

/-- `lkListConsSpec` step on `UnivEnvAt` (polymorphic in element realization predicate `R_el`). -/
theorem univEnvAt_listCons_step {α : Type} {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr hd tl : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {R_el : LkHeapMap → α → BitVec 64 → Prop} {a : α} {as : List α}
    {m : Mem 64} {Q : Post [i64]}
    (hMonoEl : ∀ {H1 H2 x p}, H1 ⊆_heap H2 → R_el H1 x p → R_el H2 x p)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hHd : R_el H a hd) (hTl : LkListRealizes H LkPersistMap.empty (R_el H) as tl)
    (hSpec : lkListConsSpec (rt, hd, tl, ()) m Q (fun _ _ _ _ => False)) :
    lkListConsSpec (rt, hd, tl, ()) m
      (fun (p, ()) m' =>
        Q (p, ()) m' ∧
        (p ≠ 0#64 → ∃ o : LkHeapObj,
          H p = none ∧ o.pay.children = [hd, tl] ∧
          FreshAllocLog H (H.insert p o)
            (fun x c => x = p ∧ (c = hd ∨ c = tl) ∧ c ≠ 0#64 ∧ isTaggedScalar c = false) ∧
          LkListRealizes (H.insert p o) LkPersistMap.empty (R_el (H.insert p o)) (a :: as) p ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.insert p o) m' ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m')))
      (fun _ _ _ _ => False) := by
  rcases hSpec with ⟨regs, live, rm, R, hm, hOom, hOk⟩
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
  refine ⟨regs, live, rm, Eq mR, hmR,
    fun m1 hoom hm1 => lkDecCoreSpec_mono _ _ _ _ _ _
      (hOom m1 hoom (by
        obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm1
        exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩))
      (fun _ m2 hd2 => lkDecCoreSpec_mono _ _ _ _ _ _ hd2 fun _ m3 hq =>
        ⟨hq, fun h => absurd rfl h⟩),
    fun p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh, hm'⟩ => ?_⟩
  have hQ' : Q (p, ()) m' := hOk p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh,
    by
      obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm'
      exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩⟩
  have hmC : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 [hd, tl].length ([] : List UInt8).length) ⋆
      array64 (p + 8#64) [hd, tl] ⋆
      bytes (p + BitVec.ofNat 64 (8 + [hd, tl].length * 8)) [] ⋆
      region (p + BitVec.ofNat 64 (8 + [hd, tl].length * 8 + ([] : List UInt8).length))
        (cap - (8 + [hd, tl].length * 8 + ([] : List UInt8).length)) ⋆ Eq mR) m' := by
    rw [show [hd, tl].length = 2 from rfl, show ([] : List UInt8).length = 0 from rfl,
      array64_two_q, BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
    change (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆
        (cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) tl) ⋆ bytes (p + 24#64) [] ⋆
        region (p + 24#64) (cap - 24) ⋆ Eq mR) m'
    rw [bytes_nil_q]
    have e : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆
        cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) tl ⋆
        region (p + 24#64) (cap - 24) ⋆ Eq mR) =
      (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆
        (cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) tl) ⋆ emp ⋆
        region (p + 24#64) (cap - 24) ⋆ Eq mR) := by simp only [sep_emp]; ac_rfl
    exact e ▸ hm'
  obtain ⟨hHnone, hLog, hCtor, hEnv', hPres⟩ := univEnvAt_alloc_ctor (tag := 1) (objs := [hd, tl])
    (sc := []) (by unfold lkMaxCtorTag; decide) (by simp) (by simp) hp0 hpns hpal
    (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapGe)
    (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapEq) hfresh hEnv hmR hmC
  let o_l : LkHeapObj :=
    { hdr := lkMkCtorHdr 1 [hd, tl].length ([] : List UInt8).length,
      cap := cap, pay := .ctor [hd, tl] [] }
  have hTl' : LkListRealizes (H.insert p o_l) LkPersistMap.empty
      (R_el (H.insert p o_l)) as tl :=
    lkListRealizes_mono_q hLog.1.1 (fun h => hMonoEl hLog.1.1 h) hTl
  refine ⟨hQ', fun _ => ⟨o_l, hHnone, rfl, hLog.mono fun x c ⟨hx, hcm, hc0, hcns⟩ =>
    ⟨hx, by simpa using hcm, hc0, hcns⟩,
    ⟨hd, tl, hCtor, hMonoEl hLog.1.1 hHd, hTl'⟩, hEnv', hPres⟩⟩

/-- `lkLevelMkParamSpec` step on `UnivEnvAt`. -/
theorem univEnvAt_levelMkParam_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nm : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {nmVal : LkName} {m : Mem 64} {Q : Post [i64]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hNm : LiveNameIn H nm nmVal)
    (hSpec : lkLevelMkParamSpec (rt, nm, ()) m Q (fun _ _ _ _ => False)) :
    lkLevelMkParamSpec (rt, nm, ()) m
      (fun (u, ()) m' =>
        Q (u, ()) m' ∧
        (u ≠ 0#64 → ∃ o : LkHeapObj,
          H u = none ∧ o.pay.children = [nm] ∧
          FreshAllocLog H (H.insert u o)
            (fun x c => x = u ∧ c = nm ∧ c ≠ 0#64 ∧ isTaggedScalar c = false) ∧
          LiveLevelIn (H.insert u o) u (.param nmVal) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.insert u o) m' ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m')))
      (fun _ _ _ _ => False) := by
  rcases hSpec with ⟨nh, regs, live, rm, R, hNAt, hm, hOom, hOk⟩
  have hNhEq : nh = nmVal.hash :=
    lkNameHashAt_det hNAt (liveNameIn_hashAt (univEnvAt_to_liveHeapInv hEnv) hNm)
  subst hNhEq
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
  refine ⟨nmVal.hash, regs, live, rm, Eq mR, hNAt, hmR,
    fun m1 hoom hm1 => lkDecCoreSpec_mono _ _ _ _ _ _
      (hOom m1 hoom (by
        obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm1
        exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩))
      (fun _ m2 hq => ⟨hq, fun h => absurd rfl h⟩),
    fun p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh, hm'⟩ => ?_⟩
  have hQ' : Q (p, ()) m' := hOk p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh,
    by
      obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm'
      exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩⟩
  have hL : (scalarToBytes i64 (LkLevel.param nmVal).data).length = 8 := scalar64_len _
  have hmC : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 [nm].length
        (scalarToBytes i64 (LkLevel.param nmVal).data).length) ⋆
      array64 (p + 8#64) [nm] ⋆
      bytes (p + BitVec.ofNat 64 (8 + [nm].length * 8))
        (scalarToBytes i64 (LkLevel.param nmVal).data) ⋆
      region (p + BitVec.ofNat 64 (8 + [nm].length * 8 +
        (scalarToBytes i64 (LkLevel.param nmVal).data).length))
        (cap - (8 + [nm].length * 8 +
          (scalarToBytes i64 (LkLevel.param nmVal).data).length)) ⋆ Eq mR) m' := by
    rw [hL, show [nm].length = 1 from rfl, array64_one_q, ← cell64_eq_bytes_scalar64]
    dsimp only [LkLevel.data]; exact hm'
  obtain ⟨hHnone, hLog, hCtor, hEnv', hPres⟩ := univEnvAt_alloc_ctor (tag := 4) (objs := [nm])
    (sc := scalarToBytes i64 (LkLevel.param nmVal).data) (by unfold lkMaxCtorTag; decide)
    (by simp) (by rw [hL]; omega) hp0 hpns hpal
    (by rw [hL]; simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapGe)
    (by rw [hL]; simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapEq)
    hfresh hEnv hmR hmC
  refine ⟨hQ', fun _ => ⟨_, hHnone, rfl, hLog.mono fun x c ⟨hx, hcm, hc0, hcns⟩ =>
    ⟨hx, by simpa using hcm, hc0, hcns⟩, ⟨nm, hCtor, liveNameIn_mono hLog.1.1 hNm⟩,
    hEnv', hPres⟩⟩

theorem univEnvAt_levelMkOne_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {m : Mem 64} {Q : Post [i64]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkLevelMkOneSpec (rt, ()) m Q (fun _ _ _ _ => False)) :
    lkLevelMkOneSpec (rt, ()) m
      (fun (u, ()) m' =>
        Q (u, ()) m' ∧
        (u ≠ 0#64 → ∃ o : LkHeapObj,
          H u = none ∧
          FreshAllocLog H (H.insert u o) (fun _ _ => False) ∧
          LiveLevelIn (H.insert u o) u (.succ .zero) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.insert u o) m' ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m')))
      (fun _ _ _ _ => False) := by
  dsimp only [lkLevelMkOneSpec, lkLevelMkSuccSpec] at hSpec ⊢
  rcases hSpec with ⟨ud, huAt, hbr⟩
  have hUd : ud = 2221#64 := by
    dsimp only [lkLevelDataAt] at huAt; rw [ite_eq_left (by decide)] at huAt; exact huAt
  subst hUd
  rw [ite_eq_right (by unfold lkLevelMaxDepth lkLvlDataDepth; decide)] at hbr
  rcases hbr with ⟨regs, live, rm, R, hm, hOom, hOk⟩
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
  refine ⟨2221#64, huAt, ?_⟩
  rw [ite_eq_right (by unfold lkLevelMaxDepth lkLvlDataDepth; decide)]
  refine ⟨regs, live, rm, Eq mR, hmR,
    fun m1 hoom hm1 => lkDecCoreSpec_mono _ _ _ _ _ _
      (hOom m1 hoom (by
        obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm1
        exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩))
      (fun _ m2 hq => ⟨hq, fun h => absurd rfl h⟩),
    fun p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh, hm'⟩ => ?_⟩
  have hQ' : Q (p, ()) m' := hOk p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh,
    by
      obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm'
      exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩⟩
  have hD : lkLevelSuccData 2221#64 = (LkLevel.succ .zero).data := by
    have : (LkLevel.zero).data = 2221#64 := by decide
    rw [← this]; rfl
  have hL : (scalarToBytes i64 (LkLevel.succ .zero).data).length = 8 := scalar64_len _
  have hmC : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 [1#64].length
        (scalarToBytes i64 (LkLevel.succ .zero).data).length) ⋆
      array64 (p + 8#64) [1#64] ⋆
      bytes (p + BitVec.ofNat 64 (8 + [1#64].length * 8))
        (scalarToBytes i64 (LkLevel.succ .zero).data) ⋆
      region (p + BitVec.ofNat 64 (8 + [1#64].length * 8 +
        (scalarToBytes i64 (LkLevel.succ .zero).data).length))
        (cap - (8 + [1#64].length * 8 +
          (scalarToBytes i64 (LkLevel.succ .zero).data).length)) ⋆ Eq mR) m' := by
    rw [hL, show [1#64].length = 1 from rfl, array64_one_q, ← hD, ← cell64_eq_bytes_scalar64]
    exact hm'
  obtain ⟨hHnone, hLog, hCtor, hEnv', hPres⟩ := univEnvAt_alloc_ctor (tag := 1) (objs := [1#64])
    (sc := scalarToBytes i64 (LkLevel.succ .zero).data) (by unfold lkMaxCtorTag; decide)
    (by simp) (by rw [hL]; omega) hp0 hpns hpal
    (by rw [hL]; simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapGe)
    (by rw [hL]; simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapEq)
    hfresh hEnv hmR hmC
  refine ⟨hQ', fun _ => ⟨_, hHnone, hLog.mono fun x c ⟨_, hcm, _, hcns⟩ => by
    have h1 : c = 1#64 := List.mem_singleton.mp hcm
    subst h1; exact absurd hcns (by decide),
    ⟨1#64, hCtor, rfl⟩, hEnv', hPres⟩⟩

theorem univEnvAt_levelMkMaxRaw_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr u v : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {lu lv : LkLevel} {m : Mem 64} {Q : Post [i64]}
    (hdep : Nat.max (lkLvlDataDepth lu.data) (lkLvlDataDepth lv.data) + 1 ≤ lkLevelMaxDepth)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hU : LiveLevelIn H u lu) (hV : LiveLevelIn H v lv)
    (hSpec : lkLevelMkMaxRawSpec (rt, u, v, ()) m Q (fun _ _ _ _ => False)) :
    lkLevelMkMaxRawSpec (rt, u, v, ()) m
      (fun (p, ()) m' =>
        Q (p, ()) m' ∧
        (p ≠ 0#64 → ∃ o : LkHeapObj,
          H p = none ∧
          FreshAllocLog H (H.insert p o)
            (fun x c => x = p ∧ (c = u ∨ c = v) ∧ c ≠ 0#64 ∧ isTaggedScalar c = false) ∧
          LiveLevelIn (H.insert p o) p (.max lu lv) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.insert p o) m' ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m')))
      (fun _ _ _ _ => False) := by
  dsimp only [lkLevelMkMaxRawSpec, lkLevelMkBinSpec] at hSpec ⊢
  rcases hSpec with ⟨ud, vd, huAt, hvAt, hbr⟩
  have hInv := univEnvAt_to_liveHeapInv hEnv
  have hUd : ud = lu.data := lkLevelDataAt_det huAt (liveLevelIn_dataAt hInv hU)
  have hVd : vd = lv.data := lkLevelDataAt_det hvAt (liveLevelIn_dataAt hInv hV)
  subst hUd hVd
  rw [ite_eq_right (by omega : ¬ lkLevelMaxDepth < _)] at hbr
  rcases hbr with ⟨regs, live, rm, R, hm, hOom, hOk⟩
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
  refine ⟨lu.data, lv.data, huAt, hvAt, ?_⟩
  rw [ite_eq_right (by omega : ¬ lkLevelMaxDepth < _)]
  refine ⟨regs, live, rm, Eq mR, hmR,
    fun m1 hoom hm1 => lkDecCoreSpec_mono _ _ _ _ _ _
      (hOom m1 hoom (by
        obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm1
        exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩))
      (fun _ m2 hd2 => lkDecCoreSpec_mono _ _ _ _ _ _ hd2 fun _ m3 hq =>
        ⟨hq, fun h => absurd rfl h⟩),
    fun p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh, hm'⟩ => ?_⟩
  have hQ' : Q (p, ()) m' := hOk p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh,
    by
      obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm'
      exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩⟩
  have hL : (scalarToBytes i64 (LkLevel.max lu lv).data).length = 8 := scalar64_len _
  have hmC : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 [u, v].length
        (scalarToBytes i64 (LkLevel.max lu lv).data).length) ⋆
      array64 (p + 8#64) [u, v] ⋆
      bytes (p + BitVec.ofNat 64 (8 + [u, v].length * 8))
        (scalarToBytes i64 (LkLevel.max lu lv).data) ⋆
      region (p + BitVec.ofNat 64 (8 + [u, v].length * 8 +
        (scalarToBytes i64 (LkLevel.max lu lv).data).length))
        (cap - (8 + [u, v].length * 8 +
          (scalarToBytes i64 (LkLevel.max lu lv).data).length)) ⋆ Eq mR) m' := by
    rw [hL, show [u, v].length = 2 from rfl, array64_two_q, BitVec.add_assoc,
      show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
      show (8 + 2 * 8 : Nat) = 24 from rfl, show (24 + 8 : Nat) = 32 from rfl,
      show BitVec.ofNat 64 24 = 24#64 from rfl, show BitVec.ofNat 64 32 = 32#64 from rfl,
      ← lkLevelBinData_max_eq, ← cell64_eq_bytes_scalar64]
    exact (by ac_rfl : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆
        cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) v ⋆
        cell64 (p + 24#64) (lkLevelBinData 2251#64 lu.data lv.data) ⋆
        region (p + 32#64) (cap - 32) ⋆ Eq mR) =
      (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆
        (cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) v) ⋆
        cell64 (p + 24#64) (lkLevelBinData 2251#64 lu.data lv.data) ⋆
        region (p + 32#64) (cap - 32) ⋆ Eq mR)) ▸ hm'
  obtain ⟨hHnone, hLog, hCtor, hEnv', hPres⟩ := univEnvAt_alloc_ctor (tag := 2) (objs := [u, v])
    (sc := scalarToBytes i64 (LkLevel.max lu lv).data) (by unfold lkMaxCtorTag; decide)
    (by simp) (by rw [hL]; omega) hp0 hpns hpal
    (by rw [hL]; simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapGe)
    (by rw [hL]; simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapEq)
    hfresh hEnv hmR hmC
  refine ⟨hQ', fun _ => ⟨_, hHnone, hLog.mono fun x c ⟨hx, hcm, hc0, hcns⟩ =>
    ⟨hx, by simpa using hcm, hc0, hcns⟩,
    ⟨u, v, hCtor, liveLevelIn_mono hLog.1.1 hU, liveLevelIn_mono hLog.1.1 hV⟩,
    hEnv', hPres⟩⟩

theorem univEnvAt_exprMkBVar_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {k : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    (hk : k.toNat < lkExprMaxBvr)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkExprMkBVarSpec (rt, lkBox k, ()) m Q (fun _ _ _ _ => False)) :
    lkExprMkBVarSpec (rt, lkBox k, ()) m
      (fun (p, ()) m' =>
        Q (p, ()) m' ∧
        (p ≠ 0#64 → ∃ o : LkHeapObj,
          H p = none ∧
          FreshAllocLog H (H.insert p o) (fun _ _ => False) ∧
          LiveExprIn (H.insert p o) p (.bvar k.toNat) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.insert p o) m' ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m')))
      (fun _ _ _ _ => False) := by
  have hSc : isTaggedScalar (lkBox k) = true := by
    unfold isTaggedScalar lkBox
    have hne : ((k <<< 1) ||| 1#64) &&& 1#64 = 1#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      cases i with
      | zero => simp
      | succ j =>
        have h0 : (1#64 : BitVec 64).getLsbD (j + 1) = false :=
          (by decide : ∀ t : Fin 63, (1#64 : BitVec 64).getLsbD (t.val + 1) = false) ⟨j, by omega⟩
        simp [BitVec.getLsbD_and, h0]
    rw [hne]; decide
  have hUn : (lkUnbox (lkBox k)).toNat = k.toNat := by
    have hkLt : k.toNat < 2 ^ 63 := by unfold lkExprMaxBvr at hk; omega
    unfold lkUnbox lkBox
    have hEq : ((k <<< 1) ||| 1#64) >>> 1 = k := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h63 : i < 63
      · have h0 : (1#64 : BitVec 64).getLsbD (1 + i) = false :=
          (by decide : ∀ t : Fin 63, (1#64 : BitVec 64).getLsbD (1 + t.val) = false) ⟨i, h63⟩
        rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, h0, Bool.or_false,
          BitVec.getLsbD_shiftLeft]
        simp [show ¬ 1 + i < 1 by omega, show 1 + i < 64 by omega]
      · have hi63 : i = 63 := by omega
        subst hi63
        have hk63 : k.getLsbD 63 = false := by
          have : k.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt hkLt
          rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit,
            Nat.shiftRight_eq_div_pow, this]; rfl
        rw [BitVec.getLsbD_ushiftRight, hk63]
        simp only [BitVec.getLsbD, BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.testBit_or,
          Bool.or_eq_false_iff]
        exact ⟨Nat.testBit_lt_two_pow (Nat.mod_lt _ (by decide)), by decide⟩
    rw [hEq]
  dsimp only [lkExprMkBVarSpec] at hSpec ⊢
  rw [hSc] at hSpec ⊢; simp only [Bool.true_eq_false, ↓reduceIte] at hSpec ⊢
  rw [hUn, ite_eq_right (by omega : ¬ lkExprMaxBvr ≤ k.toNat)] at hSpec ⊢
  rcases hSpec with ⟨regs, live, rm, R, hm, hPost⟩
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
  refine ⟨regs, live, rm, Eq mR, hmR, fun p m' hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh, hm'⟩
  · refine ⟨hPost 0#64 m' (Or.inl ⟨rfl, hoom, by
      obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm1
      exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩⟩), fun h => absurd rfl h⟩
  · have hQ' : Q (p, ()) m' := hPost p m' (Or.inr ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe,
      hcapEq, hfresh, by
        obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm'
        exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩⟩)
    have hL : (scalarToBytes i64 (LkExpr.bvar k.toNat).data).length = 8 := scalar64_len _
    have hmC : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 [lkBox k].length
          (scalarToBytes i64 (LkExpr.bvar k.toNat).data).length) ⋆
        array64 (p + 8#64) [lkBox k] ⋆
        bytes (p + BitVec.ofNat 64 (8 + [lkBox k].length * 8))
          (scalarToBytes i64 (LkExpr.bvar k.toNat).data) ⋆
        region (p + BitVec.ofNat 64 (8 + [lkBox k].length * 8 +
          (scalarToBytes i64 (LkExpr.bvar k.toNat).data).length))
          (cap - (8 + [lkBox k].length * 8 +
            (scalarToBytes i64 (LkExpr.bvar k.toNat).data).length)) ⋆ Eq mR) m' := by
      rw [hL, show [lkBox k].length = 1 from rfl, array64_one_q, ← cell64_eq_bytes_scalar64]
      exact hm'
    obtain ⟨hHnone, hLog, hCtor, hEnv', hPres⟩ := univEnvAt_alloc_ctor (tag := 0)
      (objs := [lkBox k]) (sc := scalarToBytes i64 (LkExpr.bvar k.toNat).data)
      (by unfold lkMaxCtorTag; decide) (by simp) (by rw [hL]; omega) hp0 hpns hpal
      (by rw [hL]; simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapGe)
      (by rw [hL]; simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapEq)
      hfresh hEnv hmR hmC
    let o_b : LkHeapObj :=
      { hdr := lkMkCtorHdr 0 [lkBox k].length (scalarToBytes i64 (LkExpr.bvar k.toNat).data).length,
        cap := cap, pay := .ctor [lkBox k] (scalarToBytes i64 (LkExpr.bvar k.toNat).data) }
    have hNat : LkNatTwoZone (H.insert p o_b) LkPersistMap.empty (lkBox k) k.toNat :=
      Or.inl (Or.inl ⟨by unfold lkMaxSmallNat lkExprMaxBvr at *; omega,
        by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩)
    refine ⟨hQ', fun _ => ⟨o_b, hHnone, hLog.mono (fun _ c ⟨_, hcm, _, hcns⟩ => by
      have h1 : c = lkBox k := List.mem_singleton.mp hcm
      subst h1; rw [hSc] at hcns; cases hcns),
      ⟨lkBox k, hCtor, hNat, hk⟩, hEnv', hPres⟩⟩

theorem univEnvAt_exprMkSort_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr u : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {lv : LkLevel} {m : Mem 64} {Q : Post [i64]}
    (hdb : lv.DepthBounded)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hU : LiveLevelIn H u lv)
    (hSpec : lkExprMkSortSpec (rt, u, ()) m Q (fun _ _ _ _ => False)) :
    lkExprMkSortSpec (rt, u, ()) m
      (fun (p, ()) m' =>
        Q (p, ()) m' ∧
        (p ≠ 0#64 → ∃ o : LkHeapObj,
          H p = none ∧
          FreshAllocLog H (H.insert p o)
            (fun x c => x = p ∧ c = u ∧ c ≠ 0#64 ∧ isTaggedScalar c = false) ∧
          LiveExprIn (H.insert p o) p (.sort lv) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.insert p o) m' ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m')))
      (fun _ _ _ _ => False) := by
  rcases hSpec with ⟨ud, regs, live, rm, R, huAt, hm, hOom, hOk⟩
  have hUd : ud = lv.data :=
    lkLevelDataAt_det huAt (liveLevelIn_dataAt (univEnvAt_to_liveHeapInv hEnv) hU)
  subst hUd
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
  refine ⟨lv.data, regs, live, rm, Eq mR, huAt, hmR,
    fun m1 hoom hm1 => lkDecCoreSpec_mono _ _ _ _ _ _
      (hOom m1 hoom (by
        obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm1
        exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩))
      (fun _ m2 hq => ⟨hq, fun h => absurd rfl h⟩),
    fun p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh, hm'⟩ => ?_⟩
  have hQ' : Q (p, ()) m' := hOk p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh,
    by
      obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm'
      exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩⟩
  have hL : (scalarToBytes i64 (LkExpr.sort lv).data).length = 8 := scalar64_len _
  have hmC : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 [u].length
        (scalarToBytes i64 (LkExpr.sort lv).data).length) ⋆
      array64 (p + 8#64) [u] ⋆
      bytes (p + BitVec.ofNat 64 (8 + [u].length * 8))
        (scalarToBytes i64 (LkExpr.sort lv).data) ⋆
      region (p + BitVec.ofNat 64 (8 + [u].length * 8 +
        (scalarToBytes i64 (LkExpr.sort lv).data).length))
        (cap - (8 + [u].length * 8 +
          (scalarToBytes i64 (LkExpr.sort lv).data).length)) ⋆ Eq mR) m' := by
    rw [hL, show [u].length = 1 from rfl, array64_one_q, ← lkExprSortData_eq,
      ← cell64_eq_bytes_scalar64]
    exact hm'
  obtain ⟨hHnone, hLog, hCtor, hEnv', hPres⟩ := univEnvAt_alloc_ctor (tag := 3) (objs := [u])
    (sc := scalarToBytes i64 (LkExpr.sort lv).data) (by unfold lkMaxCtorTag; decide)
    (by simp) (by rw [hL]; omega) hp0 hpns hpal
    (by rw [hL]; simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapGe)
    (by rw [hL]; simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapEq)
    hfresh hEnv hmR hmC
  refine ⟨hQ', fun _ => ⟨_, hHnone, hLog.mono fun x c ⟨hx, hcm, hc0, hcns⟩ =>
    ⟨hx, by simpa using hcm, hc0, hcns⟩, ⟨u, hCtor, liveLevelIn_mono hLog.1.1 hU, hdb⟩,
    hEnv', hPres⟩⟩

theorem univEnvAt_exprMkConst_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nm us : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {nmVal : LkName} {ls : List LkLevel} {m : Mem 64} {Q : Post [i64]}
    (hdb : ∀ lv ∈ ls, lv.DepthBounded)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hNm : LiveNameIn H nm nmVal)
    (hUs : LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) ls us)
    (hSpec : lkExprMkConstSpec (rt, nm, us, ()) m Q (fun _ _ _ _ => False)) :
    lkExprMkConstSpec (rt, nm, us, ()) m
      (fun (p, ()) m' =>
        Q (p, ()) m' ∧
        (p ≠ 0#64 → ∃ o : LkHeapObj,
          H p = none ∧ o.pay.children = [nm, us] ∧
          FreshAllocLog H (H.insert p o)
            (fun x c => x = p ∧ (c = nm ∨ c = us) ∧ c ≠ 0#64 ∧ isTaggedScalar c = false) ∧
          LiveExprIn (H.insert p o) p (.const nmVal ls) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.insert p o) m' ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m')))
      (fun _ _ _ _ => False) := by
  rcases hSpec with ⟨nh, ds, regs, live, rm, R, hNAt, hUAt, hm, hOom, hOk⟩
  have hInv := univEnvAt_to_liveHeapInv hEnv
  have hNh : nh = nmVal.hash := lkNameHashAt_det hNAt (liveNameIn_hashAt hInv hNm)
  have hDs : ds = ls.map LkLevel.data := lkLevelListMemAt_det hUAt (liveLevelListIn_memAt hInv hUs)
  subst hNh hDs
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
  refine ⟨nmVal.hash, ls.map LkLevel.data, regs, live, rm, Eq mR, hNAt, hUAt, hmR,
    fun m1 hoom hm1 => lkDecCoreSpec_mono _ _ _ _ _ _
      (hOom m1 hoom (by
        obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm1
        exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩))
      (fun _ m2 hd2 => lkDecCoreSpec_mono _ _ _ _ _ _ hd2 fun _ m3 hq =>
        ⟨hq, fun h => absurd rfl h⟩),
    fun p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh, hm'⟩ => ?_⟩
  have hQ' : Q (p, ()) m' := hOk p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh,
    by
      obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm'
      exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩⟩
  have hL : (scalarToBytes i64 (LkExpr.const nmVal ls).data).length = 8 := scalar64_len _
  have hmC : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 [nm, us].length
        (scalarToBytes i64 (LkExpr.const nmVal ls).data).length) ⋆
      array64 (p + 8#64) [nm, us] ⋆
      bytes (p + BitVec.ofNat 64 (8 + [nm, us].length * 8))
        (scalarToBytes i64 (LkExpr.const nmVal ls).data) ⋆
      region (p + BitVec.ofNat 64 (8 + [nm, us].length * 8 +
        (scalarToBytes i64 (LkExpr.const nmVal ls).data).length))
        (cap - (8 + [nm, us].length * 8 +
          (scalarToBytes i64 (LkExpr.const nmVal ls).data).length)) ⋆ Eq mR) m' := by
    rw [hL, show [nm, us].length = 2 from rfl, array64_two_q, BitVec.add_assoc,
      show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
      show (8 + 2 * 8 : Nat) = 24 from rfl, show (24 + 8 : Nat) = 32 from rfl,
      show BitVec.ofNat 64 24 = 24#64 from rfl, show BitVec.ofNat 64 32 = 32#64 from rfl,
      ← lkExprConstData_eq, ← cell64_eq_bytes_scalar64]
    exact (by ac_rfl : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 2 8) ⋆
        cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) us ⋆
        cell64 (p + 24#64) (lkExprConstData nmVal.hash (ls.map LkLevel.data)) ⋆
        region (p + 32#64) (cap - 32) ⋆ Eq mR) =
      (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 2 8) ⋆
        (cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) us) ⋆
        cell64 (p + 24#64) (lkExprConstData nmVal.hash (ls.map LkLevel.data)) ⋆
        region (p + 32#64) (cap - 32) ⋆ Eq mR)) ▸ hm'
  obtain ⟨hHnone, hLog, hCtor, hEnv', hPres⟩ := univEnvAt_alloc_ctor (tag := 4) (objs := [nm, us])
    (sc := scalarToBytes i64 (LkExpr.const nmVal ls).data) (by unfold lkMaxCtorTag; decide)
    (by simp) (by rw [hL]; omega) hp0 hpns hpal
    (by rw [hL]; simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapGe)
    (by rw [hL]; simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapEq)
    hfresh hEnv hmR hmC
  let o_c : LkHeapObj :=
    { hdr := lkMkCtorHdr 4 [nm, us].length (scalarToBytes i64 (LkExpr.const nmVal ls).data).length,
      cap := cap, pay := .ctor [nm, us] (scalarToBytes i64 (LkExpr.const nmVal ls).data) }
  have hUs' : LkListRealizes (H.insert p o_c) LkPersistMap.empty
      (LkLevel.Realizes (H.insert p o_c) LkPersistMap.empty) ls us :=
    lkListRealizes_mono_q (R_el := fun H' u q => LkLevel.Realizes H' LkPersistMap.empty u q)
      hLog.1.1 (fun h => liveLevelIn_mono hLog.1.1 h) hUs
  refine ⟨hQ', fun _ => ⟨o_c, hHnone, rfl, hLog.mono fun x c ⟨hx, hcm, hc0, hcns⟩ =>
    ⟨hx, by simpa using hcm, hc0, hcns⟩,
    ⟨nm, us, hCtor, liveNameIn_mono hLog.1.1 hNm, hUs', hdb⟩, hEnv', hPres⟩⟩

theorem univEnvAt_exprMkApp_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr fn arg : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {ef ea : LkExpr} {m : Mem 64} {Q : Post [i64]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hFn : LiveExprIn H fn ef) (hArg : LiveExprIn H arg ea)
    (hSpec : lkExprMkAppSpec (rt, fn, arg, ()) m Q (fun _ _ _ _ => False)) :
    lkExprMkAppSpec (rt, fn, arg, ()) m
      (fun (p, ()) m' =>
        Q (p, ()) m' ∧
        (p ≠ 0#64 → ∃ o : LkHeapObj,
          H p = none ∧
          FreshAllocLog H (H.insert p o)
            (fun x c => x = p ∧ (c = fn ∨ c = arg) ∧ c ≠ 0#64 ∧ isTaggedScalar c = false) ∧
          LiveExprIn (H.insert p o) p (.app ef ea) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.insert p o) m' ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m')))
      (fun _ _ _ _ => False) := by
  rcases hSpec with ⟨fHdr, aHdr, fData, aData, regs, live, rm, R, hfAt, haAt, hm, hOom, hOk⟩
  have hInv := univEnvAt_to_liveHeapInv hEnv
  obtain ⟨_, hfd⟩ := lkExprObjDataAt_det hfAt (liveExprIn_objDataAt hInv hFn).choose_spec
  obtain ⟨_, had⟩ := lkExprObjDataAt_det haAt (liveExprIn_objDataAt hInv hArg).choose_spec
  subst hfd had
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
  refine ⟨fHdr, aHdr, ef.data, ea.data, regs, live, rm, Eq mR, hfAt, haAt, hmR,
    fun m1 hoom hm1 => lkDecCoreSpec_mono _ _ _ _ _ _
      (hOom m1 hoom (by
        obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm1
        exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩))
      (fun _ m2 hd2 => lkDecCoreSpec_mono _ _ _ _ _ _ hd2 fun _ m3 hq =>
        ⟨hq, fun h => absurd rfl h⟩),
    fun p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh, hm'⟩ => ?_⟩
  have hQ' : Q (p, ()) m' := hOk p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh,
    by
      obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm'
      exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩⟩
  have hL : (scalarToBytes i64 (LkExpr.app ef ea).data).length = 8 := scalar64_len _
  have hmC : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 5 [fn, arg].length
        (scalarToBytes i64 (LkExpr.app ef ea).data).length) ⋆
      array64 (p + 8#64) [fn, arg] ⋆
      bytes (p + BitVec.ofNat 64 (8 + [fn, arg].length * 8))
        (scalarToBytes i64 (LkExpr.app ef ea).data) ⋆
      region (p + BitVec.ofNat 64 (8 + [fn, arg].length * 8 +
        (scalarToBytes i64 (LkExpr.app ef ea).data).length))
        (cap - (8 + [fn, arg].length * 8 +
          (scalarToBytes i64 (LkExpr.app ef ea).data).length)) ⋆ Eq mR) m' := by
    rw [hL, show [fn, arg].length = 2 from rfl, array64_two_q, BitVec.add_assoc,
      show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
      show (8 + 2 * 8 : Nat) = 24 from rfl, show (24 + 8 : Nat) = 32 from rfl,
      show BitVec.ofNat 64 24 = 24#64 from rfl, show BitVec.ofNat 64 32 = 32#64 from rfl,
      ← cell64_eq_bytes_scalar64]
    dsimp only [LkExpr.data]
    exact (by ac_rfl : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 5 2 8) ⋆
        cell64 (p + 8#64) fn ⋆ cell64 (p + 16#64) arg ⋆
        cell64 (p + 24#64) (lkExprMkAppData ef.data ea.data) ⋆
        region (p + 32#64) (cap - 32) ⋆ Eq mR) =
      (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 5 2 8) ⋆
        (cell64 (p + 8#64) fn ⋆ cell64 (p + 16#64) arg) ⋆
        cell64 (p + 24#64) (lkExprMkAppData ef.data ea.data) ⋆
        region (p + 32#64) (cap - 32) ⋆ Eq mR)) ▸ hm'
  obtain ⟨hHnone, hLog, hCtor, hEnv', hPres⟩ := univEnvAt_alloc_ctor (tag := 5) (objs := [fn, arg])
    (sc := scalarToBytes i64 (LkExpr.app ef ea).data) (by unfold lkMaxCtorTag; decide)
    (by simp) (by rw [hL]; omega) hp0 hpns hpal
    (by rw [hL]; simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapGe)
    (by rw [hL]; simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapEq)
    hfresh hEnv hmR hmC
  refine ⟨hQ', fun _ => ⟨_, hHnone, hLog.mono fun x c ⟨hx, hcm, hc0, hcns⟩ =>
    ⟨hx, by simpa using hcm, hc0, hcns⟩,
    ⟨fn, arg, hCtor, liveExprIn_mono hLog.1.1 hFn, liveExprIn_mono hLog.1.1 hArg⟩,
    hEnv', hPres⟩⟩

theorem univEnvAt_exprMkForall_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nm ty body : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {bi : BitVec 32} {lkenv : LkEnv} {eqQ : Bool}
    {H : LkHeapMap} {nmVal : LkName} {et eb : LkExpr} {biVal : LkBinderInfo}
    {m : Mem 64} {Q : Post [i64]}
    (hbi : ((bi &&& 3#32).setWidth 8).toNat.toUInt8 = biVal.toU8.toNat.toUInt8)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hNm : LiveNameIn H nm nmVal) (hTy : LiveExprIn H ty et) (hBody : LiveExprIn H body eb)
    (hSpec : lkExprMkBinderSpec 7 31#32 (rt, nm, ty, body, bi, ()) m Q (fun _ _ _ _ => False)) :
    lkExprMkBinderSpec 7 31#32 (rt, nm, ty, body, bi, ()) m
      (fun (p, ()) m' =>
        Q (p, ()) m' ∧
        (p ≠ 0#64 → ∃ o : LkHeapObj,
          H p = none ∧
          FreshAllocLog H (H.insert p o)
            (fun x c => x = p ∧ (c = nm ∨ c = ty ∨ c = body) ∧ c ≠ 0#64 ∧
              isTaggedScalar c = false) ∧
          LiveExprIn (H.insert p o) p (.forallE nmVal et eb biVal) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.insert p o) m' ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m')))
      (fun _ _ _ _ => False) := by
  rcases hSpec with ⟨tHdr, bHdr, td, bd, regs, live, rm, R, htAt, hbAt, hm, hOom, hOk⟩
  have hInv := univEnvAt_to_liveHeapInv hEnv
  obtain ⟨_, htd⟩ := lkExprObjDataAt_det htAt (liveExprIn_objDataAt hInv hTy).choose_spec
  obtain ⟨_, hbd⟩ := lkExprObjDataAt_det hbAt (liveExprIn_objDataAt hInv hBody).choose_spec
  subst htd hbd
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
  refine ⟨tHdr, bHdr, et.data, eb.data, regs, live, rm, Eq mR, htAt, hbAt, hmR,
    fun m1 hoom hm1 => lkDecCoreSpec_mono _ _ _ _ _ _
      (hOom m1 hoom (by
        obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm1
        exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩))
      (fun _ m2 hd2 => lkDecCoreSpec_mono _ _ _ _ _ _ hd2 fun _ m3 hd3 =>
        lkDecCoreSpec_mono _ _ _ _ _ _ hd3 fun _ m4 hq => ⟨hq, fun h => absurd rfl h⟩),
    fun p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh, hm'⟩ => ?_⟩
  have hQ' : Q (p, ()) m' := hOk p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh,
    by
      obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm'
      exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩⟩
  let sc := scalarToBytes i64 (LkExpr.forallE nmVal et eb biVal).data ++ [biVal.toU8.toNat.toUInt8]
  have hL8 : (scalarToBytes i64 (LkExpr.forallE nmVal et eb biVal).data).length = 8 :=
    scalar64_len _
  have hScLen : sc.length = 9 := by dsimp only [sc]; simp [hL8]
  have hmC : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 7 [nm, ty, body].length sc.length) ⋆
      array64 (p + 8#64) [nm, ty, body] ⋆
      bytes (p + BitVec.ofNat 64 (8 + [nm, ty, body].length * 8)) sc ⋆
      region (p + BitVec.ofNat 64 (8 + [nm, ty, body].length * 8 + sc.length))
        (cap - (8 + [nm, ty, body].length * 8 + sc.length)) ⋆ Eq mR) m' := by
    rw [hScLen, show [nm, ty, body].length = 3 from rfl, array64_three_q]
    dsimp only [sc]
    rw [bytes_append_q _ _ _ (by rw [hL8]; simp), hL8, ← cell64_eq_bytes_scalar64, ← hbi,
      ← cell8_eq_bytes_u8, ← lkExprBinderData_forall_eq nmVal et eb biVal]
    have ha1 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    have ha2 : p + 8#64 + 16#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    have ha3 : p + BitVec.ofNat 64 (8 + 3 * 8) = p + 32#64 := rfl
    have ha4 : p + 32#64 + BitVec.ofNat 64 8 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
    have ha5 : p + BitVec.ofNat 64 (8 + 3 * 8 + 9) = p + 41#64 := rfl
    rw [ha1, ha2, ha3, ha4, ha5]
    exact (by ac_rfl : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 7 3 9) ⋆
        cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆ cell64 (p + 24#64) body ⋆
        cell64 (p + 32#64) (lkExprBinderData 31#32 et.data eb.data) ⋆
        cell (t := i8) (p + 40#64) ((bi &&& 3#32).setWidth 8) ⋆
        region (p + 41#64) (cap - 41) ⋆ Eq mR) =
      (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 7 3 9) ⋆
        (cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆ cell64 (p + 24#64) body) ⋆
        (cell64 (p + 32#64) (lkExprBinderData 31#32 et.data eb.data) ⋆
         cell (t := i8) (p + 40#64) ((bi &&& 3#32).setWidth 8)) ⋆
        region (p + 41#64) (cap - 41) ⋆ Eq mR)) ▸ hm'
  obtain ⟨hHnone, hLog, hCtor, hEnv', hPres⟩ := univEnvAt_alloc_ctor (tag := 7)
    (objs := [nm, ty, body]) (sc := sc) (by unfold lkMaxCtorTag; decide) (by simp) (by omega)
    hp0 hpns hpal
    (by rw [hScLen]; simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapGe)
    (by rw [hScLen]; simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapEq)
    hfresh hEnv hmR hmC
  refine ⟨hQ', fun _ => ⟨_, hHnone, hLog.mono fun x c ⟨hx, hcm, hc0, hcns⟩ =>
    ⟨hx, by simpa using hcm, hc0, hcns⟩,
    ⟨nm, ty, body, hCtor, liveNameIn_mono hLog.1.1 hNm, liveExprIn_mono hLog.1.1 hTy,
      liveExprIn_mono hLog.1.1 hBody⟩, hEnv', hPres⟩⟩

private theorem array_i8_eq_bytes (p : BitVec 64) :
    ∀ (sc : List (BitVec 8)), sc.length ≤ 16 →
      array (t := i8) p sc = bytes p (sc.map fun b => b.toNat.toUInt8)
  | [], _ => by dsimp only [array, List.map]; exact (bytes_nil_q p).symm
  | b :: rest, hle => by
    dsimp only [array, List.map, Ty.bytes, Ty.size]
    rw [cell8_eq_bytes_u8, array_i8_eq_bytes (p + 1#64) rest (by simp at hle; omega)]
    exact (bytes_append_q p [b.toNat.toUInt8] (rest.map fun b => b.toNat.toUInt8)
      (by simp at hle ⊢; omega)).symm

theorem univEnvAt_mkCtorCore_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {tag : Nat} {objs oomDrops : List (BitVec 64)} {scBytes : List (BitVec 8)}
    {m : Mem 64} {Q : Post [i64]}
    (htag : tag ≤ lkMaxCtorTag) (hobjs : objs.length ≤ 4) (hsc : scBytes.length ≤ 9)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkMkCtorSpecCore rt tag objs scBytes oomDrops m Q) :
    lkMkCtorSpecCore rt tag objs scBytes oomDrops m
      (fun (p, ()) m' =>
        Q (p, ()) m' ∧
        (p ≠ 0#64 → ∃ o : LkHeapObj,
          H p = none ∧
          LkHeapLeInc H (H.insert p o) ∧
          LkTwoZoneCtor (H.insert p o) LkPersistMap.empty p tag objs
            (scBytes.map fun b => b.toNat.toUInt8) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.insert p o) m')) := by
  rcases hSpec with ⟨regs, live, rm, R, hm, hOom, hOk⟩
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
  refine ⟨regs, live, rm, Eq mR, hmR,
    fun m1 hoom hm1 => lkDecChainSpec_mono
      (hOom m1 hoom (by
        obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm1
        exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩))
      (fun m2 hq => ⟨hq, fun h => absurd rfl h⟩),
    fun p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh, hm'⟩ => ?_⟩
  have hQ' : Q (p, ()) m' := hOk p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hcapGe, hcapEq, hfresh,
    by
      obtain ⟨ma, _, hu, hd_, ha, rfl⟩ := sep_iff.mp hm'
      exact sep_iff.mpr ⟨ma, mR, hu, hd_, ha, hR⟩⟩
  let sc := scBytes.map fun b => b.toNat.toUInt8
  have hLen : sc.length = scBytes.length := List.length_map _
  have hmC : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag objs.length sc.length) ⋆
      array64 (p + 8#64) objs ⋆
      bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
      region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
        (cap - (8 + objs.length * 8 + sc.length)) ⋆ Eq mR) m' := by
    rw [hLen, ← array_i8_eq_bytes _ _ (by omega)]; exact hm'
  obtain ⟨hHnone, hLog, hCtor, hEnv', _⟩ := univEnvAt_alloc_ctor htag hobjs (hLen ▸ hsc) hp0 hpns
    hpal (hLen ▸ hcapGe) (hLen ▸ hcapEq) hfresh hEnv hmR hmC
  exact ⟨hQ', fun _ => ⟨_, hHnone, hLog.1, hCtor, hEnv'⟩⟩

/-! ## 4. Monotonicity Helpers & Composed Quot AST Builders (`Phase A`: `ExpectedEq*`) -/

theorem lkListConsSpec_mono_q : SpecMono lkListConsSpec :=
  fun _ _ _ _ _ _ ⟨r, l, rm, R, hm, hO, hK⟩ hi => ⟨r, l, rm, R, hm,
    fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m1 ho hm1) fun _ _ h2 =>
      lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ _ h3 => hi _ _ h3,
    fun p m' hp => hi _ _ (hK p m' hp)⟩

theorem lkLevelMkOneSpec_mono_q : SpecMono lkLevelMkOneSpec := by
  rintro ⟨rt, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ud, hAt, hbr⟩ hi; refine ⟨ud, hAt, ?_⟩
  by_cases hgt : lkLevelMaxDepth < lkLvlDataDepth ud + 1
  · rw [ite_eq_left hgt] at hbr ⊢
    exact lkDecCoreSpec_mono _ _ _ _ _ _ hbr fun _ _ h1 => hi _ _ h1
  rw [ite_eq_right hgt] at hbr ⊢; rcases hbr with ⟨r, l, rm, R, hm, hO, hK⟩
  exact ⟨r, l, rm, R, hm,
    fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m1 ho hm1) fun _ _ h1 => hi _ _ h1,
    fun p m' hp => hi _ _ (hK p m' hp)⟩

theorem lkLevelMkMaxRawSpec_mono_q : SpecMono lkLevelMkMaxRawSpec := by
  rintro ⟨rt, u, v, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ud, vd, hu, hv, hbr⟩ hi; refine ⟨ud, vd, hu, hv, ?_⟩
  by_cases hgt : lkLevelMaxDepth < Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1
  · rw [ite_eq_left hgt] at hbr ⊢
    exact lkDecCoreSpec_mono _ _ _ _ _ _ hbr fun _ _ h1 =>
      lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ _ h2 => hi _ _ h2
  rw [ite_eq_right hgt] at hbr ⊢; rcases hbr with ⟨r, l, rm, R, hm, hO, hK⟩
  exact ⟨r, l, rm, R, hm,
    fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m1 ho hm1) fun _ _ h1 =>
      lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ _ h2 => hi _ _ h2,
    fun p m' hp => hi _ _ (hK p m' hp)⟩

theorem lkExprMkBVarSpec_mono_q : SpecMono lkExprMkBVarSpec := by
  rintro ⟨rt, idx, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkExprMkBVarSpec] at h ⊢
  by_cases hs : isTaggedScalar idx = false
  · rw [ite_eq_left hs] at h ⊢; exact lkDecCoreSpec_mono _ _ _ _ _ _ h fun _ _ h1 => hi _ _ h1
  rw [ite_eq_right hs] at h ⊢
  by_cases hmx : lkExprMaxBvr ≤ (lkUnbox idx).toNat
  · rw [ite_eq_left hmx] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hmx] at h ⊢; rcases h with ⟨r, l, rm, R, hm, hk⟩
  exact ⟨r, l, rm, R, hm, fun p m' hp => hi _ _ (hk p m' hp)⟩

theorem lkExprMkSortSpec_mono_q : SpecMono lkExprMkSortSpec :=
  fun _ _ _ _ _ _ ⟨ud, r, l, rm, R, hA, hm, hO, hK⟩ hi => ⟨ud, r, l, rm, R, hA, hm,
    fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m1 ho hm1) fun _ _ h2 => hi _ _ h2,
    fun p m' hp => hi _ _ (hK p m' hp)⟩

theorem lkExprMkConstSpec_mono_q : SpecMono lkExprMkConstSpec :=
  fun _ _ _ _ _ _ ⟨nh, ds, r, l, rm, R, h1, h2, hm, hO, hK⟩ hi =>
    ⟨nh, ds, r, l, rm, R, h1, h2, hm,
      fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m1 ho hm1) fun _ _ h2' =>
        lkDecCoreSpec_mono _ _ _ _ _ _ h2' fun _ _ h3 => hi _ _ h3,
      fun _ _ hp => hi _ _ (hK _ _ hp)⟩

theorem lkExprMkAppSpec_mono_q : SpecMono lkExprMkAppSpec :=
  fun _ _ _ _ _ _ ⟨fh, ah, fd, ad, r, l, rm, R, h1, h2, hm, hO, hK⟩ hi =>
    ⟨fh, ah, fd, ad, r, l, rm, R, h1, h2, hm,
      fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m1 ho hm1) fun _ _ h2' =>
        lkDecCoreSpec_mono _ _ _ _ _ _ h2' fun _ _ h3 => hi _ _ h3,
      fun p m' hp => hi _ _ (hK p m' hp)⟩

theorem lkExprMkBinderSpec_mono_q {tag : Nat} {seed : BitVec 32} :
    SpecMono (lkExprMkBinderSpec tag seed) :=
  fun _ _ _ _ _ _ ⟨th, bh, td, bd, r, l, rm, R, h1, h2, hm, hO, hK⟩ hi =>
    ⟨th, bh, td, bd, r, l, rm, R, h1, h2, hm,
      fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m1 ho hm1) fun _ _ h2' =>
        lkDecCoreSpec_mono _ _ _ _ _ _ h2' fun _ _ h3 =>
          lkDecCoreSpec_mono _ _ _ _ _ _ h3 fun _ _ h4 => hi _ _ h4,
      fun p m' hp => hi _ _ (hK p m' hp)⟩

theorem lkQuotMkNameSpec_mono_q : SpecMono lkQuotMkNameSpec := by
  rintro ⟨rt, pre, spec, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkQuotMkNameSpec] at h ⊢
  by_cases hb : 4 < (spec >>> 48).toNat
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢; rcases h with ⟨r, l, rm, R, hm, hO, hK⟩
  exact ⟨r, l, rm, R, hm, fun m1 ho hm1 => hi _ _ (hO m1 ho hm1),
    fun s m1 hs => lkCps_mono lkIncSpec_mono (hK s m1 hs) fun ⟨⟩ m2 h2 =>
      lkCps_mono (fun _ _ _ _ _ _ ⟨ph, bs', r', l', rm', R', h1, h2, hm_, hO_, hK_⟩ hi_ =>
        ⟨ph, bs', r', l', rm', R', h1, h2, hm_,
          fun m_ ho_ hm_ => lkDecCoreSpec_mono _ _ _ _ _ _ (hO_ m_ ho_ hm_) fun _ _ hd =>
            lkDecCoreSpec_mono _ _ _ _ _ _ hd fun _ _ hq => hi_ _ _ hq,
          fun _ _ hp => hi_ _ _ (hK_ _ _ hp)⟩) h2 hi⟩

theorem lkQuotMkAppSpec_mono_q : SpecMono lkQuotMkAppSpec := by
  rintro ⟨rt, f, a, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkQuotMkAppSpec] at h ⊢
  by_cases hz : f = 0#64 ∨ a = 0#64
  · rw [ite_eq_left hz] at h ⊢
    exact lkDecCoreSpec_mono _ _ _ _ _ _ h fun _ _ h1 =>
      lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ _ h2 => hi _ _ h2
  · rw [ite_eq_right hz] at h ⊢; exact lkCps_mono lkExprMkAppSpec_mono_q h hi

theorem lkQuotMkForallSpec_mono_q : SpecMono lkQuotMkForallSpec := by
  rintro ⟨rt, nmSpec, dom, body, bi, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkQuotMkForallSpec] at h ⊢
  by_cases hz : dom = 0#64 ∨ body = 0#64
  · rw [ite_eq_left hz] at h ⊢
    exact lkDecCoreSpec_mono _ _ _ _ _ _ h fun _ _ h1 =>
      lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ _ h2 => hi _ _ h2
  · rw [ite_eq_right hz] at h ⊢
    refine lkCps_mono lkQuotMkNameSpec_mono_q h fun ⟨nm, ⟨⟩⟩ m1 h1 => ?_
    by_cases hnm : nm = 0#64
    · rw [ite_eq_left hnm] at h1 ⊢
      exact lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ _ h2 =>
        lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ _ h3 => hi _ _ h3
    · rw [ite_eq_right hnm] at h1 ⊢
      exact lkCps_mono lkExprMkBinderSpec_mono_q h1 hi

theorem lkQuotMkConst1Spec_mono_q : SpecMono lkQuotMkConst1Spec := by
  rintro ⟨rt, nm, lvl, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkQuotMkConst1Spec] at h ⊢
  refine lkCps_mono lkIncSpec_mono h fun ⟨⟩ m1 h1 =>
    lkCps_mono lkListConsSpec_mono_q h1 fun ⟨us, ⟨⟩⟩ m2 h2 => ?_
  by_cases hu : us = 0#64
  · rw [ite_eq_left hu] at h2 ⊢; exact hi _ _ h2
  · rw [ite_eq_right hu] at h2 ⊢
    exact lkCps_mono lkIncSpec_mono h2 fun ⟨⟩ m3 h3 => lkCps_mono lkExprMkConstSpec_mono_q h3 hi

theorem lkQuotMkRelTySpec_mono_q : SpecMono lkQuotMkRelTySpec := by
  rintro ⟨rt, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkQuotMkRelTySpec] at h ⊢
  exact lkCps_mono lkExprMkSortSpec_mono_q h fun _ _ h1 =>
    lkCps_mono lkExprMkBVarSpec_mono_q h1 fun _ _ h2 =>
      lkCps_mono lkQuotMkForallSpec_mono_q h2 fun _ _ h3 =>
        lkCps_mono lkExprMkBVarSpec_mono_q h3 fun _ _ h4 =>
          lkCps_mono lkQuotMkForallSpec_mono_q h4 hi

theorem lkQuotMkApp2Spec_mono_q : SpecMono lkQuotMkApp2Spec := fun _ _ _ _ _ _ h hi =>
  lkCps_mono lkQuotMkAppSpec_mono_q h fun _ _ h1 => lkCps_mono lkQuotMkAppSpec_mono_q h1 hi

theorem lkQuotMkApp3Spec_mono_q : SpecMono lkQuotMkApp3Spec := fun _ _ _ _ _ _ h hi =>
  lkCps_mono lkQuotMkApp2Spec_mono_q h fun _ _ h1 => lkCps_mono lkQuotMkAppSpec_mono_q h1 hi

theorem lkQuotMkLiftSanitySpec_mono_q : SpecMono lkQuotMkLiftSanitySpec := by
  rintro ⟨rt, nmEq, lvlV, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkQuotMkLiftSanitySpec] at h ⊢
  exact lkCps_mono lkQuotMkConst1Spec_mono_q h fun _ _ h1 =>
    lkCps_mono lkExprMkBVarSpec_mono_q h1 fun _ _ h2 =>
      lkCps_mono lkExprMkBVarSpec_mono_q h2 fun _ _ h3 =>
        lkCps_mono lkQuotMkAppSpec_mono_q h3 fun _ _ h4 =>
          lkCps_mono lkExprMkBVarSpec_mono_q h4 fun _ _ h5 =>
            lkCps_mono lkExprMkBVarSpec_mono_q h5 fun _ _ h6 =>
              lkCps_mono lkQuotMkAppSpec_mono_q h6 fun _ _ h7 =>
                lkCps_mono lkExprMkBVarSpec_mono_q h7 fun _ _ h8 =>
                  lkCps_mono lkQuotMkApp3Spec_mono_q h8 fun _ _ h9 =>
                    lkCps_mono lkExprMkBVarSpec_mono_q h9 fun _ _ h10 =>
                      lkCps_mono lkExprMkBVarSpec_mono_q h10 fun _ _ h11 =>
                        lkCps_mono lkExprMkBVarSpec_mono_q h11 fun _ _ h12 =>
                          lkCps_mono lkQuotMkApp2Spec_mono_q h12 fun _ _ h13 =>
                            lkCps_mono lkQuotMkForallSpec_mono_q h13 fun _ _ h14 =>
                              lkCps_mono lkExprMkBVarSpec_mono_q h14 fun _ _ h15 =>
                                lkCps_mono lkQuotMkForallSpec_mono_q h15 fun _ _ h16 =>
                                  lkCps_mono lkExprMkBVarSpec_mono_q h16 fun _ _ h17 =>
                                    lkCps_mono lkQuotMkForallSpec_mono_q h17 hi

theorem freshAllocLog_extend {H0 H1 H2 : LkHeapMap}
    {Ext E2 : BitVec 64 → BitVec 64 → Prop}
    (h01 : FreshAllocLog H0 H1 Ext) (h12 : FreshAllocLog H1 H2 E2)
    (hE2 : ∀ x c, H1 x = none → E2 x c → (H0 c = none ∧ ∃ oc, H1 c = some oc) ∨ Ext x c) :
    FreshAllocLog H0 H2 Ext := by
  refine ⟨h01.1.trans h12.1, fun x o h0x h2x c hc hc0 hcns => ?_⟩
  rcases (h01.trans h12).2 x o h0x h2x c hc hc0 hcns with hD | (he1 | ⟨h1x, he2⟩)
  · exact Or.inl hD
  · exact Or.inr he1
  · rcases hE2 x c h1x he2 with ⟨h0c, oc, h1c⟩ | he
    · obtain ⟨oc2, h2c, _⟩ := h12.1.1 c oc trivial h1c; exact Or.inl ⟨h0c, oc2, h2c⟩
    · exact Or.inr he

theorem h0_none_of_fresh {H0 H : LkHeapMap} {p : BitVec 64}
    (hle : H0 ⊆_heap H) (hn : H p = none) : H0 p = none := by
  cases h0 : H0 p with
  | none => rfl
  | some o0 => obtain ⟨_, h1, _⟩ := hle p o0 trivial h0; rw [hn] at h1; cases h1

/-- Composable `lkQuotMkAppSpec` step with conditional pre-state `C → ...` so OOM branches skip
cleanly without requiring `UnivEnvAt`. -/
theorem univEnvAt_quotMkApp_cond {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr f a : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv} {eqQ : Bool} {H0 : LkHeapMap}
    {Ext : BitVec 64 → BitVec 64 → Prop} {Keep : LkHeapMap → Prop}
    {ef ea : LkExpr} {m : Mem 64} {Q : Post [i64]} {C : Prop} [Decidable C]
    (hKM : ∀ {H1 H2}, LkHeapLeInc H1 H2 → Keep H1 → Keep H2)
    (hPre : C → f ≠ 0#64 → a ≠ 0#64 →
      ∃ H, Keep H ∧ FreshAllocLog H0 H Ext ∧
        (H0 f = none ∧ ∃ of_, H f = some of_) ∧ (H0 a = none ∧ ∃ oa_, H a = some oa_) ∧
        LiveExprIn H f ef ∧ LiveExprIn H a ea ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkQuotMkAppSpec (rt, f, a, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkAppSpec (rt, f, a, ()) m
      (fun (p, ()) m' =>
        Q (p, ()) m' ∧
        (p ≠ 0#64 → f ≠ 0#64 ∧ a ≠ 0#64) ∧
        (C → p ≠ 0#64 → ∃ H',
          Keep H' ∧ FreshAllocLog H0 H' Ext ∧ (H0 p = none ∧ ∃ op, H' p = some op) ∧
          LiveExprIn H' p (.app ef ea) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m' ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m')))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkAppSpec] at hSpec ⊢
  by_cases hz : f = 0#64 ∨ a = 0#64
  · rw [ite_eq_left hz] at hSpec ⊢
    exact lkDecCoreSpec_mono _ _ _ _ _ _ hSpec fun _ _ h1 =>
      lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ _ hq =>
        ⟨hq, fun h => absurd rfl h, fun _ h => absurd rfl h⟩
  · rw [ite_eq_right hz] at hSpec ⊢
    have hf : f ≠ 0#64 := fun h => hz (Or.inl h)
    have ha : a ≠ 0#64 := fun h => hz (Or.inr h)
    by_cases hc : C
    · obtain ⟨H, hK, hLog, hDf, hDa, hFn, hArg, hEnv⟩ := hPre hc hf ha
      refine lkCps_mono lkExprMkAppSpec_mono_q (univEnvAt_exprMkApp_step hEnv hFn hArg hSpec) ?_
      rintro ⟨p, ⟨⟩⟩ m' ⟨hq, hRes⟩
      refine ⟨hq, fun _ => ⟨hf, ha⟩, fun _ hp => ?_⟩
      obtain ⟨o, hHpNone, hLog1, hLive, hEnv', hPres⟩ := hRes hp
      have hLog' := freshAllocLog_extend hLog hLog1 fun _ c _ ⟨_, hfa, _, _⟩ =>
        hfa.elim (fun h => Or.inl (h ▸ hDf)) (fun h => Or.inl (h ▸ hDa))
      exact ⟨H.insert p o, hKM hLog1.1 hK, hLog', ⟨h0_none_of_fresh hLog.1.1 hHpNone, o,
        by simp [LkHeapMap.insert]⟩, hLive, hEnv', hPres⟩
    · exact lkCps_mono lkExprMkAppSpec_mono_q hSpec fun ⟨p, ⟨⟩⟩ m' hq =>
        ⟨hq, fun _ => ⟨hf, ha⟩, fun hc' _ => absurd hc' hc⟩

theorem univEnvAt_quotMkForall_cond {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nmSpec dom body : BitVec 64} {ExtFrame KeepMeta : Mem 64 →
      Prop} {bi : BitVec 32} {lkenv : LkEnv} {eqQ : Bool}
    {H0 : LkHeapMap} {Ext : BitVec 64 → BitVec 64 → Prop} {Keep : LkHeapMap → Prop}
    {et eb : LkExpr} {biVal : LkBinderInfo} {m : Mem 64} {Q : Post [i64]} {C : Prop} [Decidable C]
    (hblen : (nmSpec >>> 48).toNat ≤ 4)
    (hbi : ((bi &&& 3#32).setWidth 8).toNat.toUInt8 = biVal.toU8.toNat.toUInt8)
    (hKM : ∀ {H1 H2}, LkHeapLeInc H1 H2 → Keep H1 → Keep H2)
    (hPre : C → dom ≠ 0#64 → body ≠ 0#64 →
      ∃ H, Keep H ∧ FreshAllocLog H0 H Ext ∧
        (H0 dom = none ∧ ∃ od, H dom = some od) ∧ (H0 body = none ∧ ∃ ob, H body = some ob) ∧
        LiveExprIn H dom et ∧ LiveExprIn H body eb ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hSpec : lkQuotMkForallSpec (rt, nmSpec, dom, body, bi, ()) m Q (fun _ _ _ _ => False)) :
    let bs := lkQuotPackedBytes (nmSpec >>> 48).toNat (nmSpec &&& 0xFFFFFFFF#64)
    lkQuotMkForallSpec (rt, nmSpec, dom, body, bi, ()) m
      (fun (p, ()) m' =>
        Q (p, ()) m' ∧
        (p ≠ 0#64 → dom ≠ 0#64 ∧ body ≠ 0#64) ∧
        (C → p ≠ 0#64 → ∃ H',
          Keep H' ∧ FreshAllocLog H0 H' Ext ∧ (H0 p = none ∧ ∃ op, H' p = some op) ∧
          LiveExprIn H' p (.forallE (.str .anonymous bs) et eb biVal) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m' ∧
          (∀ H_ref, EnvSlotsIn H_ref envPtr lkenv m → EnvSlotsIn H_ref envPtr lkenv m')))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkForallSpec] at hSpec ⊢
  by_cases hz : dom = 0#64 ∨ body = 0#64
  · rw [ite_eq_left hz] at hSpec ⊢
    exact lkDecCoreSpec_mono _ _ _ _ _ _ hSpec fun _ _ h1 =>
      lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ _ hq =>
        ⟨hq, fun h => absurd rfl h, fun _ h => absurd rfl h⟩
  · rw [ite_eq_right hz] at hSpec ⊢
    have hdom : dom ≠ 0#64 := fun h => hz (Or.inl h)
    have hbody : body ≠ 0#64 := fun h => hz (Or.inr h)
    by_cases hc : C
    · obtain ⟨H, hK, hLog, ⟨h0d, od, hHd⟩, ⟨h0b, ob, hHb⟩, hTy, hBo, hEnv⟩ := hPre hc hdom hbody
      refine lkCps_mono lkQuotMkNameSpec_mono_q
        (univEnvAt_quotMkName_step hblen hEnv (preNm := .anonymous) rfl hSpec) ?_
      rintro ⟨nm, ⟨⟩⟩ m1 ⟨hbr, hNmRes⟩
      by_cases hnm0 : nm = 0#64
      · rw [ite_eq_left hnm0] at hbr ⊢
        exact lkDecCoreSpec_mono _ _ _ _ _ _ hbr fun _ _ h1 =>
          lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ _ hq =>
            ⟨hq, fun h => absurd rfl h, fun _ h => absurd rfl h⟩
      · rw [ite_eq_right hnm0] at hbr ⊢
        obtain ⟨H1, _, _, o_nm, _, hHnmNone, _, _, _, hH1nm, _, hLogNm, _, hNmLive, hEnv1,
          hPres1⟩ := hNmRes hnm0
        have hLog01 := freshAllocLog_extend hLog hLogNm fun _ _ _ ⟨_, _, hns⟩ =>
          absurd hns (by decide)
        have hDnm : H0 nm = none ∧ ∃ o_, H1 nm = some o_ :=
          ⟨h0_none_of_fresh hLog.1.1 hHnmNone, o_nm, hH1nm⟩
        obtain ⟨od1, hod1, _⟩ := hLogNm.1.1 dom od trivial hHd
        obtain ⟨ob1, hob1, _⟩ := hLogNm.1.1 body ob trivial hHb
        refine lkCps_mono lkExprMkBinderSpec_mono_q
          (univEnvAt_exprMkForall_step hbi hEnv1 hNmLive (liveExprIn_mono hLogNm.1.1 hTy)
            (liveExprIn_mono hLogNm.1.1 hBo) hbr) ?_
        rintro ⟨p, ⟨⟩⟩ m2 ⟨hq, hRes⟩
        refine ⟨hq, fun _ => ⟨hdom, hbody⟩, fun _ hp => ?_⟩
        obtain ⟨o, hH1pNone, hLog2, hLive, hEnv2, hPres2⟩ := hRes hp
        have hLog02 := freshAllocLog_extend hLog01 hLog2 fun _ c _ ⟨_, hch, _, _⟩ => by
          rcases hch with rfl | rfl | rfl
          · exact Or.inl hDnm
          · exact Or.inl ⟨h0d, od1, hod1⟩
          · exact Or.inl ⟨h0b, ob1, hob1⟩
        exact ⟨H1.insert p o, hKM (hLogNm.1.trans hLog2.1) hK, hLog02,
          ⟨h0_none_of_fresh hLog01.1.1 hH1pNone, o, by simp [LkHeapMap.insert]⟩, hLive, hEnv2,
          fun H_ref hRef => hPres2 H_ref (hPres1 H_ref hRef)⟩
    · refine lkCps_mono lkQuotMkNameSpec_mono_q hSpec fun ⟨nm, ⟨⟩⟩ m1 h1 => ?_
      by_cases hnm0 : nm = 0#64
      · rw [ite_eq_left hnm0] at h1 ⊢
        exact lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ _ h2 =>
          lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ _ hq =>
            ⟨hq, fun h => absurd rfl h, fun _ h => absurd rfl h⟩
      · rw [ite_eq_right hnm0] at h1 ⊢
        exact lkCps_mono lkExprMkBinderSpec_mono_q h1 fun ⟨p, ⟨⟩⟩ m2 hq =>
          ⟨hq, fun _ => ⟨hdom, hbody⟩, fun hc' _ => absurd hc' hc⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 LkHeapLeInc
#assert_std3 LkHeapLeInc.refl
#assert_std3 LkHeapLeInc.trans
#assert_std3 lkHeapLeInc_of_insert_fresh
#assert_std3 lkHeapLeInc_of_inc
#assert_std3 lkHeapLeInc_inc_nonLast
#assert_std3 FreshAllocLog
#assert_std3 FreshAllocLog.refl
#assert_std3 FreshAllocLog.mono
#assert_std3 FreshAllocLog.trans
#assert_std3 freshAllocLog_of_inc
#assert_std3 freshAllocLog_of_alloc
#assert_std3 freshAllocLog_to_tempDagWf
#assert_std3 univEnvAt_inc_step_full
#assert_std3 liveNameIn_hashAt
#assert_std3 liveLevelIn_dataAt
#assert_std3 liveLevelListIn_memAt
#assert_std3 liveExprIn_objDataAt
#assert_std3 lkLevelSuccData_eq
#assert_std3 lkLevelBinData_max_eq
#assert_std3 lkExprSortData_eq
#assert_std3 lkExprConstData_eq
#assert_std3 lkExprBinderData_forall_eq
#assert_std3 liveNameIn_in_heap_or_scalar_q
#assert_std3 liveLevelIn_in_heap_or_scalar_q
#assert_std3 liveLpsIn_in_heap_or_scalar_q
#assert_std3 univEnvAt_quotMkName_step
#assert_std3 univEnvAt_quotMkNameExp_step
#assert_std3 univEnvAt_listCons_step
#assert_std3 univEnvAt_levelMkParam_step
#assert_std3 univEnvAt_levelMkOne_step
#assert_std3 univEnvAt_levelMkMaxRaw_step
#assert_std3 univEnvAt_exprMkBVar_step
#assert_std3 univEnvAt_exprMkSort_step
#assert_std3 univEnvAt_exprMkConst_step
#assert_std3 univEnvAt_exprMkApp_step
#assert_std3 univEnvAt_exprMkForall_step
#assert_std3 univEnvAt_mkCtorCore_step
#assert_std3 lkListConsSpec_mono_q
#assert_std3 lkLevelMkOneSpec_mono_q
#assert_std3 lkLevelMkMaxRawSpec_mono_q
#assert_std3 lkExprMkBVarSpec_mono_q
#assert_std3 lkExprMkSortSpec_mono_q
#assert_std3 lkExprMkConstSpec_mono_q
#assert_std3 lkExprMkAppSpec_mono_q
#assert_std3 lkExprMkBinderSpec_mono_q
#assert_std3 lkQuotMkNameSpec_mono_q
#assert_std3 lkQuotMkAppSpec_mono_q
#assert_std3 lkQuotMkApp2Spec_mono_q
#assert_std3 lkQuotMkApp3Spec_mono_q
#assert_std3 lkQuotMkForallSpec_mono_q
#assert_std3 lkQuotMkConst1Spec_mono_q
#assert_std3 lkQuotMkRelTySpec_mono_q
#assert_std3 lkQuotMkLiftSanitySpec_mono_q
#assert_std3 freshAllocLog_extend
#assert_std3 h0_none_of_fresh
#assert_std3 univEnvAt_quotMkApp_cond
#assert_std3 univEnvAt_quotMkForall_cond
