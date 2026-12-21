/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZone
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpMut
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Decode↔Semantic & Zone↔EnvLive Heap Reconciliation (`SingleFile/UnivArenaSnapWpReconcile`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`, `100%`
`#assert_std3`) Round-3 heap reconciliation eliminating `SfDeclStepWfAt` and `ExtraLivePinSafe`:

1. **`sfReconcileHeap` & `lkHeapObj_atPtr_reconcile`:**
   When `H_dec` (from `SfZoneCore` / `lkDecodeModel.inv`) and `H_sem` (from `SfEnvLiveCoreAt`) both
   live inside the same `MultiHeapInv rt regs live` at the same memory `m`, every shared address
   `p ∈ dom(H_dec) ∩ dom(H_sem)` has identical `hdr`, `cap`, `children`, `mpzBuf?`, and fixed byte
   domain `lkHeapObjDom p o`, so replacing `H_dec p` by `H_sem p` preserves `SfZoneCore` verbatim
   while giving exact `H_rep p = H_sem p` on all shared objects!
2. **`sfJointDecodeSem_reconcile`:**
   Given `(lkDecodeModel.inv rt st (bagAdd envData.bag restAll) ⋆ envData.mem st envRaw ⋆ P_dec) m`
   (from `SF-E2b`'s `SfDeclStepTotalSafe`) AND `(SfEnvLiveCore rt H_sem envRaw lkenv ⋆ P_sem) m`
   (from our semantic loop) AND `∀ q, Roots q → 0 < restAll q`, reconciles `envData.slots = slots`,
   `st.2 es = some (allocCap (cap * 32))`, and produces
   `(SfZoneEnvCoreAt rt H_rep st.2 envRaw lkenv ... ⋆ P_dec) m` with
   `LkHeapLeOn (HeapReach H_sem Roots) H_sem H_rep` (`0` `SfDeclStepWfAt`, `0` `ExtraLivePinSafe`!).
3. **`sfZoneCore_reconcile_envLive`:**
   Reconciles `(SfZoneCore rt H_z raw ⋆ P_z) m` with
   `(SfEnvLiveCoreAt rt H' envPtr lkenv ... ⋆ P_e) m`
   whenever `dom(H') ⊆ dom(H_z)`, producing
   `(SfZoneEnvCoreAt rt H_rep raw envPtr lkenv ... ⋆ P_e) m`
   with `∀ q o, H' q = some o → H_rep q = some o`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpReconcile

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Name Core.Level Core.Expr Core.Spec Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.ProofsEnvMut
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWpMut UnivAddDeclCoreWpQuotPin
open UnivAddDeclCoreWpQuotWl UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivArenaSnapWpZone
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpReconcile leaked arch imports: {arch.toList}"

/-! ## 1. Low-Level Memory Determinism Helpers -/

private theorem cell_val_det_r {t : Ty} (ht : Ty.bytes t ≤ 2 ^ 64) {a : BitVec 64} {v1 v2 : Val t}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell a v1 ⋆ R1) m) (h2 : (cell a v2 ⋆ R2) m) : v1 = v2 := by
  have e1 := loadVal_cell ht h1; have e2 := loadVal_cell ht h2
  rw [e1] at e2; exact Option.some.inj e2

private theorem cell64_val_det_r {a v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 a v1 ⋆ R1) m) (h2 : (cell64 a v2 ⋆ R2) m) : v1 = v2 :=
  cell_val_det_r (t := i64) (by decide) h1 h2

private theorem array64_det_r {base : BitVec 64} :
    ∀ {xs ys : List (BitVec 64)} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      xs.length = ys.length →
      (array64 base xs ⋆ R1) m → (array64 base ys ⋆ R2) m → xs = ys
  | [], [], _, _, _, _, _, _ => rfl
  | x :: xs, y :: ys, R1, R2, m, hlen, h1, h2 => by
    simp only [array64] at h1 h2
    have hxy : x = y := cell64_val_det_r (by fperm h1) (by fperm h2)
    subst hxy
    have htl := array64_det_r (base := base + 8#64) (Nat.succ.inj hlen)
      (by fperm h1 : (array64 (base + 8#64) xs ⋆ (cell64 base x ⋆ R1)) m)
      (by fperm h2 : (array64 (base + 8#64) ys ⋆ (cell64 base x ⋆ R2)) m)
    exact congrArg (x :: ·) htl

private theorem leanObjHdr_det_r {p : BitVec 64} {h1 h2 : LeanObjHdr} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (hm1 : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ R1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ R2) m) : h1 = h2 := by
  have hw : h1.toWord = h2.toWord := cell64_val_det_r hm1 hm2
  rcases h1 with ⟨r1, c1, o1, t1⟩; rcases h2 with ⟨r2, c2, o2, t2⟩
  dsimp only [LeanObjHdr.toWord] at hw
  have hbit : ∀ i (hi : i < 64),
      ((r1.setWidth 64 ||| (c1.setWidth 64 <<< 32) ||| (o1.setWidth 64 <<< 48) |||
        (t1.setWidth 64 <<< 56)).getLsbD i) =
      ((r2.setWidth 64 ||| (c2.setWidth 64 <<< 32) ||| (o2.setWidth 64 <<< 48) |||
        (t2.setWidth 64 <<< 56)).getLsbD i) := fun i _ => congrArg (·.getLsbD i) hw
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

private theorem lkEnvFullMem_det_r {p es1 cap1 len1 tombs1 ver1 up1 gen1
    es2 cap2 len2 tombs2 ver2 up2 gen2 : BitVec 64} {qi1 tl1 qi2 tl2 : BitVec 32}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (lkEnvFullMem p es1 cap1 len1 tombs1 qi1 tl1 ver1 up1 gen1 ⋆ R1) m)
    (h2 : (lkEnvFullMem p es2 cap2 len2 tombs2 qi2 tl2 ver2 up2 gen2 ⋆ R2) m) :
    es1 = es2 ∧ cap1 = cap2 ∧ len1 = len2 ∧ tombs1 = tombs2 ∧
    qi1 = qi2 ∧ tl1 = tl2 ∧ ver1 = ver2 ∧ up1 = up2 ∧ gen1 = gen2 := by
  unfold lkEnvFullMem lkEnvStructMem at h1 h2
  refine ⟨cell64_val_det_r (by fperm h1) (by fperm h2),
    cell64_val_det_r (by fperm h1) (by fperm h2),
    cell64_val_det_r (by fperm h1) (by fperm h2),
    cell64_val_det_r (by fperm h1) (by fperm h2),
    cell_val_det_r (t := i32) (by decide) (by fperm h1) (by fperm h2),
    cell_val_det_r (t := i32) (by decide) (by fperm h1) (by fperm h2),
    cell64_val_det_r (by fperm h1) (by fperm h2),
    cell64_val_det_r (by fperm h1) (by fperm h2),
    cell64_val_det_r (by fperm h1) (by fperm h2)⟩

private theorem lkEnvSlot_det_r {p : BitVec 64} {s1 s2 : LkEnvSlot}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (s1.atPtr p ⋆ R1) m) (h2 : (s2.atPtr p ⋆ R2) m) : s1 = s2 := by
  rcases s1 with ⟨n1, c1, h1', st1⟩; rcases s2 with ⟨n2, c2, h2', st2⟩
  unfold LkEnvSlot.atPtr at h1 h2
  have e1 : n1 = n2 := cell64_val_det_r (by fperm h1) (by fperm h2)
  have e2 : c1 = c2 := cell64_val_det_r (by fperm h1) (by fperm h2)
  have e3 : h1' = h2' := cell64_val_det_r (by fperm h1) (by fperm h2)
  have e4 : st1 = st2 := cell64_val_det_r (by fperm h1) (by fperm h2)
  subst e1 e2 e3 e4; rfl

private theorem lkEnvSlots_det_r {base : BitVec 64} :
    ∀ {s1 s2 : List LkEnvSlot} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      s1.length = s2.length →
      (lkEnvSlots base s1 ⋆ R1) m → (lkEnvSlots base s2 ⋆ R2) m → s1 = s2
  | [], [], _, _, _, _, _, _ => rfl
  | a :: as, b :: bs, R1, R2, m, hlen, h1, h2 => by
    simp only [lkEnvSlots] at h1 h2
    have hab : a = b := lkEnvSlot_det_r (by fperm h1) (by fperm h2)
    subst hab
    have htl := lkEnvSlots_det_r (base := base + 32#64) (Nat.succ.inj hlen)
      (by fperm h1 : (lkEnvSlots (base + 32#64) as ⋆ (a.atPtr base ⋆ R1)) m)
      (by fperm h2 : (lkEnvSlots (base + 32#64) bs ⋆ (a.atPtr base ⋆ R2)) m)
    exact congrArg (a :: ·) htl

private theorem lkHeapObj_atPtr_props_r {p : BitVec 64} {live : AllocMap}
    {o1 o2 : LkHeapObj} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hwf1 : o1.pay.Wf o1.hdr o1.cap) (hwf2 : o2.pay.Wf o2.hdr o2.cap)
    (hlv1 : live p = some o1.cap) (hlv2 : live p = some o2.cap)
    (hmpz1 : ∀ mpD lc, o1.pay.mpzBuf? = some (mpD, lc) → live mpD = some lc)
    (hmpz2 : ∀ mpD lc, o2.pay.mpzBuf? = some (mpD, lc) → live mpD = some lc)
    (hm1 : (o1.atPtr p ⋆ R1) m) (hm2 : (o2.atPtr p ⋆ R2) m) :
    o1.hdr = o2.hdr ∧ o1.cap = o2.cap ∧
    o1.pay.children = o2.pay.children ∧
    o1.pay.mpzBuf? = o2.pay.mpzBuf? ∧
    (∀ ma1 ms1 md1 ls1 lc1 ma2 ms2 md2 ls2 lc2,
      o1.pay = .mpz ma1 ms1 md1 ls1 lc1 → o2.pay = .mpz ma2 ms2 md2 ls2 lc2 →
      ma1 = ma2 ∧ ms1 = ms2 ∧ md1 = md2 ∧ ls1.length = ls2.length ∧ lc1 = lc2) := by
  have hCap : o1.cap = o2.cap := Option.some.inj (hlv1.symm.trans hlv2)
  unfold LkHeapObj.atPtr at hm1 hm2
  have hHdr : o1.hdr = o2.hdr := leanObjHdr_det_r (by fperm hm1) (by fperm hm2)
  have hPay1 : (o1.pay.atPtr p o1.cap ⋆ (LeanObjHdr.bytesRep.atPtr p o1.hdr ⋆ R1)) m := by fperm hm1
  have hPay2 : (o2.pay.atPtr p o2.cap ⋆ (LeanObjHdr.bytesRep.atPtr p o2.hdr ⋆ R2)) m := by fperm hm2
  refine ⟨hHdr, hCap, ?_, ?_, ?_⟩
  · cases hp1 : o1.pay <;> cases hp2 : o2.pay <;>
      rw [hp1] at hwf1 hPay1 <;> rw [hp2] at hwf2 hPay2 <;>
      simp only [LkObjPayload.Wf, hHdr, lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray,
        lkTagString, lkTagMpz, lkTagThunk, lkTagTask, lkTagRef, lkTagExternal, lkTagPromise]
        at hwf1 hwf2 <;>
      try omega
    · rename_i objs1 sc1 objs2 sc2
      dsimp only [LkObjPayload.children]; unfold LkObjPayload.atPtr at hPay1 hPay2
      exact array64_det_r (hwf1.2.1.symm.trans hwf2.2.1)
        (by fperm hPay1 : (array64 (p + 8#64) objs1 ⋆
          (bytes (p + BitVec.ofNat 64 (8 + objs1.length * 8)) sc1 ⋆
           region (p + BitVec.ofNat 64 (8 + objs1.length * 8 + sc1.length))
             (o1.cap - (8 + objs1.length * 8 + sc1.length)) ⋆
          LeanObjHdr.bytesRep.atPtr p o1.hdr ⋆ R1)) m)
        (by fperm hPay2 : (array64 (p + 8#64) objs2 ⋆
          (bytes (p + BitVec.ofNat 64 (8 + objs2.length * 8)) sc2 ⋆
           region (p + BitVec.ofNat 64 (8 + objs2.length * 8 + sc2.length))
             (o2.cap - (8 + objs2.length * 8 + sc2.length)) ⋆
          LeanObjHdr.bytesRep.atPtr p o2.hdr ⋆ R2)) m)
    · rename_i fn1 ar1 nf1 pd1 objs1 fn2 ar2 nf2 pd2 objs2
      dsimp only [LkObjPayload.children]; unfold LkObjPayload.atPtr at hPay1 hPay2
      have hnf : nf1 = nf2 := cell_val_det_r (t := i16) (by decide)
        (by fperm hPay1 : (cell (t := i16) (p + 18#64) nf1 ⋆
          (cell64 (p + 8#64) fn1 ⋆ cell (t := i16) (p + 16#64) ar1 ⋆
          cell (t := i32) (p + 20#64) pd1 ⋆ array64 (p + 24#64) objs1 ⋆
          region (p + BitVec.ofNat 64 (24 + objs1.length * 8)) (o1.cap - (24 + objs1.length * 8)) ⋆
          LeanObjHdr.bytesRep.atPtr p o1.hdr ⋆ R1)) m)
        (by fperm hPay2 : (cell (t := i16) (p + 18#64) nf2 ⋆
          (cell64 (p + 8#64) fn2 ⋆ cell (t := i16) (p + 16#64) ar2 ⋆
          cell (t := i32) (p + 20#64) pd2 ⋆ array64 (p + 24#64) objs2 ⋆
          region (p + BitVec.ofNat 64 (24 + objs2.length * 8)) (o2.cap - (24 + objs2.length * 8)) ⋆
          LeanObjHdr.bytesRep.atPtr p o2.hdr ⋆ R2)) m)
      exact array64_det_r (hwf1.2.1.symm.trans (congrArg BitVec.toNat hnf |>.trans hwf2.2.1))
        (by fperm hPay1 : (array64 (p + 24#64) objs1 ⋆
          (cell64 (p + 8#64) fn1 ⋆ cell (t := i16) (p + 16#64) ar1 ⋆
          cell (t := i16) (p + 18#64) nf1 ⋆ cell (t := i32) (p + 20#64) pd1 ⋆
          region (p + BitVec.ofNat 64 (24 + objs1.length * 8)) (o1.cap - (24 + objs1.length * 8)) ⋆
          LeanObjHdr.bytesRep.atPtr p o1.hdr ⋆ R1)) m)
        (by fperm hPay2 : (array64 (p + 24#64) objs2 ⋆
          (cell64 (p + 8#64) fn2 ⋆ cell (t := i16) (p + 16#64) ar2 ⋆
          cell (t := i16) (p + 18#64) nf2 ⋆ cell (t := i32) (p + 20#64) pd2 ⋆
          region (p + BitVec.ofNat 64 (24 + objs2.length * 8)) (o2.cap - (24 + objs2.length * 8)) ⋆
          LeanObjHdr.bytesRep.atPtr p o2.hdr ⋆ R2)) m)
    · rename_i ac1 el1 ac2 el2
      dsimp only [LkObjPayload.children]; unfold LkObjPayload.atPtr at hPay1 hPay2
      have hlen : BitVec.ofNat 64 el1.length = BitVec.ofNat 64 el2.length :=
        cell64_val_det_r
          (by fperm hPay1 : (cell64 (p + 8#64) (BitVec.ofNat 64 el1.length) ⋆
            (cell64 (p + 16#64) (BitVec.ofNat 64 ac1) ⋆ array64 (p + 24#64) el1 ⋆
             region (p + BitVec.ofNat 64 (24 + el1.length * 8)) (o1.cap - (24 + el1.length * 8)) ⋆
            LeanObjHdr.bytesRep.atPtr p o1.hdr ⋆ R1)) m)
          (by fperm hPay2 : (cell64 (p + 8#64) (BitVec.ofNat 64 el2.length) ⋆
            (cell64 (p + 16#64) (BitVec.ofNat 64 ac2) ⋆ array64 (p + 24#64) el2 ⋆
             region (p + BitVec.ofNat 64 (24 + el2.length * 8)) (o2.cap - (24 + el2.length * 8)) ⋆
            LeanObjHdr.bytesRep.atPtr p o2.hdr ⋆ R2)) m)
      have hleEq : el1.length = el2.length := by
        have ht := congrArg BitVec.toNat hlen
        simp only [BitVec.toNat_ofNat] at ht
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; exact ht
      exact array64_det_r hleEq
        (by fperm hPay1 : (array64 (p + 24#64) el1 ⋆
          (cell64 (p + 8#64) (BitVec.ofNat 64 el1.length) ⋆
           cell64 (p + 16#64) (BitVec.ofNat 64 ac1) ⋆
           region (p + BitVec.ofNat 64 (24 + el1.length * 8)) (o1.cap - (24 + el1.length * 8)) ⋆
          LeanObjHdr.bytesRep.atPtr p o1.hdr ⋆ R1)) m)
        (by fperm hPay2 : (array64 (p + 24#64) el2 ⋆
          (cell64 (p + 8#64) (BitVec.ofNat 64 el2.length) ⋆
           cell64 (p + 16#64) (BitVec.ofNat 64 ac2) ⋆
           region (p + BitVec.ofNat 64 (24 + el2.length * 8)) (o2.cap - (24 + el2.length * 8)) ⋆
          LeanObjHdr.bytesRep.atPtr p o2.hdr ⋆ R2)) m)
    · rfl
    · rfl
    · rfl
    · rename_i v1 c1 v2 c2
      dsimp only [LkObjPayload.children]; unfold LkObjPayload.atPtr at hPay1 hPay2
      have hv : v1 = v2 := cell64_val_det_r
        (by fperm hPay1 : (cell64 (p + 8#64) v1 ⋆ _) m)
        (by fperm hPay2 : (cell64 (p + 8#64) v2 ⋆ _) m)
      have hc : c1 = c2 := cell64_val_det_r
        (by fperm hPay1 : (cell64 (p + 16#64) c1 ⋆ _) m)
        (by fperm hPay2 : (cell64 (p + 16#64) c2 ⋆ _) m)
      rw [hv, hc]
    · rename_i v1 _ v2 _
      dsimp only [LkObjPayload.children]; unfold LkObjPayload.atPtr at hPay1 hPay2
      have hv : v1 = v2 := cell64_val_det_r
        (by fperm hPay1 : (cell64 (p + 8#64) v1 ⋆ _) m)
        (by fperm hPay2 : (cell64 (p + 8#64) v2 ⋆ _) m)
      rw [hv]
    · rename_i v1 v2
      dsimp only [LkObjPayload.children]; unfold LkObjPayload.atPtr at hPay1 hPay2
      have hv : v1 = v2 := cell64_val_det_r
        (by fperm hPay1 : (cell64 (p + 8#64) v1 ⋆ _) m)
        (by fperm hPay2 : (cell64 (p + 8#64) v2 ⋆ _) m)
      rw [hv]
    · rfl
    · rename_i v1 v2
      dsimp only [LkObjPayload.children]; unfold LkObjPayload.atPtr at hPay1 hPay2
      have hv : v1 = v2 := cell64_val_det_r
        (by fperm hPay1 : (cell64 (p + 8#64) v1 ⋆ _) m)
        (by fperm hPay2 : (cell64 (p + 8#64) v2 ⋆ _) m)
      rw [hv]
  · cases hp1 : o1.pay <;> cases hp2 : o2.pay <;>
      rw [hp1] at hwf1 hPay1 hmpz1 <;> rw [hp2] at hwf2 hPay2 hmpz2 <;>
      simp only [LkObjPayload.Wf, hHdr, lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray,
        lkTagString, lkTagMpz, lkTagThunk, lkTagTask, lkTagRef, lkTagExternal, lkTagPromise]
        at hwf1 hwf2 <;>
      try omega
    all_goals try rfl
    rename_i ma1 ms1 md1 ls1 lc1 ma2 ms2 md2 ls2 lc2
    unfold LkObjPayload.atPtr at hPay1 hPay2
    have hmd : md1 = md2 := cell64_val_det_r
      (by fperm hPay1 : (cell64 (p + 16#64) md1 ⋆ _) m)
      (by fperm hPay2 : (cell64 (p + 16#64) md2 ⋆ _) m)
    subst hmd
    dsimp only [LkObjPayload.mpzBuf?] at hmpz1 hmpz2 ⊢
    by_cases h0 : md1 = 0#64
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte] at hmpz1 hmpz2 ⊢
      have hlc := Option.some.inj ((hmpz1 md1 lc1 rfl).symm.trans (hmpz2 md1 lc2 rfl))
      rw [hlc]
  · intro ma1 ms1 md1 ls1 lc1 ma2 ms2 md2 ls2 lc2 hp1 hp2
    rw [hp1] at hwf1 hPay1 hmpz1; rw [hp2] at hwf2 hPay2 hmpz2
    unfold LkObjPayload.atPtr at hPay1 hPay2; dsimp only [LkObjPayload.Wf] at hwf1 hwf2
    have hma : ma1 = ma2 := cell_val_det_r (t := i32) (by decide) (by fperm hPay1) (by fperm hPay2)
    have hms : ms1 = ms2 := cell_val_det_r (t := i32) (by decide) (by fperm hPay1) (by fperm hPay2)
    have hmd : md1 = md2 := cell64_val_det_r (by fperm hPay1) (by fperm hPay2)
    subst hma hms hmd
    by_cases h0 : md1 = 0#64
    · have ⟨hl1, hc1⟩ := hwf1.2.2.2.1 h0; have ⟨hl2, hc2⟩ := hwf2.2.2.2.1 h0
      exact ⟨rfl, rfl, rfl, by rw [hl1, hl2], hc1.trans hc2.symm⟩
    · have hl1 := (hwf1.2.2.2.2 h0).1; have hl2 := (hwf2.2.2.2.2 h0).1
      dsimp only [LkObjPayload.mpzBuf?] at hmpz1 hmpz2
      rw [ite_eq_right h0] at hmpz1 hmpz2
      have hlc := Option.some.inj ((hmpz1 _ _ rfl).symm.trans (hmpz2 _ _ rfl))
      exact ⟨rfl, rfl, rfl, hl1.symm.trans hl2, hlc⟩

private theorem lkHeapObj_atPtr_replace_r {p : BitVec 64} {o1 o2 : LkHeapObj}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hwf1 : o1.pay.Wf o1.hdr o1.cap) (hwf2 : o2.pay.Wf o2.hdr o2.cap)
    (hcap : o1.cap = o2.cap) (hmpz : o1.pay.mpzBuf? = o2.pay.mpzBuf?)
    (hm1 : (o1.atPtr p ⋆ R1) m) (hm2 : (o2.atPtr p ⋆ R2) m) :
    (o2.atPtr p ⋆ R1) m := by
  have hDomEq : lkHeapObjDom p o1 = lkHeapObjDom p o2 := by
    funext k; simp only [lkHeapObjDom, hcap, hmpz]
  have hfd1 : HasFixedDom (o1.atPtr p) (lkHeapObjDom p o1) := fun _ h => lkHeapObj_dom_iff hwf1 h
  have hfd2 : HasFixedDom (o2.atPtr p) (lkHeapObjDom p o1) :=
    hDomEq ▸ fun _ h => lkHeapObj_dom_iff hwf2 h
  obtain ⟨m1, mR1, hu1, hd1, h1a, h1b⟩ := sep_iff.mp hm1
  obtain ⟨m2, mR2, hu2, hd2, h2a, h2b⟩ := sep_iff.mp hm2
  have hT1 : (o1.atPtr p ⋆ Eq mR1) m := sep_iff.mpr ⟨m1, mR1, hu1, hd1, h1a, rfl⟩
  have hT2 : (o2.atPtr p ⋆ Eq mR2) m := sep_iff.mpr ⟨m2, mR2, hu2, hd2, h2a, rfl⟩
  have hREq : mR1 = mR2 := sep_fixedDom_cancel hfd1 hfd2 hT1 hT2
  subst hREq
  exact sep_iff.mpr ⟨m2, mR1, hu2, hd2, h2a, h1b⟩

private theorem lkHeapObjsMem_reconcile_r {H1 H2 : LkHeapMap} {live : AllocMap}
    {m : Mem 64}
    (hwf1 : ∀ p o, H1 p = some o → live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lc, o.pay.mpzBuf? = some (mpD, lc) → live mpD = some lc)
    (hwf2 : ∀ p o, H2 p = some o → live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lc, o.pay.mpzBuf? = some (mpD, lc) → live mpD = some lc)
    (hObj2 : ∀ p o, H2 p = some o → ∃ R, (o.atPtr p ⋆ R) m) :
    ∀ {xs : List (BitVec 64)} {R : Mem 64 → Prop},
      (lkHeapObjsMem H1 xs ⋆ R) m →
      (lkHeapObjsMem (fun p => if (H1 p).isSome && (H2 p).isSome then H2 p else H1 p) xs ⋆ R) m
  | [], _, hm => hm
  | a :: as, R, hm => by
    have hStep : ∀ {mR : Mem 64}, (lkHeapObjsMem H1 (a :: as) ⋆ Eq mR) m →
        (lkHeapObjsMem (fun p => if (H1 p).isSome && (H2 p).isSome then H2 p else H1 p)
          (a :: as) ⋆ Eq mR) m := by
      intro mR h0
      dsimp only [lkHeapObjsMem] at h0 ⊢
      cases ha1 : H1 a with
      | none =>
        rw [ha1] at h0
        obtain ⟨_, _, _, _, hf, _⟩ := sep_iff.mp h0
        obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp hf
        exact False.elim hF
      | some o1 =>
        rw [ha1] at h0
        cases ha2 : H2 a with
        | none =>
          simp only [Option.isSome_some, Option.isSome_none, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          have h1 : (lkHeapObjsMem H1 as ⋆ (o1.atPtr a ⋆ Eq mR)) m := by fperm h0
          have h2 := lkHeapObjsMem_reconcile_r hwf1 hwf2 hObj2 h1
          fperm h2
        | some o2 =>
          simp only [Option.isSome_some, Bool.and_self, ↓reduceIte]
          obtain ⟨R2, hm2⟩ := hObj2 a o2 ha2
          have h1 : (o1.atPtr a ⋆ (lkHeapObjsMem H1 as ⋆ Eq mR)) m := by fperm h0
          have hp := lkHeapObj_atPtr_props_r (hwf1 a o1 ha1).2.1 (hwf2 a o2 ha2).2.1
            (hwf1 a o1 ha1).1 (hwf2 a o2 ha2).1 (hwf1 a o1 ha1).2.2 (hwf2 a o2 ha2).2.2 h1 hm2
          have h1' := lkHeapObj_atPtr_replace_r (hwf1 a o1 ha1).2.1 (hwf2 a o2 ha2).2.1
            hp.2.1 hp.2.2.2.1 h1 hm2
          have h2 : (lkHeapObjsMem H1 as ⋆ (o2.atPtr a ⋆ Eq mR)) m := by fperm h1'
          have h3 := lkHeapObjsMem_reconcile_r hwf1 hwf2 hObj2 h2
          fperm h3
    obtain ⟨mR, hT, hR⟩ := sep_tighten_r hm
    exact sep_mono_r (fun _ h => h ▸ hR) (hStep hT)

private theorem lkHeapObjsMem_pick_obj_r {H : LkHeapMap} {addrs : List (BitVec 64)}
    {p : BitVec 64} {o : LkHeapObj} {R : Mem 64 → Prop} {m : Mem 64}
    (hnd : addrs.Nodup) (hmem : p ∈ addrs) (ho : H p = some o)
    (hm : (lkHeapObjsMem H addrs ⋆ R) m) : ∃ R', (o.atPtr p ⋆ R') m := by
  rw [lkHeapObjsMem_split_mem H hnd hmem ho] at hm
  exact ⟨lkHeapObjsMem H (addrs.erase p) ⋆ R, by fperm hm⟩

private theorem bagOfEnvSlots_pos_r {slots : List LkEnvSlot} {ent : LkEnvSlot}
    (hmem : ent ∈ slots) (hused : (ent.state &&& 3#64) = 1#64) :
    0 < bagOfEnvSlots slots ent.name ∧ 0 < bagOfEnvSlots slots ent.cinfo := by
  induction slots with
  | nil => cases hmem
  | cons s rest ih =>
    dsimp only [bagOfEnvSlots]
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [ite_eq_left hused]
      dsimp only [bagAdd, bagSingle]
      constructor <;> simp <;> omega
    · by_cases hs : (s.state &&& 3#64) = 1#64
      · rw [ite_eq_left hs]; dsimp only [bagAdd]
        have ⟨a, b⟩ := ih htl; exact ⟨by omega, by omega⟩
      · rw [ite_eq_right hs]; exact ih htl

public section

/-! ## 2. `sfReconcileHeap`, `sfZoneCore_reconcile_envLive`, & `sfJointDecodeSem_reconcile` -/

/-- Pointwise reconciled heap taking `H_sem` on every shared address `dom(H_dec) ∩ dom(H_sem)`
and `H_dec` elsewhere. -/
@[expose] def sfReconcileHeap (H_dec H_sem : LkHeapMap) : LkHeapMap :=
  fun p => if (H_dec p).isSome && (H_sem p).isSome then H_sem p else H_dec p

/-- Core pointwise heap reconciliation on `SfZoneCore rt H_z raw ⋆ P_z` + `LkLiveHeapInvCore rt H'`
(no `dom(H') ⊆ dom(H_z)` assumption needed!): produces
`SfZoneCore rt (sfReconcileHeap H_z H') raw ⋆ P_z`
AND exact agreement on every shared address `p ∈ dom(H_z) ∩ dom(H')`, plus child equality! -/
theorem sfZoneCore_reconcile_core {rt : BitVec 64} {H_z H' : LkHeapMap} {raw : RawMap}
    {P_z P_e : Mem 64 → Prop} {m : Mem 64}
    (hZone : (SfZoneCore rt H_z raw ⋆ P_z) m)
    (hInv' : (LkLiveHeapInvCore rt H' ⋆ P_e) m) :
    let H_rep := sfReconcileHeap H_z H'
    (SfZoneCore rt H_rep raw ⋆ P_z) m ∧
    (∀ p o, H' p = some o → (∃ oz, H_z p = some oz) → H_rep p = some o) ∧
    (∀ p oz os, H_z p = some oz → H' p = some os → oz.pay.children = os.pay.children) := by
  obtain ⟨mZ, mPz, huZ, hdZ, ⟨w, hw⟩, hPz⟩ := sep_iff.mp hZone
  obtain ⟨mE, mPe, huE, hdE, ⟨regs_s, live_s, rm_s, addrs_s, hnd_s, hdom_s, hwf_s, hmE⟩, hPe⟩ :=
    sep_iff.mp hInv'
  have hMhZ : (MultiHeapInv rt w.regs w.live ⋆
      (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       lkHeapObjsMem H_z w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPz)) m := by
    have t : (w.mem ⋆ Eq mPz) m := sep_iff.mpr ⟨mZ, mPz, huZ, hdZ, hw, rfl⟩
    dsimp only [LkDecodeZoneData.mem] at t; fperm t
  have hMhE : (MultiHeapInv rt regs_s live_s ⋆
      (lkRtMetaMem rt rm_s ⋆ lkHeapObjsMem H' addrs_s ⋆ Eq mPe)) m := by
    have t : ((MultiHeapInv rt regs_s live_s ⋆ lkRtMetaMem rt rm_s ⋆ lkHeapObjsMem H' addrs_s) ⋆
        Eq mPe) m := sep_iff.mpr ⟨mE, mPe, huE, hdE, hmE, rfl⟩
    fperm t
  obtain ⟨mA1, hMh1, _⟩ := sep_tighten_r hMhZ
  obtain ⟨mA2, hMh2, _⟩ := sep_tighten_r hMhE
  obtain ⟨hRgEq, hLvEq, _⟩ := multiHeapInv_det_split hMh1 hMh2
  subst hRgEq; subst hLvEq
  have hObjZ : ∀ p o, H_z p = some o → ∃ R, (o.atPtr p ⋆ R) m := fun p o ho =>
    lkHeapObjsMem_pick_obj_r w.nd ((w.domH p).mp ⟨o, ho⟩) ho
      (by fperm hMhZ : (lkHeapObjsMem H_z w.addrs ⋆
        (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPz)) m)
  have hObjS : ∀ p o, H' p = some o → ∃ R, (o.atPtr p ⋆ R) m := fun p o ho =>
    lkHeapObjsMem_pick_obj_r hnd_s ((hdom_s p).mp ⟨o, ho⟩) ho
      (by fperm hMhE : (lkHeapObjsMem H' addrs_s ⋆
        (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt rm_s ⋆ Eq mPe)) m)
  have hWfZ : ∀ p o, H_z p = some o → w.live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lc, o.pay.mpzBuf? = some (mpD, lc) → w.live mpD = some lc := fun p o ho =>
    let hw' := w.objWf p o (Or.inl ho)
    ⟨hw'.2.2.2.2.1, hw'.2.2.2.2.2.1, fun d l hdl => (hw'.2.2.2.2.2.2.2 d l hdl).2.2⟩
  have hWfS : ∀ p o, H' p = some o → w.live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lc, o.pay.mpzBuf? = some (mpD, lc) → w.live mpD = some lc := fun p o ho =>
    let hw' := hwf_s p o ho
    ⟨hw'.2.2.2.2.1, hw'.2.2.2.2.2.1, fun d l hdl => (hw'.2.2.2.2.2.2.2 d l hdl).2.2⟩
  let H_rep := sfReconcileHeap H_z H'
  have hSharedProps : ∀ p oz os, H_z p = some oz → H' p = some os →
      oz.hdr = os.hdr ∧ oz.cap = os.cap ∧ oz.pay.children = os.pay.children ∧
      oz.pay.mpzBuf? = os.pay.mpzBuf? ∧
      (∀ ma1 ms1 md1 ls1 lc1 ma2 ms2 md2 ls2 lc2,
        oz.pay = .mpz ma1 ms1 md1 ls1 lc1 → os.pay = .mpz ma2 ms2 md2 ls2 lc2 →
        ma1 = ma2 ∧ ms1 = ms2 ∧ md1 = md2 ∧ ls1.length = ls2.length ∧ lc1 = lc2) :=
    fun p oz os hoz hos =>
      let ⟨R1, hm1⟩ := hObjZ p oz hoz
      let ⟨R2, hm2⟩ := hObjS p os hos
      lkHeapObj_atPtr_props_r (hWfZ p oz hoz).2.1 (hWfS p os hos).2.1
        (hWfZ p oz hoz).1 (hWfS p os hos).1 (hWfZ p oz hoz).2.2 (hWfS p os hos).2.2 hm1 hm2
  have hDomRep : ∀ p, (∃ o, H_rep p = some o) ↔ p ∈ w.addrs := fun p => by
    rw [← w.domH p]; dsimp only [H_rep, sfReconcileHeap]
    cases hz : H_z p <;> cases hs : H' p <;> simp
  have hMpzEq : ∀ p o, H_rep p = some o →
      ∃ oz, H_z p = some oz ∧ oz.pay.mpzBuf? = o.pay.mpzBuf? ∧
        (∀ ma ms md ls lc, o.pay = .mpz ma ms md ls lc →
          ls.length < 2 ^ 31 ∧ ma.toNat < 2 ^ 31 ∧
          (md ≠ 0#64 → ms.toNat = ls.length ∧ 0 < ls.length)) := by
    intro p o ho; dsimp only [H_rep, sfReconcileHeap] at ho
    cases hz : H_z p with
    | none => simp [hz] at ho
    | some oz =>
      cases hs : H' p with
      | none =>
        simp only [hz, hs, Option.isSome_some, Option.isSome_none, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at ho
        subst ho
        exact ⟨oz, rfl, rfl, fun ma ms md ls lc hp => w.mpzWf p oz ma ms md ls lc (Or.inl hz) hp⟩
      | some os =>
        simp only [hz, hs, Option.isSome_some, Bool.and_self, ↓reduceIte, Option.some.injEq] at ho
        subst ho
        have hp := hSharedProps p oz os hz hs
        refine ⟨oz, rfl, hp.2.2.2.1, fun ma ms md ls lc hp2 => ?_⟩
        have hTag : oz.hdr.tag.toNat = lkTagMpz := by
          have hw2 := (hWfS p os hs).2.1; rw [hp2] at hw2; rw [hp.1]; exact hw2.1
        cases hp1 : oz.pay with
        | mpz ma1 ms1 md1 ls1 lc1 =>
          have hwf1 := w.mpzWf p oz ma1 ms1 md1 ls1 lc1 (Or.inl hz) hp1
          have ⟨e1, e2, e3, e4, _⟩ := hp.2.2.2.2 ma1 ms1 md1 ls1 lc1 ma ms md ls lc hp1 hp2
          subst e1 e2 e3; rw [← e4]; exact hwf1
        | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _
        | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
          have hw1 := (hWfZ p oz hz).2.1; rw [hp1] at hw1
          simp only [LkObjPayload.Wf, hTag, lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray,
            lkTagString, lkTagMpz, lkTagThunk, lkTagTask,
            lkTagRef, lkTagExternal, lkTagPromise] at hw1
          omega
  let wRep : LkDecodeZoneData rt H_rep LkHeapMap.empty [] raw 0 AllocMap.empty :=
    { w with
      disjHQ := fun _ => Or.inr rfl,
      domH := hDomRep,
      rawDisj := fun q c hqc => by
        have ⟨h1, h2, h3, h4⟩ := w.rawDisj q c hqc
        refine ⟨by dsimp only [H_rep, sfReconcileHeap]; simp [h1], h2, h3, fun r o lc hro hmb => ?_⟩
        rcases hro with hR | hQ
        · obtain ⟨oz, hoz, hme, _⟩ := hMpzEq r o hR
          exact h4 r oz lc (Or.inl hoz) (hme.trans hmb)
        · simp [LkHeapMap.empty] at hQ,
      objWf := fun p o hpo => by
        rcases hpo with hR | hQ
        · dsimp only [H_rep, sfReconcileHeap] at hR
          cases hz : H_z p with
          | none => simp [hz] at hR
          | some oz =>
            cases hs : H' p with
            | none =>
              simp only [hz, hs, Option.isSome_some, Option.isSome_none, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hR
              subst hR; exact w.objWf p oz (Or.inl hz)
            | some os =>
              simp only [hz, hs, Option.isSome_some, Bool.and_self, ↓reduceIte,
                Option.some.injEq] at hR
              subst hR; exact hwf_s p os hs
        · simp [LkHeapMap.empty] at hQ,
      mpzWf := fun p o ma ms md ls lc hpo hp => by
        rcases hpo with hR | hQ
        · obtain ⟨_, _, _, hmw⟩ := hMpzEq p o hR; exact hmw ma ms md ls lc hp
        · simp [LkHeapMap.empty] at hQ,
      liveDom := fun q => by
        rw [w.liveDom q]
        constructor
        · rintro (h | h | h | h | h | ⟨r, oz, lc, hro, hmb⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · rcases hro with hHz | hHq
            · obtain ⟨o', ho'⟩ := (hDomRep r).mpr ((w.domH r).mp ⟨oz, hHz⟩)
              obtain ⟨oz', hoz', hme, _⟩ := hMpzEq r o' ho'
              rw [hHz] at hoz'; injection hoz' with he; subst he
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o', lc, Or.inl ho', hme ▸ hmb⟩))))
            · simp [LkHeapMap.empty] at hHq
        · rintro (h | h | h | h | h | ⟨r, o', lc, hro, hmb⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · rcases hro with hHr | hHq
            · obtain ⟨oz, hoz, hme, _⟩ := hMpzEq r o' hHr
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨r, oz, lc, Or.inl hoz, hme.trans hmb⟩))))
            · simp [LkHeapMap.empty] at hHq }
  have hMemRep : (SfZoneCore rt H_rep raw ⋆ P_z) m := by
    have h0 : (lkHeapObjsMem H_z w.addrs ⋆
        (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPz)) m := by fperm hMhZ
    have h1 := lkHeapObjsMem_reconcile_r hWfZ hWfS hObjS h0
    have h2 : (wRep.mem ⋆ Eq mPz) m := by dsimp only [LkDecodeZoneData.mem, wRep]; fperm h1
    exact sep_mono_r (fun _ h => h ▸ hPz) (sep_mono (fun _ hx => ⟨wRep, hx⟩) h2)
  refine ⟨hMemRep, fun p o ho ⟨oz, hoz⟩ => ?_,
    fun p oz os hoz hos => (hSharedProps p oz os hoz hos).2.2.1⟩
  simp only [sfReconcileHeap, hoz, ho, Option.isSome_some, Bool.and_self, ↓reduceIte]

/-- **Zone↔EnvLive Reconciliation (`sfZoneCore_reconcile_envLive`):**
given `(SfZoneCore rt H_z raw ⋆ envFoot ⋆ P_rest) m` AND
`(SfEnvLiveCoreAt rt H' envPtr lkenv ... ⋆ P_e) m`
with `dom(H') ⊆ dom(H_z)`, produces `(SfZoneEnvCoreAt rt H_rep raw envPtr lkenv ... ⋆ P_rest) m`
with exact agreement `∀ p o, H' p = some o → H_rep p = some o`! -/
theorem sfZoneCore_reconcile_envLive {rt envPtr : BitVec 64} {H_z H' : LkHeapMap} {raw : RawMap}
    {lkenv : LkEnv} {es cap len tomb ver upGen : BitVec 64} {qi tl : BitVec 32}
    {slots : List LkEnvSlot} {P_rest P_e : Mem 64 → Prop} {m : Mem 64}
    (hZone : (SfZoneCore rt H_z raw ⋆
      lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap = 0#64 then emp
       else lkEnvSlots es slots ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32))
              (allocCap (cap.toNat * 32) - cap.toNat * 32)) ⋆ P_rest) m)
    (hEnv : (SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆ P_e) m)
    (hSub : ∀ p o, H' p = some o → ∃ oz, H_z p = some oz)
    (hEsRaw : cap ≠ 0#64 → raw es = some (allocCap (cap.toNat * 32))) :
    let H_rep := sfReconcileHeap H_z H'
    (∀ p o, H' p = some o → H_rep p = some o) ∧
    (SfZoneEnvCoreAt rt H_rep raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      P_rest) m := by
  obtain ⟨mE, mPe, huE, hdE, hE, _⟩ := sep_iff.mp hEnv
  rcases hE with ⟨regs_s, live_s, rm_s, addrs_s, hnd_s, hdom_s, hwf_s,
    henvNe, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp, hunu, hmE⟩
  have hInv' : (LkLiveHeapInvCore rt H' ⋆
      (LkDelStackIdleMem rm_s live_s ⋆
       (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq mPe)) m := by
    have t1 : ((MultiHeapInv rt regs_s live_s ⋆ lkRtMetaMem rt rm_s ⋆ lkHeapObjsMem H' addrs_s) ⋆
        (LkDelStackIdleMem rm_s live_s ⋆
         (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq mPe)) m := by
      have t0 : ((MultiHeapInv rt regs_s live_s ⋆ lkRtMetaMem rt rm_s ⋆ lkHeapObjsMem H' addrs_s ⋆
          LkDelStackIdleMem rm_s live_s ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32))
                   (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆ Eq mPe) m :=
        sep_iff.mpr ⟨mE, mPe, huE, hdE, hmE, rfl⟩
      fperm t0
    exact sep_mono (fun _ hc => ⟨regs_s, live_s, rm_s, addrs_s, hnd_s, hdom_s, hwf_s, hc⟩) t1
  obtain ⟨hZRep, hAgree0, _⟩ := sfZoneCore_reconcile_core
    (P_z := lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap = 0#64 then emp
       else lkEnvSlots es slots ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32))
              (allocCap (cap.toNat * 32) - cap.toNat * 32)) ⋆ P_rest)
    (by fperm hZone) hInv'
  have hAgree : ∀ p o, H' p = some o → sfReconcileHeap H_z H' p = some o :=
    fun p o ho => hAgree0 p o ho (hSub p o ho)
  have hLe : H' ⊆_heap sfReconcileHeap H_z H' := fun p o _ ho =>
    ⟨o, hAgree p o ho, rfl, rfl, rfl, rfl⟩
  refine ⟨hAgree, sep_mono (P := SfZoneCore rt (sfReconcileHeap H_z H') raw ⋆
      lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap = 0#64 then emp
       else lkEnvSlots es slots ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32))
              (allocCap (cap.toNat * 32) - cap.toNat * 32)))
    (fun _ hx => ⟨henvNe, hqi, htl, hsl, hc0, fun hcn =>
      let ⟨a, b, c, d, e, _⟩ := hcne hcn; ⟨a, b, c, d, e, hEsRaw hcn⟩,
      hcnt, hpwf,
      fun ent hm hu =>
        let ⟨nm, ci, hnm, hh, hci, hcn, hf⟩ := hsnd ent hm hu
        ⟨nm, ci, liveNameIn_mono hLe hnm, hh, liveCInfoIn_mono hLe hci, hcn, hf⟩,
      fun nm ci hf =>
        let ⟨ent, hm, hu, hnm, hh, hci⟩ := hcmp nm ci hf
        ⟨ent, hm, hu, liveNameIn_mono hLe hnm, hh, liveCInfoIn_mono hLe hci⟩,
      hunu, hx⟩) (by fperm hZRep)⟩

/-- **Decode↔Semantic Joint Reconciliation (`sfJointDecodeSem_reconcile`):**
reconciles `SF-E2b`'s
`lkDecodeModel.inv rt st (bagAdd envData.bag restAll) ⋆ envData.mem st envRaw ⋆ P_dec`
with our semantic loop's `SfEnvLiveCore rt H_sem envRaw lkenv ⋆ P_sem`, producing:
- exact `SfZoneEnvCoreAt rt H_rep st.2 envRaw lkenv es cap len tomb ver upGen qi tl slots ⋆ P_dec`
  (preserving `P_dec`, including `tcData.mem st stRaw ...`, `HookInv`, `declsArray`, `F_rest`!), AND
- `LkHeapLeOn (HeapReach H_sem Roots) H_sem H_rep` for any `Roots` covered by `restAll`! -/
theorem sfJointDecodeSem_reconcile {rt envRaw : BitVec 64} {st : DecodeSt}
    {envData : LkDecodeEnvData} {restAll : Bag} {H_sem : LkHeapMap} {lkenv : LkEnv}
    {Roots : BitVec 64 → Prop} {P_dec P_sem : Mem 64 → Prop} {m : Mem 64}
    (hDec : (lkDecodeModel.inv rt st (bagAdd envData.bag restAll) ⋆
      envData.mem st envRaw ⋆ P_dec) m)
    (hSem : (SfEnvLiveCore rt H_sem envRaw lkenv ⋆ P_sem) m)
    (hRoots : ∀ q, Roots q → 0 < restAll q) :
    ∃ (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot),
      let H_rep := sfReconcileHeap st.1 H_sem
      LkHeapLeOn (HeapReach H_sem Roots) H_sem H_rep ∧
      (SfZoneEnvCoreAt rt H_rep st.2 envRaw lkenv es cap len tomb ver upGen qi tl slots ⋆
        P_dec) m := by
  have hDecR : (lkDecodeModel.inv rt st (bagAdd envData.bag restAll) ⋆
      (envData.mem st envRaw ⋆ P_dec)) m := by fperm hDec
  obtain ⟨mInv, mRestD, huD, hdD, ⟨w, hRootLive, hNoDang, _, hwMem⟩, hRestD⟩ := sep_iff.mp hDecR
  obtain ⟨mEnvD, mPd, huD2, hdD2, hEnvD, hPd⟩ := sep_iff.mp hRestD
  obtain ⟨mSem, mPs, huS, hdS, ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots, hSemAt⟩, hPs⟩ :=
    sep_iff.mp hSem
  rcases hSemAt with ⟨regs_s, live_s, rm_s, addrs_s, hnd_s, hdom_s, hwf_s,
    henvNe, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp, hunu, hmS⟩
  have hMhD : (MultiHeapInv rt w.regs w.live ⋆
      (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mRestD)) m := by
    have t : (w.mem ⋆ Eq mRestD) m := sep_iff.mpr ⟨mInv, mRestD, huD, hdD, hwMem, rfl⟩
    dsimp only [LkDecodeZoneData.mem] at t; fperm t
  have hMhS : (MultiHeapInv rt regs_s live_s ⋆
      (lkRtMetaMem rt rm_s ⋆ lkHeapObjsMem H_sem addrs_s ⋆ LkDelStackIdleMem rm_s live_s ⋆
       (lkEnvFullMem envRaw es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq mPs)) m := by
    have t : ((MultiHeapInv rt regs_s live_s ⋆ lkRtMetaMem rt rm_s ⋆ lkHeapObjsMem H_sem addrs_s ⋆
        LkDelStackIdleMem rm_s live_s ⋆
        (lkEnvFullMem envRaw es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆ Eq mPs) m :=
      sep_iff.mpr ⟨mSem, mPs, huS, hdS, hmS, rfl⟩
    fperm t
  obtain ⟨mA1, hMh1, _⟩ := sep_tighten_r hMhD
  obtain ⟨mA2, hMh2, _⟩ := sep_tighten_r hMhS
  obtain ⟨hRgEq, hLvEq, _⟩ := multiHeapInv_det_split hMh1 hMh2
  subst hRgEq; subst hLvEq
  have hEnvFootS : (lkEnvFullMem envRaw es cap len tomb qi tl ver 0#64 upGen ⋆
      ((if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32)) ⋆
       MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt rm_s ⋆ lkHeapObjsMem H_sem addrs_s ⋆
       LkDelStackIdleMem rm_s w.live ⋆ Eq mPs)) m := by fperm hMhS
  -- Reconcile `envData` fields and spatial footprint with `SfEnvLiveCoreAt`
  have hEnvMatch : envData.slots = slots ∧
      (cap ≠ 0#64 → st.2 es = some (allocCap (cap.toNat * 32))) ∧
      (lkEnvFullMem envRaw es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32))) mEnvD := by
    unfold LkDecodeEnvData.mem at hEnvD
    by_cases hesD : envData.es = 0#64
    · rw [ite_eq_left hesD] at hEnvD
      rcases hEnvD with ⟨hSlNil, _, hFmD⟩
      have hFmD_m : (lkEnvFullMem envRaw 0#64 envData.cap envData.len envData.tombs envData.qi
          envData.tl envData.ver 0#64 envData.upGen ⋆ (Eq mInv ⋆ Eq mPd)) m := by
        have t : (Eq mInv ⋆ (lkEnvFullMem envRaw 0#64 envData.cap envData.len envData.tombs
            envData.qi envData.tl envData.ver 0#64 envData.upGen ⋆ Eq mPd)) m :=
          sep_iff.mpr ⟨mInv, mRestD, huD, hdD, rfl, sep_iff.mpr ⟨mEnvD, mPd, huD2, hdD2, hFmD, rfl⟩⟩
        fperm t
      obtain ⟨hEs0, hCapEq, hLenEq, hTbEq, hQiEq, hTlEq, hVerEq, _, hUgEq⟩ :=
        lkEnvFullMem_det_r hFmD_m hEnvFootS
      have hCap0 : cap = 0#64 := Classical.byContradiction fun hne => (hcne hne).1 hEs0.symm
      have hSl0 : slots = [] := List.eq_nil_of_length_eq_zero (by rw [hsl, hCap0]; rfl)
      refine ⟨by rw [hSlNil, hSl0], fun h => absurd hCap0 h, ?_⟩
      rw [ite_eq_left hCap0, sep_emp, ← hEs0]
      rw [hCapEq, hLenEq, hTbEq, hQiEq, hTlEq, hVerEq, hUgEq] at hFmD
      exact hFmD
    · rw [ite_eq_right hesD] at hEnvD
      cases htok : envData.tokEs with
      | none => rw [htok] at hEnvD; exact False.elim hEnvD
      | some allocSz =>
        rw [htok] at hEnvD
        rcases hEnvD with ⟨hSlD, hRawLv, hSpD⟩
        have hFmD_m : (lkEnvFullMem envRaw envData.es envData.cap envData.len envData.tombs
            envData.qi envData.tl envData.ver 0#64 envData.upGen ⋆
            (lkEnvSlots envData.es envData.slots ⋆
             lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32) allocSz ⋆
             Eq mInv ⋆ Eq mPd)) m := by
          have t : (Eq mInv ⋆ ((lkEnvFullMem envRaw envData.es envData.cap envData.len envData.tombs
              envData.qi envData.tl envData.ver 0#64 envData.upGen ⋆
              lkEnvSlots envData.es envData.slots ⋆
              lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32) allocSz) ⋆ Eq mPd)) m :=
            sep_iff.mpr ⟨mInv, mRestD, huD, hdD, rfl,
              sep_iff.mpr ⟨mEnvD, mPd, huD2, hdD2, hSpD, rfl⟩⟩
          fperm t
        obtain ⟨hEsEq, hCapEq, hLenEq, hTbEq, hQiEq, hTlEq, hVerEq, _, hUgEq⟩ :=
          lkEnvFullMem_det_r hFmD_m hEnvFootS
        have hCapNe : cap ≠ 0#64 := fun hc => hesD (hEsEq.trans (hc0 hc).1)
        have hLvEs : w.live es = some (allocCap (cap.toNat * 32)) := (hcne hCapNe).2.2.2.2.2
        have hRawEs : st.2 es = some allocSz := hEsEq ▸ hRawLv.1
        have hAllocEq : allocSz = allocCap (cap.toNat * 32) :=
          Option.some.inj ((w.rawInLive es allocSz hRawEs).symm.trans hLvEs)
        have hSlS_m : (lkEnvSlots es slots ⋆
            (region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆
             lkEnvFullMem envRaw es cap len tomb qi tl ver 0#64 upGen ⋆
             MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt rm_s ⋆ lkHeapObjsMem H_sem addrs_s ⋆
             LkDelStackIdleMem rm_s w.live ⋆ Eq mPs)) m := by
          rw [ite_eq_right hCapNe] at hEnvFootS; fperm hEnvFootS
        have hSlD_m : (lkEnvSlots es envData.slots ⋆
            (lkEnvFullMem envRaw es cap len tomb qi tl ver 0#64 upGen ⋆
             lkDecodeModel.rawSlack es (cap.toNat * 32) allocSz ⋆ Eq mInv ⋆ Eq mPd)) m := by
          rw [hEsEq, hCapEq, hLenEq, hTbEq, hQiEq, hTlEq, hVerEq, hUgEq] at hFmD_m; fperm hFmD_m
        have hSlEq : envData.slots = slots :=
          lkEnvSlots_det_r (hSlD.trans (by rw [hCapEq, hsl])) hSlD_m hSlS_m
        refine ⟨hSlEq, fun _ => hAllocEq ▸ hRawEs, ?_⟩
        rw [ite_eq_right hCapNe]
        rw [hEsEq, hCapEq, hLenEq, hTbEq, hQiEq, hTlEq, hVerEq, hUgEq, hSlEq, hAllocEq] at hSpD
        dsimp only [lkDecodeModel, lkDecodeRawSlack] at hSpD
        fperm hSpD
  obtain ⟨hSlEq, hEsRaw, hEnvFootD⟩ := hEnvMatch
  have hZoneCore : (SfZoneCore rt st.1 st.2 ⋆ (Eq mEnvD ⋆ Eq mPd)) m := by
    have t : (SfZoneCore rt st.1 st.2 ⋆ Eq mRestD) m :=
      sep_iff.mpr ⟨mInv, mRestD, huD, hdD, ⟨w, hwMem⟩, rfl⟩
    exact sep_mono_r (fun _ h => h ▸ sep_iff.mpr ⟨mEnvD, mPd, huD2, hdD2, rfl, rfl⟩) t
  have hInvSem : (LkLiveHeapInvCore rt H_sem ⋆
      (LkDelStackIdleMem rm_s w.live ⋆
       (lkEnvFullMem envRaw es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq mPs)) m := by
    have t1 : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt rm_s ⋆ lkHeapObjsMem H_sem addrs_s) ⋆
        (LkDelStackIdleMem rm_s w.live ⋆
         (lkEnvFullMem envRaw es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq mPs)) m := by fperm hMhS
    exact sep_mono (fun _ hc => ⟨w.regs, w.live, rm_s, addrs_s, hnd_s, hdom_s, hwf_s, hc⟩) t1
  obtain ⟨hZRep, hAgree, hChildEq⟩ := sfZoneCore_reconcile_core hZoneCore hInvSem
  -- Show every node reachable in `H_sem` from `bagAdd envData.bag restAll` is live in `st.1`
  have hReachLive : ∀ q,
      HeapReach H_sem (fun x => 0 < bagAdd envData.bag restAll x) q →
      LkDecodeLiveAt st.1 q := by
    intro q hr
    induction hr with
    | root hr0 => exact hRootLive _ hr0
    | @step p0 q0 _ hEdge ih =>
      have hChildIn : ∃ os, H_sem p0 = some os ∧ q0 ∈ os.pay.children := by
        rcases hEdge with ⟨_, objs, sc, ⟨_, _, ⟨os, hos, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, hq⟩ |
          ⟨elems, ⟨_, _, ⟨os, _, hos, _, hpay⟩ | ⟨_, _, _, hp, _⟩⟩, hq⟩
        · exact ⟨os, hos, by rw [hpay]; exact hq⟩
        · cases hp
        · exact ⟨os, hos, by rw [hpay]; exact hq⟩
        · cases hp
      obtain ⟨os, hos, hCh⟩ := hChildIn
      have hwf := hwf_s p0 os hos
      rcases ih with h0 | hsc | ⟨oz, hoz⟩
      · exact absurd h0 hwf.1
      · rw [hwf.2.1] at hsc; exact absurd hsc (by decide)
      · have hcD : q0 ∈ oz.pay.children := (hChildEq p0 oz os hoz hos).symm ▸ hCh
        exact hNoDang p0 oz hoz q0 hcD
  have hLeReach : LkHeapLeOn (HeapReach H_sem (fun x => 0 < bagAdd envData.bag restAll x))
      H_sem (sfReconcileHeap st.1 H_sem) := fun q os hRq hos => by
    have hwf := hwf_s q os hos
    rcases hReachLive q hRq with h0 | hsc | ⟨oz, hoz⟩
    · exact absurd h0 hwf.1
    · rw [hwf.2.1] at hsc; cases hsc
    · exact ⟨os, hAgree q os hos ⟨oz, hoz⟩, rfl, rfl, rfl, rfl⟩
  have hClAll : HeapClosed H_sem (HeapReach H_sem (fun x => 0 < bagAdd envData.bag restAll x)) :=
    heapClosed_reach H_sem _
  have hRootsSub : ∀ q, HeapReach H_sem Roots q →
      HeapReach H_sem (fun x => 0 < bagAdd envData.bag restAll x) q := fun q hr => by
    induction hr with
    | root hr0 =>
      exact TwoZoneReach.root (by dsimp only [bagAdd]; have := hRoots _ hr0; omega)
    | step _ hEdge ih => exact TwoZoneReach.step ih hEdge
  have hSlotPos : ∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      0 < bagAdd envData.bag restAll ent.name ∧ 0 < bagAdd envData.bag restAll ent.cinfo :=
    fun ent hm hu => by
      have ⟨ha, hb⟩ := bagOfEnvSlots_pos_r (hSlEq.symm ▸ hm) hu
      dsimp only [LkDecodeEnvData.bag, bagAdd]; exact ⟨by omega, by omega⟩
  have hZRepFull : (SfZoneCore rt (sfReconcileHeap st.1 H_sem) st.2 ⋆
      (lkEnvFullMem envRaw es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ P_dec) m := by
    have t1 : (Eq mEnvD ⋆ (SfZoneCore rt (sfReconcileHeap st.1 H_sem) st.2 ⋆ Eq mPd)) m := by
      fperm hZRep
    have t2 := sep_mono (fun _ h => h ▸ hEnvFootD) t1
    have t3 : (Eq mPd ⋆ (SfZoneCore rt (sfReconcileHeap st.1 H_sem) st.2 ⋆
        (lkEnvFullMem envRaw es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32))))) m := by fperm t2
    have t4 := sep_mono (fun _ h => h ▸ hPd) t3
    fperm t4
  refine ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots,
    fun q o hRq ho => hLeReach q o (hRootsSub q hRq) ho, ?_⟩
  exact sep_mono (P := SfZoneCore rt (sfReconcileHeap st.1 H_sem) st.2 ⋆
      lkEnvFullMem envRaw es cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap = 0#64 then emp
       else lkEnvSlots es slots ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32))
              (allocCap (cap.toNat * 32) - cap.toNat * 32)))
    (fun _ hx => ⟨henvNe, hqi, htl, hsl, hc0, fun hcn =>
      let ⟨a, b, c, d, e, _⟩ := hcne hcn; ⟨a, b, c, d, e, hEsRaw hcn⟩,
      hcnt, hpwf,
      fun ent hm hu =>
        let ⟨nm, ci, hnm, hh, hci, hcn, hf⟩ := hsnd ent hm hu
        let ⟨hnP, hcP⟩ := hSlotPos ent hm hu
        ⟨nm, ci, liveNameIn_mono_on hLeReach hClAll (TwoZoneReach.root hnP) hnm, hh,
          liveCInfoIn_mono_on hLeReach hClAll (TwoZoneReach.root hcP) hci, hcn, hf⟩,
      fun nm ci hf =>
        let ⟨ent, hm, hu, hnm, hh, hci⟩ := hcmp nm ci hf
        let ⟨hnP, hcP⟩ := hSlotPos ent hm hu
        ⟨ent, hm, hu, liveNameIn_mono_on hLeReach hClAll (TwoZoneReach.root hnP) hnm, hh,
          liveCInfoIn_mono_on hLeReach hClAll (TwoZoneReach.root hcP) hci⟩,
      hunu, hx⟩) (by fperm hZRepFull)

end

#assert_std3 sfReconcileHeap
#assert_std3 sfZoneCore_reconcile_core
#assert_std3 sfZoneCore_reconcile_envLive
#assert_std3 sfJointDecodeSem_reconcile

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpReconcile
