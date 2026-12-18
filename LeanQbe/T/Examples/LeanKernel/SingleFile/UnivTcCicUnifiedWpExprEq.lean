/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Unconditional `LiveExprIn`-Backed `lk_expr_eq_core` / `lk_expr_eqv` WP (ZERO `hNoSyn`!)
(`SingleFile/UnivTcCicUnifiedWpExprEq`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) FrameCalc WP soundness proofs for the
real compiled `lk_expr_eq_core.body`, `lk_expr_eqv.body`, and `lk_expr_equal.body` directly over
`LiveExprIn H` (`LkHeapWf H ∧ LkHeapTcWf M H`), using unconditional `liveExprIn_func hwfH` instead
of whole-memory `LkExprMemDet` — **completely eliminating `LkNoNonMissingSyntaxMData`,
`LkHeapNoNonMissingSyntaxMData`, and `hNoSyn` from the entire TypeChecker stack!**
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpExprEq

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
  LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
  LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicUnifiedWpExprEq leaked arch imports: {arch.toList}"

/-! ## 1. Public `LiveExprIn`-Backed Specifications (ZERO `LkNoNonMissingSyntaxMData`!) -/

public section

@[expose] def lkExprEqCoreHeapSpec : Spec [i64, i64, i64, i64, i32] [i32] :=
  fun (rt, _pool, a, b, compare_bi, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (addrs : List (BitVec 64)) (F : Mem 64 → Prop)
      (ea eb : LkExpr) (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      addrs.Nodup ∧ (∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) ∧
      LkHeapWf H ∧ (∀ q o, H q = some o → o.pay.Wf o.hdr o.cap) ∧ LkHeapTcWf M H ∧
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkHeapObjsMem H addrs ⋆ F) mR ∧
      LiveExprIn H a ea ∧ LiveExprIn H b eb ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = (if LkExpr.eqWith (compare_bi != 0#32) ea eb then 1#32 else 0#32) ∨ res = 2#32) →
        Q (res, ()) m'

@[expose] def lkExprEqvHeapSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (addrs : List (BitVec 64)) (F : Mem 64 → Prop)
      (ea eb : LkExpr) (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      addrs.Nodup ∧ (∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) ∧
      LkHeapWf H ∧ (∀ q o, H q = some o → o.pay.Wf o.hdr o.cap) ∧ LkHeapTcWf M H ∧
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkHeapObjsMem H addrs ⋆ F) mR ∧
      LiveExprIn H a ea ∧ LiveExprIn H b eb ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = (if ea.eqv eb then 1#32 else 0#32) ∨ res = 2#32) →
        Q (res, ()) m'

@[expose] def lkExprEqualHeapSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (addrs : List (BitVec 64)) (F : Mem 64 → Prop)
      (ea eb : LkExpr) (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      addrs.Nodup ∧ (∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) ∧
      LkHeapWf H ∧ (∀ q o, H q = some o → o.pay.Wf o.hdr o.cap) ∧ LkHeapTcWf M H ∧
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkHeapObjsMem H addrs ⋆ F) mR ∧
      LiveExprIn H a ea ∧ LiveExprIn H b eb ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = (if ea.equal eb then 1#32 else 0#32) ∨ res = 2#32) →
        Q (res, ()) m'

end

/-! ## 1b. Private `LiveExprIn` Heap Context, Unpackers, & Loop Invariant -/

private structure EqHeapCtx (M : Nat) (H : LkHeapMap) (addrs : List (BitVec 64))
    (F : Mem 64 → Prop) (mR : Mem 64) : Prop where
  nd : addrs.Nodup
  dom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs
  wfH : LkHeapWf H
  wfO : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap
  tcWf : LkHeapTcWf M H
  hmR : (lkHeapObjsMem H addrs ⋆ F) mR

private theorem c64_det_eq {p v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 p v1 ⋆ R1) m) (h2 : (cell64 p v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem EqHeapCtx.natCompat {M H addrs F mR} (h : EqHeapCtx M H addrs F mR) :
    LkNatPairCompat (LiveNatIn H) mR :=
  lkHeapObjsMem_to_natPairCompat h.nd h.dom h.wfH h.wfO h.tcWf.1 h.hmR

private theorem EqHeapCtx.intCompat {M H addrs F mR} (_h : EqHeapCtx M H addrs F mR) :
    LkIntPairCompat (fun _ _ => False) mR :=
  lkIntPairCompat_false mR

private theorem EqHeapCtx.toMem {M H addrs F mR} (h : EqHeapCtx M H addrs F mR)
    {p : BitVec 64} {e : LkExpr} (he : LiveExprIn H p e) :
    lkExprMemAt (LiveNatIn H) (fun _ _ => False) mR e p :=
  lkHeapObjsMem_to_exprMemAt h.dom h.wfO h.hmR he (h.tcWf.2.2 p e he).2

private theorem heapObjsMem_ext1_eq {H : LkHeapMap} {addrs : List (BitVec 64)} {p : BitVec 64}
    {o : LkHeapObj} {m : Mem 64} (hmem : p ∈ addrs) (ho : H p = some o)
    (hm : lkHeapObjsMem H addrs m) : ∃ R, (o.atPtr p ⋆ R) m := by
  induction addrs generalizing m with
  | nil => cases hmem
  | cons a rest ih =>
    dsimp only [lkHeapObjsMem] at hm
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [ho] at hm; exact ⟨_, hm⟩
    · obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
      obtain ⟨R, hR⟩ := ih hrest h2
      exact ⟨Eq m1 ⋆ R, by
        have h0 : (Eq m1 ⋆ (o.atPtr p ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩; fperm h0⟩

private theorem ctor_objs_extract_eq {M H addrs F mR} (h : EqHeapCtx M H addrs F mR)
    {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    ∃ R, (array64 (p + 8#64) objs ⋆ R) mR := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨mO, mF, hu, hd, hO, hF⟩ := sep_iff.mp h.hmR
    obtain ⟨R, hR⟩ := heapObjsMem_ext1_eq ((h.dom p).mp ⟨o, ho⟩) ho hO
    have hcomb : (o.atPtr p ⋆ (R ⋆ F)) mR := by
      have h0 : ((o.atPtr p ⋆ R) ⋆ F) mR := sep_iff.mpr ⟨mO, mF, hu, hd, hR, hF⟩; fperm h0
    dsimp only [LkHeapObj.atPtr] at hcomb; rw [hpay] at hcomb
    dsimp only [LkObjPayload.atPtr] at hcomb
    exact ⟨_, by fperm hcomb⟩
  · simp [LkPersistMap.empty] at hp

private theorem EqHeapCtx.unpack_app {M H addrs F mR} (h : EqHeapCtx M H addrs F mR)
    {p : BitVec 64} {f a : LkExpr} (he : LiveExprIn H p (.app f a)) :
    ∃ (hdr : LeanObjHdr) (fp ap : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 5#8 ∧ hdr.other = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) fp ⋆
        cell64 (p + 16#64) ap ⋆ cell64 (p + 24#64) (LkExpr.app f a).data ⋆ R) mR ∧
      LiveExprIn H fp f ∧ LiveExprIn H ap a := by
  rcases h.toMem he with ⟨_, hdr, fp, ap, R, ht, hoth, hm, _, _⟩
  rcases he with ⟨fp', ap', hc, hf', ha'⟩
  obtain ⟨Rc, hmc⟩ := ctor_objs_extract_eq h hc
  rw [array64_cons, array64_cons,
    show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at hmc
  have hfp : fp' = fp := c64_det_eq (by fperm hmc) (by fperm hm)
  have hap : ap' = ap := c64_det_eq (by fperm hmc) (by fperm hm)
  exact ⟨hdr, fp, ap, R, ht, hoth, hm, hfp ▸ hf', hap ▸ ha'⟩

private theorem EqHeapCtx.unpack_lam {M H addrs F mR} (h : EqHeapCtx M H addrs F mR)
    {p : BitVec 64} {nm : LkName} {ty b : LkExpr} {bi : LkBinderInfo}
    (he : LiveExprIn H p (.lam nm ty b bi)) :
    isTaggedScalar p = false ∧ ∃ (hdr : LeanObjHdr) (np tp bp : BitVec 64)
      (R : Mem 64 → Prop),
      hdr.tag = 6#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆
        cell64 (p + 24#64) bp ⋆ cell64 (p + 32#64) (LkExpr.lam nm ty b bi).data ⋆
        cell (t := i8) (p + 40#64) bi.toU8 ⋆ R) mR ∧
      lkNameMemAt (LiveNatIn H) mR nm np ∧ LiveExprIn H tp ty ∧ LiveExprIn H bp b := by
  rcases h.toMem he with ⟨hns, hdr, np, tp, bp, R, ht, _, hm, hnm, _, _⟩
  rcases he with ⟨np', tp', bp', hc, _, hty', hb'⟩
  obtain ⟨Rc, hmc⟩ := ctor_objs_extract_eq h hc
  rw [array64_cons, array64_cons, array64_cons,
    show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at hmc
  have htp : tp' = tp := c64_det_eq (by fperm hmc) (by fperm hm)
  have hbp : bp' = bp := c64_det_eq (by fperm hmc) (by fperm hm)
  exact ⟨hns, hdr, np, tp, bp, R, ht, hm, hnm, htp ▸ hty', hbp ▸ hb'⟩

private theorem EqHeapCtx.unpack_forallE {M H addrs F mR} (h : EqHeapCtx M H addrs F mR)
    {p : BitVec 64} {nm : LkName} {ty b : LkExpr} {bi : LkBinderInfo}
    (he : LiveExprIn H p (.forallE nm ty b bi)) :
    isTaggedScalar p = false ∧ ∃ (hdr : LeanObjHdr) (np tp bp : BitVec 64)
      (R : Mem 64 → Prop),
      hdr.tag = 7#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆
        cell64 (p + 24#64) bp ⋆ cell64 (p + 32#64) (LkExpr.forallE nm ty b bi).data ⋆
        cell (t := i8) (p + 40#64) bi.toU8 ⋆ R) mR ∧
      lkNameMemAt (LiveNatIn H) mR nm np ∧ LiveExprIn H tp ty ∧ LiveExprIn H bp b := by
  rcases h.toMem he with ⟨hns, hdr, np, tp, bp, R, ht, _, hm, hnm, _, _⟩
  rcases he with ⟨np', tp', bp', hc, _, hty', hb'⟩
  obtain ⟨Rc, hmc⟩ := ctor_objs_extract_eq h hc
  rw [array64_cons, array64_cons, array64_cons,
    show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at hmc
  have htp : tp' = tp := c64_det_eq (by fperm hmc) (by fperm hm)
  have hbp : bp' = bp := c64_det_eq (by fperm hmc) (by fperm hm)
  exact ⟨hns, hdr, np, tp, bp, R, ht, hm, hnm, htp ▸ hty', hbp ▸ hb'⟩

private theorem EqHeapCtx.unpack_letE {M H addrs F mR} (h : EqHeapCtx M H addrs F mR)
    {p : BitVec 64} {nm : LkName} {ty v b : LkExpr} {nd : Bool}
    (he : LiveExprIn H p (.letE nm ty v b nd)) :
    isTaggedScalar p = false ∧ ∃ (hdr : LeanObjHdr) (np tp vp bp : BitVec 64)
      (R : Mem 64 → Prop),
      hdr.tag = 8#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆
        cell64 (p + 24#64) vp ⋆ cell64 (p + 32#64) bp ⋆
        cell64 (p + 40#64) (LkExpr.letE nm ty v b nd).data ⋆
        cell (t := i8) (p + 48#64) (if nd then 1#8 else 0#8) ⋆ R) mR ∧
      lkNameMemAt (LiveNatIn H) mR nm np ∧
      LiveExprIn H tp ty ∧ LiveExprIn H vp v ∧ LiveExprIn H bp b := by
  rcases h.toMem he with ⟨hns, hdr, np, tp, vp, bp, R, ht, _, hm, hnm, _, _, _⟩
  rcases he with ⟨np', tp', vp', bp', hc, _, hty', hv', hb'⟩
  obtain ⟨Rc, hmc⟩ := ctor_objs_extract_eq h hc
  rw [array64_cons, array64_cons, array64_cons, array64_cons,
    show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl] at hmc
  have htp : tp' = tp := c64_det_eq (by fperm hmc) (by fperm hm)
  have hvp : vp' = vp := c64_det_eq (by fperm hmc) (by fperm hm)
  have hbp : bp' = bp := c64_det_eq (by fperm hmc) (by fperm hm)
  exact ⟨hns, hdr, np, tp, vp, bp, R, ht, hm, hnm, htp ▸ hty', hvp ▸ hv', hbp ▸ hb'⟩

private theorem EqHeapCtx.unpack_mdata {M H addrs F mR} (h : EqHeapCtx M H addrs F mR)
    {p : BitVec 64} {md : LkMData} {e' : LkExpr} (he : LiveExprIn H p (.mdata md e')) :
    ∃ (hdr : LeanObjHdr) (mp ep : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 10#8 ∧ hdr.other = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) mp ⋆
        cell64 (p + 16#64) ep ⋆ cell64 (p + 24#64) (LkExpr.mdata md e').data ⋆ R) mR ∧
      lkMDataMemAt (LiveNatIn H) (fun _ _ => False) mR md mp ∧ LiveExprIn H ep e' := by
  rcases h.toMem he with ⟨_, hdr, mp, ep, R, ht, hoth, hm, hmd, _⟩
  rcases he with ⟨mp', ep', hc, _, he'⟩
  obtain ⟨Rc, hmc⟩ := ctor_objs_extract_eq h hc
  rw [array64_cons, array64_cons,
    show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at hmc
  have hep : ep' = ep := c64_det_eq (by fperm hmc) (by fperm hm)
  exact ⟨hdr, mp, ep, R, ht, hoth, hm, hmd, hep ▸ he'⟩

private theorem EqHeapCtx.unpack_proj {M H addrs F mR} (h : EqHeapCtx M H addrs F mR)
    {p : BitVec 64} {sn : LkName} {idx : Nat} {e' : LkExpr}
    (he : LiveExprIn H p (.proj sn idx e')) :
    ∃ (hdr : LeanObjHdr) (sp ip ep : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 11#8 ∧ hdr.other = 3#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) sp ⋆
        cell64 (p + 16#64) ip ⋆ cell64 (p + 24#64) ep ⋆
        cell64 (p + 32#64) (LkExpr.proj sn idx e').data ⋆ R) mR ∧
      lkNameMemAt (LiveNatIn H) mR sn sp ∧ LiveNatIn H ip idx ∧ LiveExprIn H ep e' := by
  rcases h.toMem he with ⟨_, hdr, sp, ip, ep, R, ht, hoth, hm, hnm, hidx, _⟩
  rcases he with ⟨sp', ip', ep', hc, _, _, he'⟩
  obtain ⟨Rc, hmc⟩ := ctor_objs_extract_eq h hc
  rw [array64_cons, array64_cons, array64_cons,
    show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at hmc
  have hep : ep' = ep := c64_det_eq (by fperm hmc) (by fperm hm)
  exact ⟨hdr, sp, ip, ep, R, ht, hoth, hm, hnm, hidx, hep ▸ he'⟩

private def PsetEqInvH (cmpBi : Bool) (H : LkHeapMap) {psRaw : BitVec 64} {psCap : Nat}
    (pb : EqPsetBuf psRaw psCap) : Prop :=
  ∀ x y e1 e2, pb.Has x y → LiveExprIn H x e1 → LiveExprIn H y e2 → e1.eqWith cmpBi e2 = true

private theorem psetEqInvH_insert {psRaw a b : BitVec 64} {psCap : Nat} {cmpBi : Bool}
    {H : LkHeapMap} {pb pb' : EqPsetBuf psRaw psCap} {ea eb : LkExpr}
    (hwfH : LkHeapWf H) (hInv : PsetEqInvH cmpBi H pb)
    (ha : LiveExprIn H a ea) (hb : LiveExprIn H b eb) (heq : ea.eqWith cmpBi eb = true)
    (hHas : ∀ x y, pb'.Has x y → (x = a ∧ y = b) ∨ pb.Has x y) :
    PsetEqInvH cmpBi H pb' := by
  intro x y e1 e2 hxy he1 he2
  rcases hHas x y hxy with ⟨rfl, rfl⟩ | hold
  · rw [liveExprIn_func hwfH he1 ha, liveExprIn_func hwfH he2 hb]; exact heq
  · exact hInv x y e1 e2 hold he1 he2

private def EqStackLive (H : LkHeapMap) (st : List LkEqItem) : Prop :=
  ∀ it ∈ st, match it with
    | .pair pa pb ea eb | .mark pa pb ea eb => LiveExprIn H pa ea ∧ LiveExprIn H pb eb

private theorem eqStackLive_push {H : LkHeapMap} {ca cb : BitVec 64} {curA curB : LkExpr}
    {st xs : List LkEqItem} {b : Bool}
    (hst : EqStackLive H st) (ha : LiveExprIn H ca curA) (hb : LiveExprIn H cb curB)
    (hxs : EqStackLive H xs) :
    EqStackLive H (st ++ (if b then [.mark ca cb curA curB] else []) ++ xs) := by
  intro x hx; rw [List.mem_append, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact hst x hx
  · cases b <;> simp at hx; subst hx; exact ⟨ha, hb⟩
  · exact hxs x hx

private structure EqActiveH (rt psRaw : BitVec 64) (cmpBi target : Bool) (H : LkHeapMap)
    (regs0 : List RegionEntry) (live0 : AllocMap) (psCap : Nat) (mR : Mem 64)
    (cap stk top ca cb : BitVec 64) (curA curB : LkExpr) (st : List LkEqItem)
    (regs : List RegionEntry) (stkCap : Nat) (pb : EqPsetBuf psRaw psCap)
    (tail : List UInt8) (m : Mem 64) : Prop where
  wf : EqStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail
  psetOk : PsetEqInvH cmpBi H pb
  liveA : LiveExprIn H ca curA
  liveB : LiveExprIn H cb curB
  stLive : EqStackLive H st
  marksOk : LkEqMarksOk cmpBi (curA.eqWith cmpBi curB) st
  pairsEq : (curA.eqWith cmpBi curB && lkEqPairsOk cmpBi st) = target
  mem : eqStkMem rt psRaw stk regs live0 psCap stkCap pb (bytes64 (lkTriWords st) ++ tail) mR m

private theorem EqActiveH.toBrkFalse {rt psRaw cap stk top ca cb : BitVec 64}
    {cmpBi target : Bool} {H : LkHeapMap} {regs0 regs : List RegionEntry} {live0 : AllocMap}
    {psCap stkCap : Nat} {pb : EqPsetBuf psRaw psCap} {curA curB : LkExpr}
    {st : List LkEqItem} {tail : List UInt8} {mR m : Mem 64}
    (hAct : EqActiveH rt psRaw cmpBi target H regs0 live0 psCap mR
      cap stk top ca cb curA curB st regs stkCap pb tail m)
    (hf : curA.eqWith cmpBi curB = false) :
    EqBrkInv regs0 live0 psRaw psCap target stk 0#32 regs stkCap pb
      (bytes64 (lkTriWords st) ++ tail) := by
  have htgF : target = false := by have := hAct.pairsEq; rw [hf] at this; simpa using this.symm
  exact hAct.wf.toBrk (Or.inl (by rw [htgF]; rfl))

private def EqLoopInvH (rt psRaw : BitVec 64) (cmpBi target : Bool) (H : LkHeapMap)
    (regs0 : List RegionEntry) (live0 : AllocMap) (psCap : Nat) (mR : Mem 64)
    (s : EqLoopSt psRaw psCap) (m : Mem 64) : Prop :=
  let (cap, stk, top, ca, cb, res, done, curA, curB, st, regs, stkCap, pb, tail) := s
  if done = 0#32 then
    EqActiveH rt psRaw cmpBi target H regs0 live0 psCap mR
      cap stk top ca cb curA curB st regs stkCap pb tail m
  else
    EqBrkInv regs0 live0 psRaw psCap target stk res regs stkCap pb tail ∧
    eqStkMem rt psRaw stk regs live0 psCap stkCap pb tail mR m

/-! ## 2. Local Tactic Shorthands & Compact IR Abbreviations -/

local macro "wp_cmp" : tactic =>
  `(tactic| rw [wp] <;> dsimp only [Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits, vals, Arg.val] <;>
    rw [wp] <;> dsimp only [vals, Arg.val])

local macro "wp_ld3" : tactic =>
  `(tactic| rw [wp] <;> dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val] <;>
    rw [wp] <;> dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val] <;>
    rw [wp] <;> dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val] <;>
    rw [wp] <;> dsimp only [vals, Arg.val])

local macro "skip_tag" : tactic =>
  `(tactic| wp_cmp <;> refine eq2_cmp_f rfl ?_)

private abbrev cGet (p : BitVec 64) (i : BitVec 32) (k : Tup Val [i64] → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var p, Arg.imm i, ()) k

private abbrev cCall1 (fn : Sym) (a : BitVec 64) (k : Tup Val [i32] → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .call (as := [i64]) (bs := [i32]) fn (Arg.var a, ()) k

private abbrev cCall3 (fn : Sym) (a b c : BitVec 64) (k : Tup Val [i32] → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .call (as := [i64, i64, i64]) (bs := [i32]) fn (Arg.var a, Arg.var b, Arg.var c, ()) k

private abbrev cCall4 (fn : Sym) (a b c d : BitVec 64) (k : Tup Val [i32] → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .call (as := [i64, i64, i64, i64]) (bs := [i32]) fn
    (Arg.var a, Arg.var b, Arg.var c, Arg.var d, ()) k

private abbrev j7 (J : Cont [i64, i64, i64, i64, i64, i32, i32]) (a b c d e : BitVec 64)
    (r dn : Arg Val i32) : Expr Val Cont [i32] :=
  .jump J (Arg.var a, Arg.var b, Arg.var c, Arg.var d, Arg.var e, r, dn, ())

private abbrev optMarkAddExpr (stk top ca cb : BitVec 64) (memo : BitVec 32)
    (Jm : Cont [i64]) : Expr Val Cont [i32] :=
  eq2Cmp32 .ne (Arg.var memo) (Arg.imm 0) fun pm =>
  .jnz (Arg.var pm.fst)
    (eq2PushMarkExpr stk top ca cb fun p => .jump Jm (Arg.var p.fst, ()))
    (.jump Jm (Arg.var top, ()))

private abbrev exclPairExpr (ca cb : BitVec 64) (J : Cont [i32]) : Expr Val Cont [i32] :=
  cCall1 "lk_is_exclusive" ca fun pe1 => eq2Cmp32 .eq (Arg.var pe1.fst) (Arg.imm 0) fun pc1 =>
  .jnz (Arg.var pc1.fst)
    (cCall1 "lk_is_exclusive" cb fun pe2 => eq2Cmp32 .eq (Arg.var pe2.fst) (Arg.imm 0) fun pc2 =>
     .jnz (Arg.var pc2.fst) (.jump J (Arg.imm 1, ())) (.jump J (Arg.imm 0, ())))
    (.jump J (Arg.imm 0, ()))

private abbrev constExpr (rt pool psRaw cap stk top ca cb : BitVec 64) (res done memo : BitVec 32)
    (B Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]) : Expr Val Cont [i32] :=
  cGet ca 0 fun p38 => cGet cb 0 fun p39 => cCall3 "lk_name_eq" pool p38.fst p39.fst fun p40 =>
  eq2Cmp32 .eq (Arg.var p40.fst) (Arg.imm 0) fun p41 =>
  .jnz (Arg.var p41.fst) (j7 B cap stk top ca cb (Arg.imm 0) (Arg.imm 1))
    (cGet ca 1 fun p42 => cGet cb 1 fun p43 =>
     cCall4 "lk_level_list_eq" rt pool p42.fst p43.fst fun p44 =>
     eq2Cmp32 .ne (Arg.var p44.fst) (Arg.imm 1) fun p45 =>
     .jnz (Arg.var p45.fst) (j7 B cap stk top ca cb (Arg.var p44.fst) (Arg.imm 1))
       (.group (sig := [[i32, i32]])
         (fun _ => .cons (fun p => j7 Jpop cap stk top ca cb (Arg.var p.fst) (Arg.var p.snd.fst))
           .nil)
         fun Jm => eq2Cmp32 .ne (Arg.var memo) (Arg.imm 0) fun p46 =>
           .jnz (Arg.var p46.fst)
             (cCall4 "lk_pset_insert" rt psRaw ca cb fun pr =>
              eq2Cmp32 .eq (Arg.var pr.fst) (Arg.imm 2) fun pc =>
              .jnz (Arg.var pc.fst) (j7 B cap stk top ca cb (Arg.imm 2) (Arg.imm 1))
                (.jump Jm.fst (Arg.var res, Arg.var done, ())))
             (.jump Jm.fst (Arg.var res, Arg.var done, ()))))

private abbrev appSpineExpr (rt psRaw cap0 stk0 top0 ca0 cb0 : BitVec 64)
    (res0 done0 memo0 : BitVec 32) (B L Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]) :
    Expr Val Cont [i32] :=
  .group (sig := [[i64, i64, i64, i64, i64, i32, i32, i32, i32]])
    (fun _ => .cons (fun p =>
      let jTo J := j7 J p.fst p.snd.fst p.snd.snd.fst p.snd.snd.snd.fst p.snd.snd.snd.snd.fst
        (Arg.var p.snd.snd.snd.snd.snd.fst) (Arg.var p.snd.snd.snd.snd.snd.snd.fst)
      eq2Cmp32 .ne (Arg.var p.snd.snd.snd.snd.snd.snd.fst) (Arg.imm 0) fun p39 =>
      .jnz (Arg.var p39.fst) (jTo B)
        (eq2Cmp32 .eq (Arg.var p.snd.snd.snd.snd.snd.snd.snd.fst) (Arg.imm 2) fun p40 =>
         .jnz (Arg.var p40.fst) (jTo L) (jTo Jpop))) .nil)
    fun Jout => .group (sig := [[i64, i64, i64, i64, i64, i32, i32]])
      (fun Jsp => .cons (fun p39 =>
        let cap := p39.fst; let stk := p39.snd.fst; let top := p39.snd.snd.fst
        let ca := p39.snd.snd.snd.fst; let cb := p39.snd.snd.snd.snd.fst
        let sd := p39.snd.snd.snd.snd.snd.fst; let cm := p39.snd.snd.snd.snd.snd.snd.fst
        eq2Cmp32 .eq (Arg.var sd) (Arg.imm 0) fun p40 =>
        .jnz (Arg.var p40.fst)
          (.group (sig := [[i64, i64, i32, i32]])
            (fun _ => .cons (fun pg => .group (sig := [[i64]])
              (fun _ => .cons (fun p41 =>
                eq2PushPairGetExpr pg.snd.fst p41.fst ca cb 1 fun p53 =>
                cGet ca 0 fun p54 => cGet cb 0 fun p55 =>
                .group (sig := [[i32, i32, i32, i32]])
                  (fun _ => .cons (fun p56 =>
                    .jump Jsp.fst (Arg.var pg.fst, Arg.var pg.snd.fst, Arg.var p53.fst,
                      Arg.var p54.fst, Arg.var p55.fst, Arg.var p56.snd.snd.fst,
                      Arg.var p56.snd.snd.snd.fst, ())) .nil)
                  fun Jnext => eq2Cmp64 .eq (Arg.var p54.fst) (Arg.var p55.fst) fun p56 =>
                    .jnz (Arg.var p56.fst)
                      (.jump Jnext.fst (Arg.var pg.snd.snd.fst, Arg.var pg.snd.snd.snd.fst,
                         Arg.imm 1, Arg.var cm, ()))
                      (cCall1 "lk_expr_hash" p54.fst fun p57 =>
                       cCall1 "lk_expr_hash" p55.fst fun p58 =>
                       eq2Cmp32 .ne (Arg.var p57.fst) (Arg.var p58.fst) fun p59 =>
                       .jnz (Arg.var p59.fst)
                         (.jump Jout.fst (Arg.var pg.fst, Arg.var pg.snd.fst, Arg.var p53.fst,
                            Arg.var p54.fst, Arg.var p55.fst, Arg.imm 0, Arg.imm 1,
                            Arg.var sd, Arg.var cm, ()))
                         (cCall1 "lk_obj_tag" p54.fst fun p60 =>
                          cCall1 "lk_obj_tag" p55.fst fun p61 =>
                          eq2Cmp32 .ne (Arg.var p60.fst) (Arg.var p61.fst) fun p62 =>
                          .jnz (Arg.var p62.fst)
                            (.jump Jout.fst (Arg.var pg.fst, Arg.var pg.snd.fst, Arg.var p53.fst,
                               Arg.var p54.fst, Arg.var p55.fst, Arg.imm 0, Arg.imm 1,
                               Arg.var sd, Arg.var cm, ()))
                            (.group (sig := [[i32, i32]])
                              (fun _ => .cons (fun p63 =>
                                .jump Jnext.fst (Arg.var pg.snd.snd.fst, Arg.var pg.snd.snd.snd.fst,
                                  Arg.var p63.fst, Arg.var p63.snd.fst, ())) .nil)
                              fun Jtag => eq2Cmp32 .ne (Arg.var p60.fst) (Arg.imm 5) fun pt =>
                                .jnz (Arg.var pt.fst) (.jump Jtag.fst (Arg.imm 2, Arg.var cm, ()))
                                  (.group (sig := [[i32]])
                                    (fun _ => .cons (fun pm => .group (sig := [[i32]])
                                      (fun _ => .cons (fun psd =>
                                        .jump Jtag.fst (Arg.var psd.fst, Arg.var pm.fst, ())) .nil)
                                      fun Jsd => eq2Cmp32 .ne (Arg.var pm.fst) (Arg.imm 0) fun c =>
                                        .jnz (Arg.var c.fst)
                                          (cCall3 "lk_pset_contains" psRaw p54.fst p55.fst fun pc =>
                                           eq2Cmp32 .ne (Arg.var pc.fst) (Arg.imm 0) fun pcc =>
                                           .jnz (Arg.var pcc.fst) (.jump Jsd.fst (Arg.imm 1, ()))
                                             (.jump Jsd.fst (Arg.var sd, ())))
                                          (.jump Jsd.fst (Arg.var sd, ()))) .nil)
                                    fun Jcm => exclPairExpr p54.fst p55.fst Jcm.fst))))) .nil)
              fun Jm => optMarkAddExpr pg.snd.fst top ca cb cm Jm.fst) .nil)
            fun Jg => eq2ReallocAddExpr rt cap stk top 2
              (.jump Jout.fst (Arg.var cap, Arg.var stk, Arg.var top, Arg.var ca, Arg.var cb,
                 Arg.imm 2, Arg.imm 1, Arg.var sd, Arg.var cm, ()))
              (Arg.var res0) (Arg.var done0) Jg.fst)
          (.jump Jout.fst (Arg.var cap, Arg.var stk, Arg.var top, Arg.var ca, Arg.var cb,
             Arg.var res0, Arg.var done0, Arg.var sd, Arg.var cm, ()))) .nil)
      fun Jsp => .jump Jsp.fst (Arg.var cap0, Arg.var stk0, Arg.var top0, Arg.var ca0,
        Arg.var cb0, Arg.imm 0, Arg.var memo0, ())

private abbrev lamForallExpr (rt pool cap stk top ca cb : BitVec 64)
    (compare_bi res done memo : BitVec 32) (B L : Cont [i64, i64, i64, i64, i64, i32, i32]) :
    Expr Val Cont [i32] :=
  .group (sig := [[i32, i32]])
    (fun _ => .cons (fun p66 => .group (sig := [[i64, i64, i32, i32]])
      (fun _ => .cons (fun p68 => .group (sig := [[i64]])
        (fun _ => .cons (fun p70 =>
          eq2PushPairGetExpr p68.snd.fst p70.fst ca cb 2 fun p86 =>
          cGet ca 1 fun p87 => cGet cb 1 fun p88 =>
          j7 L p68.fst p68.snd.fst p86.fst p87.fst p88.fst
            (Arg.var p68.snd.snd.fst) (Arg.var p68.snd.snd.snd.fst)) .nil)
        fun Jm => optMarkAddExpr p68.snd.fst top ca cb memo Jm.fst) .nil)
      fun Jg => eq2ReallocAddExpr rt cap stk top 2 (j7 B cap stk top ca cb (Arg.imm 2) (Arg.imm 1))
        (Arg.var p66.fst) (Arg.var p66.snd.fst) Jg.fst) .nil)
    fun Jbi => eq2Cmp32 .ne (Arg.var compare_bi) (Arg.imm 0) fun p16 =>
      .jnz (Arg.var p16.fst)
        (cCall1 "lk_expr_binder_info" ca fun p18 => cCall1 "lk_expr_binder_info" cb fun p19 =>
         eq2Cmp32 .ne (Arg.var p18.fst) (Arg.var p19.fst) fun p20 =>
         .jnz (Arg.var p20.fst) (j7 B cap stk top ca cb (Arg.imm 0) (Arg.imm 1))
           (cGet ca 0 fun p22 => cGet cb 0 fun p23 =>
            cCall3 "lk_name_eq" pool p22.fst p23.fst fun p24 =>
            eq2Cmp32 .eq (Arg.var p24.fst) (Arg.imm 0) fun p25 =>
            .jnz (Arg.var p25.fst) (j7 B cap stk top ca cb (Arg.imm 0) (Arg.imm 1))
              (.jump Jbi.fst (Arg.var res, Arg.var done, ()))))
        (.jump Jbi.fst (Arg.var res, Arg.var done, ()))

private abbrev letEExpr (rt pool cap stk top ca cb : BitVec 64)
    (compare_bi res done memo : BitVec 32) (B L : Cont [i64, i64, i64, i64, i64, i32, i32]) :
    Expr Val Cont [i32] :=
  cCall1 "lk_expr_let_nondep" ca fun p20 => cCall1 "lk_expr_let_nondep" cb fun p21 =>
  eq2Cmp32 .ne (Arg.var p20.fst) (Arg.var p21.fst) fun p22 =>
  .jnz (Arg.var p22.fst) (j7 B cap stk top ca cb (Arg.imm 0) (Arg.imm 1))
    (.group (sig := [[i32, i32]])
      (fun _ => .cons (fun p24 => .group (sig := [[i64, i64, i32, i32]])
        (fun _ => .cons (fun p26 => .group (sig := [[i64]])
          (fun _ => .cons (fun p28 =>
            eq2PushPairGetExpr p26.snd.fst p28.fst ca cb 3 fun p44 =>
            eq2PushPairGetExpr p26.snd.fst p44.fst ca cb 2 fun p59 =>
            cGet ca 1 fun p60 => cGet cb 1 fun p61 =>
            j7 L p26.fst p26.snd.fst p59.fst p60.fst p61.fst
              (Arg.var p26.snd.snd.fst) (Arg.var p26.snd.snd.snd.fst)) .nil)
          fun Jm => optMarkAddExpr p26.snd.fst top ca cb memo Jm.fst) .nil)
        fun Jg => eq2ReallocAddExpr rt cap stk top 3 (j7 B cap stk top ca cb (Arg.imm 2)
          (Arg.imm 1)) (Arg.var p24.fst) (Arg.var p24.snd.fst) Jg.fst) .nil)
      fun Jnm => eq2Cmp32 .ne (Arg.var compare_bi) (Arg.imm 0) fun p74 =>
        .jnz (Arg.var p74.fst)
          (cGet ca 0 fun p76 => cGet cb 0 fun p77 =>
           cCall3 "lk_name_eq" pool p76.fst p77.fst fun p78 =>
           eq2Cmp32 .eq (Arg.var p78.fst) (Arg.imm 0) fun p79 =>
           .jnz (Arg.var p79.fst) (j7 B cap stk top ca cb (Arg.imm 0) (Arg.imm 1))
             (.jump Jnm.fst (Arg.var res, Arg.var done, ())))
          (.jump Jnm.fst (Arg.var res, Arg.var done, ())))

private abbrev optMarkEqExpr (rt cap stk top ca cb : BitVec 64) (res done memo : BitVec 32)
    (B : Cont [i64, i64, i64, i64, i64, i32, i32]) (Jm : Cont [i64, i64, i64, i32, i32]) :
    Expr Val Cont [i32] :=
  eq2Cmp32 .ne (Arg.var memo) (Arg.imm 0) fun pm =>
  .jnz (Arg.var pm.fst)
    (.group (sig := [[i64, i64, i32, i32]])
      (fun _ => .cons (fun pg =>
        eq2PushMarkExpr pg.snd.fst top ca cb fun pt =>
        .jump Jm (Arg.var pg.fst, Arg.var pg.snd.fst, Arg.var pt.fst,
          Arg.var pg.snd.snd.fst, Arg.var pg.snd.snd.snd.fst, ())) .nil)
      fun Jg => eq2ReallocEqExpr rt cap stk top
        (j7 B cap stk top ca cb (Arg.imm 2) (Arg.imm 1)) (Arg.var res) (Arg.var done) Jg.fst)
    (.jump Jm (Arg.var cap, Arg.var stk, Arg.var top, Arg.var res, Arg.var done, ()))

private abbrev mdataExpr (rt pool cap stk top ca cb : BitVec 64) (res done memo : BitVec 32)
    (B L : Cont [i64, i64, i64, i64, i64, i32, i32]) : Expr Val Cont [i32] :=
  cGet ca 0 fun p22 => cGet cb 0 fun p23 => cCall4 "lk_mdata_eq" rt pool p22.fst p23.fst fun p24 =>
  eq2Cmp32 .ne (Arg.var p24.fst) (Arg.imm 1) fun p25 =>
  .jnz (Arg.var p25.fst) (j7 B cap stk top ca cb (Arg.var p24.fst) (Arg.imm 1))
    (.group (sig := [[i64, i64, i64, i32, i32]])
      (fun _ => .cons (fun p27 =>
        cGet ca 1 fun p29 => cGet cb 1 fun p30 =>
        j7 L p27.fst p27.snd.fst p27.snd.snd.fst p29.fst p30.fst
          (Arg.var p27.snd.snd.snd.fst) (Arg.var p27.snd.snd.snd.snd.fst)) .nil)
      fun Jm => optMarkEqExpr rt cap stk top ca cb res done memo B Jm.fst)

private abbrev projExpr (rt pool cap stk top ca cb : BitVec 64) (res done memo : BitVec 32)
    (B L : Cont [i64, i64, i64, i64, i64, i32, i32]) : Expr Val Cont [i32] :=
  cGet ca 0 fun p24 => cGet cb 0 fun p25 => cCall3 "lk_name_eq" pool p24.fst p25.fst fun p26 =>
  eq2Cmp32 .eq (Arg.var p26.fst) (Arg.imm 0) fun p27 =>
  .jnz (Arg.var p27.fst) (j7 B cap stk top ca cb (Arg.imm 0) (Arg.imm 1))
    (cGet ca 1 fun p29 => cGet cb 1 fun p30 =>
     .call (as := [i64, i64, i64]) (bs := [i64]) "lk_nat_beq"
       (Arg.var pool, Arg.var p29.fst, Arg.var p30.fst, ()) fun p31 =>
     eq2Cmp64 .eq (Arg.var p31.fst) (Arg.imm 0) fun p32 =>
     .jnz (Arg.var p32.fst) (j7 B cap stk top ca cb (Arg.imm 0) (Arg.imm 1))
       (.group (sig := [[i64, i64, i64, i32, i32]])
         (fun _ => .cons (fun p34 =>
           cGet ca 2 fun p36 => cGet cb 2 fun p37 =>
           j7 L p34.fst p34.snd.fst p34.snd.snd.fst p36.fst p37.fst
             (Arg.var p34.snd.snd.snd.fst) (Arg.var p34.snd.snd.snd.snd.fst)) .nil)
         fun Jm => optMarkEqExpr rt cap stk top ca cb res done memo B Jm.fst))

private abbrev pass7 (J0 : Cont [i64, i64, i64, i64, i64, i32, i32])
    (k : Cont [i64, i64, i64, i64, i64, i32, i32] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  .group (sig := [[i64, i64, i64, i64, i64, i32, i32]])
    (fun _ => .cons (fun p => j7 J0 p.fst p.snd.fst p.snd.snd.fst p.snd.snd.snd.fst
      p.snd.snd.snd.snd.fst (Arg.var p.snd.snd.snd.snd.snd.fst)
      (Arg.var p.snd.snd.snd.snd.snd.snd.fst)) .nil)
    fun J => k J.fst

private abbrev nonLeafBodyExpr (rt pool psRaw cap stk top ca cb : BitVec 64)
    (ta compare_bi res done memo : BitVec 32)
    (B L Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]) : Expr Val Cont [i32] :=
  pass7 Jpop fun J11 =>
    eq2Cmp32 .eq (Arg.var ta) (Arg.imm 4) fun p37 =>
    .jnz (Arg.var p37.fst) (constExpr rt pool psRaw cap stk top ca cb res done memo B J11)
      (eq2Cmp32 .eq (Arg.var ta) (Arg.imm 5) fun p38 =>
       .jnz (Arg.var p38.fst) (appSpineExpr rt psRaw cap stk top ca cb res done memo B L J11)
         (.group (sig := [[]])
           (fun _ => .cons (fun _ =>
             lamForallExpr rt pool cap stk top ca cb compare_bi res done memo B L) .nil)
           fun Jlf =>
             eq2Cmp32 .eq (Arg.var ta) (Arg.imm 6) fun p14 =>
             .jnz (Arg.var p14.fst) (.jump Jlf.fst ())
               (eq2Cmp32 .eq (Arg.var ta) (Arg.imm 7) fun p16 =>
                .jnz (Arg.var p16.fst) (.jump Jlf.fst ())
                  (eq2Cmp32 .eq (Arg.var ta) (Arg.imm 8) fun p18 =>
                   .jnz (Arg.var p18.fst)
                     (letEExpr rt pool cap stk top ca cb compare_bi res done memo B L)
                     (eq2Cmp32 .eq (Arg.var ta) (Arg.imm 10) fun p20 =>
                      .jnz (Arg.var p20.fst)
                        (mdataExpr rt pool cap stk top ca cb res done memo B L)
                        (eq2Cmp32 .eq (Arg.var ta) (Arg.imm 11) fun p22 =>
                         .jnz (Arg.var p22.fst)
                           (projExpr rt pool cap stk top ca cb res done memo B L)
                           (j7 B cap stk top ca cb (Arg.imm 0) (Arg.imm 1))))))))

private abbrev nonLeafExpr (rt pool psRaw cap stk top ca cb : BitVec 64)
    (ta compare_bi res done : BitVec 32) (B L Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]) :
    Expr Val Cont [i32] :=
  .group (sig := [[i32]])
    (fun _ => .cons (fun p34 =>
      .group (sig := [[i32]])
        (fun _ => .cons (fun p35 =>
          pass7 Jpop fun J10 => eq2Cmp32 .eq (Arg.var p35.fst) (Arg.imm 0) fun p36 =>
            .jnz (Arg.var p36.fst)
              (nonLeafBodyExpr rt pool psRaw cap stk top ca cb ta compare_bi res done p34.fst
                B L J10)
              (j7 J10 cap stk top ca cb (Arg.var res) (Arg.var done))) .nil)
        fun J9 => eq2Cmp32 .ne (Arg.var p34.fst) (Arg.imm 0) fun p06 =>
          .jnz (Arg.var p06.fst)
            (cCall3 "lk_pset_contains" psRaw ca cb fun p08 =>
             eq2Cmp32 .ne (Arg.var p08.fst) (Arg.imm 0) fun p09 =>
             .jnz (Arg.var p09.fst) (.jump J9.fst (Arg.imm 1, ())) (.jump J9.fst (Arg.imm 0, ())))
            (.jump J9.fst (Arg.imm 0, ()))) .nil)
    fun J8 => exclPairExpr ca cb J8.fst

private theorem eq2_fvarMvar_unpack {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {mR : Mem 64} {ca cb : BitVec 64} {ea eb : LkExpr}
    {cmpBi : Bool} (ht : lkExprTag ea = lkExprTag eb)
    (hfm : lkExprTag eb = 1#32 ∨ lkExprTag eb = 2#32)
    (ha : lkExprMemAt NatAt IntAt mR ea ca) (hb : lkExprMemAt NatAt IntAt mR eb cb) :
    ∃ (na nb : LkName) (npa npb : BitVec 64) (RA RB : Mem 64 → Prop),
      (cell64 (ca + 8#64) npa ⋆ RA) mR ∧ (cell64 (cb + 8#64) npb ⋆ RB) mR ∧
      lkNameMemAt NatAt mR na npa ∧ lkNameMemAt NatAt mR nb npb ∧
      ea.eqWith cmpBi eb = (na == nb) := by
  rcases hfm with hb1 | hb2
  · have ha1 : lkExprTag ea = 1#32 := ht.trans hb1
    cases ea <;> try (simp [lkExprTag] at ha1)
    cases eb <;> try (simp [lkExprTag] at hb1)
    rcases ha with ⟨_, _, npa, _, _, _, hmA, hna⟩; rcases hb with ⟨_, _, npb, _, _, _, hmB, hnb⟩
    exact ⟨_, _, npa, npb, _, _, pk1_0 hmA, pk1_0 hmB, hna, hnb, rfl⟩
  · have ha2 : lkExprTag ea = 2#32 := ht.trans hb2
    cases ea <;> try (simp [lkExprTag] at ha2)
    cases eb <;> try (simp [lkExprTag] at hb2)
    rcases ha with ⟨_, _, npa, _, _, _, hmA, hna⟩; rcases hb with ⟨_, _, npb, _, _, _, hmB, hnb⟩
    exact ⟨_, _, npa, npb, _, _, pk1_0 hmA, pk1_0 hmB, hna, hnb, rfl⟩

private theorem eq2_wp_dead0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Unit → Expr Val Cont rs} {entry : Tup Cont [[]] → Expr Val Cont rs}
    (he : ∀ J : Cont [], wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons body .nil) entry) m :=
  wp_join_state (ts := []) (α := Unit) (fun _ => ()) (fun _ _ => False)
    (fun _ _ _ h => False.elim h) fun J _ => he J



/-! ## 3. Pop-and-Memoize Loop & Branch WP Helpers -/

private abbrev popLoopExpr (rt psRaw cap stk top ca cb : BitVec 64) (res done : BitVec 32)
    (L : Cont [i64, i64, i64, i64, i64, i32, i32]) : Expr Val Cont [i32] :=
  .group (sig := [[i64, i64, i64, i32, i32]])
    (fun _ => .cons (fun p => j7 L cap stk p.fst p.snd.fst p.snd.snd.fst
      (Arg.var p.snd.snd.snd.fst) (Arg.var p.snd.snd.snd.snd.fst)) .nil)
    fun Jout => .group (sig := [[i64]])
      (fun Jlp => .cons (fun p => eq2Cmp32 .ne (Arg.imm 1) (Arg.imm 0) fun p1 =>
        .jnz (Arg.var p1.fst)
          (eq2Cmp64 .eq (Arg.var p.fst) (Arg.imm 0) fun p2 =>
           .jnz (Arg.var p2.fst)
             (.jump Jout.fst (Arg.var p.fst, Arg.var ca, Arg.var cb, Arg.imm 1, Arg.imm 1, ()))
             (eq2Op2 (.sub i64) (Arg.var p.fst) (Arg.imm 1) fun p3 =>
              eq2Op2 (.mul i64) (Arg.var p3.fst) (Arg.imm 3) fun p4 =>
              eq2Op2 (.mul i64) (Arg.var p4.fst) (Arg.imm 8) fun p5 =>
              eq2Op2 (.add i64) (Arg.var stk) (Arg.var p5.fst) fun p6 =>
              .load (t := i64) (Arg.var p6.fst) fun ld0 =>
              eq2Op2 (.add i64) (Arg.var p4.fst) (Arg.imm 1) fun p7 =>
              eq2Op2 (.mul i64) (Arg.var p7.fst) (Arg.imm 8) fun p8 =>
              eq2Op2 (.add i64) (Arg.var stk) (Arg.var p8.fst) fun p9 =>
              .load (t := i64) (Arg.var p9.fst) fun ld1 =>
              eq2Op2 (.add i64) (Arg.var p4.fst) (Arg.imm 2) fun p10 =>
              eq2Op2 (.mul i64) (Arg.var p10.fst) (Arg.imm 8) fun p11 =>
              eq2Op2 (.add i64) (Arg.var stk) (Arg.var p11.fst) fun p12 =>
              .load (t := i64) (Arg.var p12.fst) fun ld2 =>
              eq2Cmp64 .eq (Arg.var ld2) (Arg.imm 1) fun p13 =>
              .jnz (Arg.var p13.fst)
                (cCall4 "lk_pset_insert" rt psRaw ld0 ld1 fun pr =>
                 eq2Cmp32 .eq (Arg.var pr.fst) (Arg.imm 2) fun pc =>
                 .jnz (Arg.var pc.fst)
                   (.jump Jout.fst (Arg.var p3.fst, Arg.var ca, Arg.var cb, Arg.imm 2, Arg.imm 1,
                     ()))
                   (.jump Jlp.fst (Arg.var p3.fst, ())))
                (.jump Jout.fst (Arg.var p3.fst, Arg.var ld0, Arg.var ld1, Arg.var res,
                  Arg.var done, ()))))
          (.jump Jout.fst (Arg.var p.fst, Arg.var ca, Arg.var cb, Arg.var res, Arg.var done, ())))
        .nil)
      fun Jlp => .jump Jlp.fst (Arg.var top, ())

private theorem lkExprEqCore_popLoop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec)
    {rt psRaw cap stk top0 ca cb : BitVec 64} {res done : BitVec 32} {cmpBi target : Bool}
    {M : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {F : Mem 64 → Prop}
    {regs0 regsInit : List RegionEntry} {live0 : AllocMap} {psCap stkCap wBound : Nat}
    {pbInit : EqPsetBuf psRaw psCap} {stInit : List LkEqItem} {tailInit : List UInt8}
    {curA0 curB0 : LkExpr} {mR m0 : Mem 64} {L : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hCtx : EqHeapCtx M H addrs F mR) (hd0 : done = 0#32)
    (hwf0 : EqStkWf regs0 regsInit live0 psRaw cap stk top0 psCap stkCap pbInit stInit tailInit)
    (hpset0 : PsetEqInvH cmpBi H pbInit)
    (hstMem0 : EqStackLive H stInit)
    (hmarks0 : LkEqMarksOk cmpBi true stInit) (hpairs0 : lkEqPairsOk cmpBi stInit = target)
    (hwLt : lkEqStackWeight stInit + 1 < wBound)
    (hm0 : eqStkMem rt psRaw stk regsInit live0 psCap stkCap pbInit
      (bytes64 (lkTriWords stInit) ++ tailInit) mR m0)
    (hL : ∀ (s : EqLoopSt psRaw psCap) (m' : Mem 64),
      EqLoopMeas s < wBound →
      EqLoopInvH rt psRaw cmpBi target H regs0 live0 psCap mR s m' →
      L (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, ()) m') :
    wp Γ Q X (popLoopExpr rt psRaw cap stk top0 ca cb res done L) m0 := by
  dsimp only [popLoopExpr]
  refine wp_join_state (ts := [i64, i64, i64, i32, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
      LkExpr × LkExpr × List LkEqItem × List RegionEntry × EqPsetBuf psRaw psCap × List UInt8)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
    (fun s m' =>
      let (t, na, nb, r, dn, ea, eb, st, regs, pb, tl) := s
      let stL : EqLoopSt psRaw psCap :=
        (cap, stk, t, na, nb, r, dn, ea, eb, st, regs, stkCap, pb, tl)
      EqLoopMeas stL < wBound ∧
      EqLoopInvH rt psRaw cmpBi target H regs0 live0 psCap mR stL m')
    ?_ fun Jout hJout => ?_
  · rintro _ ⟨t, na, nb, r, dn, ea, eb, st, regs, pb, tl⟩ m' ⟨hmLt, hinv⟩
    exact hL (cap, stk, t, na, nb, r, dn, ea, eb, st, regs, stkCap, pb, tl) m' hmLt hinv
  · let PopS := BitVec 64 × List LkEqItem × List RegionEntry × EqPsetBuf psRaw psCap × List UInt8
    refine wp_while_record_mem (ts := [i64]) (α := PopS)
      (fun s => (s.1, ())) (fun s => s.2.1.length)
      (fun s m' =>
        let (t, st, regs, pb, tl) := s
        EqStkWf regs0 regs live0 psRaw cap stk t psCap stkCap pb st tl ∧
        PsetEqInvH cmpBi H pb ∧ EqStackLive H st ∧
        LkEqMarksOk cmpBi true st ∧ lkEqPairsOk cmpBi st = target ∧
        lkEqStackWeight st + 1 < wBound ∧
        eqStkMem rt psRaw stk regs live0 psCap stkCap pb (bytes64 (lkTriWords st) ++ tl) mR m')
      (fun _ hJ => hJ (top0, stInit, regsInit, pbInit, tailInit) m0
        ⟨hwf0, hpset0, hstMem0, hmarks0, hpairs0, hwLt, hm0⟩) ?_
    rintro _ ⟨t, st, regs, pb, tl⟩ m1 ⟨hwf, hpset, hstMem, hmarks, hpairs, hwl, hm1⟩ ih
    simp only [Blocks.get]; wp_cmp; refine eq2_cmp_t (by decide) ?_; wp_cmp
    by_cases ht0 : t = 0#64
    · subst ht0; refine eq2_cmp_t rfl ?_
      have hstNil : st = [] := List.eq_nil_of_length_eq_zero hwf.stLen
      have htgT : target = true := by rw [← hpairs, hstNil]; rfl
      refine hJout (0#64, ca, cb, 1#32, 1#32, curA0, curB0, st, regs, pb,
        bytes64 (lkTriWords st) ++ tl) m1 ⟨by simp [EqLoopMeas]; omega, ?_⟩
      dsimp only [EqLoopInvH]; rw [ite_eq_right (by decide)]
      exact ⟨hwf.toBrk (Or.inl (by rw [htgT]; rfl)), hm1⟩
    · refine eq2_cmp_f (beq_false_of_ne ht0) ?_
      have htopLt : t.toNat < 2 ^ 59 := by have := hwf.topLe; have := hwf.capLe; omega
      let G := MultiHeapInv rt regs (eqStkLive live0 psRaw psCap stk stkCap pb) ⋆ pb.mem ⋆ Eq mR
      obtain ⟨stI, xLast, hstEq, htSub, ha0, ha1, ha2, htot', hc0, hc1, hc2, hpopMem⟩ :=
        lkTriBufPopPrep (G := G) ht0 hwf.stLen htopLt hwf.totLen hwf.stkFit
          (by unfold eqStkMem at hm1; dsimp only [G]; fperm hm1)
      let tl' := Int.toBytes 8 xLast.w0.toInt ++ Int.toBytes 8 xLast.w1.toInt ++
        Int.toBytes 8 xLast.w2.toInt ++ tl
      have htSub' : (t - 1#64).toNat = stI.length := htSub
      have hwf' : EqStkWf regs0 regs live0 psRaw cap stk (t - 1#64) psCap stkCap pb stI tl' :=
        ⟨hwf.geom, hwf.stk0, hwf.nePS, hwf.liveStk, hwf.pbWf, htSub'.symm,
         by rw [htSub']; have := hwf.stLen; have := hwf.topLe; subst hstEq; simp at *; omega,
         hwf.capPos, hwf.capLe, hwf.stkCapLe, htot', hwf.stkFit⟩
      have hstMemI : EqStackLive H stI :=
        fun y hy => hstMem y (by rw [hstEq]; exact List.mem_append_left _ hy)
      have hpopM : eqStkMem rt psRaw stk regs live0 psCap stkCap pb
          (bytes64 (lkTriWords stI) ++ tl') mR m1 := by
        unfold eqStkMem; dsimp only [G] at hpopMem; fperm hpopMem
      rw [wp]; dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val]
      wp_ld3; refine load_cell64_step _ hc0 ha0 ?_
      wp_ld3; refine load_cell64_step _ hc1 ha1 ?_
      wp_ld3; refine load_cell64_step _ hc2 ha2 ?_; wp_cmp
      cases xLast with
      | mark pa pb' ma mb =>
        dsimp only [LkEqItem.w0, LkEqItem.w1, LkEqItem.w2]
        refine eq2_cmp_t rfl ?_
        obtain ⟨heqM, hmarksI, hpairsI, hwtLt⟩ :=
          lkEqStack_pop_mark (target := target) (hstEq ▸ hmarks) (hstEq ▸ hpairs)
        rw [← hstEq] at hwtLt
        have hmemM := hstMem (.mark pa pb' ma mb) (by rw [hstEq]; simp)
        apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
        refine eqPset_insert_step (R := bytes stk (bytes64 (lkTriWords stI) ++ tl') ⋆ Eq mR)
          hwf'.pbWf (by unfold eqStkMem at hpopM; fperm hpopM)
          fun r regs' pbN m2 hgeom' hpbWf' hm2 hr => ?_
        have hwfN := hwf'.withPset hgeom' hpbWf'
        have hm2' : eqStkMem rt psRaw stk regs' live0 psCap stkCap pbN
            (bytes64 (lkTriWords stI) ++ tl') mR m2 := by unfold eqStkMem; fperm hm2
        wp_cmp
        rcases hr with rfl | ⟨rfl, _, hhas⟩ | ⟨rfl, hhas⟩
        · refine eq2_cmp_t rfl ?_
          refine hJout (t - 1#64, ca, cb, 2#32, 1#32, curA0, curB0, stI, regs', pbN,
            bytes64 (lkTriWords stI) ++ tl') m2 ⟨by simp [EqLoopMeas]; omega, ?_⟩
          dsimp only [EqLoopInvH]; rw [ite_eq_right (by decide)]
          exact ⟨hwfN.toBrk (Or.inr rfl), hm2'⟩
        · refine eq2_cmp_f (by decide) ?_
          have hpsetN : PsetEqInvH cmpBi H pbN :=
            psetEqInvH_insert hCtx.wfH hpset hmemM.1 hmemM.2 heqM
              fun x y hxy => Or.inr ((hhas x y).mp hxy)
          exact ih (t - 1#64, stI, regs', pbN, tl') m2 (by subst hstEq; simp)
            ⟨hwfN, hpsetN, hstMemI, hmarksI, hpairsI, by omega, hm2'⟩
        · refine eq2_cmp_f (by decide) ?_
          have hpsetN : PsetEqInvH cmpBi H pbN :=
            psetEqInvH_insert hCtx.wfH hpset hmemM.1 hmemM.2 heqM fun x y hxy => (hhas x y).mp hxy
          exact ih (t - 1#64, stI, regs', pbN, tl') m2 (by subst hstEq; simp)
            ⟨hwfN, hpsetN, hstMemI, hmarksI, hpairsI, by omega, hm2'⟩
      | pair pa pb' ea eb =>
        dsimp only [LkEqItem.w0, LkEqItem.w1, LkEqItem.w2]
        refine eq2_cmp_f (by simp) ?_
        obtain ⟨hmarksI, hpairsI, hwtEq⟩ :=
          lkEqStack_pop_pair (target := target) (hstEq ▸ hmarks) (hstEq ▸ hpairs)
        rw [← hstEq] at hwtEq
        have hmemP := hstMem (.pair pa pb' ea eb) (by rw [hstEq]; simp)
        refine hJout (t - 1#64, pa, pb', res, done, ea, eb, stI, regs, pb, tl') m1
          ⟨by simp [EqLoopMeas, hd0]; omega, ?_⟩
        dsimp only [EqLoopInvH]; rw [ite_eq_left hd0]
        exact ⟨hwf', hpset, hmemP.1, hmemP.2, hstMemI, hmarksI, hpairsI, hpopM⟩

private theorem lkExprEqCore_const_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hLLEq : Γ.Has "lk_level_list_eq" lkLevelListEqSpec)
    (hIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec)
    {rt pool psRaw cap stk top ca cb : BitVec 64} {res done memo : BitVec 32} {cmpBi target : Bool}
    {M : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {F : Mem 64 → Prop}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {na nb : LkName} {usa usb : List LkLevel} {mR m : Mem 64}
    {B Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hCtx : EqHeapCtx M H addrs F mR)
    (hAct : EqActiveH rt psRaw cmpBi target H regs0 live0 psCap mR
      cap stk top ca cb (.const na usa) (.const nb usb) st regs stkCap pb tail m)
    (hB : ∀ r regs' pb' m', EqBrkInv regs0 live0 psRaw psCap target stk r regs' stkCap pb'
        (bytes64 (lkTriWords st) ++ tail) →
      eqStkMem rt psRaw stk regs' live0 psCap stkCap pb' (bytes64 (lkTriWords st) ++ tail) mR m' →
      B (cap, stk, top, ca, cb, r, 1#32, ()) m')
    (hPop : ∀ regs' pb' m',
      EqActiveH rt psRaw cmpBi target H regs0 live0 psCap mR
        cap stk top ca cb (.const na usa) (.const nb usb) st regs' stkCap pb' tail m' →
      (LkExpr.const na usa).eqWith cmpBi (.const nb usb) = true →
      Jpop (cap, stk, top, ca, cb, res, done, ()) m') :
    wp Γ Q X (constExpr rt pool psRaw cap stk top ca cb res done memo B Jpop) m := by
  rcases hCtx.toMem hAct.liveA with ⟨_, _, npa, uspa, _, _, _, hmA, hna, husa⟩
  rcases hCtx.toMem hAct.liveB with ⟨_, _, npb, uspb, _, _, _, hmB, hnb, husb⟩
  dsimp only [constExpr, cGet, cCall3, cCall4, j7]
  refine eq2_wpGet hGet (by bv_omega) (pk2_0 hmA) (eqStkMem_R hAct.mem) ?_
  refine eq2_wpGet hGet (by bv_omega) (pk2_0 hmB) (eqStkMem_R hAct.mem) ?_
  refine eq2_wpNEq hNEq (eqStkMem_R hAct.mem) hCtx.natCompat hna hnb ?_; wp_cmp
  by_cases hnm : na == nb
  · rw [ite_eq_left hnm]; refine eq2_cmp_f (by decide) ?_
    refine eq2_wpGet hGet (by bv_omega) (pk2_1 hmA) (eqStkMem_R hAct.mem) ?_
    refine eq2_wpGet hGet (by bv_omega) (pk2_1 hmB) (eqStkMem_R hAct.mem) ?_
    refine eq2_wpLevelListEq hLLEq (F := bytes stk (bytes64 (lkTriWords st) ++ tail) ⋆ pb.mem)
      (by have hm := hAct.mem; unfold eqStkMem at hm; fperm hm) hCtx.natCompat husa husb
      fun rL regs1 m1 hgeom1 hm1 hrL => ?_
    have hwf1 := hAct.wf.withGeom hgeom1
    have hm1' : eqStkMem rt psRaw stk regs1 live0 psCap stkCap pb
        (bytes64 (lkTriWords st) ++ tail) mR m1 := by unfold eqStkMem; fperm hm1
    wp_cmp
    rcases hrL with rfl | rfl
    · by_cases hus : usa == usb
      · rw [ite_eq_left hus]; refine eq2_cmp_f (by decide) ?_
        have hEqT : (LkExpr.const na usa).eqWith cmpBi (.const nb usb) = true := by
          simp [LkExpr.eqWith, hnm, hus]
        refine wp_join_state (ts := [i32, i32])
          (α := List RegionEntry × EqPsetBuf psRaw psCap) (fun _ => (res, done, ()))
          (fun s m' => EqActiveH rt psRaw cmpBi target H regs0 live0 psCap mR
            cap stk top ca cb (.const na usa) (.const nb usb) st s.1 stkCap s.2 tail m')
          (fun _ s m' ha => hPop s.1 s.2 m' ha hEqT) fun Jm hJm => ?_
        wp_cmp
        by_cases hmemo : memo = 0#32
        · subst hmemo; refine eq2_cmp_f (by decide) (hJm (regs1, pb) m1
            ⟨hwf1, hAct.psetOk, hAct.liveA, hAct.liveB, hAct.stLive, hAct.marksOk, hAct.pairsEq,
              hm1'⟩)
        · refine eq2_cmp_t (bne_iff_ne.mpr hmemo) ?_
          apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
          refine eqPset_insert_step (R := bytes stk (bytes64 (lkTriWords st) ++ tail) ⋆ Eq mR)
            hwf1.pbWf (by unfold eqStkMem at hm1'; fperm hm1')
            fun rI regs2 pb2 m2 hgeom2 hpbWf2 hm2 hrI => ?_
          have hwf2 := hwf1.withPset hgeom2 hpbWf2
          have hm2' : eqStkMem rt psRaw stk regs2 live0 psCap stkCap pb2
              (bytes64 (lkTriWords st) ++ tail) mR m2 := by unfold eqStkMem; fperm hm2
          wp_cmp
          rcases hrI with rfl | ⟨rfl, _, hhas⟩ | ⟨rfl, hhas⟩
          · exact eq2_cmp_t rfl (hB 2#32 regs2 pb2 m2 (hwf2.toBrk (Or.inr rfl)) hm2')
          · exact eq2_cmp_f (by decide) (hJm (regs2, pb2) m2
              ⟨hwf2, psetEqInvH_insert hCtx.wfH hAct.psetOk hAct.liveA hAct.liveB hEqT
                (fun x y hxy => Or.inr ((hhas x y).mp hxy)),
               hAct.liveA, hAct.liveB, hAct.stLive, hAct.marksOk, hAct.pairsEq, hm2'⟩)
          · exact eq2_cmp_f (by decide) (hJm (regs2, pb2) m2
              ⟨hwf2, psetEqInvH_insert hCtx.wfH hAct.psetOk hAct.liveA hAct.liveB hEqT
                (fun x y hxy => (hhas x y).mp hxy),
               hAct.liveA, hAct.liveB, hAct.stLive, hAct.marksOk, hAct.pairsEq, hm2'⟩)
      · rw [ite_eq_right hus]; refine eq2_cmp_t (by decide) ?_
        have hAct1 : EqActiveH rt psRaw cmpBi target H regs0 live0 psCap mR
            cap stk top ca cb (.const na usa) (.const nb usb) st regs1 stkCap pb tail m1 :=
          ⟨hwf1, hAct.psetOk, hAct.liveA, hAct.liveB, hAct.stLive, hAct.marksOk, hAct.pairsEq, hm1'⟩
        exact hB 0#32 regs1 pb m1 (hAct1.toBrkFalse (by simp [LkExpr.eqWith, hus])) hm1'
    · exact eq2_cmp_t (by decide) (hB 2#32 regs1 pb m1 (hwf1.toBrk (Or.inr rfl)) hm1')
  · rw [ite_eq_right hnm]; refine eq2_cmp_t rfl ?_
    exact hB 0#32 regs pb m (hAct.toBrkFalse (by simp [LkExpr.eqWith, hnm])) hAct.mem

private theorem lkExprEqCore_appSpine_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec)
    (hCont : Γ.Has "lk_pset_contains" lkPsetContainsSpec)
    {rt psRaw cap0 stk0 top0 ca0 cb0 : BitVec 64} {res0 done0 memo0 : BitVec 32}
    {cmpBi target : Bool} {M : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)}
    {F : Mem 64 → Prop} {regs0 regsInit : List RegionEntry} {live0 : AllocMap}
    {psCap stkCap0 : Nat} {pb : EqPsetBuf psRaw psCap} {st0 : List LkEqItem} {tail0 : List UInt8}
    {fa0 aa0 fb0 ab0 : LkExpr} {mR m0 : Mem 64}
    {B L Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hCtx : EqHeapCtx M H addrs F mR) (hd0 : done0 = 0#32)
    (hAct0 : EqActiveH rt psRaw cmpBi target H regs0 live0 psCap mR
      cap0 stk0 top0 ca0 cb0 (.app fa0 aa0) (.app fb0 ab0) st0 regsInit stkCap0 pb tail0 m0)
    (hB : ∀ cap stk top ca cb r regs stkCap bs m',
      EqBrkInv regs0 live0 psRaw psCap target stk r regs stkCap pb bs →
      eqStkMem rt psRaw stk regs live0 psCap stkCap pb bs mR m' →
      B (cap, stk, top, ca, cb, r, 1#32, ()) m')
    (hL : ∀ cap stk top ca cb curA curB st regs stkCap tail m',
      lkExprSize curA + lkExprSize curB + lkEqStackWeight st <
        lkExprSize (.app fa0 aa0) + lkExprSize (.app fb0 ab0) + lkEqStackWeight st0 →
      EqActiveH rt psRaw cmpBi target H regs0 live0 psCap mR
        cap stk top ca cb curA curB st regs stkCap pb tail m' →
      L (cap, stk, top, ca, cb, res0, done0, ()) m')
    (hPop : ∀ cap stk top ca cb curA curB st regs stkCap tail m',
      lkEqStackWeight st + 1 <
        lkExprSize (.app fa0 aa0) + lkExprSize (.app fb0 ab0) + lkEqStackWeight st0 + 1 →
      EqActiveH rt psRaw cmpBi target H regs0 live0 psCap mR
        cap stk top ca cb curA curB st regs stkCap pb tail m' →
      curA.eqWith cmpBi curB = true →
      Jpop (cap, stk, top, ca, cb, res0, done0, ()) m') :
    wp Γ Q X (appSpineExpr rt psRaw cap0 stk0 top0 ca0 cb0 res0 done0 memo0 B L Jpop) m0 := by
  let w0 := lkExprSize (.app fa0 aa0) + lkExprSize (.app fb0 ab0) + lkEqStackWeight st0
  let OutS := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
    BitVec 32 × BitVec 32 × LkExpr × LkExpr × List LkEqItem × List RegionEntry × Nat × List UInt8
  dsimp only [appSpineExpr, optMarkAddExpr, exclPairExpr, j7]
  refine wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32, i32, i32]) (α := OutS)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
      s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1, ()))
    (fun s m' =>
      let (cap, stk, top, ca, cb, r, dn, sd, _cm, curA, curB, st, regs, stkCap, tl) := s
      if dn ≠ 0#32 then
        dn = 1#32 ∧ EqBrkInv regs0 live0 psRaw psCap target stk r regs stkCap pb tl ∧
        eqStkMem rt psRaw stk regs live0 psCap stkCap pb tl mR m'
      else
        r = res0 ∧ dn = done0 ∧
        lkExprSize curA + lkExprSize curB + lkEqStackWeight st < w0 ∧
        (sd = 2#32 ∨ (sd = 1#32 ∧ curA.eqWith cmpBi curB = true)) ∧
        EqActiveH rt psRaw cmpBi target H regs0 live0 psCap mR
          cap stk top ca cb curA curB st regs stkCap pb tl m') ?_ fun Jout hJout => ?_
  · rintro _ ⟨cap, stk, top, ca, cb, r, dn, sd, cm, curA, curB, st, regs, stkCap, tl⟩ m' hO
    simp only [Blocks.get] at hO ⊢; wp_cmp
    by_cases hdn : dn = 0#32
    · subst hdn; rw [ite_eq_right (fun h => h rfl)] at hO
      rcases hO with ⟨rfl, hdn0, hlt, hsd, hAct⟩; rw [← hdn0] at hL hPop
      refine eq2_cmp_f (by decide) ?_; wp_cmp
      rcases hsd with rfl | ⟨rfl, hEq⟩
      · exact eq2_cmp_t rfl (hL cap stk top ca cb curA curB st regs stkCap tl m' hlt hAct)
      · refine eq2_cmp_f (by decide) (hPop cap stk top ca cb curA curB st regs stkCap tl m' ?_
          hAct hEq)
        have := lkExprSize_pos curA; have := lkExprSize_pos curB; omega
    · rw [ite_eq_left hdn] at hO; rcases hO with ⟨rfl, hbrk, hm'⟩
      exact eq2_cmp_t (by decide) (hB cap stk top ca cb r regs stkCap tl m' hbrk hm')
  · let SpS := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
      LkExpr × LkExpr × List LkEqItem × List RegionEntry × Nat × List UInt8
    refine wp_while_record_mem (ts := [i64, i64, i64, i64, i64, i32, i32]) (α := SpS)
      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, ()))
      (fun s => if s.2.2.2.2.2.1 ≠ 0#32 then 0 else lkExprSize s.2.2.2.2.2.2.2.1 + 1)
      (fun s m' =>
        let (cap, stk, top, ca, cb, sd, _cm, curA, curB, st, regs, stkCap, tl) := s
        EqActiveH rt psRaw cmpBi target H regs0 live0 psCap mR
          cap stk top ca cb curA curB st regs stkCap pb tl m' ∧
        ((sd = 0#32 ∧ (∃ fa aa fb ab, curA = .app fa aa ∧ curB = .app fb ab) ∧
          lkExprSize curA + lkExprSize curB + lkEqStackWeight st ≤ w0) ∨
         ((sd = 2#32 ∨ (sd = 1#32 ∧ curA.eqWith cmpBi curB = true)) ∧
          lkExprSize curA + lkExprSize curB + lkEqStackWeight st < w0)))
      (fun _ hJ => hJ (cap0, stk0, top0, ca0, cb0, 0#32, memo0, .app fa0 aa0, .app fb0 ab0, st0,
        regsInit, stkCap0, tail0) m0
        ⟨hAct0, Or.inl ⟨rfl, ⟨fa0, aa0, fb0, ab0, rfl, rfl⟩, Nat.le_refl _⟩⟩) ?_
    rintro _ ⟨cap, stk, top, ca, cb, sd, cm, curA, curB, st, regs, stkCap, tl⟩ m1 ⟨hAct, hSt⟩ ih
    simp only [Blocks.get]; wp_cmp
    rcases hSt with ⟨rfl, ⟨fa, aa, fb, ab, rfl, rfl⟩, hwLe⟩ | ⟨hsd, hwLt⟩
    · refine eq2_cmp_t rfl ?_
      obtain ⟨_, fpa, apa, _, _, _, hmA, hfa, haa⟩ := hCtx.unpack_app hAct.liveA
      obtain ⟨_, fpb, apb, _, _, _, hmB, hfb, hab⟩ := hCtx.unpack_app hAct.liveB
      refine wp_join_state (ts := [i64, i64, i32, i32])
        (α := BitVec 64 × BitVec 64 × List RegionEntry × Nat × List UInt8)
        (fun s => (s.1, s.2.1, res0, done0, ()))
        (fun s m2 =>
          let (cap', stk', regs', stkCap', tl') := s
          EqStkWf regs0 regs' live0 psRaw cap' stk' top psCap stkCap' pb st tl' ∧
          top.toNat + 2 ≤ cap'.toNat ∧
          eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
            (bytes64 (lkTriWords st) ++ tl') mR m2) ?_ fun Jg hJg => ?_
      · rintro _ ⟨cap', stk', regs', stkCap', tl'⟩ m2 ⟨hwf2, htop2, hm2⟩
        refine wp_join_state (ts := [i64]) (α := BitVec 64 × List LkEqItem × List UInt8)
          (fun s => (s.1, ()))
          (fun s m3 =>
            let (topM, stM, tlM) := s
            EqStkWf regs0 regs' live0 psRaw cap' stk' topM psCap stkCap' pb stM tlM ∧
            topM.toNat + 1 ≤ cap'.toNat ∧
            stM = st ++ (if cm != 0#32 then [.mark ca cb (.app fa aa) (.app fb ab)] else []) ∧
            eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
              (bytes64 (lkTriWords stM) ++ tlM) mR m3) ?_ fun Jm hJm => ?_
        · rintro _ ⟨topM, stM, tlM⟩ m3 ⟨hwfM, htop1, hstM, hm3⟩
          have htopLt : topM.toNat < 2 ^ 59 := by have := hwfM.capLe; omega
          have htl24 : 24 ≤ tlM.length := by
            have := hwfM.totLen; have := hwfM.stLen; have := hwfM.stkCapLe; omega
          refine lkTriBufPushPairGetStep (ea := aa) (eb := ab) hGet (by bv_omega) (by bv_omega)
            (pk2_1 hmA) (pk2_1 hmB) hwfM.stLen htopLt htl24 hwfM.totLen hwfM.stkFit hm3
            fun m4 hm4 => ?_
          let stN := stM ++ [.pair apa apb aa ab]
          have hwfN := hwfM.push1 (.pair apa apb aa ab) htop1
          have hstMemN : EqStackLive H stN := by
            dsimp only [stN]; rw [hstM]
            exact eqStackLive_push hAct.stLive hAct.liveA hAct.liveB
              (fun _ h => by simp at h; subst h; exact ⟨haa, hab⟩)
          obtain ⟨hmarksN, hpairsN⟩ := lkEqStack_push_step (cm != 0#32) hAct.marksOk hAct.pairsEq
            (nextA := fa) (nextB := fb) (children := [.pair apa apb aa ab])
            (by simp [LkExpr.eqWith, lkEqPairsOk]) (by intro x hx; simp at hx; subst hx; trivial)
          have hActN : EqActiveH rt psRaw cmpBi target H regs0 live0 psCap mR
              cap' stk' (topM + 1#64) fpa fpb fa fb stN regs' stkCap' pb (tlM.drop 24) m4 :=
            ⟨hwfN, hAct.psetOk, hfa, hfb, hstMemN,
             by dsimp only [stN]; rw [hstM]; exact hmarksN,
             by dsimp only [stN]; rw [hstM]; exact hpairsN, hm4⟩
          have hwDrop : lkExprSize fa + lkExprSize fb + lkEqStackWeight stN < w0 := by
            have : lkEqStackWeight (if cm != 0#32 then [.mark ca cb (.app fa aa) (.app fb ab)]
                else []) ≤ 1 := by
              cases (cm != 0#32) <;> simp [lkEqStackWeight, lkEqItemWeight]
            dsimp only [stN]; rw [hstM, lkEqStackWeight_append, lkEqStackWeight_append]
            simp only [lkEqStackWeight, lkEqItemWeight, lkExprSize] at hwLe ⊢; omega
          have hmDec : lkExprSize fa + 1 < lkExprSize (.app fa aa) + 1 := by
            simp only [lkExprSize]; have := lkExprSize_pos aa; omega
          dsimp only [cGet]
          refine eq2_wpGet hGet (by bv_omega) (pk2_0 hmA) (eqStkMem_R hm4) ?_
          refine eq2_wpGet hGet (by bv_omega) (pk2_0 hmB) (eqStkMem_R hm4) ?_
          refine wp_join_state (ts := [i32, i32, i32, i32]) (α := BitVec 32 × BitVec 32)
            (fun s => (res0, done0, s.1, s.2, ()))
            (fun s m' => m' = m4 ∧
              ((s.1 = 0#32 ∧ ∃ f1 a1 f2 a2, fa = .app f1 a1 ∧ fb = .app f2 a2) ∨
               s.1 = 2#32 ∨ (s.1 = 1#32 ∧ fa.eqWith cmpBi fb = true))) ?_ fun Jnext hJnext => ?_
          · rintro _ ⟨sd', cm'⟩ m4' ⟨hm4', hs'⟩; subst m4'
            rcases hs' with ⟨rfl, happs⟩ | rfl | ⟨rfl, hEq⟩
            · exact ih (cap', stk', topM + 1#64, fpa, fpb, 0#32, cm', fa, fb, stN, regs', stkCap',
                tlM.drop 24) m4 (by simp; omega) ⟨hActN, Or.inl ⟨rfl, happs, by omega⟩⟩
            · exact ih (cap', stk', topM + 1#64, fpa, fpb, 2#32, cm', fa, fb, stN, regs', stkCap',
                tlM.drop 24) m4 (by simp) ⟨hActN, Or.inr ⟨Or.inl rfl, hwDrop⟩⟩
            · exact ih (cap', stk', topM + 1#64, fpa, fpb, 1#32, cm', fa, fb, stN, regs', stkCap',
                tlM.drop 24) m4 (by simp) ⟨hActN, Or.inr ⟨Or.inr ⟨rfl, hEq⟩, hwDrop⟩⟩
          · wp_cmp
            by_cases hfptr : fpa = fpb
            · subst hfptr; refine eq2_cmp_t (by simp) ?_
              have hfeq : fa = fb := liveExprIn_func hCtx.wfH hfa hfb
              exact hJnext (1#32, cm) m4 ⟨rfl, Or.inr (Or.inr ⟨rfl,
                by rw [hfeq]; exact lkExpr_eqWith_refl cmpBi fb⟩)⟩
            · refine eq2_cmp_f (beq_false_of_ne hfptr) ?_
              dsimp only [cCall1]
              refine eq2_wpHash hHash (eqStkMem_R hm4) (hCtx.toMem hfa) ?_
              refine eq2_wpHash hHash (eqStkMem_R hm4) (hCtx.toMem hfb) ?_; wp_cmp
              by_cases hh : lkDataHash fa.data = lkDataHash fb.data
              · rw [hh]; refine eq2_cmp_f (by simp) ?_
                refine eq2_wpTag hTag (eqStkMem_R hm4) (hCtx.toMem hfa) ?_
                refine eq2_wpTag hTag (eqStkMem_R hm4) (hCtx.toMem hfb) ?_; wp_cmp
                by_cases ht : lkExprTag fa = lkExprTag fb
                · rw [ht]; refine eq2_cmp_f (by simp) ?_
                  refine wp_join_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
                    (fun s => (s.1, s.2, ()))
                    (fun s m' => m' = m4 ∧
                      ((s.1 = 0#32 ∧ ∃ f1 a1 f2 a2, fa = .app f1 a1 ∧ fb = .app f2 a2) ∨
                       s.1 = 2#32 ∨ (s.1 = 1#32 ∧ fa.eqWith cmpBi fb = true)))
                    (fun _ s m' h => hJnext s m' h) fun Jtag hJtag => ?_
                  wp_cmp
                  by_cases ht5 : lkExprTag fb = 5#32
                  · rw [ht5]; refine eq2_cmp_f (by decide) ?_
                    have hfa5 : lkExprTag fa = 5#32 := ht.trans ht5
                    have happs : ∃ f1 a1 f2 a2, fa = .app f1 a1 ∧ fb = .app f2 a2 := by
                      cases fa <;> try simp [lkExprTag] at hfa5
                      cases fb <;> try simp [lkExprTag] at ht5
                      exact ⟨_, _, _, _, rfl, rfl⟩
                    refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun s => (s, ()))
                      (fun _ m' => m' = m4) ?_ fun Jcm hJcm => ?_
                    · rintro _ cm' m4' hm4'; subst m4'
                      refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun s => (s, ()))
                        (fun s m' => m' = m4 ∧ (s = 0#32 ∨ (s = 1#32 ∧ fa.eqWith cmpBi fb = true)))
                        ?_ fun Jsd hJsd => ?_
                      · rintro _ sd' m4'' ⟨hm4'', hs⟩; subst m4''
                        rcases hs with rfl | ⟨rfl, hEq⟩
                        · exact hJtag (0#32, cm') m4 ⟨rfl, Or.inl ⟨rfl, happs⟩⟩
                        · exact hJtag (1#32, cm') m4 ⟨rfl, Or.inr (Or.inr ⟨rfl, hEq⟩)⟩
                      · wp_cmp
                        by_cases hcm0 : cm' = 0#32
                        · subst hcm0; exact eq2_cmp_f (by decide) (hJsd 0#32 m4 ⟨rfl, Or.inl rfl⟩)
                        · refine eq2_cmp_t (bne_iff_ne.mpr hcm0) ?_
                          dsimp only [cCall3]
                          apply wp_call_of_spec; apply hCont; dsimp only [vals, Arg.val]
                          refine eqPset_contains_step
                            (R := MultiHeapInv rt regs' (eqStkLive live0 psRaw psCap stk' stkCap'
                              pb) ⋆ bytes stk' (bytes64 (lkTriWords stN) ++ tlM.drop 24) ⋆ Eq mR)
                            hwfN.pbWf (by unfold eqStkMem at hm4; fperm hm4) fun rc hrc => ?_
                          wp_cmp
                          rcases hrc with rfl | ⟨rfl, hhas⟩
                          · exact eq2_cmp_f (by decide) (hJsd 0#32 m4 ⟨rfl, Or.inl rfl⟩)
                          · exact eq2_cmp_t (by decide) (hJsd 1#32 m4 ⟨rfl, Or.inr ⟨rfl,
                              hAct.psetOk fpa fpb fa fb hhas hfa hfb⟩⟩)
                    · refine eq2_wpIsExcl hExcl (eqStkMem_R hm4) (hCtx.toMem hfa)
                        fun e1 he1 => ?_; wp_cmp
                      rcases he1 with rfl | rfl
                      · refine eq2_cmp_t rfl ?_
                        refine eq2_wpIsExcl hExcl (eqStkMem_R hm4) (hCtx.toMem hfb)
                          fun e2 he2 => ?_; wp_cmp
                        rcases he2 with rfl | rfl
                        · exact eq2_cmp_t rfl (hJcm 1#32 m4 rfl)
                        · exact eq2_cmp_f (by decide) (hJcm 0#32 m4 rfl)
                      · exact eq2_cmp_f (by decide) (hJcm 0#32 m4 rfl)
                  · exact eq2_cmp_t (bne_iff_ne.mpr ht5) (hJtag (2#32, cm) m4 ⟨rfl, Or.inr
                      (Or.inl rfl)⟩)
                · refine eq2_cmp_t (bne_iff_ne.mpr ht) ?_
                  refine hJout (cap', stk', topM + 1#64, fpa, fpb, 0#32, 1#32, 0#32, cm, fa, fb,
                    stN, regs', stkCap', bytes64 (lkTriWords stN) ++ tlM.drop 24) m4 ?_
                  dsimp only; rw [ite_eq_left (by decide)]
                  exact ⟨rfl, hActN.toBrkFalse (lkExpr_eqWith_false_of_tag_ne ht), hm4⟩
              · refine eq2_cmp_t (bne_iff_ne.mpr hh) ?_
                refine hJout (cap', stk', topM + 1#64, fpa, fpb, 0#32, 1#32, 0#32, cm, fa, fb,
                  stN, regs', stkCap', bytes64 (lkTriWords stN) ++ tlM.drop 24) m4 ?_
                dsimp only; rw [ite_eq_left (by decide)]
                exact ⟨rfl, hActN.toBrkFalse (lkExpr_eqWith_false_of_hash_ne hh), hm4⟩
        · exact eq2OptPushMarkAdd_wp (ea := .app fa aa) (eb := .app fb ab) (by decide) htop2
            hwf2 hm2 fun topM stM tlM m3 hwfM htop1 hstM hm3 =>
              hJm (topM, stM, tlM) m3 ⟨hwfM, htop1, hstM, hm3⟩
      · exact lkTriBufReallocAdd hRealloc (by decide) hAct.wf hAct.mem
          (fun m' hm' => hJout (cap, stk, top, ca, cb, 2#32, 1#32, 0#32, cm, .app fa aa,
              .app fb ab, st, regs, stkCap, bytes64 (lkTriWords st) ++ tl) m' (by
            dsimp only; rw [ite_eq_left (by decide)]; exact ⟨rfl, hAct.wf.toBrk (Or.inr rfl), hm'⟩))
          fun cap' stk' regs' stkCap' tl' m2 hwf2 htop2 hm2 =>
            hJg (cap', stk', regs', stkCap', tl') m2 ⟨hwf2, htop2, hm2⟩
    · have hsd0 : sd ≠ 0#32 := by rcases hsd with rfl | ⟨rfl, _⟩ <;> decide
      refine eq2_cmp_f (beq_false_of_ne hsd0) ?_
      refine hJout (cap, stk, top, ca, cb, res0, done0, sd, cm, curA, curB, st, regs, stkCap, tl)
        m1 ?_
      dsimp only; rw [ite_eq_right (fun h => h hd0)]
      exact ⟨rfl, rfl, hwLt, hsd, hAct⟩

private theorem lkExprEqCore_lamForall_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    {rt pool psRaw cap stk top ca cb : BitVec 64} {compare_bi res done memo : BitVec 32}
    {target : Bool} {M : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {F : Mem 64 → Prop}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {curA curB : LkExpr} {mR m : Mem 64} {B L : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hCtx : EqHeapCtx M H addrs F mR)
    (hAct : EqActiveH rt psRaw (compare_bi != 0#32) target H regs0 live0 psCap mR
      cap stk top ca cb curA curB st regs stkCap pb tail m)
    (hTag : (lkExprTag curA = 6#32 ∧ lkExprTag curB = 6#32) ∨
            (lkExprTag curA = 7#32 ∧ lkExprTag curB = 7#32))
    (hB : ∀ r bs m', EqBrkInv regs0 live0 psRaw psCap target stk r regs stkCap pb bs →
      eqStkMem rt psRaw stk regs live0 psCap stkCap pb bs mR m' →
      B (cap, stk, top, ca, cb, r, 1#32, ()) m')
    (hL : ∀ cap' stk' top' na nb ea eb st' regs' stkCap' tail' m',
      lkExprSize ea + lkExprSize eb + lkEqStackWeight st' <
        lkExprSize curA + lkExprSize curB + lkEqStackWeight st →
      EqActiveH rt psRaw (compare_bi != 0#32) target H regs0 live0 psCap mR
        cap' stk' top' na nb ea eb st' regs' stkCap' pb tail' m' →
      L (cap', stk', top', na, nb, res, done, ()) m') :
    wp Γ Q X (lamForallExpr rt pool cap stk top ca cb compare_bi res done memo B L) m := by
  have hUnpack : ∃ (na nb : LkName) (ta tb ba bb : LkExpr) (bia bib : LkBinderInfo)
      (hdrA hdrB : LeanObjHdr) (npa npb tpa tpb bpa bpb : BitVec 64) (RA RB : Mem 64 → Prop),
      isTaggedScalar ca = false ∧ isTaggedScalar cb = false ∧
      (hdrA.tag = 6#8 ∨ hdrA.tag = 7#8) ∧ (hdrB.tag = 6#8 ∨ hdrB.tag = 7#8) ∧
      (LeanObjHdr.bytesRep.atPtr ca hdrA ⋆ cell64 (ca + 8#64) npa ⋆ cell64 (ca + 16#64) tpa ⋆
        cell64 (ca + 24#64) bpa ⋆ cell64 (ca + 32#64) curA.data ⋆
        cell (t := i8) (ca + 40#64) bia.toU8 ⋆ RA) mR ∧
      (LeanObjHdr.bytesRep.atPtr cb hdrB ⋆ cell64 (cb + 8#64) npb ⋆ cell64 (cb + 16#64) tpb ⋆
        cell64 (cb + 24#64) bpb ⋆ cell64 (cb + 32#64) curB.data ⋆
        cell (t := i8) (cb + 40#64) bib.toU8 ⋆ RB) mR ∧
      lkNameMemAt (LiveNatIn H) mR na npa ∧ lkNameMemAt (LiveNatIn H) mR nb npb ∧
      LiveExprIn H tpa ta ∧ LiveExprIn H tpb tb ∧
      LiveExprIn H bpa ba ∧ LiveExprIn H bpb bb ∧
      curA.eqWith (compare_bi != 0#32) curB =
        ((!(compare_bi != 0#32) || (na == nb && bia == bib)) &&
          ta.eqWith (compare_bi != 0#32) tb && ba.eqWith (compare_bi != 0#32) bb) ∧
      lkExprSize curA = lkExprSize ta + lkExprSize ba + 1 ∧
      lkExprSize curB = lkExprSize tb + lkExprSize bb + 1 := by
    rcases hTag with ⟨ha6, hb6⟩ | ⟨ha7, hb7⟩
    · cases curA <;> try simp [lkExprTag] at ha6
      cases curB <;> try simp [lkExprTag] at hb6
      obtain ⟨hnsa, hdrA, npa, tpa, bpa, RA, hta, hmA, hna, htaM, hbaM⟩ :=
        hCtx.unpack_lam hAct.liveA
      obtain ⟨hnsb, hdrB, npb, tpb, bpb, RB, htb, hmB, hnb, htbM, hbbM⟩ :=
        hCtx.unpack_lam hAct.liveB
      exact ⟨_, _, _, _, _, _, _, _, hdrA, hdrB, npa, npb, tpa, tpb, bpa, bpb, RA, RB, hnsa, hnsb,
        Or.inl hta, Or.inl htb, hmA, hmB, hna, hnb, htaM, htbM, hbaM, hbbM, rfl, rfl, rfl⟩
    · cases curA <;> try simp [lkExprTag] at ha7
      cases curB <;> try simp [lkExprTag] at hb7
      obtain ⟨hnsa, hdrA, npa, tpa, bpa, RA, hta, hmA, hna, htaM, hbaM⟩ :=
        hCtx.unpack_forallE hAct.liveA
      obtain ⟨hnsb, hdrB, npb, tpb, bpb, RB, htb, hmB, hnb, htbM, hbbM⟩ :=
        hCtx.unpack_forallE hAct.liveB
      exact ⟨_, _, _, _, _, _, _, _, hdrA, hdrB, npa, npb, tpa, tpb, bpa, bpb, RA, RB, hnsa, hnsb,
        Or.inr hta, Or.inr htb, hmA, hmB, hna, hnb, htaM, htbM, hbaM, hbbM, rfl, rfl, rfl⟩
  obtain ⟨na, nb, ta, tb, ba, bb, bia, bib, hdrA, hdrB, npa, npb, tpa, tpb, bpa, bpb, RA, RB,
    hnsa, hnsb, hta, htb, hmA, hmB, hna, hnb, htaM, htbM, hbaM, hbbM, hEqF, hszA, hszB⟩ := hUnpack
  dsimp only [lamForallExpr, optMarkAddExpr, cGet, cCall1, cCall3, j7]
  refine wp_join_state (ts := [i32, i32]) (α := Unit) (fun _ => (res, done, ()))
    (fun _ m1 => m1 = m ∧ (!(compare_bi != 0#32) || (na == nb && bia == bib)) = true)
    ?_ fun Jbi hJbi => ?_
  · rintro _ _ m1 ⟨rfl, hMeta⟩
    refine wp_join_state (ts := [i64, i64, i32, i32])
      (α := BitVec 64 × BitVec 64 × List RegionEntry × Nat × List UInt8)
      (fun s => (s.1, s.2.1, res, done, ()))
      (fun s m2 =>
        let (cap', stk', regs', stkCap', tl') := s
        EqStkWf regs0 regs' live0 psRaw cap' stk' top psCap stkCap' pb st tl' ∧
        top.toNat + 2 ≤ cap'.toNat ∧
        eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
          (bytes64 (lkTriWords st) ++ tl') mR m2) ?_ fun Jg hJg => ?_
    · rintro _ ⟨cap', stk', regs', stkCap', tl'⟩ m2 ⟨hwf2, htop2, hm2⟩
      refine wp_join_state (ts := [i64]) (α := BitVec 64 × List LkEqItem × List UInt8)
        (fun s => (s.1, ()))
        (fun s m3 =>
          let (topM, stM, tlM) := s
          EqStkWf regs0 regs' live0 psRaw cap' stk' topM psCap stkCap' pb stM tlM ∧
          topM.toNat + 1 ≤ cap'.toNat ∧
          stM = st ++ (if memo != 0#32 then [.mark ca cb curA curB] else []) ∧
          eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
            (bytes64 (lkTriWords stM) ++ tlM) mR m3) ?_ fun Jm hJm => ?_
      · rintro _ ⟨topM, stM, tlM⟩ m3 ⟨hwfM, htop1, hstM, hm3⟩
        have htopLt : topM.toNat < 2 ^ 59 := by have := hwfM.capLe; omega
        have htl24 : 24 ≤ tlM.length := by
          have := hwfM.totLen; have := hwfM.stLen; have := hwfM.stkCapLe; omega
        refine lkTriBufPushPairGetStep (ea := ba) (eb := bb) hGet (by bv_omega) (by bv_omega)
          (pkB3_2 hmA) (pkB3_2 hmB) hwfM.stLen htopLt htl24 hwfM.totLen hwfM.stkFit hm3
          fun m4 hm4 => ?_
        refine eq2_wpGet hGet (by bv_omega) (pkB3_1 hmA) (eqStkMem_R hm4) ?_
        refine eq2_wpGet hGet (by bv_omega) (pkB3_1 hmB) (eqStkMem_R hm4) ?_
        let stN := stM ++ [.pair bpa bpb ba bb]
        have hwfN := hwfM.push1 (.pair bpa bpb ba bb) htop1
        have hstMemN : EqStackLive H stN := by
          dsimp only [stN]; rw [hstM]
          exact eqStackLive_push hAct.stLive hAct.liveA hAct.liveB
            (fun _ h => by simp at h; subst h; exact ⟨hbaM, hbbM⟩)
        obtain ⟨hmarksN, hpairsN⟩ := lkEqStack_push_step (memo != 0#32) hAct.marksOk hAct.pairsEq
          (nextA := ta) (nextB := tb) (children := [.pair bpa bpb ba bb])
          (by rw [hEqF, hMeta]; simp [lkEqPairsOk]) (by intro x hx; simp at hx; subst hx; trivial)
        refine hL cap' stk' (topM + 1#64) tpa tpb ta tb stN regs' stkCap' (tlM.drop 24) m4 ?_
          ⟨hwfN, hAct.psetOk, htaM, htbM, hstMemN,
           by dsimp only [stN]; rw [hstM]; exact hmarksN,
           by dsimp only [stN]; rw [hstM]; exact hpairsN, hm4⟩
        have : lkEqStackWeight (if memo != 0#32 then [.mark ca cb curA curB] else []) ≤ 1 := by
          cases (memo != 0#32) <;> simp [lkEqStackWeight, lkEqItemWeight]
        dsimp only [stN]; rw [hstM, lkEqStackWeight_append, lkEqStackWeight_append]
        simp only [lkEqStackWeight, lkEqItemWeight]; omega
      · exact eq2OptPushMarkAdd_wp (ea := curA) (eb := curB) (by decide) htop2 hwf2 hm2
          fun tM sM lM m3 hwfM htop1 hstM hm3 => hJm (tM, sM, lM) m3 ⟨hwfM, htop1, hstM, hm3⟩
    · exact lkTriBufReallocAdd hRealloc (by decide) hAct.wf hAct.mem
        (fun m' hm' => hB 2#32 (bytes64 (lkTriWords st) ++ tail) m' (hAct.wf.toBrk (Or.inr rfl))
          hm')
        fun cap' stk' regs' stkCap' tl' m2 hwf2 htop2 hm2 =>
          hJg (cap', stk', regs', stkCap', tl') m2 ⟨hwf2, htop2, hm2⟩
  · wp_cmp
    by_cases hcbi : compare_bi = 0#32
    · subst hcbi; exact eq2_cmp_f (by decide) (hJbi () m ⟨rfl, by simp⟩)
    · refine eq2_cmp_t (bne_iff_ne.mpr hcbi) ?_
      refine eq2_wpBinderInfo hBI (eqStkMem_R hAct.mem) hnsa hta (pkB3_bi hmA) ?_
      refine eq2_wpBinderInfo hBI (eqStkMem_R hAct.mem) hnsb htb (pkB3_bi hmB) ?_; wp_cmp
      by_cases hbi : bia = bib
      · subst hbi; refine eq2_cmp_f (by simp) ?_
        refine eq2_wpGet hGet (by bv_omega) (pkB3_0 hmA) (eqStkMem_R hAct.mem) ?_
        refine eq2_wpGet hGet (by bv_omega) (pkB3_0 hmB) (eqStkMem_R hAct.mem) ?_
        refine eq2_wpNEq hNEq (eqStkMem_R hAct.mem) hCtx.natCompat hna hnb ?_; wp_cmp
        by_cases hnm : na == nb
        · rw [ite_eq_left hnm]; refine eq2_cmp_f (by decide) ?_
          exact hJbi () m ⟨rfl, by simp [hnm]⟩
        · rw [ite_eq_right hnm]; refine eq2_cmp_t rfl ?_
          exact hB 0#32 (bytes64 (lkTriWords st) ++ tail) m
            (hAct.toBrkFalse (by rw [hEqF, bne_iff_ne.mpr hcbi]; simp [hnm])) hAct.mem
      · have hbiNe : bia.toU8.setWidth 32 ≠ bib.toU8.setWidth 32 :=
          fun h => hbi ((lkBinderInfo_toU8_w32_eq_iff bia bib).mp h)
        refine eq2_cmp_t (bne_iff_ne.mpr hbiNe) ?_
        exact hB 0#32 (bytes64 (lkTriWords st) ++ tail) m
          (hAct.toBrkFalse (by rw [hEqF, bne_iff_ne.mpr hcbi, beq_false_of_ne hbi]; simp))
          hAct.mem

private theorem lkExprEqCore_letE_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hND : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec)
    {rt pool psRaw cap stk top ca cb : BitVec 64} {compare_bi res done memo : BitVec 32}
    {target : Bool} {M : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {F : Mem 64 → Prop}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {na nb : LkName} {ta tb va vb ba bb : LkExpr} {nda ndb : Bool} {mR m : Mem 64}
    {B L : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hCtx : EqHeapCtx M H addrs F mR)
    (hAct : EqActiveH rt psRaw (compare_bi != 0#32) target H regs0 live0 psCap mR
      cap stk top ca cb (.letE na ta va ba nda) (.letE nb tb vb bb ndb) st regs stkCap pb tail m)
    (hB : ∀ r bs m', EqBrkInv regs0 live0 psRaw psCap target stk r regs stkCap pb bs →
      eqStkMem rt psRaw stk regs live0 psCap stkCap pb bs mR m' →
      B (cap, stk, top, ca, cb, r, 1#32, ()) m')
    (hL : ∀ cap' stk' top' pa pb' ea eb st' regs' stkCap' tail' m',
      lkExprSize ea + lkExprSize eb + lkEqStackWeight st' <
        lkExprSize (.letE na ta va ba nda) + lkExprSize (.letE nb tb vb bb ndb) +
          lkEqStackWeight st →
      EqActiveH rt psRaw (compare_bi != 0#32) target H regs0 live0 psCap mR
        cap' stk' top' pa pb' ea eb st' regs' stkCap' pb tail' m' →
      L (cap', stk', top', pa, pb', res, done, ()) m') :
    wp Γ Q X (letEExpr rt pool cap stk top ca cb compare_bi res done memo B L) m := by
  obtain ⟨hnsa, _, npa, tpa, vpa, bpa, _, hta, hmA, hna, htaM, hvaM, hbaM⟩ :=
    hCtx.unpack_letE hAct.liveA
  obtain ⟨hnsb, _, npb, tpb, vpb, bpb, _, htb, hmB, hnb, htbM, hvbM, hbbM⟩ :=
    hCtx.unpack_letE hAct.liveB
  dsimp only [letEExpr, optMarkAddExpr, cGet, cCall1, cCall3, j7]
  refine eq2_wpLetNondep hND (eqStkMem_R hAct.mem) hnsa hta (pkB4_nd hmA) ?_
  refine eq2_wpLetNondep hND (eqStkMem_R hAct.mem) hnsb htb (pkB4_nd hmB) ?_; wp_cmp
  by_cases hnd : nda = ndb
  · subst hnd; refine eq2_cmp_f (by simp) ?_
    refine wp_join_state (ts := [i32, i32]) (α := Unit) (fun _ => (res, done, ()))
      (fun _ m1 => m1 = m ∧ (!(compare_bi != 0#32) || na == nb) = true)
      ?_ fun Jnm hJnm => ?_
    · rintro _ _ m1 ⟨hm1, hMeta⟩; subst m1
      refine wp_join_state (ts := [i64, i64, i32, i32])
        (α := BitVec 64 × BitVec 64 × List RegionEntry × Nat × List UInt8)
        (fun s => (s.1, s.2.1, res, done, ()))
        (fun s m2 =>
          let (cap', stk', regs', stkCap', tl') := s
          EqStkWf regs0 regs' live0 psRaw cap' stk' top psCap stkCap' pb st tl' ∧
          top.toNat + 3 ≤ cap'.toNat ∧
          eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
            (bytes64 (lkTriWords st) ++ tl') mR m2) ?_ fun Jg hJg => ?_
      · rintro _ ⟨cap', stk', regs', stkCap', tl'⟩ m2 ⟨hwf2, htop3, hm2⟩
        refine wp_join_state (ts := [i64]) (α := BitVec 64 × List LkEqItem × List UInt8)
          (fun s => (s.1, ()))
          (fun s m3 =>
            let (topM, stM, tlM) := s
            EqStkWf regs0 regs' live0 psRaw cap' stk' topM psCap stkCap' pb stM tlM ∧
            topM.toNat + 2 ≤ cap'.toNat ∧
            stM = st ++ (if memo != 0#32 then
              [.mark ca cb (.letE na ta va ba nda) (.letE nb tb vb bb nda)] else []) ∧
            eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
              (bytes64 (lkTriWords stM) ++ tlM) mR m3) ?_ fun Jm hJm => ?_
        · rintro _ ⟨topM, stM, tlM⟩ m3 ⟨hwfM, htop2, hstM, hm3⟩
          have htopLt1 : topM.toNat < 2 ^ 59 := by have := hwfM.capLe; omega
          have htl48 : 48 ≤ tlM.length := by
            have := hwfM.totLen; have := hwfM.stLen; have := hwfM.stkCapLe; omega
          refine lkTriBufPushPairGetStep (ea := ba) (eb := bb) hGet (by bv_omega) (by bv_omega)
            (pkB4_3 hmA) (pkB4_3 hmB) hwfM.stLen htopLt1 (by omega) hwfM.totLen hwfM.stkFit hm3
            fun m4 hm4 => ?_
          have hwf4 := hwfM.push1 (.pair bpa bpb ba bb) (by omega)
          have htopLt2 : (topM + 1#64).toNat < 2 ^ 59 := by
            have := hwf4.topLe; have := hwf4.capLe; omega
          have htl24 : 24 ≤ (tlM.drop 24).length := by rw [List.length_drop]; omega
          refine lkTriBufPushPairGetStep (ea := va) (eb := vb) hGet (by bv_omega) (by bv_omega)
            (pkB4_2 hmA) (pkB4_2 hmB) hwf4.stLen htopLt2 htl24 hwf4.totLen hwf4.stkFit hm4
            fun m5 hm5 => ?_
          refine eq2_wpGet hGet (by bv_omega) (pkB4_1 hmA) (eqStkMem_R hm5) ?_
          refine eq2_wpGet hGet (by bv_omega) (pkB4_1 hmB) (eqStkMem_R hm5) ?_
          let stN := stM ++ [.pair bpa bpb ba bb] ++ [.pair vpa vpb va vb]
          have hwfN := hwf4.push1 (.pair vpa vpb va vb)
            (by rw [bv64_add1_toNat (by have := hwfM.capLe; omega)]; omega)
          have hstEq : stN = st ++ (if memo != 0#32 then
              [.mark ca cb (.letE na ta va ba nda) (.letE nb tb vb bb nda)] else []) ++
              [.pair bpa bpb ba bb, .pair vpa vpb va vb] := by
            dsimp only [stN]; rw [hstM, List.append_assoc]; rfl
          have hstMemN : EqStackLive H stN := by
            rw [hstEq]
            exact eqStackLive_push hAct.stLive hAct.liveA hAct.liveB fun _ h => by
              simp at h; rcases h with rfl | rfl; exact ⟨hbaM, hbbM⟩; exact ⟨hvaM, hvbM⟩
          obtain ⟨hmarksN, hpairsN⟩ := lkEqStack_push_step (memo != 0#32) hAct.marksOk hAct.pairsEq
            (nextA := ta) (nextB := tb) (children := [.pair bpa bpb ba bb, .pair vpa vpb va vb])
            (by simp only [LkExpr.eqWith, beq_self_eq_true, Bool.true_and, hMeta, lkEqPairsOk,
              Bool.and_true]; cases ta.eqWith (compare_bi != 0#32) tb <;>
              cases va.eqWith (compare_bi != 0#32) vb <;>
              cases ba.eqWith (compare_bi != 0#32) bb <;> rfl)
            (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> trivial)
          refine hL cap' stk' (topM + 1#64 + 1#64) tpa tpb ta tb stN regs' stkCap'
            ((tlM.drop 24).drop 24) m5 ?_
            ⟨hwfN, hAct.psetOk, htaM, htbM, hstMemN, by rw [hstEq]; exact hmarksN,
             by rw [hstEq]; exact hpairsN, hm5⟩
          have : lkEqStackWeight (if memo != 0#32 then
              [.mark ca cb (.letE na ta va ba nda) (.letE nb tb vb bb nda)] else []) ≤ 1 := by
            cases (memo != 0#32) <;> simp [lkEqStackWeight, lkEqItemWeight]
          rw [hstEq, lkEqStackWeight_append, lkEqStackWeight_append]
          simp only [lkEqStackWeight, lkEqItemWeight, lkExprSize]; omega
        · exact eq2OptPushMarkAdd_wp (ea := .letE na ta va ba nda) (eb := .letE nb tb vb bb nda)
            (by decide) htop3 hwf2 hm2 fun topM stM tlM m3 hwfM htop2 hstM hm3 =>
              hJm (topM, stM, tlM) m3 ⟨hwfM, htop2, hstM, hm3⟩
      · exact lkTriBufReallocAdd hRealloc (by decide) hAct.wf hAct.mem
          (fun m' hm' => hB 2#32 (bytes64 (lkTriWords st) ++ tail) m' (hAct.wf.toBrk (Or.inr rfl))
            hm')
          fun cap' stk' regs' stkCap' tl' m2 hwf2 htop3 hm2 =>
            hJg (cap', stk', regs', stkCap', tl') m2 ⟨hwf2, htop3, hm2⟩
    · wp_cmp
      by_cases hcbi : compare_bi = 0#32
      · subst hcbi; exact eq2_cmp_f (by decide) (hJnm () m ⟨rfl, by simp⟩)
      · refine eq2_cmp_t (bne_iff_ne.mpr hcbi) ?_
        refine eq2_wpGet hGet (by bv_omega) (pkB4_0 hmA) (eqStkMem_R hAct.mem) ?_
        refine eq2_wpGet hGet (by bv_omega) (pkB4_0 hmB) (eqStkMem_R hAct.mem) ?_
        refine eq2_wpNEq hNEq (eqStkMem_R hAct.mem) hCtx.natCompat hna hnb ?_; wp_cmp
        by_cases hnm : na == nb
        · rw [ite_eq_left hnm]; exact eq2_cmp_f (by decide) (hJnm () m ⟨rfl, by simp [hnm]⟩)
        · rw [ite_eq_right hnm]; refine eq2_cmp_t rfl ?_
          exact hB 0#32 (bytes64 (lkTriWords st) ++ tail) m
            (hAct.toBrkFalse (by simp [LkExpr.eqWith, bne_iff_ne.mpr hcbi, hnm])) hAct.mem
  · have hndNe : (if nda then 1#8 else 0#8).setWidth 32 ≠
        (if ndb then 1#8 else 0#8).setWidth 32 :=
      fun h => hnd ((lkNondep_w32_eq_iff nda ndb).mp h)
    refine eq2_cmp_t (bne_iff_ne.mpr hndNe) ?_
    exact hB 0#32 (bytes64 (lkTriWords st) ++ tail) m
      (hAct.toBrkFalse (by simp [LkExpr.eqWith, beq_false_of_ne hnd])) hAct.mem

private theorem lkExprEqCore_mdata_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hMdEq : Γ.Has "lk_mdata_eq" lkMDataEqSpec)
    {rt pool psRaw cap stk top ca cb : BitVec 64} {res done memo : BitVec 32} {cmpBi target : Bool}
    {M : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {F : Mem 64 → Prop}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {mda mdb : LkMData} {ea eb : LkExpr} {mR m : Mem 64}
    {B L : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hCtx : EqHeapCtx M H addrs F mR)
    (hAct : EqActiveH rt psRaw cmpBi target H regs0 live0 psCap mR
      cap stk top ca cb (.mdata mda ea) (.mdata mdb eb) st regs stkCap pb tail m)
    (hB : ∀ r regs' bs m', EqBrkInv regs0 live0 psRaw psCap target stk r regs' stkCap pb bs →
      eqStkMem rt psRaw stk regs' live0 psCap stkCap pb bs mR m' →
      B (cap, stk, top, ca, cb, r, 1#32, ()) m')
    (hL : ∀ cap' stk' top' pa pb' st' regs' stkCap' tail' m',
      lkExprSize ea + lkExprSize eb + lkEqStackWeight st' <
        lkExprSize (.mdata mda ea) + lkExprSize (.mdata mdb eb) + lkEqStackWeight st →
      EqActiveH rt psRaw cmpBi target H regs0 live0 psCap mR
        cap' stk' top' pa pb' ea eb st' regs' stkCap' pb tail' m' →
      L (cap', stk', top', pa, pb', res, done, ()) m') :
    wp Γ Q X (mdataExpr rt pool cap stk top ca cb res done memo B L) m := by
  obtain ⟨_, mpa, epa, _, _, _, hmA, hma, hea⟩ := hCtx.unpack_mdata hAct.liveA
  obtain ⟨_, mpb, epb, _, _, _, hmB, hmb, heb⟩ := hCtx.unpack_mdata hAct.liveB
  dsimp only [mdataExpr, optMarkEqExpr, cGet, cCall4, j7]
  refine eq2_wpGet hGet (by bv_omega) (pk2_0 hmA) (eqStkMem_R hAct.mem) ?_
  refine eq2_wpGet hGet (by bv_omega) (pk2_0 hmB) (eqStkMem_R hAct.mem) ?_
  refine eq2_wpMDataEq hMdEq (F := bytes stk (bytes64 (lkTriWords st) ++ tail) ⋆ pb.mem)
    (by have hm := hAct.mem; unfold eqStkMem at hm; fperm hm) hCtx.natCompat hCtx.intCompat hma hmb
    fun rM regs1 m1 hgeom1 hm1 hrM => ?_
  have hwf1 := hAct.wf.withGeom hgeom1
  have hm1' : eqStkMem rt psRaw stk regs1 live0 psCap stkCap pb
      (bytes64 (lkTriWords st) ++ tail) mR m1 := by unfold eqStkMem; fperm hm1
  wp_cmp
  rcases hrM with rfl | rfl
  · by_cases hmd : lkMDataBeq mda mdb = true
    · rw [ite_eq_left hmd]; refine eq2_cmp_f (by decide) ?_
      refine wp_join_state (ts := [i64, i64, i64, i32, i32])
        (α := BitVec 64 × BitVec 64 × BitVec 64 × List LkEqItem × List RegionEntry × Nat ×
          List UInt8)
        (fun s => (s.1, s.2.1, s.2.2.1, res, done, ()))
        (fun s m2 =>
          let (cap', stk', top', st', regs', stkCap', tl') := s
          EqStkWf regs0 regs' live0 psRaw cap' stk' top' psCap stkCap' pb st' tl' ∧
          st' = st ++ (if memo != 0#32 then [.mark ca cb (.mdata mda ea) (.mdata mdb eb)] else []) ∧
          eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
            (bytes64 (lkTriWords st') ++ tl') mR m2) ?_ fun Jm hJm => ?_
      · rintro _ ⟨cap', stk', top', st', regs', stkCap', tl'⟩ m2 ⟨hwf2, hst', hm2⟩
        refine eq2_wpGet hGet (by bv_omega) (pk2_1 hmA) (eqStkMem_R hm2) ?_
        refine eq2_wpGet hGet (by bv_omega) (pk2_1 hmB) (eqStkMem_R hm2) ?_
        have hstMem' : EqStackLive H st' := by
          rw [hst', ← List.append_nil (st ++ _)]
          exact eqStackLive_push hAct.stLive hAct.liveA hAct.liveB (fun _ h => by cases h)
        obtain ⟨hmarks', hpairs'⟩ := lkEqStack_push_step (memo != 0#32) hAct.marksOk hAct.pairsEq
          (nextA := ea) (nextB := eb) (children := [])
          (by simp [LkExpr.eqWith, hmd, lkEqPairsOk]) (by intro _ h; cases h)
        refine hL cap' stk' top' epa epb st' regs' stkCap' tl' m2 ?_
          ⟨hwf2, hAct.psetOk, hea, heb, hstMem',
           by rw [hst']; simpa using hmarks', by rw [hst']; simpa using hpairs', hm2⟩
        have : lkEqStackWeight (if memo != 0#32 then
            [.mark ca cb (.mdata mda ea) (.mdata mdb eb)] else []) ≤ 1 := by
          cases (memo != 0#32) <;> simp [lkEqStackWeight, lkEqItemWeight]
        rw [hst', lkEqStackWeight_append]; simp only [lkExprSize]; omega
      · exact eq2OptPushMarkEq_wp hRealloc (ea := .mdata mda ea) (eb := .mdata mdb eb) hwf1 hm1'
          (fun m' hm' => hB 2#32 regs1 (bytes64 (lkTriWords st) ++ tail) m'
            (hwf1.toBrk (Or.inr rfl)) hm')
          fun cap' stk' top' st' regs' stkCap' tl' m2 hwf2 hst' hm2 =>
            hJm (cap', stk', top', st', regs', stkCap', tl') m2 ⟨hwf2, hst', hm2⟩
    · rw [ite_eq_right hmd]; refine eq2_cmp_t (by decide) ?_
      have hAct1 : EqActiveH rt psRaw cmpBi target H regs0 live0 psCap mR
          cap stk top ca cb (.mdata mda ea) (.mdata mdb eb) st regs1 stkCap pb tail m1 :=
        ⟨hwf1, hAct.psetOk, hAct.liveA, hAct.liveB, hAct.stLive, hAct.marksOk, hAct.pairsEq, hm1'⟩
      exact hB 0#32 regs1 (bytes64 (lkTriWords st) ++ tail) m1
        (hAct1.toBrkFalse (by simp [LkExpr.eqWith, Bool.eq_false_iff.mpr hmd])) hm1'
  · exact eq2_cmp_t (by decide) (hB 2#32 regs1 (bytes64 (lkTriWords st) ++ tail) m1
      (hwf1.toBrk (Or.inr rfl)) hm1')

private theorem lkExprEqCore_proj_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec)
    {rt pool psRaw cap stk top ca cb : BitVec 64} {res done memo : BitVec 32} {cmpBi target : Bool}
    {M : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {F : Mem 64 → Prop}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {sna snb : LkName} {ia ib : Nat} {ea eb : LkExpr} {mR m : Mem 64}
    {B L : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hCtx : EqHeapCtx M H addrs F mR)
    (hAct : EqActiveH rt psRaw cmpBi target H regs0 live0 psCap mR
      cap stk top ca cb (.proj sna ia ea) (.proj snb ib eb) st regs stkCap pb tail m)
    (hB : ∀ r bs m', EqBrkInv regs0 live0 psRaw psCap target stk r regs stkCap pb bs →
      eqStkMem rt psRaw stk regs live0 psCap stkCap pb bs mR m' →
      B (cap, stk, top, ca, cb, r, 1#32, ()) m')
    (hL : ∀ cap' stk' top' pa pb' st' regs' stkCap' tail' m',
      lkExprSize ea + lkExprSize eb + lkEqStackWeight st' <
        lkExprSize (.proj sna ia ea) + lkExprSize (.proj snb ib eb) + lkEqStackWeight st →
      EqActiveH rt psRaw cmpBi target H regs0 live0 psCap mR
        cap' stk' top' pa pb' ea eb st' regs' stkCap' pb tail' m' →
      L (cap', stk', top', pa, pb', res, done, ()) m') :
    wp Γ Q X (projExpr rt pool cap stk top ca cb res done memo B L) m := by
  obtain ⟨_, spa, ipa, epa, _, _, _, hmA, hna, hia, hea⟩ := hCtx.unpack_proj hAct.liveA
  obtain ⟨_, spb, ipb, epb, _, _, _, hmB, hnb, hib, heb⟩ := hCtx.unpack_proj hAct.liveB
  dsimp only [projExpr, optMarkEqExpr, cGet, cCall3, j7]
  refine eq2_wpGet hGet (by bv_omega) (pk3_0 hmA) (eqStkMem_R hAct.mem) ?_
  refine eq2_wpGet hGet (by bv_omega) (pk3_0 hmB) (eqStkMem_R hAct.mem) ?_
  refine eq2_wpNEq hNEq (eqStkMem_R hAct.mem) hCtx.natCompat hna hnb ?_; wp_cmp
  by_cases hnm : sna == snb
  · rw [ite_eq_left hnm]; refine eq2_cmp_f (by decide) ?_
    refine eq2_wpGet hGet (by bv_omega) (pk3_1 hmA) (eqStkMem_R hAct.mem) ?_
    refine eq2_wpGet hGet (by bv_omega) (pk3_1 hmB) (eqStkMem_R hAct.mem) ?_
    refine eq2_wpNatBeq hNatBeq (eqStkMem_R hAct.mem) hCtx.natCompat hia hib ?_; wp_cmp
    by_cases hi : ia = ib
    · subst hi; rw [ite_eq_left rfl]; refine eq2_cmp_f (by decide) ?_
      refine wp_join_state (ts := [i64, i64, i64, i32, i32])
        (α := BitVec 64 × BitVec 64 × BitVec 64 × List LkEqItem × List RegionEntry × Nat ×
          List UInt8)
        (fun s => (s.1, s.2.1, s.2.2.1, res, done, ()))
        (fun s m2 =>
          let (cap', stk', top', st', regs', stkCap', tl') := s
          EqStkWf regs0 regs' live0 psRaw cap' stk' top' psCap stkCap' pb st' tl' ∧
          st' = st ++ (if memo != 0#32 then
            [.mark ca cb (.proj sna ia ea) (.proj snb ia eb)] else []) ∧
          eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
            (bytes64 (lkTriWords st') ++ tl') mR m2) ?_ fun Jm hJm => ?_
      · rintro _ ⟨cap', stk', top', st', regs', stkCap', tl'⟩ m2 ⟨hwf2, hst', hm2⟩
        refine eq2_wpGet hGet (by bv_omega) (pk3_2 hmA) (eqStkMem_R hm2) ?_
        refine eq2_wpGet hGet (by bv_omega) (pk3_2 hmB) (eqStkMem_R hm2) ?_
        have hstMem' : EqStackLive H st' := by
          rw [hst', ← List.append_nil (st ++ _)]
          exact eqStackLive_push hAct.stLive hAct.liveA hAct.liveB (fun _ h => by cases h)
        obtain ⟨hmarks', hpairs'⟩ := lkEqStack_push_step (memo != 0#32) hAct.marksOk hAct.pairsEq
          (nextA := ea) (nextB := eb) (children := [])
          (by simp [LkExpr.eqWith, hnm, lkEqPairsOk]) (by intro _ h; cases h)
        refine hL cap' stk' top' epa epb st' regs' stkCap' tl' m2 ?_
          ⟨hwf2, hAct.psetOk, hea, heb, hstMem',
           by rw [hst']; simpa using hmarks', by rw [hst']; simpa using hpairs', hm2⟩
        have : lkEqStackWeight (if memo != 0#32 then
            [.mark ca cb (.proj sna ia ea) (.proj snb ia eb)] else []) ≤ 1 := by
          cases (memo != 0#32) <;> simp [lkEqStackWeight, lkEqItemWeight]
        rw [hst', lkEqStackWeight_append]; simp only [lkExprSize]; omega
      · exact eq2OptPushMarkEq_wp hRealloc (ea := .proj sna ia ea) (eb := .proj snb ia eb)
          hAct.wf hAct.mem
          (fun m' hm' => hB 2#32 (bytes64 (lkTriWords st) ++ tail) m' (hAct.wf.toBrk (Or.inr rfl))
            hm')
          fun cap' stk' top' st' regs' stkCap' tl' m2 hwf2 hst' hm2 =>
            hJm (cap', stk', top', st', regs', stkCap', tl') m2 ⟨hwf2, hst', hm2⟩
    · rw [ite_eq_right hi]; refine eq2_cmp_t rfl ?_
      exact hB 0#32 (bytes64 (lkTriWords st) ++ tail) m
        (hAct.toBrkFalse (by simp [LkExpr.eqWith, beq_false_of_ne hi])) hAct.mem
  · rw [ite_eq_right hnm]; refine eq2_cmp_t rfl ?_
    exact hB 0#32 (bytes64 (lkTriWords st) ++ tail) m
      (hAct.toBrkFalse (by simp [LkExpr.eqWith, hnm])) hAct.mem

private theorem lkExprEqCore_nonLeaf_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec)
    (hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hND : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec) (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hLLEq : Γ.Has "lk_level_list_eq" lkLevelListEqSpec)
    (hMdEq : Γ.Has "lk_mdata_eq" lkMDataEqSpec)
    (hCont : Γ.Has "lk_pset_contains" lkPsetContainsSpec)
    (hIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec)
    {rt pool psRaw cap stk top ca cb : BitVec 64} {compare_bi res done : BitVec 32}
    {target : Bool} {M : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {F : Mem 64 → Prop}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {curA curB : LkExpr} {mR m : Mem 64}
    {B L Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hCtx : EqHeapCtx M H addrs F mR) (hd0 : done = 0#32)
    (hTagEq : lkExprTag curA = lkExprTag curB)
    (hNotLeaf : lkExprTag curA ≠ 0#32 ∧ lkExprTag curA ≠ 1#32 ∧ lkExprTag curA ≠ 2#32 ∧
      lkExprTag curA ≠ 3#32 ∧ lkExprTag curA ≠ 9#32)
    (hAct : EqActiveH rt psRaw (compare_bi != 0#32) target H regs0 live0 psCap mR
      cap stk top ca cb curA curB st regs stkCap pb tail m)
    (hB : ∀ cap' stk' top' ca' cb' r regs' stkCap' pb' bs m',
      EqBrkInv regs0 live0 psRaw psCap target stk' r regs' stkCap' pb' bs →
      eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb' bs mR m' →
      B (cap', stk', top', ca', cb', r, 1#32, ()) m')
    (hL : ∀ cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m',
      lkExprSize ea + lkExprSize eb + lkEqStackWeight st' <
        lkExprSize curA + lkExprSize curB + lkEqStackWeight st →
      EqActiveH rt psRaw (compare_bi != 0#32) target H regs0 live0 psCap mR
        cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m' →
      L (cap', stk', top', ca', cb', res, done, ()) m')
    (hPop : ∀ cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m',
      lkEqStackWeight st' + 1 <
        lkExprSize curA + lkExprSize curB + lkEqStackWeight st + 1 →
      EqActiveH rt psRaw (compare_bi != 0#32) target H regs0 live0 psCap mR
        cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m' →
      ea.eqWith (compare_bi != 0#32) eb = true →
      Jpop (cap', stk', top', ca', cb', res, done, ()) m') :
    wp Γ Q X (nonLeafExpr rt pool psRaw cap stk top ca cb (lkExprTag curA) compare_bi res done
      B L Jpop) m := by
  dsimp only [nonLeafExpr, nonLeafBodyExpr, exclPairExpr, pass7, cCall1, cCall3, j7]
  refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun s => (s, ())) (fun _ m1 => m1 = m)
    ?_ fun J8 hJ8 => ?_
  · rintro _ memo m1 hm1; subst m1
    refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun s => (s, ()))
      (fun s m2 => m2 = m ∧ (s = 0#32 ∨ (s = 1#32 ∧ curA.eqWith (compare_bi != 0#32) curB = true)))
      ?_ fun J9 hJ9 => ?_
    · rintro _ cached m2 ⟨hm2, hca⟩; subst m2
      refine eq2_wp_pass7 fun J10 hJ10 => ?_; wp_cmp
      rcases hca with rfl | ⟨rfl, hEq⟩
      · refine eq2_cmp_t rfl ?_; refine eq2_wp_pass7 fun J11 hJ11 => ?_
        have hPop11 : ∀ cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m',
            lkEqStackWeight st' + 1 <
              lkExprSize curA + lkExprSize curB + lkEqStackWeight st + 1 →
            EqActiveH rt psRaw (compare_bi != 0#32) target H regs0 live0 psCap mR
              cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m' →
            ea.eqWith (compare_bi != 0#32) eb = true →
            J11 (cap', stk', top', ca', cb', res, done, ()) m' :=
          fun cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m' hw ha he =>
            hJ11 _ _ _ _ _ _ _ _ (hJ10 _ _ _ _ _ _ _ _ (hPop cap' stk' top' ca' cb' ea eb st' regs'
              stkCap' pb' tail' m' hw ha he))
        have hB0 : ∀ r bs m', EqBrkInv regs0 live0 psRaw psCap target stk r regs stkCap pb bs →
            eqStkMem rt psRaw stk regs live0 psCap stkCap pb bs mR m' →
            B (cap, stk, top, ca, cb, r, 1#32, ()) m' :=
          fun r bs m' hb hm' => hB cap stk top ca cb r regs stkCap pb bs m' hb hm'
        have hL0 : ∀ cap' stk' top' pa pb' ea eb st' regs' stkCap' tl' m',
            lkExprSize ea + lkExprSize eb + lkEqStackWeight st' <
              lkExprSize curA + lkExprSize curB + lkEqStackWeight st →
            EqActiveH rt psRaw (compare_bi != 0#32) target H regs0 live0 psCap mR
              cap' stk' top' pa pb' ea eb st' regs' stkCap' pb tl' m' →
            L (cap', stk', top', pa, pb', res, done, ()) m' :=
          fun cap' stk' top' pa pb' ea eb st' regs' stkCap' tl' m' hlt ha =>
            hL cap' stk' top' pa pb' ea eb st' regs' stkCap' pb tl' m' hlt ha
        cases curA with
        | bvar _ | fvar _ | mvar _ | sort _ | lit _ => simp [lkExprTag] at hNotLeaf
        | const na usa =>
          cases curB <;> try (simp [lkExprTag] at hTagEq)
          wp_cmp; refine eq2_cmp_t rfl ?_
          exact lkExprEqCore_const_wp hGet hNEq hLLEq hIns hCtx hAct
            (fun r regs' pb' m' hb hm' => hB cap stk top ca cb r regs' stkCap pb' _ m' hb hm')
            fun regs' pb' m' ha he => hPop11 cap stk top ca cb _ _ st regs' stkCap pb' tail m'
              (by simp [lkExprSize]) ha he
        | app fa aa =>
          cases curB <;> try (simp [lkExprTag] at hTagEq)
          skip_tag; wp_cmp; refine eq2_cmp_t rfl ?_
          exact lkExprEqCore_appSpine_wp hRealloc hGet hHash hTag hExcl hCont hCtx hd0 hAct
            (fun cap' stk' top' ca' cb' r regs' stkCap' bs m' hb hm' =>
              hB cap' stk' top' ca' cb' r regs' stkCap' pb bs m' hb hm')
            hL0 fun cap' stk' top' ca' cb' ea eb st' regs' stkCap' tl' m' hw ha he =>
              hPop11 cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb tl' m' hw ha he
        | lam na ta ba bia =>
          cases curB <;> try (simp [lkExprTag] at hTagEq)
          skip_tag; skip_tag
          refine wp_join_state (ts := []) (α := Unit) (fun _ => ()) (fun _ m' => m' = m)
            (fun _ _ m' hm' => by
              subst m'; exact lkExprEqCore_lamForall_wp hRealloc hGet hNEq hBI hCtx hAct
                (Or.inl ⟨rfl, rfl⟩) hB0 hL0) fun Jlf hJlf => ?_
          wp_cmp; exact eq2_cmp_t rfl (hJlf () m rfl)
        | forallE na ta ba bia =>
          cases curB <;> try (simp [lkExprTag] at hTagEq)
          skip_tag; skip_tag
          refine wp_join_state (ts := []) (α := Unit) (fun _ => ()) (fun _ m' => m' = m)
            (fun _ _ m' hm' => by
              subst m'; exact lkExprEqCore_lamForall_wp hRealloc hGet hNEq hBI hCtx hAct
                (Or.inr ⟨rfl, rfl⟩) hB0 hL0) fun Jlf hJlf => ?_
          skip_tag; wp_cmp; exact eq2_cmp_t rfl (hJlf () m rfl)
        | letE na ta va ba nda =>
          cases curB <;> try (simp [lkExprTag] at hTagEq)
          skip_tag; skip_tag; refine eq2_wp_dead0 fun _ => ?_
          skip_tag; skip_tag; wp_cmp; refine eq2_cmp_t rfl ?_
          exact lkExprEqCore_letE_wp hRealloc hGet hNEq hND hCtx hAct hB0 hL0
        | mdata mda ea =>
          cases curB <;> try (simp [lkExprTag] at hTagEq)
          skip_tag; skip_tag; refine eq2_wp_dead0 fun _ => ?_
          skip_tag; skip_tag; skip_tag; wp_cmp; refine eq2_cmp_t rfl ?_
          exact lkExprEqCore_mdata_wp hRealloc hGet hMdEq hCtx hAct
            (fun r regs' bs m' hb hm' => hB cap stk top ca cb r regs' stkCap pb bs m' hb hm')
            fun cap' stk' top' pa pb' st' regs' stkCap' tl' m' hlt ha =>
              hL0 cap' stk' top' pa pb' ea _ st' regs' stkCap' tl' m' hlt ha
        | proj sna ia ea =>
          cases curB <;> try (simp [lkExprTag] at hTagEq)
          skip_tag; skip_tag; refine eq2_wp_dead0 fun _ => ?_
          skip_tag; skip_tag; skip_tag; skip_tag; wp_cmp; refine eq2_cmp_t rfl ?_
          exact lkExprEqCore_proj_wp hRealloc hGet hNEq hNatBeq hCtx hAct hB0
            fun cap' stk' top' pa pb' st' regs' stkCap' tl' m' hlt ha =>
              hL0 cap' stk' top' pa pb' ea _ st' regs' stkCap' tl' m' hlt ha
      · refine eq2_cmp_f (by decide) (hJ10 _ _ _ _ _ _ _ _ (hPop cap stk top ca cb curA curB st
          regs stkCap pb tail m ?_ hAct hEq))
        have := lkExprSize_pos curA; have := lkExprSize_pos curB; omega
    · wp_cmp
      by_cases hm0 : memo = 0#32
      · subst hm0; exact eq2_cmp_f (by decide) (hJ9 0#32 m ⟨rfl, Or.inl rfl⟩)
      · refine eq2_cmp_t (bne_iff_ne.mpr hm0) ?_
        apply wp_call_of_spec; apply hCont; dsimp only [vals, Arg.val]
        refine eqPset_contains_step
          (R := MultiHeapInv rt regs (eqStkLive live0 psRaw psCap stk stkCap pb) ⋆
            bytes stk (bytes64 (lkTriWords st) ++ tail) ⋆ Eq mR)
          hAct.wf.pbWf (by have hm := hAct.mem; unfold eqStkMem at hm; fperm hm) fun rc hrc => ?_
        wp_cmp
        rcases hrc with rfl | ⟨rfl, hhas⟩
        · exact eq2_cmp_f (by decide) (hJ9 0#32 m ⟨rfl, Or.inl rfl⟩)
        · exact eq2_cmp_t (by decide) (hJ9 1#32 m ⟨rfl, Or.inr ⟨rfl,
            hAct.psetOk ca cb curA curB hhas hAct.liveA hAct.liveB⟩⟩)
  · refine eq2_wpIsExcl hExcl (eqStkMem_R hAct.mem) (hCtx.toMem hAct.liveA) fun e1 he1 => ?_
    wp_cmp
    rcases he1 with rfl | rfl
    · refine eq2_cmp_t rfl ?_
      refine eq2_wpIsExcl hExcl (eqStkMem_R hAct.mem) (hCtx.toMem hAct.liveB) fun e2 he2 => ?_
      wp_cmp
      rcases he2 with rfl | rfl
      · exact eq2_cmp_t rfl (hJ8 1#32 m rfl)
      · exact eq2_cmp_f (by decide) (hJ8 0#32 m rfl)
    · exact eq2_cmp_f (by decide) (hJ8 0#32 m rfl)

private abbrev loopStepExpr (rt pool psRaw cap stk top ca cb : BitVec 64)
    (compare_bi res done : BitVec 32)
    (B L Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]) : Expr Val Cont [i32] :=
  let jB r := j7 B cap stk top ca cb r (Arg.imm 1)
  let jP J := j7 J cap stk top ca cb (Arg.var res) (Arg.var done)
  eq2Cmp64 .ne (Arg.var ca) (Arg.var cb) fun p0 => .jnz (Arg.var p0.fst)
    (cCall1 "lk_expr_hash" ca fun ph1 => cCall1 "lk_expr_hash" cb fun ph2 =>
     eq2Cmp32 .ne (Arg.var ph1.fst) (Arg.var ph2.fst) fun phc =>
     .jnz (Arg.var phc.fst) (jB (Arg.imm 0))
       (cCall1 "lk_obj_tag" ca fun pt1 => cCall1 "lk_obj_tag" cb fun pt2 =>
        eq2Cmp32 .ne (Arg.var pt1.fst) (Arg.var pt2.fst) fun ptc =>
        .jnz (Arg.var ptc.fst) (jB (Arg.imm 0))
          (pass7 Jpop fun J1 => eq2Cmp32 .eq (Arg.var pt1.fst) (Arg.imm 0) fun pbv =>
           .jnz (Arg.var pbv.fst)
             (cGet ca 0 fun p1 => cGet cb 0 fun p2 =>
              .call (as := [i64, i64, i64]) (bs := [i64]) "lk_nat_beq"
                (Arg.var pool, Arg.var p1.fst, Arg.var p2.fst, ()) fun p3 =>
              eq2Cmp64 .eq (Arg.var p3.fst) (Arg.imm 0) fun p4 =>
              .jnz (Arg.var p4.fst) (jB (Arg.imm 0)) (jP J1))
             (pass7 J1 fun J2 => .group (sig := [[]])
                (fun _ => .cons (fun _ => cGet ca 0 fun p1 => cGet cb 0 fun p2 =>
                  cCall3 "lk_name_eq" pool p1.fst p2.fst fun p3 =>
                  eq2Cmp32 .eq (Arg.var p3.fst) (Arg.imm 0) fun p4 =>
                  .jnz (Arg.var p4.fst) (jB (Arg.imm 0)) (jP J2)) .nil)
                fun Jfm => eq2Cmp32 .eq (Arg.var pt1.fst) (Arg.imm 1) fun pf =>
                  .jnz (Arg.var pf.fst) (.jump Jfm.fst ())
                    (eq2Cmp32 .eq (Arg.var pt1.fst) (Arg.imm 2) fun pm =>
                     .jnz (Arg.var pm.fst) (.jump Jfm.fst ())
                       (pass7 J2 fun J3 => eq2Cmp32 .eq (Arg.var pt1.fst) (Arg.imm 3) fun ps =>
                        .jnz (Arg.var ps.fst)
                          (cGet ca 0 fun p1 => cGet cb 0 fun p2 =>
                           cCall4 "lk_level_eq" rt pool p1.fst p2.fst fun p3 =>
                           eq2Cmp32 .ne (Arg.var p3.fst) (Arg.imm 1) fun p4 =>
                           .jnz (Arg.var p4.fst) (jB (Arg.var p3.fst)) (jP J3))
                          (pass7 J3 fun J4 => eq2Cmp32 .eq (Arg.var pt1.fst) (Arg.imm 9) fun pl =>
                           .jnz (Arg.var pl.fst)
                             (cGet ca 0 fun p1 => cGet cb 0 fun p2 =>
                              cCall3 "lk_lit_eq" pool p1.fst p2.fst fun p3 =>
                              eq2Cmp32 .eq (Arg.var p3.fst) (Arg.imm 0) fun p4 =>
                              .jnz (Arg.var p4.fst) (jB (Arg.imm 0)) (jP J4))
                             (nonLeafExpr rt pool psRaw cap stk top ca cb pt1.fst compare_bi
                               res done B L J4))))))))
    (jP Jpop)

private theorem lkExprEqCore_loopStep_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec)
    (hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hND : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec) (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hLevEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hLLEq : Γ.Has "lk_level_list_eq" lkLevelListEqSpec)
    (hLitEq : Γ.Has "lk_lit_eq" lkLitEqSpec) (hMdEq : Γ.Has "lk_mdata_eq" lkMDataEqSpec)
    (hCont : Γ.Has "lk_pset_contains" lkPsetContainsSpec)
    (hIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec)
    {rt pool psRaw cap stk top ca cb : BitVec 64} {compare_bi res done : BitVec 32}
    {target : Bool} {M : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {F : Mem 64 → Prop}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {curA curB : LkExpr} {mR m : Mem 64}
    {B L Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hCtx : EqHeapCtx M H addrs F mR) (hd0 : done = 0#32)
    (hAct : EqActiveH rt psRaw (compare_bi != 0#32) target H regs0 live0 psCap mR
      cap stk top ca cb curA curB st regs stkCap pb tail m)
    (hB : ∀ cap' stk' top' ca' cb' r regs' stkCap' pb' bs m',
      EqBrkInv regs0 live0 psRaw psCap target stk' r regs' stkCap' pb' bs →
      eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb' bs mR m' →
      B (cap', stk', top', ca', cb', r, 1#32, ()) m')
    (hL : ∀ cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m',
      lkExprSize ea + lkExprSize eb + lkEqStackWeight st' <
        lkExprSize curA + lkExprSize curB + lkEqStackWeight st →
      EqActiveH rt psRaw (compare_bi != 0#32) target H regs0 live0 psCap mR
        cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m' →
      L (cap', stk', top', ca', cb', res, done, ()) m')
    (hPop : ∀ cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m',
      lkEqStackWeight st' + 1 <
        lkExprSize curA + lkExprSize curB + lkEqStackWeight st + 1 →
      EqActiveH rt psRaw (compare_bi != 0#32) target H regs0 live0 psCap mR
        cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m' →
      ea.eqWith (compare_bi != 0#32) eb = true →
      Jpop (cap', stk', top', ca', cb', res, done, ()) m') :
    wp Γ Q X (loopStepExpr rt pool psRaw cap stk top ca cb compare_bi res done B L Jpop) m := by
  dsimp only [loopStepExpr, pass7, cGet, cCall1, cCall3, cCall4, j7]; wp_cmp
  by_cases hptr : ca = cb
  · subst hptr; refine eq2_cmp_f (by simp) ?_
    have heq : curA = curB := liveExprIn_func hCtx.wfH hAct.liveA hAct.liveB
    refine hPop cap stk top ca ca curA curB st regs stkCap pb tail m ?_ hAct
      (by rw [heq]; exact lkExpr_eqWith_refl _ curB)
    have := lkExprSize_pos curA; have := lkExprSize_pos curB; omega
  · refine eq2_cmp_t (bne_iff_ne.mpr hptr) ?_
    refine eq2_wpHash hHash (eqStkMem_R hAct.mem) (hCtx.toMem hAct.liveA) ?_
    refine eq2_wpHash hHash (eqStkMem_R hAct.mem) (hCtx.toMem hAct.liveB) ?_; wp_cmp
    by_cases hh : lkDataHash curA.data = lkDataHash curB.data
    · rw [hh]; refine eq2_cmp_f (by simp) ?_
      refine eq2_wpTag hTag (eqStkMem_R hAct.mem) (hCtx.toMem hAct.liveA) ?_
      refine eq2_wpTag hTag (eqStkMem_R hAct.mem) (hCtx.toMem hAct.liveB) ?_; wp_cmp
      by_cases ht : lkExprTag curA = lkExprTag curB
      · rw [ht]; refine eq2_cmp_f (by simp) ?_
        refine eq2_wp_pass7 fun J1 hJ1 => ?_; wp_cmp
        by_cases ht0 : lkExprTag curB = 0#32
        · rw [ht0]; refine eq2_cmp_t rfl ?_; have ha0 : lkExprTag curA = 0#32 := ht.trans ht0
          cases curA <;> try (simp [lkExprTag] at ha0)
          cases curB <;> try (simp [lkExprTag] at ht0)
          rename_i ia ib
          rcases hCtx.toMem hAct.liveA with ⟨_, _, _, ipa, _, _, _, hmA, hia, _, _⟩
          rcases hCtx.toMem hAct.liveB with ⟨_, _, _, ipb, _, _, _, hmB, hib, _, _⟩
          refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmA) (eqStkMem_R hAct.mem) ?_
          refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmB) (eqStkMem_R hAct.mem) ?_
          refine eq2_wpNatBeq hNatBeq (eqStkMem_R hAct.mem) hCtx.natCompat hia hib ?_; wp_cmp
          by_cases hi : ia = ib
          · subst hi; rw [ite_eq_left rfl]; refine eq2_cmp_f (by decide) ?_
            exact hJ1 _ _ _ _ _ _ _ _ (hPop cap stk top ca cb _ _ st regs stkCap pb tail m
              (by simp [lkExprSize]) hAct (by simp [LkExpr.eqWith]))
          · rw [ite_eq_right hi]; refine eq2_cmp_t rfl ?_
            exact hB cap stk top ca cb 0#32 regs stkCap pb _ m
              (hAct.toBrkFalse (by simp [LkExpr.eqWith, beq_false_of_ne hi])) hAct.mem
        · refine eq2_cmp_f (beq_false_of_ne ht0) ?_
          refine eq2_wp_pass7 fun J2 hJ2 => ?_
          refine wp_join_state (ts := []) (α := Unit) (fun _ => ())
            (fun _ m1 => m1 = m ∧ (lkExprTag curB = 1#32 ∨ lkExprTag curB = 2#32))
            ?_ fun Jfm hJfm => ?_
          · rintro _ _ m1 ⟨hm1, hfm⟩; subst m1
            obtain ⟨na, nb, npa, npb, _, _, hcA, hcB, hna, hnb, hEqF⟩ :=
              eq2_fvarMvar_unpack (cmpBi := compare_bi != 0#32) ht hfm
                (hCtx.toMem hAct.liveA) (hCtx.toMem hAct.liveB)
            refine eq2_wpGet hGet (by bv_omega) hcA (eqStkMem_R hAct.mem) ?_
            refine eq2_wpGet hGet (by bv_omega) hcB (eqStkMem_R hAct.mem) ?_
            refine eq2_wpNEq hNEq (eqStkMem_R hAct.mem) hCtx.natCompat hna hnb ?_; wp_cmp
            by_cases hnm : na == nb
            · rw [ite_eq_left hnm]; refine eq2_cmp_f (by decide) ?_
              refine hJ2 _ _ _ _ _ _ _ _ (hJ1 _ _ _ _ _ _ _ _ (hPop cap stk top ca cb curA curB st
                regs stkCap pb tail m ?_ hAct (by rw [hEqF, hnm])))
              have := lkExprSize_pos curA; have := lkExprSize_pos curB; omega
            · rw [ite_eq_right hnm]; refine eq2_cmp_t rfl ?_
              exact hB cap stk top ca cb 0#32 regs stkCap pb _ m
                (hAct.toBrkFalse (by rw [hEqF, Bool.eq_false_iff.mpr hnm])) hAct.mem
          · wp_cmp
            by_cases ht1 : lkExprTag curB = 1#32
            · rw [ht1]; exact eq2_cmp_t rfl (hJfm () m ⟨rfl, Or.inl ht1⟩)
            · refine eq2_cmp_f (beq_false_of_ne ht1) ?_; wp_cmp
              by_cases ht2 : lkExprTag curB = 2#32
              · rw [ht2]; exact eq2_cmp_t rfl (hJfm () m ⟨rfl, Or.inr ht2⟩)
              · refine eq2_cmp_f (beq_false_of_ne ht2) ?_
                refine eq2_wp_pass7 fun J3 hJ3 => ?_; wp_cmp
                by_cases ht3 : lkExprTag curB = 3#32
                · rw [ht3]; refine eq2_cmp_t rfl ?_; have ha3 : lkExprTag curA = 3#32 :=
                    ht.trans ht3
                  cases curA <;> try (simp [lkExprTag] at ha3)
                  cases curB <;> try (simp [lkExprTag] at ht3)
                  rename_i ua ub
                  rcases hCtx.toMem hAct.liveA with ⟨_, _, upa, _, _, _, hmA, hua⟩
                  rcases hCtx.toMem hAct.liveB with ⟨_, _, upb, _, _, _, hmB, hub⟩
                  refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmA) (eqStkMem_R hAct.mem) ?_
                  refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmB) (eqStkMem_R hAct.mem) ?_
                  refine eq2_wpLevelEq hLevEq
                    (F := bytes stk (bytes64 (lkTriWords st) ++ tail) ⋆ pb.mem)
                    (by have hm := hAct.mem; unfold eqStkMem at hm; fperm hm) hCtx.natCompat hua hub
                    fun rL regs1 m1 hgeom1 hm1 hrL => ?_
                  have hwf1 := hAct.wf.withGeom hgeom1
                  have hm1' : eqStkMem rt psRaw stk regs1 live0 psCap stkCap pb
                      (bytes64 (lkTriWords st) ++ tail) mR m1 := by unfold eqStkMem; fperm hm1
                  have hAct1 : EqActiveH rt psRaw (compare_bi != 0#32) target H regs0
                      live0 psCap mR cap stk top ca cb (.sort ua) (.sort ub) st regs1 stkCap pb
                      tail m1 :=
                    ⟨hwf1, hAct.psetOk, hAct.liveA, hAct.liveB, hAct.stLive, hAct.marksOk,
                      hAct.pairsEq, hm1'⟩
                  wp_cmp
                  rcases hrL with rfl | rfl
                  · by_cases hu : ua == ub
                    · rw [ite_eq_left hu]; refine eq2_cmp_f (by decide) ?_
                      exact hJ3 _ _ _ _ _ _ _ _ (hJ2 _ _ _ _ _ _ _ _ (hJ1 _ _ _ _ _ _ _ _
                        (hPop cap stk top ca cb _ _ st regs1 stkCap pb tail m1
                          (by simp [lkExprSize]) hAct1 (by simp [LkExpr.eqWith, hu]))))
                    · rw [ite_eq_right hu]; refine eq2_cmp_t (by decide) ?_
                      exact hB cap stk top ca cb 0#32 regs1 stkCap pb _ m1
                        (hAct1.toBrkFalse (by simp [LkExpr.eqWith, hu])) hm1'
                  · exact eq2_cmp_t (by decide) (hB cap stk top ca cb 2#32 regs1 stkCap pb _ m1
                      (hwf1.toBrk (Or.inr rfl)) hm1')
                · refine eq2_cmp_f (beq_false_of_ne ht3) ?_
                  refine eq2_wp_pass7 fun J4 hJ4 => ?_; wp_cmp
                  by_cases ht9 : lkExprTag curB = 9#32
                  · rw [ht9]; refine eq2_cmp_t rfl ?_
                    have ha9 : lkExprTag curA = 9#32 := ht.trans ht9
                    cases curA <;> try (simp [lkExprTag] at ha9)
                    cases curB <;> try (simp [lkExprTag] at ht9)
                    rename_i la lb
                    rcases hCtx.toMem hAct.liveA with ⟨_, _, lpa, _, _, _, hmA, hla⟩
                    rcases hCtx.toMem hAct.liveB with ⟨_, _, lpb, _, _, _, hmB, hlb⟩
                    refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmA) (eqStkMem_R hAct.mem) ?_
                    refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmB) (eqStkMem_R hAct.mem) ?_
                    refine eq2_wpLitEq hLitEq (eqStkMem_R hAct.mem) hCtx.natCompat hla hlb ?_
                    wp_cmp
                    by_cases hl : la == lb
                    · rw [ite_eq_left hl]; refine eq2_cmp_f (by decide) ?_
                      exact hJ4 _ _ _ _ _ _ _ _ (hJ3 _ _ _ _ _ _ _ _ (hJ2 _ _ _ _ _ _ _ _
                        (hJ1 _ _ _ _ _ _ _ _ (hPop cap stk top ca cb _ _ st regs stkCap pb tail m
                          (by simp [lkExprSize]) hAct (by simp [LkExpr.eqWith, hl])))))
                    · rw [ite_eq_right hl]; refine eq2_cmp_t rfl ?_
                      exact hB cap stk top ca cb 0#32 regs stkCap pb _ m
                        (hAct.toBrkFalse (by simp [LkExpr.eqWith, hl])) hAct.mem
                  · refine eq2_cmp_f (beq_false_of_ne ht9) ?_
                    rw [← ht]
                    exact lkExprEqCore_nonLeaf_wp hRealloc hGet hHash hTag hExcl hBI hND hNatBeq
                      hNEq hLLEq hMdEq hCont hIns hCtx hd0 ht
                      ⟨by rw [ht]; exact ht0, by rw [ht]; exact ht1, by rw [ht]; exact ht2,
                       by rw [ht]; exact ht3, by rw [ht]; exact ht9⟩
                      hAct hB hL
                      fun cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tl' m' hw ha he =>
                        hJ4 _ _ _ _ _ _ _ _ (hJ3 _ _ _ _ _ _ _ _ (hJ2 _ _ _ _ _ _ _ _
                          (hJ1 _ _ _ _ _ _ _ _ (hPop cap' stk' top' ca' cb' ea eb st' regs' stkCap'
                            pb' tl' m' hw ha he))))
      · refine eq2_cmp_t (bne_iff_ne.mpr ht) ?_
        exact hB cap stk top ca cb 0#32 regs stkCap pb _ m
          (hAct.toBrkFalse (lkExpr_eqWith_false_of_tag_ne ht)) hAct.mem
    · refine eq2_cmp_t (bne_iff_ne.mpr hh) ?_
      exact hB cap stk top ca cb 0#32 regs stkCap pb _ m
        (hAct.toBrkFalse (lkExpr_eqWith_false_of_hash_ne hh)) hAct.mem

/-! ## 4. Public WP & `Spec.XFree` Theorems -/

public section

theorem lk_expr_eq_core_heap_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec) (hLevEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hLLEq : Γ.Has "lk_level_list_eq" lkLevelListEqSpec)
    (hHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hND : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec)
    (hLitEq : Γ.Has "lk_lit_eq" lkLitEqSpec) (hMdEq : Γ.Has "lk_mdata_eq" lkMDataEqSpec)
    (hPsetInit : Γ.Has "lk_pset_init" lkPsetInitSpec)
    (hPsetDest : Γ.Has "lk_pset_destroy" lkPsetDestroySpec)
    (hCont : Γ.Has "lk_pset_contains" lkPsetContainsSpec)
    (hIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec) :
    ∀ xs m Q X, lkExprEqCoreHeapSpec xs m Q X → Func.wp Γ lk_expr_eq_core.body xs m Q X := by
  rintro ⟨rt, pool, a, b, compare_bi, ⟨⟩⟩ m0 Q X
    ⟨M, H, addrs, F, ea0, eb0, regs0, live0, mR, hnd, hdom, hwfH, hwfO, htc, hm0, hmR, ha0, hb0,
     hQ0⟩
  have hCtx : EqHeapCtx M H addrs F mR := ⟨hnd, hdom, hwfH, hwfO, htc, hmR⟩
  have ha0M := hCtx.toMem ha0; have hb0M := hCtx.toMem hb0
  have hm0R : (MultiHeapInv rt regs0 live0 ⋆ Eq mR) m0 := hm0
  have hm0emp : (MultiHeapInv rt regs0 live0 ⋆ emp ⋆ Eq mR) m0 := by
    have h1 : (MultiHeapInv rt regs0 live0 ⋆ emp ⋆ Eq mR) =
        (MultiHeapInv rt regs0 live0 ⋆ Eq mR) := by rw [sep_assoc, emp_sep]
    rwa [h1]
  let cmpBi := compare_bi != 0#32
  let target := ea0.eqWith cmpBi eb0
  change wp Γ Q X _ m0; dsimp only [lk_expr_eq_core, lk_expr_eq_core_body]
  wp_cmp
  by_cases hptr0 : a = b
  · subst hptr0; refine eq2_cmp_t (by simp) ?_
    have heq : ea0 = eb0 := liveExprIn_func hwfH ha0 hb0
    exact hQ0 1#32 regs0 m0 (SameRegionsGeom.refl regs0) hm0
      (Or.inl (by rw [heq, lkExpr_eqWith_refl]; rfl))
  · refine eq2_cmp_f (beq_false_of_ne hptr0) ?_
    refine eq2_wpHash hHash hm0R ha0M ?_; refine eq2_wpHash hHash hm0R hb0M ?_; wp_cmp
    by_cases hh0 : lkDataHash ea0.data = lkDataHash eb0.data
    · rw [hh0]; refine eq2_cmp_f (by simp) ?_
      refine eq2_wpTag hTag hm0R ha0M ?_; refine eq2_wpTag hTag hm0R hb0M ?_; wp_cmp
      by_cases ht0 : lkExprTag ea0 = lkExprTag eb0
      · rw [ht0]; refine eq2_cmp_f (by simp) ?_; wp_cmp
        by_cases h0 : lkExprTag eb0 = 0#32
        · rw [h0]; refine eq2_cmp_t rfl ?_; have ha0t : lkExprTag ea0 = 0#32 := ht0.trans h0
          cases ea0 <;> try (simp [lkExprTag] at ha0t)
          cases eb0 <;> try (simp [lkExprTag] at h0)
          rename_i ia ib
          rcases ha0M with ⟨_, _, _, ipa, _, _, _, hmA, hia, _, _⟩
          rcases hb0M with ⟨_, _, _, ipb, _, _, _, hmB, hib, _, _⟩
          refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun s => (s, ()))
            (fun r m' => m' = m0 ∧ r = (if ia == ib then 1#32 else 0#32))
            (fun _ r m' ⟨hm', hr⟩ => by
              subst m'; exact hQ0 r regs0 m0 (SameRegionsGeom.refl regs0) hm0 (Or.inl hr))
            fun Jb hJb => ?_
          refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmA) hm0R ?_
          refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmB) hm0R ?_
          refine eq2_wpNatBeq hNatBeq hm0R hCtx.natCompat hia hib ?_; wp_cmp
          by_cases hi : ia = ib
          · subst hi; rw [ite_eq_left rfl]; exact eq2_cmp_t (by decide) (hJb 1#32 m0 ⟨rfl, by simp⟩)
          · rw [ite_eq_right hi]
            exact eq2_cmp_f (by decide) (hJb 0#32 m0 ⟨rfl, by simp [beq_false_of_ne hi]⟩)
        · refine eq2_cmp_f (beq_false_of_ne h0) ?_
          refine wp_join_state (ts := []) (α := Unit) (fun _ => ())
            (fun _ m1 => m1 = m0 ∧ (lkExprTag eb0 = 1#32 ∨ lkExprTag eb0 = 2#32))
            ?_ fun Jfm hJfm => ?_
          · rintro _ _ m1 ⟨hm1, hfm⟩; subst m1
            obtain ⟨na, nb, npa, npb, _, _, hcA, hcB, hna, hnb, hEqF⟩ :=
              eq2_fvarMvar_unpack (cmpBi := cmpBi) ht0 hfm ha0M hb0M
            refine eq2_wpGet hGet (by bv_omega) hcA hm0R ?_
            refine eq2_wpGet hGet (by bv_omega) hcB hm0R ?_
            refine eq2_wpNEq hNEq hm0R hCtx.natCompat hna hnb ?_
            exact hQ0 _ regs0 m0 (SameRegionsGeom.refl regs0) hm0 (Or.inl (by rw [hEqF]; rfl))
          · wp_cmp
            by_cases h1 : lkExprTag eb0 = 1#32
            · rw [h1]; exact eq2_cmp_t rfl (hJfm () m0 ⟨rfl, Or.inl h1⟩)
            · refine eq2_cmp_f (beq_false_of_ne h1) ?_; wp_cmp
              by_cases h2 : lkExprTag eb0 = 2#32
              · rw [h2]; exact eq2_cmp_t rfl (hJfm () m0 ⟨rfl, Or.inr h2⟩)
              · refine eq2_cmp_f (beq_false_of_ne h2) ?_; wp_cmp
                by_cases h3 : lkExprTag eb0 = 3#32
                · rw [h3]; refine eq2_cmp_t rfl ?_; have ha3 : lkExprTag ea0 = 3#32 := ht0.trans h3
                  cases ea0 <;> try (simp [lkExprTag] at ha3)
                  cases eb0 <;> try (simp [lkExprTag] at h3)
                  rcases ha0M with ⟨_, _, upa, _, _, _, hmA, hua⟩
                  rcases hb0M with ⟨_, _, upb, _, _, _, hmB, hub⟩
                  refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmA) hm0R ?_
                  refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmB) hm0R ?_
                  refine eq2_wpLevelEq hLevEq hm0emp hCtx.natCompat hua hub
                    fun r regs' m' hg hm' hr =>
                    hQ0 r regs' m' hg (by rw [sep_assoc, emp_sep] at hm'; exact hm') hr
                · refine eq2_cmp_f (beq_false_of_ne h3) ?_; wp_cmp
                  by_cases h9 : lkExprTag eb0 = 9#32
                  · rw [h9]; refine eq2_cmp_t rfl ?_
                    have ha9 : lkExprTag ea0 = 9#32 := ht0.trans h9
                    cases ea0 <;> try (simp [lkExprTag] at ha9)
                    cases eb0 <;> try (simp [lkExprTag] at h9)
                    rcases ha0M with ⟨_, _, lpa, _, _, _, hmA, hla⟩
                    rcases hb0M with ⟨_, _, lpb, _, _, _, hmB, hlb⟩
                    refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmA) hm0R ?_
                    refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmB) hm0R ?_
                    refine eq2_wpLitEq hLitEq hm0R hCtx.natCompat hla hlb ?_
                    exact hQ0 _ regs0 m0 (SameRegionsGeom.refl regs0) hm0 (Or.inl rfl)
                  · refine eq2_cmp_f (beq_false_of_ne h9) ?_; wp_cmp
                    by_cases h4 : lkExprTag eb0 = 4#32
                    · rw [h4]; refine eq2_cmp_t rfl ?_
                      have ha4 : lkExprTag ea0 = 4#32 := ht0.trans h4
                      cases ea0 <;> try (simp [lkExprTag] at ha4)
                      cases eb0 <;> try (simp [lkExprTag] at h4)
                      rename_i na usa nb usb
                      rcases ha0M with ⟨_, _, npa, uspa, _, _, _, hmA, hna, husa⟩
                      rcases hb0M with ⟨_, _, npb, uspb, _, _, _, hmB, hnb, husb⟩
                      refine eq2_wpGet hGet (by bv_omega) (pk2_0 hmA) hm0R ?_
                      refine eq2_wpGet hGet (by bv_omega) (pk2_0 hmB) hm0R ?_
                      refine eq2_wpNEq hNEq hm0R hCtx.natCompat hna hnb ?_; wp_cmp
                      by_cases hnm : na == nb
                      · rw [ite_eq_left hnm]; refine eq2_cmp_f (by decide) ?_
                        refine eq2_wpGet hGet (by bv_omega) (pk2_1 hmA) hm0R ?_
                        refine eq2_wpGet hGet (by bv_omega) (pk2_1 hmB) hm0R ?_
                        refine eq2_wpLevelListEq hLLEq hm0emp hCtx.natCompat husa husb
                          fun r regs' m' hg hm' hr => hQ0 r regs' m' hg
                            (by rw [sep_assoc, emp_sep] at hm'; exact hm')
                            (by simpa [LkExpr.eqWith, hnm] using hr)
                      · rw [ite_eq_right hnm]; refine eq2_cmp_t rfl ?_
                        exact hQ0 0#32 regs0 m0 (SameRegionsGeom.refl regs0) hm0
                          (Or.inl (by simp [LkExpr.eqWith, hnm]))
                    · refine eq2_cmp_f (beq_false_of_ne h4) ?_
                      apply wp_call_of_spec; apply hMalloc
                      dsimp only [vals, Arg.val, c0MheapMallocSpec]
                      refine ⟨regs0, live0, Eq mR, hm0, ?_⟩
                      rintro psRaw m1 (⟨rfl, _, hm1⟩ | ⟨regs1, psCap, hgeom1, hps0, _, hps24, _, _,
                        _, hpsFit, hlivePS, hm1⟩)
                      · wp_cmp; exact eq2_cmp_t rfl (hQ0 2#32 regs0 m1
                          (SameRegionsGeom.refl regs0) hm1 (Or.inr rfl))
                      · wp_cmp; refine eq2_cmp_f (beq_false_of_ne hps0) ?_
                        obtain ⟨e0, c0, l0, hm1h⟩ := eq2_region_to_psetHdr
                          (F := MultiHeapInv rt regs1 (AllocMap.insert live0 psRaw psCap) ⋆ Eq mR)
                          hps24 (by omega) (by fperm hm1)
                        apply wp_call_of_spec; apply hPsetInit
                        dsimp only [vals, Arg.val, lkPsetInitSpec]
                        refine ⟨e0, c0, l0, MultiHeapInv rt regs1 (live0.insert psRaw psCap) ⋆
                          region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR, by fperm hm1h,
                          fun m2 hm2 => ?_⟩
                        rw [wp]; dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val]
                        apply wp_call_of_spec; apply hMalloc
                        dsimp only [vals, Arg.val, c0MheapMallocSpec]
                        refine ⟨regs1, AllocMap.insert live0 psRaw psCap,
                          lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24)
                            ⋆ Eq mR, by fperm hm2, ?_⟩
                        rintro stk0 m3 (⟨rfl, _, hm3⟩ | ⟨regs2, stkCap0, hgeom2, hstk0, _, hstkLe,
                          _, _, _, hstkFit, hliveStk0, hm3⟩)
                        · wp_cmp; refine eq2_cmp_t rfl ?_
                          exact eqPset_oom_cleanup hFree hPsetDest hgeom1 hps0 hlivePS hps24
                            (by omega) (by fperm hm3) fun regs' m' hg hm' =>
                              hQ0 2#32 regs' m' hg hm' (Or.inr rfl)
                        · wp_cmp; refine eq2_cmp_f (beq_false_of_ne hstk0) ?_
                          have hnePS0 : stk0 ≠ psRaw := fun h => by
                            subst h; simp [AllocMap.insert] at hliveStk0
                          have hliveStk : live0 stk0 = none := by
                            simpa [AllocMap.insert, hnePS0] using hliveStk0
                          obtain ⟨tail0, htail0Len, hm3b⟩ := region_sep_unpack
                            (by fperm hm3 : (region stk0 stkCap0 ⋆
                              (MultiHeapInv rt regs2 ((AllocMap.insert live0 psRaw psCap).insert
                                stk0 stkCap0) ⋆ lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆
                               region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR)) m3)
                          let pb0 : EqPsetBuf psRaw psCap := ⟨0#64, 0#64, 0#64, [], 0⟩
                          have hpb0Wf : pb0.Wf live0 stk0 :=
                            ⟨hps24, by omega, ⟨fun _ => rfl, fun _ => rfl⟩, Nat.le_refl _,
                             by change (0#64 : BitVec 64).toNat < 2 ^ 59; decide,
                             fun h => absurd rfl h⟩
                          have hwf0 : EqStkWf regs0 regs2 live0 psRaw 32#64 stk0 0#64 psCap
                              stkCap0 pb0 [] tail0 :=
                            ⟨SameRegionsGeom.trans hgeom1 hgeom2, hstk0, hnePS0, hliveStk, hpb0Wf,
                             rfl, by decide, by decide, by decide,
                             by change (32#64 * 24#64).toNat ≤ _ at hstkLe; simpa using hstkLe,
                             by simpa using htail0Len, hstkFit⟩
                          have hm3e : eqStkMem rt psRaw stk0 regs2 live0 psCap stkCap0 pb0
                              (bytes64 (lkTriWords []) ++ tail0) mR m3 := by
                            unfold eqStkMem eqStkLive EqPsetBuf.mem lkSlot24BufFoot
                            simp only [pb0, lkTriWords, bytes64, ↓reduceIte]
                            fperm hm3b
                          let p7 {α : Type _} (s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
                              BitVec 64 × BitVec 32 × BitVec 32 × α) :
                              Tup Val [i64, i64, i64, i64, i64, i32, i32] :=
                            (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1,
                              s.2.2.2.2.2.2.1, ())
                          let BrkS := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
                            BitVec 32 × BitVec 32 × List RegionEntry × Nat × EqPsetBuf psRaw psCap ×
                            List UInt8
                          refine wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32])
                            (α := BrkS) p7
                            (fun s m' =>
                              let (_, stk, _, _, _, res, _, regs, stkCap, pb, bs) := s
                              EqBrkInv regs0 live0 psRaw psCap target stk res regs stkCap pb bs ∧
                              eqStkMem rt psRaw stk regs live0 psCap stkCap pb bs mR m')
                            (fun _ ⟨_, stk, _, _, _, res, _, regs, stkCap, pb, bs⟩ m' ⟨hb, hm'⟩ =>
                              eqPset_brk_wp hFree hPsetDest hps0 hlivePS hb hm' hQ0) fun B hB => ?_
                          refine wp_while_record_mem (ts := [i64, i64, i64, i64, i64, i32, i32])
                            (α := EqLoopSt psRaw psCap) p7 EqLoopMeas
                            (EqLoopInvH rt psRaw cmpBi target H regs0 live0 psCap mR)
                            (fun _ hJ => hJ (32#64, stk0, 0#64, a, b, 1#32, 0#32, ea0, eb0, [],
                              regs2, stkCap0, pb0, tail0) m3
                              (by dsimp only [EqLoopInvH]; rw [ite_eq_left rfl]
                                  exact ⟨hwf0, fun _ _ _ _ h => absurd rfl h.1, ha0, hb0,
                                    (fun _ h => by cases h), trivial,
                                    by simp [lkEqPairsOk, target], hm3e⟩)) ?_
                          rintro _ ⟨cap, stk, top, ca, cb, res, done, curA, curB, st, regs, stkCap,
                            pb, tl⟩ mL hInv ih
                          simp only [Blocks.get]; wp_cmp
                          by_cases hd0 : done = 0#32
                          · subst hd0; dsimp only [EqLoopInvH] at hInv; rw [ite_eq_left rfl] at hInv
                            refine eq2_cmp_t rfl ?_
                            let meas0 := lkExprSize curA + lkExprSize curB + lkEqStackWeight st + 1
                            refine wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32])
                              (α := EqLoopSt psRaw psCap) p7
                              (fun s m' =>
                                let (cap', stk', top', ca', cb', _, dn', ea', eb', st', regs',
                                  stkCap', pb', tl') := s
                                dn' = 0#32 ∧ lkEqStackWeight st' + 1 < meas0 ∧
                                ea'.eqWith cmpBi eb' = true ∧
                                EqActiveH rt psRaw cmpBi target H regs0 live0 psCap mR
                                  cap' stk' top' ca' cb' ea' eb' st' regs' stkCap' pb' tl' m')
                              ?_ fun Jpop hJpop => ?_
                            · rintro _ ⟨cap', stk', top', ca', cb', r', dn', ea', eb', st', regs',
                                stkCap', pb', tl'⟩ m' ⟨hdn', hwl, hEq', hAct'⟩
                              have hmarks' := hAct'.marksOk; rw [hEq'] at hmarks'
                              have hpairs' := hAct'.pairsEq; rw [hEq', Bool.true_and] at hpairs'
                              exact lkExprEqCore_popLoop_wp (curA0 := ea') (curB0 := eb')
                                hIns hCtx hdn' hAct'.wf hAct'.psetOk hAct'.stLive hmarks' hpairs'
                                hwl hAct'.mem fun s' m'' hlt' hinv' =>
                                  ih s' m'' (by simpa [EqLoopMeas] using hlt') hinv'
                            · exact lkExprEqCore_loopStep_wp hRealloc hGet hHash hTag hExcl hBI hND
                                hNatBeq hNEq hLevEq hLLEq hLitEq hMdEq hCont hIns hCtx
                                rfl hInv
                                (fun cap' stk' top' ca' cb' r' regs' stkCap' pb' bs m' hb hm' =>
                                  hB (cap', stk', top', ca', cb', r', 1#32, regs', stkCap', pb', bs)
                                    m' ⟨hb, hm'⟩)
                                (fun cap' stk' top' ca' cb' ea' eb' st' regs' stkCap' pb' tl' m'
                                    hlt' ha' =>
                                  ih (cap', stk', top', ca', cb', res, 0#32, ea', eb', st', regs',
                                      stkCap', pb', tl') m'
                                    (by simp only [EqLoopMeas]; rw [ite_eq_right (by decide),
                                      ite_eq_right (by decide)]; omega)
                                    (by dsimp only [EqLoopInvH]; rw [ite_eq_left rfl]; exact ha'))
                                fun cap' stk' top' ca' cb' ea' eb' st' regs' stkCap' pb' tl' m'
                                    hwl' ha' he' =>
                                  hJpop (cap', stk', top', ca', cb', res, 0#32, ea', eb', st',
                                    regs', stkCap', pb', tl') m' ⟨rfl, hwl', he', ha'⟩
                          · dsimp only [EqLoopInvH] at hInv; rw [ite_eq_right hd0] at hInv
                            exact eq2_cmp_f (beq_false_of_ne hd0)
                              (hB (cap, stk, top, ca, cb, res, done, regs, stkCap, pb, tl) mL hInv)
      · refine eq2_cmp_t (bne_iff_ne.mpr ht0) ?_
        exact hQ0 0#32 regs0 m0 (SameRegionsGeom.refl regs0) hm0
          (Or.inl (by rw [lkExpr_eqWith_false_of_tag_ne ht0]; rfl))
    · refine eq2_cmp_t (bne_iff_ne.mpr hh0) ?_
      exact hQ0 0#32 regs0 m0 (SameRegionsGeom.refl regs0) hm0
        (Or.inl (by rw [lkExpr_eqWith_false_of_hash_ne hh0]; rfl))


theorem lk_expr_eqv_heap_wp (Γ : Env) (hCore : Γ.Has "lk_expr_eq_core" lkExprEqCoreHeapSpec) :
    ∀ xs m Q X, lkExprEqvHeapSpec xs m Q X → Func.wp Γ lk_expr_eqv.body xs m Q X := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m0 Q X
    ⟨M, H, addrs, F, ea, eb, regs0, live0, mR, hnd, hdom, hwfH, hwfO, htc, hm0, hmR, ha, hb, hQ0⟩
  change wp Γ Q X _ m0; dsimp only [lk_expr_eqv, lk_expr_eqv_body]
  apply wp_call_of_spec; apply hCore; dsimp only [vals, Arg.val, lkExprEqCoreHeapSpec]
  exact ⟨M, H, addrs, F, ea, eb, regs0, live0, mR, hnd, hdom, hwfH, hwfO, htc, hm0, hmR, ha, hb,
    hQ0⟩

theorem lk_expr_equal_heap_wp (Γ : Env) (hCore : Γ.Has "lk_expr_eq_core" lkExprEqCoreHeapSpec) :
    ∀ xs m Q X, lkExprEqualHeapSpec xs m Q X → Func.wp Γ lk_expr_equal.body xs m Q X := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m0 Q X
    ⟨M, H, addrs, F, ea, eb, regs0, live0, mR, hnd, hdom, hwfH, hwfO, htc, hm0, hmR, ha, hb, hQ0⟩
  change wp Γ Q X _ m0; dsimp only [lk_expr_equal, lk_expr_equal_body]
  apply wp_call_of_spec; apply hCore; dsimp only [vals, Arg.val, lkExprEqCoreHeapSpec]
  exact ⟨M, H, addrs, F, ea, eb, regs0, live0, mR, hnd, hdom, hwfH, hwfO, htc, hm0, hmR, ha, hb,
    hQ0⟩

theorem lkExprEqCoreHeapSpec_xfree : lkExprEqCoreHeapSpec.XFree := fun _ _ _ _ _ h => h
theorem lkExprEqvHeapSpec_xfree : lkExprEqvHeapSpec.XFree := fun _ _ _ _ _ h => h
theorem lkExprEqualHeapSpec_xfree : lkExprEqualHeapSpec.XFree := fun _ _ _ _ _ h => h

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkExprEqCoreHeapSpec
#assert_std3 lkExprEqvHeapSpec
#assert_std3 lkExprEqualHeapSpec
#assert_std3 lk_expr_eq_core_heap_wp
#assert_std3 lk_expr_eqv_heap_wp
#assert_std3 lk_expr_equal_heap_wp
#assert_std3 lkExprEqCoreHeapSpec_xfree
#assert_std3 lkExprEqvHeapSpec_xfree
#assert_std3 lkExprEqualHeapSpec_xfree

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpExprEq
