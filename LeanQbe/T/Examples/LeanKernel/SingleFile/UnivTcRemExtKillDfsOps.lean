/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 `LkDfsExprAlloc`-Preserving Exact-RC Expr Ctors, Updaters, & `LkReplaceCache` Ops
(`SingleFile/UnivTcRemExtKillDfsOps`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) `LkDfsExprAlloc`-preserving lifts of:
- `lk_expr_mk_{app,lam,forall,let,mdata,proj}`,
- `lk_expr_update_{app,lam,forall,let,mdata,proj}`,
- `lk_rep_cache_destroy` & `lk_rep_cache_insert` (preserving `LkHeapSubEq H' H` / `LkDfsExprAlloc`),
so every DFS traversal (`lk_expr_shift_loose_bvars_core`, `lk_expr_lower_loose_bvars`,
`lk_expr_abstract`, and `lk_expr_instantiate_lparams`) preserves `LkHeapFVarsFreshForGen ng H'`
and all read-only structural heap invariants!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillDfsOps

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace (lkRepProbeInsert)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors (lkExprMkAppExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
  (lkTwoZoneExt_liveName_to_hashAt lkExprMkAppData_eq_app_data)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase (rcUnit)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcRemExtKillDfsOps leaked arch imports: {arch.toList}"

/-! ## 0. Private Payload, `Expr.Data`, & Cache Helpers -/

private theorem sameRegionsGeom_refl_o (regs : List RegionEntry) : SameRegionsGeom regs regs :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

private theorem bytes_sc64_o (p v : BitVec 64) : bytes p (scalarToBytes i64 v) = cell64 p v := rfl

private theorem bytes_sc8_o (p : BitVec 64) (b : BitVec 8) :
    bytes p [b.toNat.toUInt8] = cell (t := i8) p b := by
  funext m; have hb := b.isLt
  have h1 : Int.toBytes 1 b.toInt = [b.toNat.toUInt8] := by
    change [UInt8.ofNat (b.toInt % 256).toNat] = [UInt8.ofNat b.toNat]
    congr 2; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  change (bytes p [b.toNat.toUInt8] m) = (Eq ((Int.toBytes 1 b.toInt).At p) m); rw [h1]; rfl

private theorem pay_ctor2_u64_o (p c0 c1 d : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [c0, c1] (scalarToBytes i64 d)).atPtr p cap =
    (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) d ⋆
     region (p + 32#64) (cap - 32)) := by
  funext m; have hl := scalarToBytes_length i64 d
  simp only [LkObjPayload.atPtr, array64, List.length_cons, List.length_nil, hl, bytes_sc64_o,
    sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide]
  rfl

private theorem pay_ctor3_u64_o (p c0 c1 c2 d : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [c0, c1, c2] (scalarToBytes i64 d)).atPtr p cap =
    (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) c2 ⋆
     cell64 (p + 32#64) d ⋆ region (p + 40#64) (cap - 40)) := by
  funext m; have hl := scalarToBytes_length i64 d
  simp only [LkObjPayload.atPtr, array64, List.length_cons, List.length_nil, hl, bytes_sc64_o,
    sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
    show (16#64 : BitVec 64) + 8 = 24#64 by decide]
  change (cell64 (p + 8#64) c0 ⋆ (cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) c2) ⋆
    cell64 (p + 32#64) d ⋆ region (p + 40#64) (cap - 40)) m = _
  apply propext; constructor <;> (intro h; fperm h)

private theorem pay_ctor3_u64_u8_o (p c0 c1 c2 d : BitVec 64) (b : BitVec 8) (cap : Nat) :
    (LkObjPayload.ctor [c0, c1, c2] (scalarToBytes i64 d ++ [b.toNat.toUInt8])).atPtr p cap =
    (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) c2 ⋆
     cell64 (p + 32#64) d ⋆ cell (t := i8) (p + 40#64) b ⋆ region (p + 41#64) (cap - 41)) := by
  funext m; have hl := scalarToBytes_length i64 d
  have h1 := eq_append_At (p + 32#64) (scalarToBytes i64 d) [b.toNat.toUInt8]
    (by rw [hl, List.length_singleton]; decide)
  simp only [LkObjPayload.atPtr, array64, List.length_cons, List.length_nil, List.length_append,
    hl, sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
    show (16#64 : BitVec 64) + 8 = 24#64 by decide]
  change (cell64 (p + 8#64) c0 ⋆ (cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) c2) ⋆
    bytes (p + 32#64) (scalarToBytes i64 d ++ [b.toNat.toUInt8]) ⋆
    region (p + 41#64) (cap - 41)) m = _
  rw [show bytes (p + 32#64) (scalarToBytes i64 d ++ [b.toNat.toUInt8]) =
    (bytes (p + 32#64) (scalarToBytes i64 d) ⋆
     bytes (p + 32#64 + BitVec.ofNat 64 (scalarToBytes i64 d).length) [b.toNat.toUInt8]) from h1,
    hl, show p + 32#64 + BitVec.ofNat 64 i64.bytes = p + 40#64 by rw [BitVec.add_assoc]; rfl,
    bytes_sc64_o, bytes_sc8_o]
  apply propext; constructor <;> (intro h; fperm h)

private theorem pay_ctor4_u64_u8_o (p c0 c1 c2 c3 d : BitVec 64) (b : BitVec 8) (cap : Nat) :
    (LkObjPayload.ctor [c0, c1, c2, c3] (scalarToBytes i64 d ++ [b.toNat.toUInt8])).atPtr p cap =
    (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) c2 ⋆
     cell64 (p + 32#64) c3 ⋆ cell64 (p + 40#64) d ⋆ cell (t := i8) (p + 48#64) b ⋆
     region (p + 49#64) (cap - 49)) := by
  funext m; have hl := scalarToBytes_length i64 d
  have h1 := eq_append_At (p + 40#64) (scalarToBytes i64 d) [b.toNat.toUInt8]
    (by rw [hl, List.length_singleton]; decide)
  simp only [LkObjPayload.atPtr, array64, List.length_cons, List.length_nil, List.length_append,
    hl, sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
    show (16#64 : BitVec 64) + 8 = 24#64 by decide,
    show (24#64 : BitVec 64) + 8 = 32#64 by decide]
  change (cell64 (p + 8#64) c0 ⋆ (cell64 (p + 16#64) c1 ⋆
    (cell64 (p + 24#64) c2 ⋆ cell64 (p + 32#64) c3)) ⋆
    bytes (p + 40#64) (scalarToBytes i64 d ++ [b.toNat.toUInt8]) ⋆
    region (p + 49#64) (cap - 49)) m = _
  rw [show bytes (p + 40#64) (scalarToBytes i64 d ++ [b.toNat.toUInt8]) =
    (bytes (p + 40#64) (scalarToBytes i64 d) ⋆
     bytes (p + 40#64 + BitVec.ofNat 64 (scalarToBytes i64 d).length) [b.toNat.toUInt8]) from h1,
    hl, show p + 40#64 + BitVec.ofNat 64 i64.bytes = p + 48#64 by rw [BitVec.add_assoc]; rfl,
    bytes_sc64_o, bytes_sc8_o]
  apply propext; constructor <;> (intro h; fperm h)

private theorem ctor_obj_wf_cs_o {tag nObj nSc cap : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} (htag : tag ≤ lkMaxCtorTag) (hno : objs.length = nObj)
    (hnoLe : nObj ≤ lkMaxCtorNumObjs) (hns : sc.length = nSc)
    (hcs : lkCtorAlignedSize nObj nSc < 65536)
    (hcapGe : lkCtorAlignedSize nObj nSc ≤ cap) (hcapLe : cap ≤ 2 ^ 64) :
    let eo : LkHeapObj := { hdr := lkMkCtorHdr tag nObj nSc, cap := cap, pay := .ctor objs sc }
    eo.pay.Wf eo.hdr eo.cap ∧ LkObjCsSzWf eo ∧ eo.hdr.rc = 1#32 ∧ eo.hdr.rc ≠ 0#32 ∧
      eo.hdr.tag.toNat = tag ∧ eo.hdr.other.toNat = nObj := by
  dsimp only
  have ht256 : tag < 256 := Nat.lt_of_le_of_lt htag (by decide)
  have ho256 : nObj < 256 := Nat.lt_of_le_of_lt hnoLe (by decide)
  have htagN : (lkMkCtorHdr tag nObj nSc).tag.toNat = tag := by
    unfold lkMkCtorHdr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht256]
  have hothN : (lkMkCtorHdr tag nObj nSc).other.toNat = nObj := by
    unfold lkMkCtorHdr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho256]
  have hrawLe : 8 + nObj * 8 + nSc ≤ lkCtorAlignedSize nObj nSc := by
    unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; omega
  have hcsWf : LkObjCsSzWf
      { hdr := lkMkCtorHdr tag nObj nSc, cap := cap, pay := .ctor objs sc } := by
    intro _ _ hpay; cases hpay
    have hcsN : (lkMkCtorHdr tag nObj nSc).csSz.toNat = lkCtorAlignedSize nObj nSc := by
      unfold lkMkCtorHdr; dsimp only; rw [ite_eq_left hcs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcs]
    rw [hcsN, hno, hns]; exact ⟨hrawLe, hcapGe⟩
  exact ⟨⟨htagN.symm ▸ htag, hothN.trans hno.symm, hno.symm ▸ hnoLe,
      by rw [hno, hns]; omega, hcapLe⟩,
    hcsWf, rfl, by unfold lkMkCtorHdr; exact (by decide : (1#32 : BitVec 32) ≠ 0#32), htagN, hothN⟩

private theorem lkExprMkDataFlags_eq_o (h : BitVec 32) (bvr dp : Nat) (d : BitVec 64) :
    lkExprMkDataFlags h bvr dp (((d >>> 40) &&& 15#64).setWidth 32) =
      lkExprMkData h bvr dp (lkDataHasFVar d) (lkDataHasExprMVar d) (lkDataHasLevelMVar d)
        (lkDataHasLevelParam d) := by
  have hbit : ∀ k, k < 64 → (((d >>> k) &&& 1#64) == 1#64) = d.getLsbD k := fun k hk => by
    by_cases hb : d.getLsbD k = true
    · have h1 : ((d >>> k) &&& 1#64) = 1#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj; cases j with
        | zero => simp [hk, hb]
        | succ _ => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      rw [h1, hb]; rfl
    · have hbf := Bool.eq_false_iff.mpr hb
      have h0 : ((d >>> k) &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj; cases j with
        | zero =>
          rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.add_zero, hbf, Bool.false_and]
          rfl
        | succ _ => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      rw [h0, hbf]; rfl
  have hfl : (((d >>> 40) &&& 15#64).setWidth 32 &&& 15#32) =
      (lkExprFlagsWord (lkDataHasFVar d) (lkDataHasExprMVar d) (lkDataHasLevelMVar d)
        (lkDataHasLevelParam d) &&& 15#32) := by
    unfold lkDataHasFVar lkDataHasExprMVar lkDataHasLevelMVar lkDataHasLevelParam lkExprFlagsWord
    rw [hbit 40 (by decide), hbit 41 (by decide), hbit 42 (by decide), hbit 43 (by decide)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h4 : i < 4
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
        (cases hb0 : d.getLsbD 40 <;> cases hb1 : d.getLsbD 41 <;>
          cases hb2 : d.getLsbD 42 <;> cases hb3 : d.getLsbD 43 <;>
          simp [-BitVec.getLsbD_eq_getElem, hb0, hb1, hb2, hb3])
    · have h15 : (15#32 : BitVec 32).getLsbD i = false := by
        have : ∀ j : Fin 32, 4 ≤ j.val → (15#32 : BitVec 32).getLsbD j.val = false := by decide
        exact this ⟨i, hi⟩ (by dsimp only; omega)
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, h15, Bool.and_false, Bool.and_false]
  unfold lkExprMkData lkExprMkDataFlags; rw [hfl]

private theorem lkDataHas_or_o (a b : BitVec 64) :
    lkDataHasFVar (a ||| b) = (lkDataHasFVar a || lkDataHasFVar b) ∧
    lkDataHasExprMVar (a ||| b) = (lkDataHasExprMVar a || lkDataHasExprMVar b) ∧
    lkDataHasLevelMVar (a ||| b) = (lkDataHasLevelMVar a || lkDataHasLevelMVar b) ∧
    lkDataHasLevelParam (a ||| b) = (lkDataHasLevelParam a || lkDataHasLevelParam b) := by
  have bit1 : ∀ (x : BitVec 64) (k : Nat), k < 64 →
      (((x >>> k) &&& 1#64) == 1#64) = x.getLsbD k := fun x k hk => by
    by_cases hb : x.getLsbD k = true
    · have h1 : ((x >>> k) &&& 1#64) = 1#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj; cases j with
        | zero => simp [hk, hb]
        | succ _ => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      rw [h1, hb]; rfl
    · have hbf := Bool.eq_false_iff.mpr hb
      have h0 : ((x >>> k) &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj; cases j with
        | zero =>
          rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.add_zero, hbf, Bool.false_and]
          rfl
        | succ _ => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      rw [h0, hbf]; rfl
  unfold lkDataHasFVar lkDataHasExprMVar lkDataHasLevelMVar lkDataHasLevelParam
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [bit1 (a ||| b) _ (by decide), bit1 a _ (by decide), bit1 b _ (by decide),
      BitVec.getLsbD_or])

private theorem lkExprBinderData_eq_o (isFor : Bool) (nm : LkName) (ty bd : LkExpr)
    (bi : LkBinderInfo) :
    lkExprBinderData (if isFor then 31#32 else 29#32) ty.data bd.data =
      (if isFor then LkExpr.forallE nm ty bd bi else LkExpr.lam nm ty bd bi).data := by
  cases isFor <;>
    (simp only [↓reduceIte, Bool.false_eq_true]
     dsimp only [lkExprBinderData, LkExpr.data]
     rw [lkExprMkDataFlags_eq_o]; simp only [lkDataHas_or_o])

private theorem lkExprLetData_eq_o (nm : LkName) (ty val bd : LkExpr) (nd : Bool) :
    lkExprLetData ty.data val.data bd.data (if nd then 1#32 else 0#32) =
      (LkExpr.letE nm ty val bd nd).data := by
  dsimp only [lkExprLetData, LkExpr.data]; rw [lkExprMkDataFlags_eq_o]
  cases nd <;> simp only [lkDataHas_or_o] <;> rfl

private theorem lkExprMDataData_eq_o (md : LkMData) (e : LkExpr) :
    lkExprMDataData e.data = (LkExpr.mdata md e).data := by
  dsimp only [lkExprMDataData, LkExpr.data]; rw [lkExprMkDataFlags_eq_o]

private theorem lkExprProjData_eq_o (sn : LkName) (idx : Nat) (e : LkExpr) :
    lkExprProjData sn.hash (BitVec.ofNat 64 idx) e.data = (LkExpr.proj sn idx e).data := by
  dsimp only [lkExprProjData, LkExpr.data]; rw [lkExprMkDataFlags_eq_o]

private theorem bi_and3_eq_o (bi : LkBinderInfo) :
    ((bi.toU8.setWidth 32 &&& 3#32).setWidth 8) = bi.toU8 := by cases bi <;> decide

private theorem liveNameIn_liveObjAt_o {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (hnm : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [hnm]; exact Or.inr (Or.inl (by decide))
  | str _ _ | num _ _ =>
    rcases hnm with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem liveNatIn_liveObjAt_o {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (hn : LiveNatIn H p n) : LkLiveObjAtH H p := by
  rcases hn with (⟨_, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp, _⟩
  · exact Or.inr (Or.inl (by
      unfold isTaggedScalar lkBox
      have h0 : ((BitVec.ofNat 64 n <<< (1 : Nat)) &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft,
          show (1#64 : BitVec 64).toNat = 1 from rfl, show (0#64 : BitVec 64).toNat = 0 from rfl,
          Nat.and_one_is_mod, Nat.shiftLeft_eq, Nat.pow_one]; omega
      rw [BitVec.and_or_distrib_right, h0]; decide))
  · exact Or.inr (Or.inr ⟨o, ho⟩)
  · cases hp

private theorem liveNatIn_to_modU64At_o {rt p : BitVec 64} {n : Nat} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hwf : LkHeapWf H) (hn : LiveNatIn H p n) :
    lkNatModU64At p (BitVec.ofNat 64 n) m := by
  unfold lkNatModU64At
  rcases hn with (⟨hsm, rfl⟩ |
      ⟨_, o, ma, ms, md, ls, lc, ho, _, hpay, hmd0, hms, hpos, _, hval⟩) | ⟨_, _, _, _, hp, _⟩
  · have hsc : isTaggedScalar (lkBox (BitVec.ofNat 64 n)) = true := by
      unfold isTaggedScalar lkBox
      have h0 : ((BitVec.ofNat 64 n <<< (1 : Nat)) &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft,
          show (1#64 : BitVec 64).toNat = 1 from rfl, show (0#64 : BitVec 64).toNat = 0 from rfl,
          Nat.and_one_is_mod, Nat.shiftLeft_eq, Nat.pow_one]; omega
      rw [BitVec.and_or_distrib_right, h0]; decide
    rw [ite_eq_left hsc]; unfold lkUnbox lkBox
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_one]
    by_cases h63 : i + 1 < 64
    · simp [show 1 + i < 64 by omega]
    · have hi63 : i = 63 := by omega
      subst hi63; simp only [show ¬(63 + 1 < 64) by decide, BitVec.getLsbD_ofNat]
      have hlt63 : n < 2 ^ 63 := Nat.lt_of_le_of_lt hsm (by decide)
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt63]
  · rw [ite_eq_right (by simp [(hwf p o ho).2])]
    obtain ⟨F, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj; dsimp only [LkObjPayload.atPtr] at hobj
    rw [ite_eq_right hmd0] at hobj
    have hmsNe : ms ≠ 0#32 := fun hz => by rw [hz] at hms; simp at hms; omega
    cases hls : ls with
    | nil => rw [hls] at hpos; simp at hpos
    | cons l0 lrest =>
      rw [hls] at hobj hval
      have hl0Eq : l0 = BitVec.ofNat 64 n := by
        rw [← hval]; unfold limbsVal
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l0.isLt]
      rw [array64_cons, hl0Eq] at hobj
      exact ⟨ms, md, _, by rw [ite_eq_right hmsNe]; fperm hobj⟩
  · cases hp

private theorem lkExprBinderInfoSpec_mono_o {e : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i32]}
    {X1 X2 : XPost} (h : lkExprBinderInfoSpec (e, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprBinderInfoSpec (e, ()) m Q2 X2 := by
  rcases h with ⟨hns, hdr, R, hbr⟩; refine ⟨hns, hdr, R, ?_⟩
  by_cases hbi : hdr.tag = 6#8 ∨ hdr.tag = 7#8
  · rw [ite_eq_left hbi] at hbr ⊢; rcases hbr with ⟨bi, hm, hQ⟩; exact ⟨bi, hm, himp _ _ hQ⟩
  · rw [ite_eq_right hbi] at hbr ⊢; exact ⟨hbr.1, himp _ _ hbr.2⟩

private theorem lkExprLetNondepSpec_mono_o {e : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i32]}
    {X1 X2 : XPost} (h : lkExprLetNondepSpec (e, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprLetNondepSpec (e, ()) m Q2 X2 := by
  rcases h with ⟨hns, hdr, R, hbr⟩; refine ⟨hns, hdr, R, ?_⟩
  by_cases h8 : hdr.tag = 8#8
  · rw [ite_eq_left h8] at hbr ⊢; rcases hbr with ⟨nd, hm, hQ⟩; exact ⟨nd, hm, himp _ _ hQ⟩
  · rw [ite_eq_right h8] at hbr ⊢; exact ⟨hbr.1, himp _ _ hbr.2⟩

private theorem lkAlgRc_upd_trans_inc_o {M : Nat} {H H2 : LkHeapMap} {R Rbig : BitVec 64 → Nat}
    {p : BitVec 64} (hSt : LkAlgRcState M H Rbig) (hRle : ∀ q, R q ≤ Rbig q)
    (hle1 : H ⊆_heap H.incAtN p 1)
    (hle2 : LkHeapLeOn (HeapReach (H.incAtN p 1) (rcSupp R)) (H.incAtN p 1) H2) :
    LkHeapLeOn (HeapReach H (rcSupp R)) H H2 := by
  have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; have := hRle q; omega)
  exact (hle1.to_on.anti fun _ _ => trivial).trans
    (hle2.anti fun q hq => heapReach_of_heapLeOn hfpR (hle1.to_on.anti fun _ _ => trivial)
      (fun _ h => TwoZoneReach.root h) q hq)

private theorem lkDfsExprAlloc_of_sub_left_o {H0 H1 H2 : LkHeapMap}
    (hsub : LkHeapSubEq H1 H0) (h12 : LkDfsExprAlloc H1 H2) : LkDfsExprAlloc H0 H2 :=
  fun p o2 hp2 h0none => h12 p o2 hp2 (by
    cases h1 : H1 p with
    | none => rfl
    | some o1 => obtain ⟨o0, ho0, _⟩ := hsub p o1 h1; rw [h0none] at ho0; cases ho0)

private theorem lkLiveHeapInv_ctor_arr_o {rt p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop), hdr.tag.toNat = tag ∧ isTaggedScalar p = false ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ array64 (p + 8#64) objs ⋆ F) m := by
  rcases hc with ⟨_, hns, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨F, hm⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm; dsimp only [LkObjPayload.atPtr] at hm
    exact ⟨o.hdr, _, ht, hns, by fperm hm⟩
  · cases hp

private theorem lkLiveHeapInv_ctor_cells2 {rt p c0 c1 : BitVec 64} {tag : Nat} {sc : List UInt8}
    {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag [c0, c1] sc) :
    ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop), hdr.tag.toNat = tag ∧ isTaggedScalar p = false ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ F) m := by
  obtain ⟨hdr, F, ht, hns, hm⟩ := lkLiveHeapInv_ctor_arr_o hinv hc
  simp only [array64, sep_emp, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm
  exact ⟨hdr, F, ht, hns, by fperm hm⟩

private theorem lkLiveHeapInv_ctor_cells3 {rt p c0 c1 c2 : BitVec 64} {tag : Nat} {sc : List UInt8}
    {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag [c0, c1, c2] sc) :
    ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop), hdr.tag.toNat = tag ∧ isTaggedScalar p = false ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆
       cell64 (p + 24#64) c2 ⋆ F) m := by
  obtain ⟨hdr, F, ht, hns, hm⟩ := lkLiveHeapInv_ctor_arr_o hinv hc
  simp only [array64, sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
    show (16#64 : BitVec 64) + 8 = 24#64 by decide] at hm
  exact ⟨hdr, F, ht, hns, by fperm hm⟩

private theorem lkLiveHeapInv_ctor_cells4 {rt p c0 c1 c2 c3 : BitVec 64} {tag : Nat}
    {sc : List UInt8} {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag [c0, c1, c2, c3] sc) :
    ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop), hdr.tag.toNat = tag ∧ isTaggedScalar p = false ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆
       cell64 (p + 24#64) c2 ⋆ cell64 (p + 32#64) c3 ⋆ F) m := by
  obtain ⟨hdr, F, ht, hns, hm⟩ := lkLiveHeapInv_ctor_arr_o hinv hc
  simp only [array64, sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
    show (16#64 : BitVec 64) + 8 = 24#64 by decide,
    show (24#64 : BitVec 64) + 8 = 32#64 by decide] at hm
  exact ⟨hdr, F, ht, hns, by fperm hm⟩

private theorem lkLiveHeapInv_sc8_o {p : BitVec 64} {dw : BitVec 64} {b : BitVec 8}
    {o : LkHeapObj} {objs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (h1 : p + BitVec.ofNat 64 (8 + 8 * objs.length) + BitVec.ofNat 64 i64.bytes =
      p + BitVec.ofNat 64 (16 + 8 * objs.length))
    (hm : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
      (array64 (p + 8#64) objs ⋆
       bytes (p + BitVec.ofNat 64 (8 + 8 * objs.length))
         (scalarToBytes i64 dw ++ [b.toNat.toUInt8]) ⋆
       region (p + BitVec.ofNat 64 (17 + 8 * objs.length))
         (o.cap - (17 + 8 * objs.length))) ⋆ F) m) :
    ∃ R : Mem 64 → Prop, (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
      cell (t := i8) (p + BitVec.ofNat 64 (16 + 8 * objs.length)) b ⋆ R) m := by
  have hl := scalarToBytes_length i64 dw
  have happ := eq_append_At (p + BitVec.ofNat 64 (8 + 8 * objs.length)) (scalarToBytes i64 dw)
    [b.toNat.toUInt8] (by rw [hl, List.length_singleton]; decide)
  rw [show bytes (p + BitVec.ofNat 64 (8 + 8 * objs.length))
      (scalarToBytes i64 dw ++ [b.toNat.toUInt8]) =
    (bytes (p + BitVec.ofNat 64 (8 + 8 * objs.length)) (scalarToBytes i64 dw) ⋆
     bytes (p + BitVec.ofNat 64 (8 + 8 * objs.length) +
       BitVec.ofNat 64 (scalarToBytes i64 dw).length) [b.toNat.toUInt8]) from happ,
    hl, h1, bytes_sc8_o] at hm
  exact ⟨_, by fperm hm⟩

private theorem lkLiveHeapInv_binder_info {rt p : BitVec 64} {nm : LkName} {ty bd : LkExpr}
    {bi : LkBinderInfo} {isFor : Bool} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (he : LiveExprIn H p (if isFor then .forallE nm ty bd bi else .lam nm ty bd bi)) :
    lkExprBinderInfoSpec (p, ()) m (fun (r, ()) m' => r = bi.toU8.setWidth 32 ∧ m' = m)
      (fun _ _ _ _ => False) := by
  have h1 : ∃ np tp bp, LkTwoZoneCtor H LkPersistMap.empty p (if isFor then 7 else 6) [np, tp, bp]
      (scalarToBytes i64 (if isFor then LkExpr.forallE nm ty bd bi else LkExpr.lam nm ty bd bi).data
        ++ [bi.toU8.toNat.toUInt8]) := by
    cases isFor <;> (rcases he with ⟨np, tp, bp, hc, _⟩; exact ⟨np, tp, bp, hc⟩)
  obtain ⟨np, tp, bp, _, hns, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩ := h1
  · obtain ⟨F, hm⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm
    have htag67 : o.hdr.tag = 6#8 ∨ o.hdr.tag = 7#8 := by
      cases isFor
      · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using ht))
      · exact Or.inr (BitVec.eq_of_toNat_eq (by simpa using ht))
    simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, List.length_append] at hm
    obtain ⟨R, hm'⟩ := lkLiveHeapInv_sc8_o (p := p)
      (dw := (if isFor then LkExpr.forallE nm ty bd bi else LkExpr.lam nm ty bd bi).data)
      (b := bi.toU8) (objs := [np, tp, bp])
      (by rw [BitVec.add_assoc]; rfl)
      (by simpa [scalarToBytes_length, show i64.bytes = 8 from rfl] using hm)
    dsimp only [lkExprBinderInfoSpec]; refine ⟨hns, o.hdr, R, ?_⟩
    rw [ite_eq_left htag67]; exact ⟨bi.toU8, hm', rfl, rfl⟩
  · cases hp

private theorem lkLiveHeapInv_let_nondep {rt p : BitVec 64} {nm : LkName} {ty val bd : LkExpr}
    {nd : Bool} {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (he : LiveExprIn H p (.letE nm ty val bd nd)) :
    lkExprLetNondepSpec (p, ()) m (fun (r, ()) m' => r = (if nd then 1#32 else 0#32) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  rcases he with ⟨np, tp, vp, bp, ⟨_, hns, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _⟩
  · obtain ⟨F, hm⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm
    have htag8 : o.hdr.tag = 8#8 := BitVec.eq_of_toNat_eq (by simpa using ht)
    let ndB : BitVec 8 := if nd then 1#8 else 0#8
    have hnb : ndB.toNat.toUInt8 = (if nd then (1 : UInt8) else 0) := by cases nd <;> rfl
    simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, List.length_append] at hm
    obtain ⟨R, hm'⟩ := lkLiveHeapInv_sc8_o (p := p) (dw := (LkExpr.letE nm ty val bd nd).data)
      (b := ndB) (objs := [np, tp, vp, bp])
      (by rw [BitVec.add_assoc]; rfl)
      (by rw [hnb]; simpa [scalarToBytes_length, show i64.bytes = 8 from rfl] using hm)
    dsimp only [lkExprLetNondepSpec]; refine ⟨hns, o.hdr, R, ?_⟩
    rw [ite_eq_left htag8]
    exact ⟨ndB, hm', by dsimp only [ndB]; cases nd <;> decide, rfl⟩
  · cases hp

private theorem lkAlgRc_upd_dec1_share_sub {M : Nat} {rt orig e1 : BitVec 64} {e0 : LkExpr}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hFr : LkExtFramed ext F) (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H)
    (hRge : ∀ q, R_pin0 q ≤ R q) (hSt : LkAlgRcState M H (rcAdd1 R e1))
    (horig0 : LiveExprIn H0 orig e0) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapSubEq H' H →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r e0) → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, e1, ()) m (fun _ m1 =>
      lkIncSpec (orig, ()) m1 (fun _ m2 => Q (orig, ()) m2) (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  refine lkAlgRc_dec_pin_sub hFr hPinBase hPin hRge hSt hm
    fun _ H1 m1 hPin1 hSub1 hle1 hSt1 hm1 => ?_
  have horig1 := liveExprIn_mono hPin1.1 horig0
  refine lkAlgRc_inc hSt1 (liveExprIn_liveObjAt horig1) hm1 fun m2 hle2 hSt2 hm2 => ?_
  have horigNe := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some horig1).1
  have hSubAll : LkHeapSubEq (H1.incAtN orig 1) H :=
    lkHeapSubEq_trans (lkHeapSubEq_incAtN H1 orig) hSub1
  exact hQ orig (H1.incAtN orig 1) m2 (lkHeapPin_incAtN orig hPin1) hSubAll
    (hle1.trans (hle2.to_on.anti fun _ _ => trivial))
    (by rw [ite_eq_right horigNe]; exact hSt2) hm2 fun _ => liveExprIn_mono hle2 horig1

private theorem lkAlgRc_upd_dec2_share_sub {M : Nat} {rt orig e1 e2 : BitVec 64} {e0 : LkExpr}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hFr : LkExtFramed ext F) (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H)
    (hRge : ∀ q, R_pin0 q ≤ R q) (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 R e1) e2))
    (horig0 : LiveExprIn H0 orig e0) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapSubEq H' H →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r e0) → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, e1, ()) m (fun _ m1 =>
      lkDecExtCoreSpec (rt, e2, ()) m1 (fun _ m2 =>
        lkIncSpec (orig, ()) m2 (fun _ m3 => Q (orig, ()) m3) (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)) (fun _ _ _ _ => False) := by
  have hSwap : rcAdd1 (rcAdd1 R e1) e2 = rcAdd1 (rcAdd1 R e2) e1 := by
    funext q; simp only [rcAdd1]; omega
  refine lkAlgRc_dec_pin_sub hFr hPinBase hPin
    (fun q => Nat.le_trans (hRge q) (rc_le_add1 R e2 q))
    (hSwap ▸ hSt) hm fun _ H1 m1 hPin1 hSub1 hle1 hSt1 hm1 => ?_
  have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
  have h1 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
    hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
  exact lkAlgRc_upd_dec1_share_sub hFr hPinBase hPin1 hRge hSt1 horig0 hm1
    fun r H2 m2 hPin2 hSub12 hle2 hSt2 hm2 hr =>
      hQ r H2 m2 hPin2 (lkHeapSubEq_trans hSub12 hSub1)
        (h1.trans (hle2.anti fun q hq =>
          heapReach_of_heapLeOn hfpR h1 (fun _ h => TwoZoneReach.root h) q hq))
        hSt2 hm2 hr

private theorem lkRepSlotRc_set_zero_o :
    ∀ {xs : List LkRepEntryVal} {idx : Nat} {ent : LkRepEntryVal}
      (hlt : idx < xs.length) (_ : xs[idx].key = 0#64) (q : BitVec 64),
      lkRepSlotRc (xs.set idx ent) q =
        lkRepSlotRc xs q + if ent.key = 0#64 then 0 else rcUnit ent.val q
  | [], _, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | _ :: _, 0, _, _, h0, _ => by
    simp only [List.getElem_cons_zero] at h0
    simp only [List.set_cons_zero, lkRepSlotRc, h0, ↓reduceIte, Nat.zero_add]; omega
  | _ :: _, idx + 1, _, hlt, h0, q => by
    simp only [List.getElem_cons_succ] at h0
    simp only [List.set_cons_succ, lkRepSlotRc,
      lkRepSlotRc_set_zero_o (Nat.lt_of_succ_lt_succ hlt) h0 q]; omega

private theorem list_mem_set_o {α : Type} {xs : List α} {idx : Nat} {v x : α}
    (hx : x ∈ xs.set idx v) : x ∈ xs ∨ x = v := by
  induction xs generalizing idx with
  | nil => simp at hx
  | cons a as ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at hx
      exact hx.elim Or.inr (fun h => Or.inl (List.mem_cons_of_mem a h))
    | succ k =>
      simp only [List.set_cons_succ, List.mem_cons] at hx
      exact hx.elim (fun h => Or.inl (h ▸ List.mem_cons_self))
        fun h => (ih h).elim (fun h1 => Or.inl (List.mem_cons_of_mem a h1)) Or.inr

private theorem lkRepProbeInsert_some_none_o {slots : List LkRepEntryVal} {mask : Nat}
    {key : BitVec 64} {off : BitVec 32} {idx fuel rIdx : Nat}
    (h : lkRepProbeInsert slots mask key off idx fuel = some (rIdx, none)) :
    ∃ (hlt : rIdx < slots.length), slots[rIdx].key = 0#64 := by
  induction fuel generalizing idx with
  | zero => simp [lkRepProbeInsert] at h
  | succ f ih =>
    unfold lkRepProbeInsert at h
    cases hg : slots[idx]? with
    | none => rw [hg] at h; cases h
    | some ent =>
      rw [hg] at h; dsimp only at h
      have hlt : idx < slots.length := by
        cases hc : decide (idx < slots.length)
        · rw [List.getElem?_eq_none (by simp at hc; omega)] at hg; cases hg
        · simp at hc; exact hc
      have hget : slots[idx]'hlt = ent := by rw [List.getElem?_eq_getElem hlt] at hg; cases hg; rfl
      by_cases hk0 : ent.key = 0#64
      · rw [ite_eq_left hk0] at h; cases h; exact ⟨hlt, hget.symm ▸ hk0⟩
      · rw [ite_eq_right hk0] at h
        by_cases hm : ent.key = key ∧ ent.offset = off
        · rw [ite_eq_left hm] at h; cases h
        · rw [ite_eq_right hm] at h; exact ih h

private theorem cell_to_reg8_o {p v : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v ⋆ F) m) : (region p 8 ⋆ F) m :=
  sep_mono (P := cell64 p v)
    (fun _ hc => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 v.toInt, hc.symm⟩) h

private theorem cell_to_reg4_o {p : BitVec 64} {v : BitVec 32} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i32) p v ⋆ F) m) : (region p 4 ⋆ F) m :=
  sep_mono (P := cell (t := i32) p v)
    (fun _ hc => ⟨Int.toBytes 4 v.toInt, Int.toBytes_length 4 v.toInt, hc.symm⟩) h

private theorem craw_reg408_o {craw a b c : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (h1 : (region craw 384 ⋆ cell64 (craw + 384#64) a ⋆ cell64 (craw + 392#64) b ⋆
      cell64 (craw + 400#64) c ⋆ P) m) : (region craw 408 ⋆ P) m := by
  have a1 := cell_to_reg8_o (by fperm h1 : (cell64 (craw + 384#64) a ⋆ _) m)
  have a2 := cell_to_reg8_o (by fperm a1 : (cell64 (craw + 392#64) b ⋆ _) m)
  have a3 := cell_to_reg8_o (by fperm a2 : (cell64 (craw + 400#64) c ⋆ _) m)
  rw [region_split_at (p := craw) (a := 384) (b := 408) (by decide) (by decide),
    show (408 - 384 : Nat) = 24 from rfl,
    region_split_at (p := craw + 384#64) (a := 8) (b := 24) (by decide) (by decide),
    show craw + 384#64 + BitVec.ofNat 64 8 = craw + 392#64 by rw [BitVec.add_assoc]; rfl,
    show (24 - 8 : Nat) = 16 from rfl,
    region_split_at (p := craw + 392#64) (a := 8) (b := 16) (by decide) (by decide),
    show craw + 392#64 + BitVec.ofNat 64 8 = craw + 400#64 by rw [BitVec.add_assoc]; rfl,
    show (16 - 8 : Nat) = 8 from rfl]
  fperm a3

private theorem lkRepEntriesMem_to_reg_o :
    ∀ {p : BitVec 64} {xs : List LkRepEntryVal} {F : Mem 64 → Prop} {m : Mem 64},
      xs.length * 24 < 2 ^ 64 → (lkRepEntriesMem p xs ⋆ F) m → (region p (xs.length * 24) ⋆ F) m
  | _, [], _, _, _, hm => by simpa [lkRepEntriesMem, region_zero] using hm
  | p, e :: xs, F, m, hlt, hm => by
    simp only [lkRepEntriesMem, List.length_cons] at hm hlt ⊢
    have he24 : (region p 24 ⋆ (lkRepEntriesMem (p + 24#64) xs ⋆ F)) m := by
      have hm0 : (e.atPtr p ⋆ (lkRepEntriesMem (p + 24#64) xs ⋆ F)) m := by fperm hm
      unfold LkRepEntryVal.atPtr at hm0
      have a1 := cell_to_reg8_o (by fperm hm0 : (cell64 p e.key ⋆ _) m)
      have a2 := cell_to_reg4_o (by fperm a1 : (cell (t := i32) (p + 8#64) e.offset ⋆ _) m)
      have a3 := cell_to_reg4_o (by fperm a2 : (cell (t := i32) (p + 12#64) e.pad ⋆ _) m)
      have a4 := cell_to_reg8_o (by fperm a3 : (cell64 (p + 16#64) e.val ⋆ _) m)
      rw [region_split_at (p := p) (a := 8) (b := 24) (by decide) (by decide),
        show (24 - 8 : Nat) = 16 from rfl,
        region_split_at (p := p + 8#64) (a := 4) (b := 16) (by decide) (by decide),
        show p + 8#64 + BitVec.ofNat 64 4 = p + 12#64 by rw [BitVec.add_assoc]; rfl,
        show (16 - 4 : Nat) = 12 from rfl,
        region_split_at (p := p + 12#64) (a := 4) (b := 12) (by decide) (by decide),
        show p + 12#64 + BitVec.ofNat 64 4 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show (12 - 4 : Nat) = 8 from rfl]
      fperm a4
    have h2 := lkRepEntriesMem_to_reg_o (p := p + 24#64) (xs := xs) (F := region p 24 ⋆ F)
      (by omega) (by fperm he24)
    rw [region_split_at (p := p) (a := 24) (b := (xs.length + 1) * 24) (by omega) (by omega),
      show (xs.length + 1) * 24 - 24 = xs.length * 24 by omega]
    fperm h2

/-! ## 1. `LkDfsExprAlloc`-Preserving Exact-RC Expr Constructors (`app`, `binder`, `let`,
`mdata`, `proj`) -/

public section

/-- Unconditionally transitive DFS heap step: every object in `H'` either already existed in `H`
with identical `(pay, tag, other, csSz)` OR satisfies `LkDfsExprTagOk`! -/
@[expose] def LkDfsExprStep (H H' : LkHeapMap) : Prop :=
  ∀ p o', H' p = some o' →
    (∃ o, H p = some o ∧ o'.pay = o.pay ∧ o'.hdr.tag = o.hdr.tag ∧
      o'.hdr.other = o.hdr.other ∧ o'.hdr.csSz = o.hdr.csSz) ∨
    LkDfsExprTagOk o'

theorem lkDfsExprStep_refl (H : LkHeapMap) : LkDfsExprStep H H :=
  fun _ o hp => Or.inl ⟨o, hp, rfl, rfl, rfl, rfl⟩

theorem lkDfsExprStep_of_sub {H H' : LkHeapMap} (h : LkHeapSubEq H' H) : LkDfsExprStep H H' :=
  fun p o' hp' => Or.inl (h p o' hp')

theorem lkDfsExprStep_insert_fresh {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hok : LkDfsExprTagOk eo) : LkDfsExprStep H (H.insert p eo) := fun q o hq => by
  by_cases hqp : q = p
  · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
    exact Or.inr hok
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact Or.inl ⟨o, hq, rfl, rfl, rfl, rfl⟩

theorem lkDfsExprStep_trans {H0 H1 H2 : LkHeapMap}
    (h01 : LkDfsExprStep H0 H1) (h12 : LkDfsExprStep H1 H2) : LkDfsExprStep H0 H2 :=
  fun p o2 hp2 => (h12 p o2 hp2).elim
    (fun ⟨o1, hp1, hpay, htag, hoth, hcs⟩ => (h01 p o1 hp1).elim
      (fun ⟨o0, hp0, hpay0, htag0, hoth0, hcs0⟩ =>
        Or.inl ⟨o0, hp0, hpay.trans hpay0, htag.trans htag0, hoth.trans hoth0, hcs.trans hcs0⟩)
      (fun hok => Or.inr (by unfold LkDfsExprTagOk at hok ⊢; rw [htag, hoth, hpay]; exact hok)))
    Or.inr

theorem lkDfsExprAlloc_step {H0 H1 H2 : LkHeapMap}
    (h01 : LkDfsExprAlloc H0 H1) (h12 : LkDfsExprStep H1 H2) : LkDfsExprAlloc H0 H2 :=
  fun p o2 hp2 h0none => (h12 p o2 hp2).elim
    (fun ⟨o1, hp1, hpay, htag, hoth, _⟩ => by
      have hok := h01 p o1 hp1 h0none
      unfold LkDfsExprTagOk at hok ⊢; rw [htag, hoth, hpay]; exact hok)
    id

theorem lkAlgRc_expr_mk_app_alloc {M : Nat} {rt fn arg : BitVec 64} {fnE argE : LkExpr}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 R fn) arg))
    (hfn : LiveExprIn H fn fnE) (harg : LiveExprIn H arg argE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkDfsExprStep H H' →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.app fnE argE)) → Q (r, ()) m') :
    lkExprMkAppExtSpec (rt, fn, arg, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨fH, _, hmF⟩ := lkLiveHeapInv_extract_expr_data hinv hfn
  obtain ⟨aH, _, hmA⟩ := lkLiveHeapInv_extract_expr_data hinv harg
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨fH, aH, fnE.data, argE.data, regs, live, rm, R0, ⟨_, hmF⟩, ⟨_, hmA⟩, hmU,
    fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl_o regs) hm1
    have hSwap : rcAdd1 (rcAdd1 R fn) arg = rcAdd1 (rcAdd1 R arg) fn := by
      funext q; simp only [rcAdd1]; omega
    refine lkAlgRc_dec_pin_sub hFr hPinBase hPin
      (fun q => Nat.le_trans (hRge q) (rc_le_add1 R arg q))
      (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hPin1 hSub1 hle1 hSt1 hm2 => ?_
    refine lkAlgRc_dec_pin_sub hFr hPinBase hPin1 hRge hSt1 hm2
      fun _ H2 m3 hPin2 hSub2 hle2 hSt2 hm3 => ?_
    have hle1' : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have hle2' : LkHeapLeOn (HeapReach H (rcSupp R)) H1 H2 :=
      hle2.anti fun q hq => heapReach_of_heapLeOn hfpR hle1' (fun _ h => TwoZoneReach.root h) q hq
    exact hQ 0#64 H2 m3 hPin2
      (lkDfsExprStep_of_sub (lkHeapSubEq_trans hSub2 hSub1))
      (hle1'.trans hle2') (by rw [ite_eq_left rfl]; exact hSt2) hm3 fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h32, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 5 2 8, cap := cap,
        pay := .ctor [fn, arg] (scalarToBytes i64 (LkExpr.app fnE argE).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_o (tag := 5) (nObj := 2) (nSc := 8) (cap := cap) (objs := [fn, arg])
        (sc := scalarToBytes i64 (LkExpr.app fnE argE).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) h32 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor2_u64_o, ← lkExprMkAppData_eq_app_data fnE argE]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hListEq : rcAdd1 (rcAdd1 R fn) arg = rcAddList R [fn, arg] := by
      funext q; simp only [rcAddList, rcAdd1]; omega
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have happ : LiveExprIn (H.insert p eo) p (.app fnE argE) :=
      ⟨fn, arg, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveExprIn_mono hle0 hfn, liveExprIn_mono hle0 harg⟩
    obtain ⟨hle, hSt'⟩ := lkAlgRc_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ hc => by cases hc) heoCs
      (fun c hc => by
        dsimp only [eo, LkObjPayload.children] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact liveExprIn_liveObjAt hfn
        · exact liveExprIn_liveObjAt harg)
      (fun e he => by
        have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
          by_cases hqp : q = p; · subst hqp; exact ⟨hp0, hpNs⟩
          · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
        have heq := liveExprIn_func hwf' he happ; subst heq
        exact ⟨Nat.zero_le _, (hSt.2.2.1.2.2 fn fnE hfn).2, (hSt.2.2.1.2.2 arg argE harg).2⟩)
    have hTagOk : LkDfsExprTagOk eo := Or.inr (Or.inl ⟨rfl, rfl⟩)
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh)
      (lkDfsExprStep_insert_fresh hTagOk) hle.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, happ⟩

theorem lkAlgRc_expr_mk_binder_alloc (isFor : Bool) {M : Nat} {rt nm ty body : BitVec 64}
    {nmN : LkName} {tyE bdE : LkExpr} {biE : LkBinderInfo}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) body))
    (hnm : LiveNameIn H nm nmN) (hty : LiveExprIn H ty tyE) (hbd : LiveExprIn H body bdE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkDfsExprStep H H' →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧
        LiveExprIn H' r (if isFor then .forallE nmN tyE bdE biE else .lam nmN tyE bdE biE)) →
      Q (r, ()) m') :
    lkExprMkBinderExtSpec (if isFor then 7 else 6) (if isFor then 31#32 else 29#32)
      (rt, nm, ty, body, biE.toU8.setWidth 32, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨tH, _, hmT⟩ := lkLiveHeapInv_extract_expr_data hinv hty
  obtain ⟨bH, _, hmB⟩ := lkLiveHeapInv_extract_expr_data hinv hbd
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨tH, bH, tyE.data, bdE.data, regs, live, rm, R0, ⟨_, hmT⟩, ⟨_, hmB⟩, hmU,
    fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl_o regs) hm1
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) body = rcAdd1 (rcAdd1 (rcAdd1 R body) ty) nm := by
      funext q; simp only [rcAdd1]; omega
    refine lkAlgRc_dec_pin_sub hFr hPinBase hPin
      (fun q => by have := hRge q; simp only [rcAdd1]; omega)
      (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hPin1 hSub1 hle1 hSt1 hm2 => ?_
    refine lkAlgRc_dec_pin_sub hFr hPinBase hPin1
      (fun q => Nat.le_trans (hRge q) (rc_le_add1 R body q))
      hSt1 hm2 fun _ H2 m3 hPin2 hSub2 hle2 hSt2 hm3 => ?_
    refine lkAlgRc_dec_pin_sub hFr hPinBase hPin2 hRge hSt2 hm3
      fun _ H3 m4 hPin3 hSub3 hle3 hSt3 hm4 => ?_
    have hle1' : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have hle2' : LkHeapLeOn (HeapReach H (rcSupp R)) H1 H2 :=
      hle2.anti fun q hq => heapReach_mono_root (fun _ h => by unfold rcSupp rcAdd1 at *; omega) q
        (heapReach_of_heapLeOn hfpR hle1' (fun _ h => TwoZoneReach.root h) q hq)
    have hle02 := hle1'.trans hle2'
    have hle3' : LkHeapLeOn (HeapReach H (rcSupp R)) H2 H3 :=
      hle3.anti fun q hq => heapReach_of_heapLeOn hfpR hle02 (fun _ h => TwoZoneReach.root h) q hq
    exact hQ 0#64 H3 m4 hPin3
      (lkDfsExprStep_of_sub
        (lkHeapSubEq_trans hSub3 (lkHeapSubEq_trans hSub2 hSub1)))
      (hle02.trans hle3') (by rw [ite_eq_left rfl]; exact hSt3) hm4 fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h48, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let resE : LkExpr := if isFor then .forallE nmN tyE bdE biE else .lam nmN tyE bdE biE
    let tag : Nat := if isFor then 7 else 6
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr tag 3 9, cap := cap,
        pay := .ctor [nm, ty, body] (scalarToBytes i64 resE.data ++ [biE.toU8.toNat.toUInt8]) }
    have htagLe : tag ≤ lkMaxCtorTag := by cases isFor <;> decide
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_o (tag := tag) (nObj := 3) (nSc := 9) (cap := cap) (objs := [nm, ty, body])
        (sc := scalarToBytes i64 resE.data ++ [biE.toU8.toNat.toUInt8])
        htagLe rfl (by decide) (by rw [List.length_append, scalarToBytes_length]; rfl)
        (by decide) h48 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo, resE, tag]
      rw [pay_ctor3_u64_u8_o, ← lkExprBinderData_eq_o isFor nmN tyE bdE biE]
      rw [bi_and3_eq_o] at hm1; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hListEq : rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) body = rcAddList R [nm, ty, body] := by
      funext q; simp only [rcAddList, rcAdd1]; omega
    have hnmLive : LkLiveObjAtH H nm := liveNameIn_liveObjAt_o hnm
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hreal : LiveExprIn (H.insert p eo) p resE := by
      cases isFor <;>
        exact ⟨nm, ty, body,
          ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
          liveNameIn_mono hle0 hnm, liveExprIn_mono hle0 hty, liveExprIn_mono hle0 hbd⟩
    obtain ⟨hle, hSt'⟩ := lkAlgRc_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ hc => by cases hc) heoCs
      (fun c hc => by
        dsimp only [eo, LkObjPayload.children] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact hnmLive
        · exact liveExprIn_liveObjAt hty
        · exact liveExprIn_liveObjAt hbd)
      (fun e he => by
        have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
          by_cases hqp : q = p; · subst hqp; exact ⟨hp0, hpNs⟩
          · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
        have heq := liveExprIn_func hwf' he hreal; subst heq
        cases isFor <;>
          exact ⟨Nat.zero_le _, (hSt.2.2.1.2.2 ty tyE hty).2, (hSt.2.2.1.2.2 body bdE hbd).2⟩)
    have hTagOk : LkDfsExprTagOk eo := by
      cases isFor
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh)
      (lkDfsExprStep_insert_fresh hTagOk) hle.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, hreal⟩

theorem lkAlgRc_expr_mk_let_alloc {M : Nat} {rt nm ty val body : BitVec 64}
    {nmN : LkName} {tyE valE bdE : LkExpr} {nd : Bool}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) val) body))
    (hnm : LiveNameIn H nm nmN) (hty : LiveExprIn H ty tyE)
    (hval : LiveExprIn H val valE) (hbd : LiveExprIn H body bdE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkDfsExprStep H H' →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.letE nmN tyE valE bdE nd)) → Q (r, ()) m') :
    lkExprMkLetExtSpec (rt, nm, ty, val, body, if nd then 1#32 else 0#32, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨tH, _, hmT⟩ := lkLiveHeapInv_extract_expr_data hinv hty
  obtain ⟨vH, _, hmV⟩ := lkLiveHeapInv_extract_expr_data hinv hval
  obtain ⟨bH, _, hmB⟩ := lkLiveHeapInv_extract_expr_data hinv hbd
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨tH, vH, bH, tyE.data, valE.data, bdE.data, regs, live, rm, R0,
    ⟨_, hmT⟩, ⟨_, hmV⟩, ⟨_, hmB⟩, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl_o regs) hm1
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) val) body =
        rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R body) val) ty) nm := by funext q; simp only [rcAdd1]; omega
    refine lkAlgRc_dec_pin_sub hFr hPinBase hPin
      (fun q => by have := hRge q; simp only [rcAdd1]; omega)
      (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hPin1 hSub1 hle1 hSt1 hm2 => ?_
    refine lkAlgRc_dec_pin_sub hFr hPinBase hPin1
      (fun q => by have := hRge q; simp only [rcAdd1]; omega)
      hSt1 hm2 fun _ H2 m3 hPin2 hSub2 hle2 hSt2 hm3 => ?_
    refine lkAlgRc_dec_pin_sub hFr hPinBase hPin2
      (fun q => Nat.le_trans (hRge q) (rc_le_add1 R body q))
      hSt2 hm3 fun _ H3 m4 hPin3 hSub3 hle3 hSt3 hm4 => ?_
    refine lkAlgRc_dec_pin_sub hFr hPinBase hPin3 hRge hSt3 hm4
      fun _ H4 m5 hPin4 hSub4 hle4 hSt4 hm5 => ?_
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have h1 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    have h2 : LkHeapLeOn (HeapReach H (rcSupp R)) H1 H2 :=
      hle2.anti fun q hq => heapReach_mono_root (fun _ h => by unfold rcSupp rcAdd1 at *; omega) q
        (heapReach_of_heapLeOn hfpR h1 (fun _ h => TwoZoneReach.root h) q hq)
    have h02 := h1.trans h2
    have h3 : LkHeapLeOn (HeapReach H (rcSupp R)) H2 H3 :=
      hle3.anti fun q hq => heapReach_mono_root (fun _ h => by unfold rcSupp rcAdd1 at *; omega) q
        (heapReach_of_heapLeOn hfpR h02 (fun _ h => TwoZoneReach.root h) q hq)
    have h03 := h02.trans h3
    have h4 : LkHeapLeOn (HeapReach H (rcSupp R)) H3 H4 :=
      hle4.anti fun q hq => heapReach_of_heapLeOn hfpR h03 (fun _ h => TwoZoneReach.root h) q hq
    have hSubAll : LkHeapSubEq H4 H :=
      lkHeapSubEq_trans hSub4 (lkHeapSubEq_trans hSub3 (lkHeapSubEq_trans hSub2 hSub1))
    exact hQ 0#64 H4 m5 hPin4 (lkDfsExprStep_of_sub hSubAll) (h03.trans h4)
      (by rw [ite_eq_left rfl]; exact hSt4) hm5 fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h56, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let ndB : BitVec 8 := if nd then 1#8 else 0#8
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 8 4 9, cap := cap,
        pay := .ctor [nm, ty, val, body]
          (scalarToBytes i64 (LkExpr.letE nmN tyE valE bdE nd).data ++ [ndB.toNat.toUInt8]) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_o (tag := 8) (nObj := 4) (nSc := 9) (cap := cap) (objs := [nm, ty, val, body])
        (sc := scalarToBytes i64 (LkExpr.letE nmN tyE valE bdE nd).data ++ [ndB.toNat.toUInt8])
        (by decide) rfl (by decide) (by rw [List.length_append, scalarToBytes_length]; rfl)
        (by decide) h56 hcapLt
    have hndEq : (if (if nd then 1#32 else 0#32) != 0#32 then 1#8 else 0#8) = ndB := by
      cases nd <;> decide
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor4_u64_u8_o, ← lkExprLetData_eq_o nmN tyE valE bdE nd]
      rw [hndEq] at hm1; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hListEq : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) val) body =
        rcAddList R [nm, ty, val, body] := by funext q; simp only [rcAddList, rcAdd1]; omega
    have hnmLive : LkLiveObjAtH H nm := liveNameIn_liveObjAt_o hnm
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hreal : LiveExprIn (H.insert p eo) p (.letE nmN tyE valE bdE nd) :=
      ⟨nm, ty, val, body,
        ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth,
          by dsimp only [eo, ndB]; cases nd <;> rfl⟩⟩,
        liveNameIn_mono hle0 hnm, liveExprIn_mono hle0 hty, liveExprIn_mono hle0 hval,
        liveExprIn_mono hle0 hbd⟩
    obtain ⟨hle, hSt'⟩ := lkAlgRc_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ hc => by cases hc) heoCs
      (fun c hc => by
        dsimp only [eo, LkObjPayload.children] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact hnmLive
        · exact liveExprIn_liveObjAt hty
        · exact liveExprIn_liveObjAt hval
        · exact liveExprIn_liveObjAt hbd)
      (fun e he => by
        have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
          by_cases hqp : q = p; · subst hqp; exact ⟨hp0, hpNs⟩
          · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
        have heq := liveExprIn_func hwf' he hreal; subst heq
        exact ⟨Nat.zero_le _, (hSt.2.2.1.2.2 ty tyE hty).2,
          (hSt.2.2.1.2.2 val valE hval).2, (hSt.2.2.1.2.2 body bdE hbd).2⟩)
    have hTagOk : LkDfsExprTagOk eo :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh)
      (lkDfsExprStep_insert_fresh hTagOk) hle.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, hreal⟩

theorem lkAlgRc_expr_mk_mdata_alloc {M : Nat} {rt md e : BitVec 64} {mdV : LkMData} {eE : LkExpr}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 R md) e))
    (hmd : LkListRealizes H LkPersistMap.empty (LkMDataEntryRealizes H LkPersistMap.empty) mdV md)
    (he : LiveExprIn H e eE) (hmdEmpty : mdV = []) (hDepth : lkMDataDepth eE + 1 ≤ M)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkDfsExprStep H H' →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.mdata mdV eE)) → Q (r, ()) m') :
    lkExprMkMDataExtSpec (rt, md, e, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨eH, _, hmE⟩ := lkLiveHeapInv_extract_expr_data hinv he
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨eH, eE.data, regs, live, rm, R0, ⟨_, hmE⟩, hmU,
    fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl_o regs) hm1
    have hSwap : rcAdd1 (rcAdd1 R md) e = rcAdd1 (rcAdd1 R e) md := by
      funext q; simp only [rcAdd1]; omega
    refine lkAlgRc_dec_pin_sub hFr hPinBase hPin
      (fun q => Nat.le_trans (hRge q) (rc_le_add1 R e q))
      (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hPin1 hSub1 hle1 hSt1 hm2 => ?_
    refine lkAlgRc_dec_pin_sub hFr hPinBase hPin1 hRge hSt1 hm2
      fun _ H2 m3 hPin2 hSub2 hle2 hSt2 hm3 => ?_
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have h1 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    have h2 : LkHeapLeOn (HeapReach H (rcSupp R)) H1 H2 :=
      hle2.anti fun q hq => heapReach_of_heapLeOn hfpR h1 (fun _ h => TwoZoneReach.root h) q hq
    exact hQ 0#64 H2 m3 hPin2
      (lkDfsExprStep_of_sub (lkHeapSubEq_trans hSub2 hSub1))
      (h1.trans h2) (by rw [ite_eq_left rfl]; exact hSt2) hm3 fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h32, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 10 2 8, cap := cap,
        pay := .ctor [md, e] (scalarToBytes i64 (LkExpr.mdata mdV eE).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_o (tag := 10) (nObj := 2) (nSc := 8) (cap := cap) (objs := [md, e])
        (sc := scalarToBytes i64 (LkExpr.mdata mdV eE).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) h32 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor2_u64_o, ← lkExprMDataData_eq_o mdV eE]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hListEq : rcAdd1 (rcAdd1 R md) e = rcAddList R [md, e] := by
      funext q; simp only [rcAddList, rcAdd1]; omega
    subst hmdEmpty; have hmd1 : md = 1#64 := hmd
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hreal : LiveExprIn (H.insert p eo) p (.mdata [] eE) :=
      ⟨md, e, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        hmd1, liveExprIn_mono hle0 he⟩
    obtain ⟨hle, hSt'⟩ := lkAlgRc_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ hc => by cases hc) heoCs
      (fun c hc => by
        dsimp only [eo, LkObjPayload.children] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · rw [hmd1]; exact Or.inr (Or.inl (by decide))
        · exact liveExprIn_liveObjAt he)
      (fun ex hex => by
        have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
          by_cases hqp : q = p; · subst hqp; exact ⟨hp0, hpNs⟩
          · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
        have heq := liveExprIn_func hwf' hex hreal; subst heq
        exact ⟨hDepth, rfl, (hSt.2.2.1.2.2 e eE he).2⟩)
    have hTagOk : LkDfsExprTagOk eo :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh)
      (lkDfsExprStep_insert_fresh hTagOk) hle.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, hreal⟩

theorem lkAlgRc_expr_mk_proj_alloc {M : Nat} {rt sn idx e : BitVec 64}
    {snN : LkName} {idxN : Nat} {eE : LkExpr}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 (rcAdd1 R sn) idx) e))
    (hsn : LiveNameIn H sn snN) (hidx : LiveNatIn H idx idxN) (he : LiveExprIn H e eE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkDfsExprStep H H' →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.proj snN idxN eE)) → Q (r, ()) m') :
    lkExprMkProjExtSpec (rt, sn, idx, e, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  have hSnAt := lkTwoZoneExt_liveName_to_hashAt hm hsn
  have hIdxAt := liveNatIn_to_modU64At_o hinv hSt.1 hidx
  obtain ⟨eH, _, hmE⟩ := lkLiveHeapInv_extract_expr_data hinv he
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨snN.hash, BitVec.ofNat 64 idxN, eH, eE.data, regs, live, rm, R0,
    hSnAt, hIdxAt, ⟨_, hmE⟩, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl_o regs) hm1
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R sn) idx) e = rcAdd1 (rcAdd1 (rcAdd1 R e) idx) sn := by
      funext q; simp only [rcAdd1]; omega
    refine lkAlgRc_dec_pin_sub hFr hPinBase hPin
      (fun q => by have := hRge q; simp only [rcAdd1]; omega)
      (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hPin1 hSub1 hle1 hSt1 hm2 => ?_
    refine lkAlgRc_dec_pin_sub hFr hPinBase hPin1
      (fun q => Nat.le_trans (hRge q) (rc_le_add1 R e q))
      hSt1 hm2 fun _ H2 m3 hPin2 hSub2 hle2 hSt2 hm3 => ?_
    refine lkAlgRc_dec_pin_sub hFr hPinBase hPin2 hRge hSt2 hm3
      fun _ H3 m4 hPin3 hSub3 hle3 hSt3 hm4 => ?_
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have h1 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    have h2 : LkHeapLeOn (HeapReach H (rcSupp R)) H1 H2 :=
      hle2.anti fun q hq => heapReach_mono_root (fun _ h => by unfold rcSupp rcAdd1 at *; omega) q
        (heapReach_of_heapLeOn hfpR h1 (fun _ h => TwoZoneReach.root h) q hq)
    have h02 := h1.trans h2
    have h3 : LkHeapLeOn (HeapReach H (rcSupp R)) H2 H3 :=
      hle3.anti fun q hq => heapReach_of_heapLeOn hfpR h02 (fun _ h => TwoZoneReach.root h) q hq
    exact hQ 0#64 H3 m4 hPin3
      (lkDfsExprStep_of_sub
        (lkHeapSubEq_trans hSub3 (lkHeapSubEq_trans hSub2 hSub1)))
      (h02.trans h3) (by rw [ite_eq_left rfl]; exact hSt3) hm4 fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h40, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 11 3 8, cap := cap,
        pay := .ctor [sn, idx, e] (scalarToBytes i64 (LkExpr.proj snN idxN eE).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_o (tag := 11) (nObj := 3) (nSc := 8) (cap := cap) (objs := [sn, idx, e])
        (sc := scalarToBytes i64 (LkExpr.proj snN idxN eE).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) h40 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor3_u64_o, ← lkExprProjData_eq_o snN idxN eE]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hListEq : rcAdd1 (rcAdd1 (rcAdd1 R sn) idx) e = rcAddList R [sn, idx, e] := by
      funext q; simp only [rcAddList, rcAdd1]; omega
    have hsnLive := liveNameIn_liveObjAt_o hsn
    have hidxLive := liveNatIn_liveObjAt_o hidx
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hreal : LiveExprIn (H.insert p eo) p (.proj snN idxN eE) :=
      ⟨sn, idx, e, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveNameIn_mono hle0 hsn, liveNatIn_mono hle0 hidx, liveExprIn_mono hle0 he⟩
    obtain ⟨hle, hSt'⟩ := lkAlgRc_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ hc => by cases hc) heoCs
      (fun c hc => by
        dsimp only [eo, LkObjPayload.children] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact hsnLive
        · exact hidxLive
        · exact liveExprIn_liveObjAt he)
      (fun ex hex => by
        have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
          by_cases hqp : q = p; · subst hqp; exact ⟨hp0, hpNs⟩
          · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
        have heq := liveExprIn_func hwf' hex hreal; subst heq
        exact ⟨Nat.zero_le _, (hSt.2.2.1.2.2 e eE he).2⟩)
    have hTagOk : LkDfsExprTagOk eo :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh)
      (lkDfsExprStep_insert_fresh hTagOk) hle.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, hreal⟩

/-! ## 2. `LkDfsExprStep`-Preserving Exact-RC Pointer-Sharing Updaters -/

theorem lkAlgRc_expr_update_app_alloc {M : Nat} {rt orig nfn narg : BitVec 64}
    {ofnE oargE nfnE nargE : LkExpr} {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 R nfn) narg))
    (horig0 : LiveExprIn H0 orig (.app ofnE oargE))
    (hnfn : LiveExprIn H nfn nfnE) (hnarg : LiveExprIn H narg nargE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkDfsExprStep H H' →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.app nfnE nargE)) → Q (r, ()) m') :
    lkExprUpdateAppExtSpec (rt, orig, nfn, narg, ()) m Q X := by
  have horig := liveExprIn_mono hPin.1 horig0
  rcases horig with ⟨ofn, oarg, hc, hofn, hoarg⟩
  obtain ⟨_, _, _, _, hcells⟩ :=
    lkLiveHeapInv_ctor_cells2 (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hc
  refine ⟨ofn, oarg, _, by fperm hcells, ?_⟩
  by_cases hsame : nfn = ofn ∧ narg = oarg
  · rw [ite_eq_left hsame]; rcases hsame with ⟨rfl, rfl⟩
    have heqF := liveExprIn_func hSt.1 hnfn hofn; subst heqF
    have heqA := liveExprIn_func hSt.1 hnarg hoarg; subst heqA
    exact lkAlgRc_upd_dec2_share_sub hFr hPinBase hPin hRge hSt horig0 hm
      fun r H' m' hPin' hSub' hle hSt' hm' hr =>
        hQ r H' m' hPin' (lkDfsExprStep_of_sub hSub') hle hSt' hm' hr
  · rw [ite_eq_right hsame]
    exact lkAlgRc_expr_mk_app_alloc hFr hPinBase hPin hRge hSt hnfn hnarg hm
      fun r H' m' hPin' hDfs hle hSt' hm' hr => hQ r H' m' hPin' hDfs hle hSt' hm' fun hr0 =>
        (hr hr0).2

theorem lkAlgRc_expr_update_binder_alloc (isFor : Bool) {M : Nat} {rt orig nty nbody : BitVec 64}
    {nmN : LkName} {otyE obdE ntyE nbdE : LkExpr} {bi : LkBinderInfo}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 R nty) nbody))
    (horig0 : LiveExprIn H0 orig
      (if isFor then .forallE nmN otyE obdE bi else .lam nmN otyE obdE bi))
    (hnty : LiveExprIn H nty ntyE) (hnbd : LiveExprIn H nbody nbdE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkDfsExprStep H H' →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r
        (if isFor then .forallE nmN ntyE nbdE bi else .lam nmN ntyE nbdE bi)) → Q (r, ()) m') :
    lkExprUpdateBinderExtSpec (if isFor then 7 else 6) (if isFor then 31#32 else 29#32)
      (rt, orig, nty, nbody, ()) m Q X := by
  have horig := liveExprIn_mono hPin.1 horig0
  have h1 : ∃ nm oty obd sc, LkTwoZoneCtor H LkPersistMap.empty orig (if isFor then 7 else 6)
      [nm, oty, obd] sc ∧ LiveNameIn H nm nmN ∧ LiveExprIn H oty otyE ∧ LiveExprIn H obd obdE := by
    cases isFor <;> (rcases horig with ⟨nm, oty, obd, hc, hnm, hoty, hobd⟩
                     exact ⟨nm, oty, obd, _, hc, hnm, hoty, hobd⟩)
  obtain ⟨nm, oty, obd, sc, hc, hnm, hoty, hobd⟩ := h1
  obtain ⟨_, _, _, _, hcells⟩ :=
    lkLiveHeapInv_ctor_cells3 (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hc
  refine ⟨nm, oty, obd, _, by fperm hcells, ?_⟩
  by_cases hsame : nty = oty ∧ nbody = obd
  · rw [ite_eq_left hsame]; rcases hsame with ⟨rfl, rfl⟩
    have heqT := liveExprIn_func hSt.1 hnty hoty; subst heqT
    have heqB := liveExprIn_func hSt.1 hnbd hobd; subst heqB
    exact lkAlgRc_upd_dec2_share_sub hFr hPinBase hPin hRge hSt horig0 hm
      fun r H' m' hPin' hSub' hle hSt' hm' hr =>
        hQ r H' m' hPin' (lkDfsExprStep_of_sub hSub') hle hSt' hm' hr
  · rw [ite_eq_right hsame]
    refine lkAlgRc_inc hSt (liveNameIn_liveObjAt_o hnm) hm fun m1 hle1 hSt1 hm1 => ?_
    refine lkExprBinderInfoSpec_mono_o
      (lkLiveHeapInv_binder_info (lkTwoZoneExt_to_liveHeapInv hm1 hSt1.2.2.2.2.2.1)
        (liveExprIn_mono hle1 horig)) fun (biW, ()) m2 ⟨hbiEq, hmEq⟩ => ?_
    subst hbiEq; subst hmEq
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R nty) nbody) nm =
        rcAdd1 (rcAdd1 (rcAdd1 R nm) nty) nbody := by funext q; simp only [rcAdd1]; omega
    exact lkAlgRc_expr_mk_binder_alloc isFor hFr hPinBase (lkHeapPin_incAtN nm hPin) hRge
      (hSwap ▸ hSt1) (liveNameIn_mono hle1 hnm)
      (liveExprIn_mono hle1 hnty) (liveExprIn_mono hle1 hnbd) hm1
      fun r H2 m3 hPin2 hDfs12 hle2 hSt2 hm2 hr =>
        hQ r H2 m3 hPin2
          (lkDfsExprStep_trans (lkDfsExprStep_of_sub (lkHeapSubEq_incAtN H nm)) hDfs12)
          (lkAlgRc_upd_trans_inc_o hSt (fun q => by simp only [rcAdd1]; omega) hle1 hle2)
          hSt2 hm2 fun hr0 => (hr hr0).2

theorem lkAlgRc_expr_update_let_alloc {M : Nat} {rt orig nty nval nbody : BitVec 64}
    {nmN : LkName} {otyE ovalE obdE ntyE nvalE nbdE : LkExpr} {nd : Bool}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 (rcAdd1 R nty) nval) nbody))
    (horig0 : LiveExprIn H0 orig (.letE nmN otyE ovalE obdE nd))
    (hnty : LiveExprIn H nty ntyE) (hnval : LiveExprIn H nval nvalE)
    (hnbd : LiveExprIn H nbody nbdE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkDfsExprStep H H' →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.letE nmN ntyE nvalE nbdE nd)) → Q (r, ()) m') :
    lkExprUpdateLetExtSpec (rt, orig, nty, nval, nbody, ()) m Q X := by
  have horig := liveExprIn_mono hPin.1 horig0
  rcases horig with ⟨nm, oty, oval, obd, hc, hnm, hoty, hoval, hobd⟩
  have horig' : LiveExprIn H orig (.letE nmN otyE ovalE obdE nd) :=
    ⟨nm, oty, oval, obd, hc, hnm, hoty, hoval, hobd⟩
  obtain ⟨_, _, _, _, hcells⟩ :=
    lkLiveHeapInv_ctor_cells4 (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hc
  refine ⟨nm, oty, oval, obd, _, by fperm hcells, ?_⟩
  by_cases hsame : nty = oty ∧ nval = oval ∧ nbody = obd
  · rw [ite_eq_left hsame]; rcases hsame with ⟨rfl, rfl, rfl⟩
    have heqT := liveExprIn_func hSt.1 hnty hoty; subst heqT
    have heqV := liveExprIn_func hSt.1 hnval hoval; subst heqV
    have heqB := liveExprIn_func hSt.1 hnbd hobd; subst heqB
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R nty) nval) nbody =
        rcAdd1 (rcAdd1 (rcAdd1 R nval) nbody) nty := by funext q; simp only [rcAdd1]; omega
    refine lkAlgRc_dec_pin_sub hFr hPinBase hPin
      (fun q => by have := hRge q; simp only [rcAdd1]; omega)
      (hSwap ▸ hSt) hm fun _ H1 m1 hPin1 hSub1 hle1 hSt1 hm1 => ?_
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have h1 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    exact lkAlgRc_upd_dec2_share_sub hFr hPinBase hPin1 hRge hSt1 horig0 hm1
      fun r H2 m2 hPin2 hSub12 hle2 hSt2 hm2 hr =>
        hQ r H2 m2 hPin2 (lkDfsExprStep_of_sub (lkHeapSubEq_trans hSub12 hSub1))
          (h1.trans (hle2.anti fun q hq =>
            heapReach_of_heapLeOn hfpR h1 (fun _ h => TwoZoneReach.root h) q hq))
          hSt2 hm2 hr
  · rw [ite_eq_right hsame]
    refine lkAlgRc_inc hSt (liveNameIn_liveObjAt_o hnm) hm fun m1 hle1 hSt1 hm1 => ?_
    refine lkExprLetNondepSpec_mono_o
      (lkLiveHeapInv_let_nondep (lkTwoZoneExt_to_liveHeapInv hm1 hSt1.2.2.2.2.2.1)
        (liveExprIn_mono hle1 horig')) fun (ndW, ()) m2 ⟨hndEq, hmEq⟩ => ?_
    subst hndEq; subst hmEq
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R nty) nval) nbody) nm =
        rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R nm) nty) nval) nbody := by
      funext q; simp only [rcAdd1]; omega
    exact lkAlgRc_expr_mk_let_alloc hFr hPinBase (lkHeapPin_incAtN nm hPin) hRge
      (hSwap ▸ hSt1) (liveNameIn_mono hle1 hnm)
      (liveExprIn_mono hle1 hnty) (liveExprIn_mono hle1 hnval) (liveExprIn_mono hle1 hnbd) hm1
      fun r H2 m3 hPin2 hDfs12 hle2 hSt2 hm2 hr =>
        hQ r H2 m3 hPin2
          (lkDfsExprStep_trans (lkDfsExprStep_of_sub (lkHeapSubEq_incAtN H nm)) hDfs12)
          (lkAlgRc_upd_trans_inc_o hSt (fun q => by simp only [rcAdd1]; omega) hle1 hle2)
          hSt2 hm2 fun hr0 => (hr hr0).2

theorem lkAlgRc_expr_update_mdata_alloc {M : Nat} {rt orig ne : BitVec 64}
    {mdV : LkMData} {oeE neE : LkExpr} {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 R ne))
    (horig0 : LiveExprIn H0 orig (.mdata mdV oeE))
    (hne : LiveExprIn H ne neE) (hDepth : lkMDataDepth neE + 1 ≤ M)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkDfsExprStep H H' →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.mdata mdV neE)) → Q (r, ()) m') :
    lkExprUpdateMDataExtSpec (rt, orig, ne, ()) m Q X := by
  have horig := liveExprIn_mono hPin.1 horig0
  have hmdEmpty : mdV = [] := (hSt.2.2.1.2.2 orig (.mdata mdV oeE) horig).2.1
  rcases horig with ⟨md, oe, hc, hmd, hoe⟩
  obtain ⟨_, _, _, _, hcells⟩ :=
    lkLiveHeapInv_ctor_cells2 (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hc
  refine ⟨md, oe, _, by fperm hcells, ?_⟩
  by_cases hsame : ne = oe
  · rw [ite_eq_left hsame]; subst hsame
    have heqE := liveExprIn_func hSt.1 hne hoe; subst heqE
    exact lkAlgRc_upd_dec1_share_sub hFr hPinBase hPin hRge hSt horig0 hm
      fun r H' m' hPin' hSub' hle hSt' hm' hr =>
        hQ r H' m' hPin' (lkDfsExprStep_of_sub hSub') hle hSt' hm' hr
  · rw [ite_eq_right hsame]
    have hmd1 : md = 1#64 := by subst hmdEmpty; exact hmd
    have hmdLive : LkLiveObjAtH H md := by rw [hmd1]; exact Or.inr (Or.inl (by decide))
    refine lkAlgRc_inc hSt hmdLive hm fun m1 hle1 hSt1 hm1 => ?_
    have hSwap : rcAdd1 (rcAdd1 R ne) md = rcAdd1 (rcAdd1 R md) ne := by
      funext q; simp only [rcAdd1]; omega
    have hmdMono : LkListRealizes (H.incAtN md 1) LkPersistMap.empty
        (LkMDataEntryRealizes (H.incAtN md 1) LkPersistMap.empty) mdV md := by
      subst hmdEmpty; exact hmd1
    exact lkAlgRc_expr_mk_mdata_alloc hFr hPinBase (lkHeapPin_incAtN md hPin) hRge
      (hSwap ▸ hSt1) hmdMono (liveExprIn_mono hle1 hne) hmdEmpty
      hDepth hm1 fun r H2 m2 hPin2 hDfs12 hle2 hSt2 hm2 hr =>
        hQ r H2 m2 hPin2
          (lkDfsExprStep_trans (lkDfsExprStep_of_sub (lkHeapSubEq_incAtN H md)) hDfs12)
          (lkAlgRc_upd_trans_inc_o hSt (fun q => by simp only [rcAdd1]; omega) hle1 hle2)
          hSt2 hm2 fun hr0 => (hr hr0).2

theorem lkAlgRc_expr_update_proj_alloc {M : Nat} {rt orig ne : BitVec 64}
    {snN : LkName} {idxN : Nat} {oeE neE : LkExpr} {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 R ne))
    (horig0 : LiveExprIn H0 orig (.proj snN idxN oeE))
    (hne : LiveExprIn H ne neE) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkDfsExprStep H H' →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.proj snN idxN neE)) → Q (r, ()) m') :
    lkExprUpdateProjExtSpec (rt, orig, ne, ()) m Q X := by
  have horig := liveExprIn_mono hPin.1 horig0
  rcases horig with ⟨sn, ix, oe, hc, hsn, hix, hoe⟩
  obtain ⟨_, _, _, _, hcells⟩ :=
    lkLiveHeapInv_ctor_cells3 (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hc
  refine ⟨sn, ix, oe, _, by fperm hcells, ?_⟩
  by_cases hsame : ne = oe
  · rw [ite_eq_left hsame]; subst hsame
    have heqE := liveExprIn_func hSt.1 hne hoe; subst heqE
    exact lkAlgRc_upd_dec1_share_sub hFr hPinBase hPin hRge hSt horig0 hm
      fun r H' m' hPin' hSub' hle hSt' hm' hr =>
        hQ r H' m' hPin' (lkDfsExprStep_of_sub hSub') hle hSt' hm' hr
  · rw [ite_eq_right hsame]
    have hixLive := liveNatIn_liveObjAt_o hix
    refine lkAlgRc_inc hSt (liveNameIn_liveObjAt_o hsn) hm fun m1 hle1 hSt1 hm1 => ?_
    refine lkAlgRc_inc hSt1 (by
      rcases hixLive with rfl | h1 | ⟨o, ho⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h1)
      · obtain ⟨o', ho', _⟩ := hle1 ix o trivial ho; exact Or.inr (Or.inr ⟨o', ho'⟩)) hm1
      fun m2 hle2 hSt2 hm2 => ?_
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R ne) sn) ix = rcAdd1 (rcAdd1 (rcAdd1 R sn) ix) ne := by
      funext q; simp only [rcAdd1]; omega
    have hle12 : H ⊆_heap (H.incAtN sn 1).incAtN ix 1 := hle1.trans hle2
    have hSub02 : LkHeapSubEq ((H.incAtN sn 1).incAtN ix 1) H :=
      lkHeapSubEq_trans (lkHeapSubEq_incAtN (H.incAtN sn 1) ix) (lkHeapSubEq_incAtN H sn)
    exact lkAlgRc_expr_mk_proj_alloc hFr hPinBase (lkHeapPin_incAtN ix (lkHeapPin_incAtN sn hPin))
      hRge (hSwap ▸ hSt2) (liveNameIn_mono hle12 hsn) (liveNatIn_mono hle12 hix)
      (liveExprIn_mono hle12 hne) hm2 fun r H3 m3 hPin3 hDfs23 hle3 hSt3 hm3 hr =>
        hQ r H3 m3 hPin3 (lkDfsExprStep_trans (lkDfsExprStep_of_sub hSub02) hDfs23)
          (lkAlgRc_upd_trans_inc_o hSt (fun q => by simp only [rcAdd1]; omega) hle1
            (lkAlgRc_upd_trans_inc_o hSt1 (fun q => by simp only [rcAdd1]; omega) hle2 hle3))
          hSt3 hm3 fun hr0 => (hr hr0).2

/-! ## 3. `LkHeapSubEq`-Preserving `LkReplaceCache` Destroy & Insert Wrappers -/

theorem lkRepCacheBuf_rc_destroy_sub {M : Nat} {rt craw : BitVec 64}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {cb : LkRepCacheBuf craw}
    {f : Nat → LkExpr → LkExpr} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hFr : LkExtFramed (if cb.es = craw then ext else ext.erase cb.es)
      (region craw 408 ⋆ F))
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (fun q => R q + lkRepSlotRc cb.slots q))
    (hcb : lkRepCacheWfOn cb ext H f)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cb.mem ⋆ F) m)
    (hQ : ∀ H' m', LkHeapPin H0 H' → LkHeapSubEq H' H →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' → LkAlgRcState M H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (if cb.es = craw then ext else ext.erase cb.es) ⋆
        region craw 408 ⋆ F) m' → Q () m') :
    lkRepCacheDestroyExtSpec (rt, craw, ()) m Q X := by
  let Fc := cell64 (craw + 384#64) cb.es ⋆ cell64 (craw + 392#64) cb.mask ⋆
    cell64 (craw + 400#64) cb.len
  let Rrest : Mem 64 → Prop :=
    if cb.es = craw then F
    else region craw 384 ⋆
      region (cb.es + BitVec.ofNat 64 (cb.slots.length * 24))
        (cb.spilledCap - cb.slots.length * 24) ⋆ F
  have hcbSp : ∀ {H1 : LkHeapMap} {m1}, (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
      cb.mem ⋆ F) m1 → (lkRepEntriesMem cb.es cb.slots ⋆ Fc ⋆
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Rrest)) m1 := fun {H1 m1} hm1 => by
    unfold LkRepCacheBuf.mem at hm1; dsimp only [Fc, Rrest]
    by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hm1 ⊢
      have h1 : lkRepEntriesMem craw cb.slots = lkRepEntriesMem cb.es cb.slots :=
        congrArg (fun x => lkRepEntriesMem x cb.slots) hc.symm
      rw [h1] at hm1; fperm hm1
    · rw [ite_eq_right hc] at hm1 ⊢; fperm hm1
  have hFrLoop : ∀ (xs : List LkRepEntryVal), xs.length = cb.slots.length →
      LkExtFramed ext (lkRepEntriesMem cb.es xs ⋆ Fc ⋆ Rrest) := fun xs hlen => by
    by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hFr; dsimp only [Rrest]; rw [ite_eq_left hc]
      intro p c hp m1 hm1
      have h16 := hcb.2.2.2.2.2.1 hc
      have hreg := lkRepEntriesMem_to_reg_o (p := cb.es) (xs := xs) (by omega)
        (by fperm hm1 : (lkRepEntriesMem cb.es xs ⋆ (Fc ⋆ F)) m1)
      rw [hc, hlen, h16] at hreg
      exact hFr p c hp m1 (craw_reg408_o (by dsimp only [Fc] at hreg; fperm hreg))
    · rw [ite_eq_right hc] at hFr; dsimp only [Rrest]; rw [ite_eq_right hc]
      obtain ⟨hspLe, hspLt, hspExt⟩ := hcb.2.2.2.2.2.2.1 hc
      have hExtEq : ext = (ext.erase cb.es).insert cb.es cb.spilledCap := by
        funext q; by_cases hq : q = cb.es
        · subst hq; simp [AllocMap.insert, hspExt]
        · simp [AllocMap.insert, AllocMap.erase, hq]
      rw [hExtEq]; intro p c hp m1 hm1
      by_cases hpe : p = cb.es
      · subst hpe
        have hr1 := lkRepEntriesMem_to_reg_o (p := cb.es) (xs := xs)
          (by have := hcb.2.2.2.1; omega) (by fperm hm1 : (lkRepEntriesMem cb.es xs ⋆ _) m1)
        rw [hlen] at hr1
        have hr2 : (region cb.es cb.spilledCap ⋆ (region craw 384 ⋆ Fc ⋆ F)) m1 := by
          rw [region_split_at (p := cb.es) (a := cb.slots.length * 24) (b := cb.spilledCap)
            hspLe (by omega)]; fperm hr1
        exact sep_mem_of_left hr2 (fun _ => region_mem_base (by have := hcb.2.2.1; omega))
      · rw [AllocMap.insert_ne _ hpe] at hp
        have hr408 := craw_reg408_o (P := F ⋆ lkRepEntriesMem cb.es xs ⋆
          region (cb.es + BitVec.ofNat 64 (cb.slots.length * 24))
            (cb.spilledCap - cb.slots.length * 24)) (by dsimp only [Fc] at hm1; fperm hm1)
        exact sep_mem_of_left (by fperm hr408 : ((region craw 408 ⋆ F) ⋆ _) m1) (hFr p c hp)
  dsimp only [lkRepCacheDestroyExtSpec]
  refine ⟨cb.es, cb.mask, cb.len, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Rrest, ?_⟩
  rw [ite_eq_right hcb.2.2.2.2.1]
  refine ⟨cb.slots, hcb.1, by have := hcb.2.2.2.1; omega, hcbSp hm, ?_⟩
  have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
  have hloop : ∀ (pref rest : List LkRepEntryVal) (Hk : LkHeapMap) (mk : Mem 64),
      pref.length + rest.length = cb.slots.length →
      LkHeapPin H0 Hk → LkHeapSubEq Hk H → LkHeapLeOn (HeapReach H (rcSupp R)) H Hk →
      LkAlgRcState M Hk (fun q => R q + lkRepSlotRc rest q) →
      (lkRepEntriesMem cb.es (pref ++ rest) ⋆ Fc ⋆
        (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ Rrest)) mk →
      lkRepDestroySlotsExtSpec rt cb.es Fc pref rest mk fun m1 =>
        if cb.es = craw then ∃ R1 : Mem 64 → Prop, (Fc ⋆ R1) m1 ∧ ∀ m',
          (cell64 (craw + 384#64) craw ⋆ cell64 (craw + 392#64) 15#64 ⋆
           cell64 (craw + 400#64) 0#64 ⋆ R1) m' → Q () m'
        else c0MheapFreeSpec (rt, cb.es, ()) m1 (fun _ m2 => ∃ R2 : Mem 64 → Prop, (Fc ⋆ R2) m2 ∧
          ∀ m', (cell64 (craw + 384#64) craw ⋆ cell64 (craw + 392#64) 15#64 ⋆
            cell64 (craw + 400#64) 0#64 ⋆ R2) m' → Q () m') (fun _ _ _ _ => False) := by
    intro pref rest; induction rest generalizing pref with
    | nil =>
      intro Hk mk hlen hPink hSubk hlek hStk hmk
      have hR0 : (fun q => R q + lkRepSlotRc [] q) = R := by funext q; simp [lkRepSlotRc]
      rw [hR0] at hStk; rw [List.append_nil] at hmk
      unfold lkRepDestroySlotsExtSpec; dsimp only; by_cases hc : cb.es = craw
      · rw [ite_eq_left hc]
        have h16 := hcb.2.2.2.2.2.1 hc; dsimp only [Rrest] at hmk; rw [ite_eq_left hc] at hmk
        have hreg := lkRepEntriesMem_to_reg_o (p := cb.es) (xs := pref) (by omega)
          (by fperm hmk : (lkRepEntriesMem cb.es pref ⋆ _) mk)
        rw [hc, show pref.length = 16 by simp at hlen; omega] at hreg
        refine ⟨LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ region craw 384 ⋆ F,
          by fperm hreg, fun m' hm' => ?_⟩
        exact hQ Hk m' hPink hSubk hlek hStk
          (by rw [ite_eq_left hc]; have := craw_reg408_o (by fperm hm'); fperm this)
      · rw [ite_eq_right hc]; obtain ⟨hspLe, hspLt, hspExt⟩ := hcb.2.2.2.2.2.2.1 hc
        dsimp only [Rrest] at hmk; rw [ite_eq_right hc] at hmk
        have hreg := lkRepEntriesMem_to_reg_o (p := cb.es) (xs := pref)
          (by have := hcb.2.2.2.1; simp at hlen; omega)
          (by fperm hmk : (lkRepEntriesMem cb.es pref ⋆ _) mk)
        rw [show pref.length = cb.slots.length by simp at hlen; omega] at hreg
        have hregSp : (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ region cb.es cb.spilledCap ⋆
            (Fc ⋆ region craw 384 ⋆ F)) mk := by
          rw [region_split_at (p := cb.es) (a := cb.slots.length * 24) (b := cb.spilledCap)
            hspLe (by omega)]; fperm hreg
        have hFrF : LkExtFramed (ext.erase cb.es) (Fc ⋆ region craw 384 ⋆ F) := by
          rw [ite_eq_right hc] at hFr; intro p c hp m1 hm1
          exact hFr p c hp m1 (craw_reg408_o (by dsimp only [Fc] at hm1; fperm hm1))
        refine lkTwoZoneExt_free_buf hcb.2.2.2.2.1 (by have := hcb.2.2.1; omega) hspExt hFrF
          hregSp fun m2 hm2 => ⟨LkTwoZoneExtInv rt Hk LkPersistMap.empty (ext.erase cb.es) ⋆
            region craw 384 ⋆ F, by fperm hm2, fun m' hm' =>
            hQ Hk m' hPink hSubk hlek hStk
              (by rw [ite_eq_right hc]; have := craw_reg408_o (by fperm hm'); fperm this)⟩
    | cons ent rest ih =>
      intro Hk mk hlen hPink hSubk hlek hStk hmk; unfold lkRepDestroySlotsExtSpec
      by_cases hk0 : ent.key = 0#64
      · rw [ite_eq_left hk0]
        have hEqRc : (fun q => R q + lkRepSlotRc (ent :: rest) q) =
            (fun q => R q + lkRepSlotRc rest q) := by
          funext q; simp [lkRepSlotRc, hk0]
        rw [hEqRc] at hStk
        exact ih (pref ++ [ent]) Hk mk (by simp at hlen ⊢; omega) hPink hSubk hlek hStk
          (by simpa [List.append_assoc] using hmk)
      · rw [ite_eq_right hk0]
        have hEqRc : (fun q => R q + lkRepSlotRc (ent :: rest) q) =
            rcAdd1 (fun q => R q + lkRepSlotRc rest q) ent.val := by
          funext q; simp only [lkRepSlotRc, ite_eq_right hk0, rcAdd1, rcUnit]; omega
        refine lkAlgRc_dec_pin_sub (hFrLoop (pref ++ ent :: rest) (by simp at hlen ⊢; omega))
          hPinBase hPink (fun q => Nat.le_trans (hRge q) (Nat.le_add_right _ _))
          (hEqRc ▸ hStk) (by fperm hmk) fun _ H1 m1 hPin1 hSub1 hle1 hSt1 hm1 => ?_
        have hle1' : LkHeapLeOn (HeapReach H (rcSupp R)) Hk H1 :=
          hle1.anti fun q hq => heapReach_mono_root
            (fun _ h => by unfold rcSupp at h ⊢; dsimp only at h ⊢; omega) q
            (heapReach_of_heapLeOn hfpR hlek (fun _ h => TwoZoneReach.root h) q hq)
        exact ⟨LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Rrest, by fperm hm1, fun m2 hm2 =>
          ih (pref ++ [⟨0#64, ent.offset, ent.pad, 1#64⟩]) H1 m2 (by simp at hlen ⊢; omega)
            hPin1 (lkHeapSubEq_trans hSub1 hSubk) (hlek.trans hle1') hSt1
            (by simpa [List.append_assoc] using hm2)⟩
  exact hloop [] cb.slots H m (by simp) hPin (lkHeapSubEq_refl H) (LkHeapLeOn.refl _ H) hSt
    (by simpa using hcbSp hm)

theorem lkRepCacheBuf_rc_insert_sub {M : Nat} {rt craw key val : BitVec 64} {off : BitVec 32}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {cb : LkRepCacheBuf craw}
    {e : LkExpr} {f : Nat → LkExpr → LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcExt : ext craw ≠ none)
    (hFrSpill : cb.es ≠ craw → LkExtFramed (ext.erase cb.es)
      (region craw 384 ⋆ cell64 (craw + 384#64) cb.es ⋆ cell64 (craw + 392#64) cb.mask ⋆
       cell64 (craw + 400#64) cb.len ⋆ F))
    (hSt : LkAlgRcState M H (fun q => R q + lkRepSlotRc cb.slots q))
    (hcb : lkRepCacheWfOn cb ext H f)
    (he : LiveExprIn H key e) (hv : LiveExprIn H val (f off.toNat e))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cb.mem ⋆ F) m)
    (hQ : ∀ r H' ext' (cb' : LkRepCacheBuf craw) m',
      LkHeapPin H H' → LkHeapSubEq H' H →
      ((cb'.es = cb.es ∧ ext' = ext) ∨
        (cb'.es ≠ craw ∧ ext cb'.es = none ∧
         ext' = (if cb.es = craw then ext else ext.erase cb.es).insert cb'.es cb'.spilledCap)) →
      lkRepCacheWfOn cb' ext' H' f →
      (∀ ent ∈ cb'.slots, ent.key ≠ 0#64 →
        (∃ e' ∈ cb.slots, e'.key = ent.key) ∨ ent.key = key) →
      LkAlgRcState M H' (fun q => R q + lkRepSlotRc cb'.slots q) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ cb'.mem ⋆ F) m' → Q (r, ()) m') :
    lkRepCacheInsertRcSpec (rt, craw, key, off, val, ()) m Q X := by
  have hk0 : key ≠ 0#64 := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).1
  dsimp only [lkRepCacheInsertRcSpec]; rw [ite_eq_right hk0]
  have hAfter : ∀ (ext1 : AllocMap) (cb1 : LkRepCacheBuf craw) (m1 : Mem 64),
      ((cb1.es = cb.es ∧ ext1 = ext) ∨
        (cb1.es ≠ craw ∧ ext cb1.es = none ∧
         ext1 = (if cb.es = craw then ext else ext.erase cb.es).insert cb1.es cb1.spilledCap)) →
      lkRepCacheWfOn cb1 ext1 H f →
      (∀ ent ∈ cb1.slots, ent.key ≠ 0#64 → ∃ e' ∈ cb.slots, e'.key = ent.key) →
      (∀ q, lkRepSlotRc cb1.slots q = lkRepSlotRc cb.slots q) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ cb1.mem ⋆ F) m1 →
      lkRepInsertAfterGrowRcSpec rt craw key off val m1 Q :=
    fun ext1 cb1 m1 hExt1 hcb1 hKsub hRc1 hm1 => by
    let R1 : Mem 64 → Prop :=
      if cb1.es = craw then F
      else region craw 384 ⋆
        region (cb1.es + BitVec.ofNat 64 (cb1.slots.length * 24))
          (cb1.spilledCap - cb1.slots.length * 24) ⋆ F
    have hsp1 : ∀ {H' : LkHeapMap} {slots' : List LkRepEntryVal} {len' : BitVec 64} {m'},
        slots'.length = cb1.slots.length →
        ((LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆
          ({ cb1 with slots := slots', len := len' } : LkRepCacheBuf craw).mem ⋆ F) m' ↔
         (cell64 (craw + 384#64) cb1.es ⋆ cell64 (craw + 392#64) cb1.mask ⋆
          cell64 (craw + 400#64) len' ⋆ lkRepEntriesMem cb1.es slots' ⋆
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆ R1)) m') :=
      fun {H' slots' len' m'} hsl => by
      unfold LkRepCacheBuf.mem; dsimp only [R1]; by_cases hc : cb1.es = craw
      · rw [ite_eq_left hc, ite_eq_left hc, hc]; exact ⟨fun h => by fperm h, fun h => by fperm h⟩
      · rw [ite_eq_right hc, ite_eq_right hc, hsl]; exact ⟨fun h => by fperm h, fun h => by fperm h⟩
    have hSt1 : LkAlgRcState M H (fun q => R q + lkRepSlotRc cb1.slots q) := by
      have hEq : (fun q => R q + lkRepSlotRc cb1.slots q) =
          (fun q => R q + lkRepSlotRc cb.slots q) := by funext q; rw [hRc1 q]
      exact hEq ▸ hSt
    refine ⟨cb1.es, cb1.mask, cb1.len, cb1.slots,
      LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ R1,
      hcb1.1, by have := hcb1.2.2.2.1; omega, (hsp1 rfl).mp hm1, ?_⟩
    cases hp : lkRepProbeInsert cb1.slots cb1.mask.toNat key off
        ((lkRepHash key off &&& cb1.mask).toNat) cb1.slots.length with
    | none =>
      exact hQ 0#64 H ext1 cb1 m1 (lkHeapPin_refl H) (lkHeapSubEq_refl H) hExt1 hcb1
        (fun ent hE hk => Or.inl (hKsub ent hE hk)) hSt1 hm1
    | some p =>
      rcases p with ⟨idx, mv⟩; cases mv with
      | some _ =>
        exact hQ 1#64 H ext1 cb1 m1 (lkHeapPin_refl H) (lkHeapSubEq_refl H) hExt1 hcb1
          (fun ent hE hk => Or.inl (hKsub ent hE hk)) hSt1 hm1
      | none =>
        obtain ⟨hidxLt, hkey0⟩ := lkRepProbeInsert_some_none_o hp
        refine lkAlgRc_inc hSt1 (liveExprIn_liveObjAt hv) (by fperm hm1) fun m2 hle2 hSt2 hm2 => ?_
        refine ⟨LkTwoZoneExtInv rt _ LkPersistMap.empty ext1 ⋆ R1,
          (hsp1 rfl).mp (by fperm hm2), fun m3 hm3 => ?_⟩
        let cb2 : LkRepCacheBuf craw :=
          { cb1 with len := cb1.len + 1#64, slots := cb1.slots.set idx ⟨key, off, 0#32, val⟩ }
        have hRc2 : rcAdd1 (fun q => R q + lkRepSlotRc cb1.slots q) val =
            (fun q => R q + lkRepSlotRc cb2.slots q) := by
          funext q; dsimp only [cb2]; rw [lkRepSlotRc_set_zero_o hidxLt hkey0 q, ite_eq_right hk0]
          simp only [rcAdd1, rcUnit]; omega
        have hcb2 : lkRepCacheWfOn cb2 ext1 (H.incAtN val 1) f := by
          rcases hcb1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
          refine ⟨by simpa [cb2] using a1, by simpa [cb2] using a2, by simpa [cb2] using a3,
            by simpa [cb2] using a4, a5, by simpa [cb2] using a6, by simpa [cb2] using a7,
            fun ent hE hk => (list_mem_set_o hE).elim (fun h0 =>
              let ⟨e', heK, heV⟩ := a8 ent h0 hk
              ⟨e', liveExprIn_mono hle2 heK, liveExprIn_mono hle2 heV⟩)
              fun he' => he' ▸ ⟨e, liveExprIn_mono hle2 he, liveExprIn_mono hle2 hv⟩⟩
        exact hQ 1#64 _ ext1 cb2 m3 (lkHeapPin_incAtN val (lkHeapPin_refl H))
          (lkHeapSubEq_incAtN H val) hExt1 hcb2
          (fun ent hE hk => (list_mem_set_o hE).elim
            (fun h0 => Or.inl (hKsub ent h0 hk)) (fun he => Or.inr (he ▸ rfl)))
          (hRc2 ▸ hSt2) ((hsp1 (by simp)).mpr hm3)
  have hHdr0 : ∃ R0, (cell64 (craw + 392#64) cb.mask ⋆ cell64 (craw + 400#64) cb.len ⋆ R0) m := by
    unfold LkRepCacheBuf.mem at hm; by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hm; exact ⟨_, by fperm hm⟩
    · rw [ite_eq_right hc] at hm; exact ⟨_, by fperm hm⟩
  obtain ⟨R0, hR0⟩ := hHdr0; refine ⟨cb.mask, cb.len, R0, hR0, ?_⟩
  by_cases hneed : (cb.mask + 1#64).ult ((cb.len + 1#64) * 2#64) = true
  · rw [ite_eq_left hneed]
    refine ⟨H, ext, cb, F, hcb.1, hcb.2.1, hcb.2.2.1, hcb.2.2.2.1, hcb.2.2.2.2.1, hcExt,
      hcb.2.2.2.2.2.1, fun hne => let ⟨a, b, c⟩ := hcb.2.2.2.2.2.2.1 hne; ⟨a, b, c, hFrSpill hne⟩,
      hm, fun gr ext1 cb1 m1 hgr0 hgr1 hm1 => ?_⟩
    dsimp only; by_cases hg0 : gr = 0#64
    · rw [ite_eq_left hg0]; obtain ⟨rfl, rfl⟩ := hgr0 hg0
      exact hQ 0#64 H ext1 cb1 m1 (lkHeapPin_refl H) (lkHeapSubEq_refl H) (Or.inl ⟨rfl, rfl⟩) hcb
        (fun ent hE _ => Or.inl ⟨ent, hE, rfl⟩) hSt hm1
    · rw [ite_eq_right hg0]
      obtain ⟨_, hes1, hneC1, hExtNone1, hm1', hpow1, hlen1, hmax1, _, hspLe1, hspLt1, hExtEq1,
        hsub1, hrc1⟩ := hgr1 hg0
      have hcb1 : lkRepCacheWfOn cb1 ext1 H f :=
        ⟨hm1', hpow1, by have := hcb.2.2.1; omega, hmax1, hes1, fun h => absurd h hneC1,
          fun _ => ⟨hspLe1, hspLt1, by rw [hExtEq1, AllocMap.insert_self]⟩,
          fun ent hE hk => let ⟨e', he'M, hkE, hoE, hvE⟩ := hsub1 ent hE hk
            let ⟨e0, h1, h2⟩ := hcb.2.2.2.2.2.2.2 e' he'M (by rw [hkE]; exact hk)
            ⟨e0, hkE ▸ h1, hoE ▸ hvE ▸ h2⟩⟩
      exact hAfter ext1 cb1 m1 (Or.inr ⟨hneC1, hExtNone1, hExtEq1⟩) hcb1
        (fun ent hE hk => let ⟨e', hm', hk', _, _⟩ := hsub1 ent hE hk; ⟨e', hm', hk'⟩) hrc1 hm1
  · rw [ite_eq_right hneed]
    exact hAfter ext cb m (Or.inl ⟨rfl, rfl⟩) hcb (fun ent hE _ => ⟨ent, hE, rfl⟩) (fun _ => rfl) hm

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 LkDfsExprStep
#assert_std3 lkDfsExprStep_refl
#assert_std3 lkDfsExprStep_of_sub
#assert_std3 lkDfsExprStep_insert_fresh
#assert_std3 lkDfsExprStep_trans
#assert_std3 lkDfsExprAlloc_step
#assert_std3 lkAlgRc_expr_mk_app_alloc
#assert_std3 lkAlgRc_expr_mk_binder_alloc
#assert_std3 lkAlgRc_expr_mk_let_alloc
#assert_std3 lkAlgRc_expr_mk_mdata_alloc
#assert_std3 lkAlgRc_expr_mk_proj_alloc
#assert_std3 lkAlgRc_expr_update_app_alloc
#assert_std3 lkAlgRc_expr_update_binder_alloc
#assert_std3 lkAlgRc_expr_update_let_alloc
#assert_std3 lkAlgRc_expr_update_mdata_alloc
#assert_std3 lkAlgRc_expr_update_proj_alloc
#assert_std3 lkRepCacheBuf_rc_destroy_sub
#assert_std3 lkRepCacheBuf_rc_insert_sub

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillDfsOps
