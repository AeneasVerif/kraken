/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inclusive-MPZ Expr & Level Constructor Steps (`SingleFile/UnivMpzBoundLeCtors`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) inclusive-MPZ
(`LkAlgHeapInvLe`) mirrors of all `7` core Expr & Level constructor step lemmas:
`lkAlgLe_expr_mk_{bvar,app,binder,let,mdata,proj}` and `lkAlgLe_level_mk_bin_raw`, each exposing
`LkHeapNoNewMpzStep` / exact `LkHeapSubClosed` preservation!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors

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
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
  (LkHeapMpzBoundLe LkAlgHeapInvLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeCtors leaked arch imports: {arch.toList}"

/-! ## 0. Private Payload, `Expr.Data`, `Level.Data`, & Address Helpers -/

private theorem array64_to_region_c : ∀ {p : BitVec 64} {xs : List (BitVec 64)} {F : Mem 64 → Prop}
    {m : Mem 64}, 8 * xs.length < 2 ^ 64 → (array64 p xs ⋆ F) m → (region p (8 * xs.length) ⋆ F) m
  | _, [], _, _, _, hm => by simpa [array64, region_zero] using hm
  | p, x :: xs, F, m, hlt, hm => by
    rw [array64_cons] at hm; simp only [List.length_cons] at hlt ⊢
    have h1 : (region p 8 ⋆ (array64 (p + 8) xs ⋆ F)) m :=
      sep_mono (P := cell64 p x)
        (fun _ hc => ⟨Int.toBytes 8 x.toInt, Int.toBytes_length 8 x.toInt, hc.symm⟩) (by fperm hm)
    have h2 := array64_to_region_c (p := p + 8) (xs := xs) (F := region p 8 ⋆ F)
      (by omega) (by fperm h1)
    rw [region_split_at (p := p) (a := 8) (b := 8 * (xs.length + 1)) (by omega) (by omega),
      show 8 * (xs.length + 1) - 8 = 8 * xs.length by omega]
    change (region p 8 ⋆ region (p + 8) (8 * xs.length) ⋆ F) m; fperm h2

private theorem array64_extract_cell_c : ∀ {p : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}, (hi : i < xs.length) → 8 * xs.length < 2 ^ 64 →
    (array64 p xs ⋆ F) m → ∃ R, (cell64 (p + BitVec.ofNat 64 (8 * i)) xs[i] ⋆ R) m
  | p, x :: xs, 0, F, _, _, _, hm => by
    rw [array64_cons] at hm; refine ⟨array64 (p + 8) xs ⋆ F, ?_⟩
    simp only [Nat.mul_zero, List.getElem_cons_zero]
    change (cell64 (p + 0#64) x ⋆ _) _; rw [BitVec.add_zero]; fperm hm
  | p, _ :: xs, i + 1, _, _, hi, hlt, hm => by
    rw [array64_cons] at hm; simp only [List.length_cons] at hlt ⊢
    obtain ⟨R, hR⟩ := array64_extract_cell_c (p := p + 8) (xs := xs) (i := i)
      (Nat.lt_of_succ_lt_succ hi) (by omega) (by fperm hm)
    have ha : p + 8 + BitVec.ofNat 64 (8 * i) = p + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (8 : BitVec 64).toNat = 8 from rfl]; omega
    rw [ha] at hR; exact ⟨R, hR⟩

private theorem sameRegionsGeom_refl_c (regs : List RegionEntry) : SameRegionsGeom regs regs :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

private theorem liveNameIn_liveObjAt_c {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (hnm : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous =>
    dsimp only [LiveNameIn, LkName.Realizes] at hnm; subst hnm; exact Or.inr (Or.inl (by decide))
  | str _ _ | num _ _ =>
    rcases hnm with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem bytes_sc64_c (p v : BitVec 64) : bytes p (scalarToBytes i64 v) = cell64 p v := rfl

private theorem bytes_sc8_c (p : BitVec 64) (b : BitVec 8) :
    bytes p [b.toNat.toUInt8] = cell (t := i8) p b := by
  funext m; have hb := b.isLt
  have h1 : Int.toBytes 1 b.toInt = [b.toNat.toUInt8] := by
    change [UInt8.ofNat (b.toInt % 256).toNat] = [UInt8.ofNat b.toNat]
    congr 2; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  change (bytes p [b.toNat.toUInt8] m) = (Eq ((Int.toBytes 1 b.toInt).At p) m); rw [h1]; rfl

private theorem pay_ctor1_u64_c (p c0 d : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [c0] (scalarToBytes i64 d)).atPtr p cap =
    (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) d ⋆ region (p + 24#64) (cap - 24)) := by
  funext m; have hl := scalarToBytes_length i64 d
  simp only [LkObjPayload.atPtr, array64, List.length_singleton, hl, bytes_sc64_c, sep_emp]
  rfl

private theorem pay_ctor2_u64_c (p c0 c1 d : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [c0, c1] (scalarToBytes i64 d)).atPtr p cap =
    (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) d ⋆
     region (p + 32#64) (cap - 32)) := by
  funext m; have hl := scalarToBytes_length i64 d
  simp only [LkObjPayload.atPtr, array64, List.length_cons, List.length_nil, hl, bytes_sc64_c,
    sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide]
  rfl

private theorem pay_ctor3_u64_c (p c0 c1 c2 d : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [c0, c1, c2] (scalarToBytes i64 d)).atPtr p cap =
    (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) c2 ⋆
     cell64 (p + 32#64) d ⋆ region (p + 40#64) (cap - 40)) := by
  funext m; have hl := scalarToBytes_length i64 d
  simp only [LkObjPayload.atPtr, array64, List.length_cons, List.length_nil, hl, bytes_sc64_c,
    sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
    show (16#64 : BitVec 64) + 8 = 24#64 by decide]
  change (cell64 (p + 8#64) c0 ⋆ (cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) c2) ⋆
    cell64 (p + 32#64) d ⋆ region (p + 40#64) (cap - 40)) m = _
  apply propext; constructor <;> (intro h; fperm h)

private theorem pay_ctor3_u64_u8_c (p c0 c1 c2 d : BitVec 64) (b : BitVec 8) (cap : Nat) :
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
    bytes_sc64_c, bytes_sc8_c]
  apply propext; constructor <;> (intro h; fperm h)

private theorem pay_ctor4_u64_u8_c (p c0 c1 c2 c3 d : BitVec 64) (b : BitVec 8) (cap : Nat) :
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
    bytes_sc64_c, bytes_sc8_c]
  apply propext; constructor <;> (intro h; fperm h)

private theorem ctor_obj_wf_cs_c {tag nObj nSc cap : Nat} {objs : List (BitVec 64)}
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
    rw [← hno, ← hns] at hcs hcapGe ⊢
    exact lkObjCsSzWf_mkCtor hcs hcapGe
  refine ⟨⟨by rw [htagN]; exact htag, by rw [hothN, hno], by rw [hno]; exact hnoLe,
      by rw [hno, hns]; omega, hcapLe⟩,
    hcsWf, rfl, by unfold lkMkCtorHdr; exact (by decide : (1#32 : BitVec 32) ≠ 0#32), htagN, hothN⟩

private theorem lkExprMkDataFlags_eq_c (h : BitVec 32) (bvr dp : Nat) (d : BitVec 64) :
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

private theorem lkDataHas_or_c (a b : BitVec 64) :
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

private theorem lkExprBinderData_eq_c (isFor : Bool) (nm : LkName) (ty bd : LkExpr)
    (bi : LkBinderInfo) :
    lkExprBinderData (if isFor then 31#32 else 29#32) ty.data bd.data =
      (if isFor then LkExpr.forallE nm ty bd bi else LkExpr.lam nm ty bd bi).data := by
  cases isFor <;>
    (simp only [↓reduceIte, Bool.false_eq_true]
     dsimp only [lkExprBinderData, LkExpr.data]
     rw [lkExprMkDataFlags_eq_c]; simp only [lkDataHas_or_c])

private theorem lkExprLetData_eq_c (nm : LkName) (ty val bd : LkExpr) (nd : Bool) :
    lkExprLetData ty.data val.data bd.data (if nd then 1#32 else 0#32) =
      (LkExpr.letE nm ty val bd nd).data := by
  dsimp only [lkExprLetData, LkExpr.data]; rw [lkExprMkDataFlags_eq_c]
  cases nd <;> simp only [lkDataHas_or_c] <;> rfl

private theorem lkExprMDataData_eq_c (md : LkMData) (e : LkExpr) :
    lkExprMDataData e.data = (LkExpr.mdata md e).data := by
  dsimp only [lkExprMDataData, LkExpr.data]; rw [lkExprMkDataFlags_eq_c]

private theorem lkExprProjData_eq_c (sn : LkName) (idx : Nat) (e : LkExpr) :
    lkExprProjData sn.hash (BitVec.ofNat 64 idx) e.data = (LkExpr.proj sn idx e).data := by
  dsimp only [lkExprProjData, LkExpr.data]; rw [lkExprMkDataFlags_eq_c]

private theorem lkLevelBinData_max_eq_c (u v : LkLevel) :
    lkLevelBinData 2251#64 u.data v.data = (LkLevel.max u v).data := rfl

private theorem lkLevelBinData_imax_eq_c (u v : LkLevel) :
    lkLevelBinData 2267#64 u.data v.data = (LkLevel.imax u v).data := rfl

private theorem bi_and3_eq_c (bi : LkBinderInfo) :
    ((bi.toU8.setWidth 32 &&& 3#32).setWidth 8) = bi.toU8 := by
  cases bi <;> decide

private theorem liveNatIn_to_modU64At_c {rt p : BitVec 64} {n : Nat} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hwf : LkHeapWf H) (hn : LiveNatIn H p n) :
    lkNatModU64At p (BitVec.ofNat 64 n) m := by
  unfold lkNatModU64At
  rcases hn with (⟨hsm, rfl⟩ |
      ⟨hgt, o, ma, ms, md, ls, lc, ho, _, hpay, hmd0, hms, hpos, _, hval⟩) | ⟨_, _, _, _, hp, _⟩
  · have hsc : isTaggedScalar (lkBox (BitVec.ofNat 64 n)) = true := by
      unfold isTaggedScalar lkBox
      have h0 : ((BitVec.ofNat 64 n <<< (1 : Nat)) &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft,
          show (1#64 : BitVec 64).toNat = 1 from rfl, show (0#64 : BitVec 64).toNat = 0 from rfl,
          Nat.and_one_is_mod, Nat.shiftLeft_eq, Nat.pow_one]
        omega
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

private theorem liveLevel_getOffset_le_depth : ∀ (u : LkLevel), u.getOffset ≤ u.structDepth
  | .zero | .param _ | .mvar _ | .max _ _ | .imax _ _ => Nat.zero_le _
  | .succ u' => Nat.succ_le_succ (liveLevel_getOffset_le_depth u')

private theorem liveLevel_depthBounded_offset_lt {u : LkLevel} (hdb : u.DepthBounded) :
    u.getOffset < 2 ^ 64 := by
  have h1 := liveLevel_getOffset_le_depth u
  have h2 : u.structDepth ≤ lkLevelMaxDepth := hdb
  unfold lkLevelMaxDepth at h2; omega

private theorem liveLevel_zero_iff_c {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (hu : LiveLevelIn H p u) : (p = 1#64 ↔ u = .zero) ∧ (isTaggedScalar p = true ↔ u = .zero) := by
  cases u with
  | zero =>
    dsimp only [LiveLevelIn, LkLevel.Realizes] at hu; subst hu
    exact ⟨by simp, by simp [isTaggedScalar]⟩
  | succ _ | param _ | mvar _ =>
    rcases hu with ⟨_, ⟨_, hns, _⟩, _⟩
    exact ⟨⟨fun h => by rw [h] at hns; simp [isTaggedScalar] at hns, fun h => by cases h⟩,
      ⟨fun h => (by rw [hns] at h; cases h), fun h => by cases h⟩⟩
  | max _ _ | imax _ _ =>
    rcases hu with ⟨_, _, ⟨_, hns, _⟩, _⟩
    exact ⟨⟨fun h => by rw [h] at hns; simp [isTaggedScalar] at hns, fun h => by cases h⟩,
      ⟨fun h => (by rw [hns] at h; cases h), fun h => by cases h⟩⟩

public section

/-- Exact non-MPZ child provenance for a single constructor/update step (`H → H'`). -/
@[expose] def LkHeapCtorStep (H H' : LkHeapMap) (cs : List (BitVec 64)) : Prop :=
  ∀ q o', H' q = some o' →
    (∃ o, H q = some o ∧ o'.pay = o.pay) ∨
    ((∀ a s d ls c, o'.pay ≠ .mpz a s d ls c) ∧ ∀ c ∈ o'.pay.children, c ∈ cs)

theorem lkHeapCtorStep_refl (H : LkHeapMap) (cs : List (BitVec 64)) : LkHeapCtorStep H H cs :=
  fun _ o h => Or.inl ⟨o, h, rfl⟩

theorem lkHeapCtorStep_of_sub {H H' : LkHeapMap} {cs : List (BitVec 64)}
    (h : ∀ q o', H' q = some o' → ∃ o, H q = some o ∧ o'.pay = o.pay) : LkHeapCtorStep H H' cs :=
  fun q o' hq' => Or.inl (h q o' hq')

theorem lkSubPay_trans {H0 H1 H2 : LkHeapMap}
    (h01 : ∀ q o1, H1 q = some o1 → ∃ o0, H0 q = some o0 ∧ o1.pay = o0.pay)
    (h12 : ∀ q o2, H2 q = some o2 → ∃ o1, H1 q = some o1 ∧ o2.pay = o1.pay) :
    ∀ q o2, H2 q = some o2 → ∃ o0, H0 q = some o0 ∧ o2.pay = o0.pay := fun q o2 h2 =>
  let ⟨o1, h1, hp2⟩ := h12 q o2 h2
  let ⟨o0, h0, hp1⟩ := h01 q o1 h1
  ⟨o0, h0, hp2.trans hp1⟩

theorem lkHeapCtorStep_insert_ctor {H : LkHeapMap} {p : BitVec 64} {hdr : LeanObjHdr} {cap : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} :
    LkHeapCtorStep H (H.insert p ⟨hdr, cap, .ctor objs sc⟩) objs := by
  intro q o' hq'
  by_cases hqp : q = p
  · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq'
    subst hq'; exact Or.inr ⟨(fun _ _ _ _ _ h => nomatch h), fun _ hc => hc⟩
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq'; exact Or.inl ⟨o', hq', rfl⟩

theorem lkHeapSubClosed_of_ctorStep {H_sub H0 H H' : LkHeapMap} {cs : List (BitVec 64)}
    (hCl : LkHeapSubClosed H_sub H0 H) (hle0 : H0 ⊆_heap H')
    (hStep : LkHeapCtorStep H H' cs)
    (hcs : ∀ c ∈ cs, ∀ oc0, H0 c = some oc0 → H_sub c = some oc0) :
    LkHeapSubClosed H_sub H0 H' := by
  refine ⟨hle0, fun p o' h0 hp' => ?_⟩
  rcases hStep p o' hp' with ⟨o, ho, hpay⟩ | ⟨hnm, hch⟩
  · obtain ⟨hnm0, hch0⟩ := hCl.2 p o h0 ho
    exact ⟨fun a s d ls c h => hnm0 a s d ls c (hpay.symm.trans h),
      fun c oc0 hc => hch0 c oc0 (hpay ▸ hc)⟩
  · exact ⟨hnm, fun c oc0 hc => hcs c (hch c hc) oc0⟩

end


public section

/-! ## 1. Group 1 — Exact-RC Expr & Level Constructors (`4` Targets + Helpers) -/

/-- Target #1 (`lk_expr_mk_bvar`) on `LkTwoZoneExtInv` + `LkAlgHeapInvLe`:
for any tagged-scalar `idx` (`LiveNatIn H idx n`, `isTaggedScalar idx = true`),
preserves `LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r)` and `LkHeapPin H H'`
(hence `H ⊆_heap H'` on all branches; the underlying `lk_expr_mk_bvar_ext_wp` covers non-scalar
`idx` as well via `lk_dec`)! -/
theorem lkAlgLe_expr_mk_bvar {M : Nat} {rt idx : BitVec 64} {n : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSt : LkAlgHeapInvLe M H R) (hn : LiveNatIn H idx n) (hsc : isTaggedScalar idx = true)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H H' → LkHeapCtorStep H H' [idx] →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.bvar n)) → Q (r, ()) m') :
    lkExprMkBVarExtSpec (rt, idx, ()) m Q X := by
  have hnsF : isTaggedScalar idx = false → False := fun h => by rw [hsc] at h; cases h
  dsimp only [lkExprMkBVarExtSpec]; rw [ite_eq_right hnsF]
  have hunbN : (lkUnbox idx).toNat = n := by
    rcases hn with (⟨hsm, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp, _⟩
    · have hm1 := liveNatIn_to_modU64At_c (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hSt.1
        (Or.inl (Or.inl ⟨hsm, rfl⟩))
      unfold lkNatModU64At at hm1; rw [ite_eq_left hsc] at hm1
      rw [← hm1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hsm (by decide))]
    · rw [(hSt.1 idx o ho).2] at hsc; cases hsc
    · cases hp
  by_cases hge : lkExprMaxBvr ≤ (lkUnbox idx).toNat
  · rw [ite_eq_left hge]
    exact hQ 0#64 H m (lkHeapPin_refl H) (lkHeapCtorStep_refl H [idx])
      (by rw [ite_eq_left rfl]; exact hSt) hm
      fun h => absurd rfl h
  · rw [ite_eq_right hge]
    have hlt : n < lkExprMaxBvr := by omega
    obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
    refine ⟨regs, live, rm, R0, hmU, fun p m' hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
        ⟨regs', cap, hgeom, hp0, hal, hpNs, h24, hcapEq, hnone, hm1⟩
    · exact hQ 0#64 H m' (lkHeapPin_refl H) (lkHeapCtorStep_refl H [idx])
        (by rw [ite_eq_left rfl]; exact hSt)
        (hKeep regs m' (sameRegionsGeom_refl_c regs) hm1) fun h => absurd rfl h
    · have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
      let eo : LkHeapObj :=
        { hdr := lkMkCtorHdr 0 1 8, cap := cap,
          pay := .ctor [idx] (scalarToBytes i64 (LkExpr.bvar n).data) }
      obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
        ctor_obj_wf_cs_c (tag := 0) (nObj := 1) (nSc := 8) (cap := cap) (objs := [idx])
          (sc := scalarToBytes i64 (LkExpr.bvar n).data)
          (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) h24 hcapLt
      have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
          lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
        dsimp only [eo]; rw [pay_ctor1_u64_c, ← hunbN]; fperm hm1
      obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
        hnone heoWf rfl hm1Pay
      have hSt1 : LkAlgHeapInvLe M H (rcAddList R [idx]) :=
        lkAlgLe_add_scalar (Or.inr hsc) hSt
      have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
      have hbvar : LiveExprIn (H.insert p eo) p (.bvar n) :=
        ⟨idx, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
          liveNatIn_mono hle0 hn, hlt⟩
      obtain ⟨hle, hSt'⟩ := lkAlgLe_insert_fresh_steal hSt1 hp0 hpNs hfresh heoRc1 rfl
        (fun _ _ _ _ _ hc => by cases hc) heoCs
        (fun c hc => by
          simp only [List.mem_singleton] at hc; subst hc; exact Or.inr (Or.inl hsc))
        (fun e he => by
          have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
            by_cases hqp : q = p; · subst hqp; exact ⟨hp0, hpNs⟩
            · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
          have heq := liveExprIn_func hwf' he hbvar; subst heq
          exact ⟨Nat.zero_le _, trivial⟩)
      exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh (lkHeapPin_refl H) hfresh)
        lkHeapCtorStep_insert_ctor (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => hbvar


/-- Exact-RC `lk_expr_mk_app` (`lkExprMkAppExtSpec`) on `LkTwoZoneExtInv` + `LkAlgHeapInvLe`:
steals `rcAdd1 (rcAdd1 R fn) arg` → `R` (OOM) / `rcAdd1 R r` (success), preserving `LkHeapPin`. -/
theorem lkAlgLe_expr_mk_app {M : Nat} {rt fn arg : BitVec 64} {fnE argE : LkExpr}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 (rcAdd1 R fn) arg))
    (hfn : LiveExprIn H fn fnE) (harg : LiveExprIn H arg argE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkHeapCtorStep H H' [fn, arg] →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.app fnE argE)) → Q (r, ()) m') :
    lkExprMkAppExtSpec (rt, fn, arg, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨fH, _, hmF⟩ := lkLiveHeapInv_extract_expr_data hinv hfn
  obtain ⟨aH, _, hmA⟩ := lkLiveHeapInv_extract_expr_data hinv harg
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨fH, aH, fnE.data, argE.data, regs, live, rm, R0, ⟨_, hmF⟩, ⟨_, hmA⟩, hmU,
    fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl_c regs) hm1
    have hSwap : rcAdd1 (rcAdd1 R fn) arg = rcAdd1 (rcAdd1 R arg) fn := by
      funext q; simp only [rcAdd1]; omega
    refine lkAlgLe_dec_pin hFr hPinBase hPin (fun q => Nat.le_trans (hRge q) (rc_le_add1 R arg q))
      (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hPin1 hle1 hsub1 hSt1 hm2 => ?_
    refine lkAlgLe_dec_pin hFr hPinBase hPin1 hRge hSt1 hm2
      fun _ H2 m3 hPin2 hle2 hsub2 hSt2 hm3 => ?_
    have hle1' : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have hle2' : LkHeapLeOn (HeapReach H (rcSupp R)) H1 H2 :=
      hle2.anti fun q hq => heapReach_of_heapLeOn hfpR hle1' (fun _ h => TwoZoneReach.root h) q hq
    exact hQ 0#64 H2 m3 hPin2 (hle1'.trans hle2')
      (lkHeapCtorStep_of_sub (lkSubPay_trans hsub1 hsub2))
      (by rw [ite_eq_left rfl]; exact hSt2) hm3
      fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h32, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 5 2 8, cap := cap,
        pay := .ctor [fn, arg] (scalarToBytes i64 (LkExpr.app fnE argE).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_c (tag := 5) (nObj := 2) (nSc := 8) (cap := cap) (objs := [fn, arg])
        (sc := scalarToBytes i64 (LkExpr.app fnE argE).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) h32 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor2_u64_c, ← lkExprMkAppData_eq_app_data fnE argE]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hListEq : rcAdd1 (rcAdd1 R fn) arg = rcAddList R [fn, arg] := by
      funext q; simp only [rcAddList, rcAdd1]; omega
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have happ : LiveExprIn (H.insert p eo) p (.app fnE argE) :=
      ⟨fn, arg, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveExprIn_mono hle0 hfn, liveExprIn_mono hle0 harg⟩
    obtain ⟨hle, hSt'⟩ := lkAlgLe_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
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
        exact ⟨Nat.zero_le _, (hSt.2.2.1 fn fnE hfn).2, (hSt.2.2.1 arg argE harg).2⟩)
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle.to_on
      lkHeapCtorStep_insert_ctor
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, happ⟩

/-- Exact-RC `lk_expr_mk_{lam,forall}` (`lkExprMkBinderExtSpec`) on `LkTwoZoneExtInv` +
`LkAlgHeapInvLe`: steals `rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) body` → `R` (OOM) / `rcAdd1 R r`! -/

theorem lkAlgLe_expr_mk_binder (isFor : Bool) {M : Nat} {rt nm ty body : BitVec 64}
    {nmN : LkName} {tyE bdE : LkExpr} {biE : LkBinderInfo}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) body))
    (hnm : LiveNameIn H nm nmN) (hty : LiveExprIn H ty tyE) (hbd : LiveExprIn H body bdE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkHeapCtorStep H H' [nm, ty, body] →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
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
  · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl_c regs) hm1
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) body = rcAdd1 (rcAdd1 (rcAdd1 R body) ty) nm := by
      funext q; simp only [rcAdd1]; omega
    refine lkAlgLe_dec_pin hFr hPinBase hPin
      (fun q => by have := hRge q; simp only [rcAdd1]; omega)
      (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hPin1 hle1 hsub1 hSt1 hm2 => ?_
    refine lkAlgLe_dec_pin hFr hPinBase hPin1
      (fun q => Nat.le_trans (hRge q) (rc_le_add1 R body q))
      hSt1 hm2 fun _ H2 m3 hPin2 hle2 hsub2 hSt2 hm3 => ?_
    refine lkAlgLe_dec_pin hFr hPinBase hPin2 hRge hSt2 hm3
      fun _ H3 m4 hPin3 hle3 hsub3 hSt3 hm4 => ?_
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
    exact hQ 0#64 H3 m4 hPin3 (hle02.trans hle3')
      (lkHeapCtorStep_of_sub (lkSubPay_trans (lkSubPay_trans hsub1 hsub2) hsub3))
      (by rw [ite_eq_left rfl]; exact hSt3) hm4
      fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h48, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let resE : LkExpr := if isFor then .forallE nmN tyE bdE biE else .lam nmN tyE bdE biE
    let tag : Nat := if isFor then 7 else 6
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr tag 3 9, cap := cap,
        pay := .ctor [nm, ty, body] (scalarToBytes i64 resE.data ++ [biE.toU8.toNat.toUInt8]) }
    have htagLe : tag ≤ lkMaxCtorTag := by cases isFor <;> decide
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_c (tag := tag) (nObj := 3) (nSc := 9) (cap := cap) (objs := [nm, ty, body])
        (sc := scalarToBytes i64 resE.data ++ [biE.toU8.toNat.toUInt8])
        htagLe rfl (by decide) (by rw [List.length_append, scalarToBytes_length]; rfl)
        (by decide) h48 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo, resE, tag]
      rw [pay_ctor3_u64_u8_c, ← lkExprBinderData_eq_c isFor nmN tyE bdE biE]
      rw [bi_and3_eq_c] at hm1; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hListEq : rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) body = rcAddList R [nm, ty, body] := by
      funext q; simp only [rcAddList, rcAdd1]; omega
    have hnmLive : LkLiveObjAtH H nm := liveNameIn_liveObjAt_c hnm
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hreal : LiveExprIn (H.insert p eo) p resE := by
      cases isFor with
      | false =>
        exact ⟨nm, ty, body,
          ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
          liveNameIn_mono hle0 hnm, liveExprIn_mono hle0 hty, liveExprIn_mono hle0 hbd⟩
      | true =>
        exact ⟨nm, ty, body,
          ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
          liveNameIn_mono hle0 hnm, liveExprIn_mono hle0 hty, liveExprIn_mono hle0 hbd⟩
    obtain ⟨hle, hSt'⟩ := lkAlgLe_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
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
          exact ⟨Nat.zero_le _, (hSt.2.2.1 ty tyE hty).2, (hSt.2.2.1 body bdE hbd).2⟩)
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle.to_on
      lkHeapCtorStep_insert_ctor
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, hreal⟩



/-- Exact-RC `lk_expr_mk_let` (`lkExprMkLetExtSpec`) on `LkTwoZoneExtInv` + `LkAlgHeapInvLe`. -/
theorem lkAlgLe_expr_mk_let {M : Nat} {rt nm ty val body : BitVec 64}
    {nmN : LkName} {tyE valE bdE : LkExpr} {nd : Bool}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) val) body))
    (hnm : LiveNameIn H nm nmN) (hty : LiveExprIn H ty tyE)
    (hval : LiveExprIn H val valE) (hbd : LiveExprIn H body bdE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkHeapCtorStep H H' [nm, ty, val, body] →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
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
  · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl_c regs) hm1
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) val) body =
        rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R body) val) ty) nm := by funext q; simp only [rcAdd1]; omega
    refine lkAlgLe_dec_pin hFr hPinBase hPin
      (fun q => by have := hRge q; simp only [rcAdd1]; omega)
      (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hPin1 hle1 hsub1 hSt1 hm2 => ?_
    refine lkAlgLe_dec_pin hFr hPinBase hPin1
      (fun q => by have := hRge q; simp only [rcAdd1]; omega)
      hSt1 hm2 fun _ H2 m3 hPin2 hle2 hsub2 hSt2 hm3 => ?_
    refine lkAlgLe_dec_pin hFr hPinBase hPin2
      (fun q => Nat.le_trans (hRge q) (rc_le_add1 R body q))
      hSt2 hm3 fun _ H3 m4 hPin3 hle3 hsub3 hSt3 hm4 => ?_
    refine lkAlgLe_dec_pin hFr hPinBase hPin3 hRge hSt3 hm4
      fun _ H4 m5 hPin4 hle4 hsub4 hSt4 hm5 => ?_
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
    exact hQ 0#64 H4 m5 hPin4 (h03.trans h4)
      (lkHeapCtorStep_of_sub
        (lkSubPay_trans (lkSubPay_trans (lkSubPay_trans hsub1 hsub2) hsub3) hsub4))
      (by rw [ite_eq_left rfl]; exact hSt4) hm5
      fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h56, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let ndB : BitVec 8 := if nd then 1#8 else 0#8
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 8 4 9, cap := cap,
        pay := .ctor [nm, ty, val, body]
          (scalarToBytes i64 (LkExpr.letE nmN tyE valE bdE nd).data ++ [ndB.toNat.toUInt8]) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_c (tag := 8) (nObj := 4) (nSc := 9) (cap := cap) (objs := [nm, ty, val, body])
        (sc := scalarToBytes i64 (LkExpr.letE nmN tyE valE bdE nd).data ++ [ndB.toNat.toUInt8])
        (by decide) rfl (by decide) (by rw [List.length_append, scalarToBytes_length]; rfl)
        (by decide) h56 hcapLt
    have hndEq : (if (if nd then 1#32 else 0#32) != 0#32 then 1#8 else 0#8) = ndB := by
      cases nd <;> decide
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor4_u64_u8_c, ← lkExprLetData_eq_c nmN tyE valE bdE nd]
      rw [hndEq] at hm1; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hListEq : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) val) body =
        rcAddList R [nm, ty, val, body] := by funext q; simp only [rcAddList, rcAdd1]; omega
    have hnmLive : LkLiveObjAtH H nm := liveNameIn_liveObjAt_c hnm
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hreal : LiveExprIn (H.insert p eo) p (.letE nmN tyE valE bdE nd) :=
      ⟨nm, ty, val, body,
        ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth,
          by dsimp only [eo, ndB]; cases nd <;> rfl⟩⟩,
        liveNameIn_mono hle0 hnm, liveExprIn_mono hle0 hty, liveExprIn_mono hle0 hval,
        liveExprIn_mono hle0 hbd⟩
    obtain ⟨hle, hSt'⟩ := lkAlgLe_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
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
        exact ⟨Nat.zero_le _, (hSt.2.2.1 ty tyE hty).2,
          (hSt.2.2.1 val valE hval).2, (hSt.2.2.1 body bdE hbd).2⟩)
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle.to_on
      lkHeapCtorStep_insert_ctor
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, hreal⟩


/-- Exact-RC `lk_expr_mk_mdata` (`lkExprMkMDataExtSpec`) on `LkTwoZoneExtInv` + `LkAlgHeapInvLe`. -/
theorem lkAlgLe_expr_mk_mdata {M : Nat} {rt md e : BitVec 64} {mdV : LkMData} {eE : LkExpr}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 (rcAdd1 R md) e))
    (hmd : LkListRealizes H LkPersistMap.empty (LkMDataEntryRealizes H LkPersistMap.empty) mdV md)
    (he : LiveExprIn H e eE)
    (hmdEmpty : mdV = []) (hDepth : lkMDataDepth eE + 1 ≤ M)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkHeapCtorStep H H' [md, e] →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.mdata mdV eE)) → Q (r, ()) m') :
    lkExprMkMDataExtSpec (rt, md, e, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨eH, _, hmE⟩ := lkLiveHeapInv_extract_expr_data hinv he
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨eH, eE.data, regs, live, rm, R0, ⟨_, hmE⟩, hmU,
    fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl_c regs) hm1
    have hSwap : rcAdd1 (rcAdd1 R md) e = rcAdd1 (rcAdd1 R e) md := by
      funext q; simp only [rcAdd1]; omega
    refine lkAlgLe_dec_pin hFr hPinBase hPin (fun q => Nat.le_trans (hRge q) (rc_le_add1 R e q))
      (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hPin1 hle1 hsub1 hSt1 hm2 => ?_
    refine lkAlgLe_dec_pin hFr hPinBase hPin1 hRge hSt1 hm2
      fun _ H2 m3 hPin2 hle2 hsub2 hSt2 hm3 => ?_
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have h1 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    have h2 : LkHeapLeOn (HeapReach H (rcSupp R)) H1 H2 :=
      hle2.anti fun q hq => heapReach_of_heapLeOn hfpR h1 (fun _ h => TwoZoneReach.root h) q hq
    exact hQ 0#64 H2 m3 hPin2 (h1.trans h2)
      (lkHeapCtorStep_of_sub (lkSubPay_trans hsub1 hsub2))
      (by rw [ite_eq_left rfl]; exact hSt2) hm3
      fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h32, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 10 2 8, cap := cap,
        pay := .ctor [md, e] (scalarToBytes i64 (LkExpr.mdata mdV eE).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_c (tag := 10) (nObj := 2) (nSc := 8) (cap := cap) (objs := [md, e])
        (sc := scalarToBytes i64 (LkExpr.mdata mdV eE).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) h32 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor2_u64_c, ← lkExprMDataData_eq_c mdV eE]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hListEq : rcAdd1 (rcAdd1 R md) e = rcAddList R [md, e] := by
      funext q; simp only [rcAddList, rcAdd1]; omega
    subst hmdEmpty
    have hmd1 : md = 1#64 := hmd
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hreal : LiveExprIn (H.insert p eo) p (.mdata [] eE) :=
      ⟨md, e, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        hmd1, liveExprIn_mono hle0 he⟩
    obtain ⟨hle, hSt'⟩ := lkAlgLe_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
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
        exact ⟨hDepth, rfl, (hSt.2.2.1 e eE he).2⟩)
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle.to_on
      lkHeapCtorStep_insert_ctor
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, hreal⟩

/-- Target #3 (`lk_expr_mk_proj`) on `LkTwoZoneExtInv` + `LkAlgHeapInvLe`:
works for BOTH small scalar `idx` and big `mpz` `idx` (`LiveNatIn H idx idxN`), stealing

`rcAdd1 (rcAdd1 (rcAdd1 R sn) idx) e` → `R` (OOM) / `rcAdd1 R r` (success)! -/
theorem lkAlgLe_expr_mk_proj {M : Nat} {rt sn idx e : BitVec 64}
    {snN : LkName} {idxN : Nat} {eE : LkExpr}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 (rcAdd1 (rcAdd1 R sn) idx) e))
    (hsn : LiveNameIn H sn snN) (hidx : LiveNatIn H idx idxN) (he : LiveExprIn H e eE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkHeapCtorStep H H' [sn, idx, e] →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.proj snN idxN eE)) → Q (r, ()) m') :
    lkExprMkProjExtSpec (rt, sn, idx, e, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  have hSnAt := lkTwoZoneExt_liveName_to_hashAt hm hsn
  have hIdxAt := liveNatIn_to_modU64At_c hinv hSt.1 hidx
  obtain ⟨eH, _, hmE⟩ := lkLiveHeapInv_extract_expr_data hinv he
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨snN.hash, BitVec.ofNat 64 idxN, eH, eE.data, regs, live, rm, R0,
    hSnAt, hIdxAt, ⟨_, hmE⟩, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl_c regs) hm1
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R sn) idx) e = rcAdd1 (rcAdd1 (rcAdd1 R e) idx) sn := by
      funext q; simp only [rcAdd1]; omega
    refine lkAlgLe_dec_pin hFr hPinBase hPin
      (fun q => by have := hRge q; simp only [rcAdd1]; omega)
      (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hPin1 hle1 hsub1 hSt1 hm2 => ?_
    refine lkAlgLe_dec_pin hFr hPinBase hPin1
      (fun q => Nat.le_trans (hRge q) (rc_le_add1 R e q))
      hSt1 hm2 fun _ H2 m3 hPin2 hle2 hsub2 hSt2 hm3 => ?_
    refine lkAlgLe_dec_pin hFr hPinBase hPin2 hRge hSt2 hm3
      fun _ H3 m4 hPin3 hle3 hsub3 hSt3 hm4 => ?_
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
    exact hQ 0#64 H3 m4 hPin3 (h02.trans h3)
      (lkHeapCtorStep_of_sub (lkSubPay_trans (lkSubPay_trans hsub1 hsub2) hsub3))
      (by rw [ite_eq_left rfl]; exact hSt3) hm4
      fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h40, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 11 3 8, cap := cap,
        pay := .ctor [sn, idx, e] (scalarToBytes i64 (LkExpr.proj snN idxN eE).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_c (tag := 11) (nObj := 3) (nSc := 8) (cap := cap) (objs := [sn, idx, e])
        (sc := scalarToBytes i64 (LkExpr.proj snN idxN eE).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) h40 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor3_u64_c, ← lkExprProjData_eq_c snN idxN eE]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hListEq : rcAdd1 (rcAdd1 (rcAdd1 R sn) idx) e = rcAddList R [sn, idx, e] := by
      funext q; simp only [rcAddList, rcAdd1]; omega
    have hsnLive : LkLiveObjAtH H sn := liveNameIn_liveObjAt_c hsn
    have hidxLive : LkLiveObjAtH H idx := by
      rcases hidx with (⟨_, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp, _⟩
      · exact Or.inr (Or.inl (by
          unfold isTaggedScalar lkBox
          have h0 : ((BitVec.ofNat 64 idxN <<< (1 : Nat)) &&& 1#64) = 0#64 := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft,
              show (1#64 : BitVec 64).toNat = 1 from rfl,
              show (0#64 : BitVec 64).toNat = 0 from rfl,
              Nat.and_one_is_mod, Nat.shiftLeft_eq, Nat.pow_one]
            omega
          rw [BitVec.and_or_distrib_right, h0]; decide))
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hreal : LiveExprIn (H.insert p eo) p (.proj snN idxN eE) :=
      ⟨sn, idx, e, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveNameIn_mono hle0 hsn, liveNatIn_mono hle0 hidx, liveExprIn_mono hle0 he⟩
    obtain ⟨hle, hSt'⟩ := lkAlgLe_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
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
        exact ⟨Nat.zero_le _, (hSt.2.2.1 e eE he).2⟩)
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle.to_on
      lkHeapCtorStep_insert_ctor
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, hreal⟩


/-- Exact-RC `lk_level_mk_{max,imax}_raw` (`lkLevelMkBinExtSpec`) on `LkTwoZoneExtInv` +
`LkAlgHeapInvLe`: steals `rcAdd1 (rcAdd1 R u) v` → `R` (OOM/overflow) / `rcAdd1 R r` (success). -/
theorem lkAlgLe_level_mk_bin_raw (isIMax : Bool) {M : Nat} {rt u v : BitVec 64} {lu lv : LkLevel}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 (rcAdd1 R u) v))
    (hu : LiveLevelIn H u lu) (hv : LiveLevelIn H v lv)
    (hdbU : lu.DepthBounded) (hdbV : lv.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkHeapCtorStep H H' [u, v] →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧
        LiveLevelIn H' r (if isIMax then .imax lu lv else .max lu lv) ∧
        (if isIMax then LkLevel.imax lu lv else LkLevel.max lu lv).DepthBounded) → Q (r, ()) m') :
    lkLevelMkBinExtSpec (if isIMax then 3 else 2) (if isIMax then 2267#64 else 2251#64)
      (rt, u, v, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  have hAtU := lkLiveHeapInv_extract_level_data hinv hu
  have hAtV := lkLiveHeapInv_extract_level_data hinv hv
  have hDrop2 : ∀ m1, (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m1 →
      lkDecExtCoreSpec (rt, u, ()) m1 (fun _ m2 => lkDecExtCoreSpec (rt, v, ()) m2
        (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False)) (fun _ _ _ _ => False) := by
    intro m1 hm1TZ
    have hSwap : rcAdd1 (rcAdd1 R u) v = rcAdd1 (rcAdd1 R v) u := by
      funext q; simp only [rcAdd1]; omega
    refine lkAlgLe_dec_pin hFr hPinBase hPin (fun q => Nat.le_trans (hRge q) (rc_le_add1 R v q))
      (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hPin1 hle1 hsub1 hSt1 hm2 => ?_
    refine lkAlgLe_dec_pin hFr hPinBase hPin1 hRge hSt1 hm2
      fun _ H2 m3 hPin2 hle2 hsub2 hSt2 hm3 => ?_
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have h1 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    have h2 : LkHeapLeOn (HeapReach H (rcSupp R)) H1 H2 :=
      hle2.anti fun q hq => heapReach_of_heapLeOn hfpR h1 (fun _ h => TwoZoneReach.root h) q hq
    exact hQ 0#64 H2 m3 hPin2 (h1.trans h2)
      (lkHeapCtorStep_of_sub (lkSubPay_trans hsub1 hsub2))
      (by rw [ite_eq_left rfl]; exact hSt2) hm3
      fun h => absurd rfl h
  dsimp only [lkLevelMkBinExtSpec]; refine ⟨lu.data, lv.data, hAtU, hAtV, ?_⟩
  by_cases hbig : lkLevelMaxDepth < Nat.max (lkLvlDataDepth lu.data) (lkLvlDataDepth lv.data) + 1
  · rw [ite_eq_left hbig]; exact hDrop2 m hm
  · rw [ite_eq_right hbig]
    have hdbRes : (if isIMax then LkLevel.imax lu lv else LkLevel.max lu lv).DepthBounded := by
      have iu := lkLevel_data_invariant lu hdbU; have iv := lkLevel_data_invariant lv hdbV
      cases isIMax <;>
        (change Nat.max lu.structDepth lv.structDepth + 1 ≤ lkLevelMaxDepth
         rw [← iu.2.2, ← iv.2.2]; exact Nat.le_of_not_lt hbig)
    obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
    refine ⟨regs, live, rm, R0, hmU,
      fun m1 _ hm1 => hDrop2 m1 (hKeep regs m1 (sameRegionsGeom_refl_c _) hm1),
      fun p m' hres => ?_⟩
    rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h32, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let resL : LkLevel := if isIMax then .imax lu lv else .max lu lv
    let tag : Nat := if isIMax then 3 else 2
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr tag 2 8, cap := cap,
        pay := .ctor [u, v] (scalarToBytes i64 resL.data) }
    have htagLe : tag ≤ lkMaxCtorTag := by cases isIMax <;> decide
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_c (tag := tag) (nObj := 2) (nSc := 8) (cap := cap) (objs := [u, v])
        (sc := scalarToBytes i64 resL.data)
        htagLe rfl (by decide) (scalarToBytes_length i64 _) (by decide) h32 hcapLt
    have hdataEq : lkLevelBinData (if isIMax then 2267#64 else 2251#64) lu.data lv.data =
        resL.data := by
      cases isIMax
      · exact lkLevelBinData_max_eq_c lu lv
      · exact lkLevelBinData_imax_eq_c lu lv
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo, tag]; rw [pay_ctor2_u64_c, ← hdataEq]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hListEq : rcAdd1 (rcAdd1 R u) v = rcAddList R [u, v] := by
      funext q; simp only [rcAddList, rcAdd1]; omega
    obtain ⟨hle, hSt'⟩ := lkAlgLe_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ hc => by cases hc) heoCs
      (fun c hc => by
        dsimp only [eo, LkObjPayload.children] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact liveLevelIn_liveObjAt hu
        · exact liveLevelIn_liveObjAt hv)
      (fun e he => by
        have hBad : ∀ {t os sc}, LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p t os sc →
            t = tag ∧ os.length = 2 := fun hc => by
          rcases hc with ⟨_, _, ⟨o, ho, ht, _, hp⟩ | ⟨_, hp, _⟩⟩
          · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
            cases hp; exact ⟨ht.symm.trans heoTag, rfl⟩
          · cases hp
        cases e with
        | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
          rcases he with ⟨_, hc, _⟩; obtain ⟨ht, hl⟩ := hBad hc
          cases isIMax <;> simp [tag] at ht hl
        | const _ _ | app _ _ | mdata _ _ =>
          rcases he with ⟨_, _, hc, _⟩; obtain ⟨ht, hl⟩ := hBad hc
          cases isIMax <;> simp [tag] at ht hl
        | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
          rcases he with ⟨_, _, _, hc, _⟩; obtain ⟨ht, hl⟩ := hBad hc
          cases isIMax <;> simp [tag] at ht hl
        | letE _ _ _ _ _ =>
          rcases he with ⟨_, _, _, _, hc, _⟩; obtain ⟨ht, hl⟩ := hBad hc
          cases isIMax <;> simp [tag] at ht hl)
    have hreal : LiveLevelIn (H.insert p eo) p resL := by
      cases isIMax <;>
        exact ⟨u, v, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
          liveLevelIn_mono hle hu, liveLevelIn_mono hle hv⟩
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle.to_on
      lkHeapCtorStep_insert_ctor
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, hreal, hdbRes⟩


end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 LkHeapCtorStep
#assert_std3 lkHeapCtorStep_refl
#assert_std3 lkHeapCtorStep_of_sub
#assert_std3 lkSubPay_trans
#assert_std3 lkHeapCtorStep_insert_ctor
#assert_std3 lkHeapSubClosed_of_ctorStep
#assert_std3 lkAlgLe_expr_mk_bvar
#assert_std3 lkAlgLe_expr_mk_app
#assert_std3 lkAlgLe_expr_mk_binder
#assert_std3 lkAlgLe_expr_mk_let
#assert_std3 lkAlgLe_expr_mk_mdata
#assert_std3 lkAlgLe_expr_mk_proj
#assert_std3 lkAlgLe_level_mk_bin_raw

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
