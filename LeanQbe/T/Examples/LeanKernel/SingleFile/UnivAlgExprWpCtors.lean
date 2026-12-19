/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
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
# Wave-E3 Exact-RC Expr/Level Ctors & TypeChecker Vec/Slice Helpers
(`SingleFile/UnivAlgExprWpCtors`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) discharge of Groups 1 & 2 (`7/11`
targets) directly on `LkTwoZoneExtInv` + exact `LkRcInv` (`LkAlgRcState` + `SfUnifiedTcInvAt`):

1. **Group 1 — Expr & Level Constructors (`4` targets + helpers):**
   - `lk_expr_mk_bvar` (Target #1), `lk_expr_mk_lam` (Target #2), `lk_expr_mk_proj` (Target #3),
     `lk_level_mk_imax` (Target #4) — plus `lk_level_mk_max`, `lk_level_get_level_offset`, and
     `lk_expr_mk_{app,forall,let,mdata}` used by `UnivAlgExprWpInst` & `UnivAlgExprWpBeta`.
2. **Group 2 — TypeChecker Vec & Slice Helpers (`3` targets):**
   - `lk_tc_mk_dont_care` (Target #5), `lk_tc_obj_vec_free` (Target #6),
     `lk_tc_mk_app_slice` (Target #7) — real compiled C0 WPs over `lkDecExtCoreSpec` /
     `lkExprMkAppExtSpec` / `lkMkConstStr1ExtSpec`, lifted to `LkAlgRcState` and `SfUnifiedTcInvAt`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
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
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgExprWpCtors leaked arch imports: {arch.toList}"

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

/-- Exact `LiveLevelIn`-preserving WP spec for `lk_level_get_level_offset` (returning a real
`LiveLevelIn H bp lu.getLevelOffset` pointer in `H` for ALL `LkLevel`s!). -/
@[expose] def lkLevelGetLevelOffsetLiveSpec : Spec [i64] [i64] :=
  fun (u, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (lu : LkLevel),
      LkLiveHeapInv rt H m ∧ LiveLevelIn H u lu ∧
      ∀ bp, LiveLevelIn H bp lu.getLevelOffset → Q (bp, ()) m

theorem lk_level_get_level_offset_live_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkLevelGetLevelOffsetLiveSpec xs m Q X →
      Func.wp Γ lk_level_get_level_offset.body xs m Q X := by
  dsimp [lk_level_get_level_offset]; rintro ⟨u0, ⟨⟩⟩ m Q X ⟨rt, H, lu0, hinv, hu0, hQ0⟩
  unfold Func.wp lk_level_get_level_offset_body
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkLevel)
    (fun s => (s.1, ())) (fun s => s.2.getOffset)
    (fun s => LiveLevelIn H s.1 s.2 ∧ s.2.getLevelOffset = lu0.getLevelOffset)
    (fun _ => Eq m) emp
    (fun _L hL => hL (u0, lu0) m ⟨hu0, rfl⟩ (by rw [sep_emp]))
    fun _L ⟨cur, lu⟩ m1 ⟨hlu, hlo⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hlu hlo ⊢
  cases lu with
  | zero =>
    dsimp only [LiveLevelIn, LkLevel.Realizes] at hlu; subst hlu
    have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
    have hQ : Q (1#64, ()) m := hQ0 1#64 (by rw [← hlo]; rfl)
    clear ih; sym => fsteps; tactic => exact hQ
  | succ u' =>
    rcases hlu with ⟨up, hc, hup⟩
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hc.2.1
    rcases hc with ⟨h0, hns, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · obtain ⟨Rt, hRt⟩ := lkLiveHeapInv_extract_hdr hinv ho
      obtain ⟨Rg, hRg⟩ := lkLiveHeapInv_extract_ctor_field hinv ho hpay (idx := 0#32) (by simp)
      have ht1 : o.hdr.tag.setWidth 32 = 1#32 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, ht]; decide
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
        rw [ite_eq_right (by simp [hns])]; refine ⟨o.hdr, Rt, hRt, ?_⟩
        rw [ht1]; sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
          refine ⟨up, Rg, hRg, ?_⟩
          exact ih (up, u') m (by simp [LkLevel.getOffset]) ⟨hup, hlo⟩ (by rw [sep_emp])
    · cases hp
  | max _ _ | imax _ _ | param _ | mvar _ =>
    have hc : ∃ tag objs sc, LkTwoZoneCtor H LkPersistMap.empty cur tag objs sc ∧ tag ≠ 1 := by
      first
      | (rcases hlu with ⟨_, hcz, _⟩; exact ⟨_, _, _, hcz, by decide⟩)
      | (rcases hlu with ⟨_, _, hcz, _⟩; exact ⟨_, _, _, hcz, by decide⟩)
    obtain ⟨tag, objs, sc, ⟨_, hns, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩, htNe1⟩ := hc
    · have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hns
      obtain ⟨Rt, hRt⟩ := lkLiveHeapInv_extract_hdr hinv ho
      have htNe : o.hdr.tag.setWidth 32 ≠ 1#32 := fun heq => by
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans o.hdr.tag.isLt (by decide)), ht]
          at this
        exact htNe1 this
      have hQ : Q (cur, ()) m := hQ0 cur (hlo ▸ hlu)
      clear ih; sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
        rw [ite_eq_right (by simp [hns])]; refine ⟨o.hdr, Rt, hRt, ?_⟩
        sym => fsteps; tactic => exact hQ
    · cases hp

/-! ## 1. Group 1 — Exact-RC Expr & Level Constructors (`4` Targets + Helpers) -/

/-- Target #1 (`lk_expr_mk_bvar`) on `LkTwoZoneExtInv` + `LkAlgRcState`:
for any tagged-scalar `idx` (`LiveNatIn H idx n`, `isTaggedScalar idx = true`),
preserves `LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r)` and `LkHeapPin H H'`
(hence `H ⊆_heap H'` on all branches; the underlying `lk_expr_mk_bvar_ext_wp` covers non-scalar
`idx` as well via `lk_dec`)! -/
theorem lkAlgRc_expr_mk_bvar {M : Nat} {rt idx : BitVec 64} {n : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSt : LkAlgRcState M H R) (hn : LiveNatIn H idx n) (hsc : isTaggedScalar idx = true)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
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
    exact hQ 0#64 H m (lkHeapPin_refl H) (by rw [ite_eq_left rfl]; exact hSt) hm
      fun h => absurd rfl h
  · rw [ite_eq_right hge]
    have hlt : n < lkExprMaxBvr := by omega
    obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
    refine ⟨regs, live, rm, R0, hmU, fun p m' hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
        ⟨regs', cap, hgeom, hp0, hal, hpNs, h24, hcapEq, hnone, hm1⟩
    · exact hQ 0#64 H m' (lkHeapPin_refl H) (by rw [ite_eq_left rfl]; exact hSt)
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
      have hSt1 : LkAlgRcState M H (rcAddList R [idx]) :=
        lkAlgRcState_add_scalar (Or.inr hsc) hSt
      have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
      have hbvar : LiveExprIn (H.insert p eo) p (.bvar n) :=
        ⟨idx, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
          liveNatIn_mono hle0 hn, hlt⟩
      obtain ⟨hle, hSt'⟩ := lkAlgRc_insert_fresh_steal hSt1 hp0 hpNs hfresh heoRc1 rfl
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
        (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => hbvar

/-- Target #1 (`lk_expr_mk_bvar`) lifted directly to `SfUnifiedTcInvAt`! -/
theorem sfu_exprMkBVar_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k idx n m} {Q : Post [i64]}
    (hSpec : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarExtSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hn : LiveNatIn H idx n) (hsc : isTaggedScalar idx = true)
    (hQ : ∀ r H' m', H ⊆_heap H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.bvar n)) → Q (r, ()) m') :
    Γ "lk_expr_mk_bvar" [i64, i64] [i64] (cfg.base.rt, idx, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨dyn, cs, R_pin, Frest, _, hSt, hmTZ, hRepack⟩ := sfUnifiedTcInvAt_unpack_algRc hm
  apply hSpec; refine lkAlgRc_expr_mk_bvar hSt hn hsc hmTZ fun r H' m' hPin hSt' hm' hReal => ?_
  have hsum : (if r = 0#64 then (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env R p)
      else rcAdd1 (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env R p) r) =
      (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) p) := by
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]; funext p; simp only [rcAdd1, rcFull]; omega
  exact hQ r H' m' hPin.1 (hRepack _ H' m' hPin.1.to_on (hsum ▸ hSt') hm') hReal

/-- Exact-RC `lk_expr_mk_app` (`lkExprMkAppExtSpec`) on `LkTwoZoneExtInv` + `LkAlgRcState`:
steals `rcAdd1 (rcAdd1 R fn) arg` → `R` (OOM) / `rcAdd1 R r` (success), preserving `LkHeapPin`. -/
theorem lkAlgRc_expr_mk_app {M : Nat} {rt fn arg : BitVec 64} {fnE argE : LkExpr}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 R fn) arg))
    (hfn : LiveExprIn H fn fnE) (harg : LiveExprIn H arg argE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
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
  · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl_c regs) hm1
    have hSwap : rcAdd1 (rcAdd1 R fn) arg = rcAdd1 (rcAdd1 R arg) fn := by
      funext q; simp only [rcAdd1]; omega
    refine lkAlgRc_dec_pin hFr hPinBase hPin (fun q => Nat.le_trans (hRge q) (rc_le_add1 R arg q))
      (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hPin1 hle1 hSt1 hm2 => ?_
    refine lkAlgRc_dec_pin hFr hPinBase hPin1 hRge hSt1 hm2 fun _ H2 m3 hPin2 hle2 hSt2 hm3 => ?_
    have hle1' : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have hle2' : LkHeapLeOn (HeapReach H (rcSupp R)) H1 H2 :=
      hle2.anti fun q hq => heapReach_of_heapLeOn hfpR hle1' (fun _ h => TwoZoneReach.root h) q hq
    exact hQ 0#64 H2 m3 hPin2 (hle1'.trans hle2') (by rw [ite_eq_left rfl]; exact hSt2) hm3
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
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, happ⟩

/-- Exact-RC `lk_expr_mk_{lam,forall}` (`lkExprMkBinderExtSpec`) on `LkTwoZoneExtInv` +
`LkAlgRcState`: steals `rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) body` → `R` (OOM) / `rcAdd1 R r`! -/
theorem lkAlgRc_expr_mk_binder (isFor : Bool) {M : Nat} {rt nm ty body : BitVec 64}
    {nmN : LkName} {tyE bdE : LkExpr} {biE : LkBinderInfo}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) body))
    (hnm : LiveNameIn H nm nmN) (hty : LiveExprIn H ty tyE) (hbd : LiveExprIn H body bdE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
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
  · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl_c regs) hm1
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) body = rcAdd1 (rcAdd1 (rcAdd1 R body) ty) nm := by
      funext q; simp only [rcAdd1]; omega
    refine lkAlgRc_dec_pin hFr hPinBase hPin
      (fun q => by have := hRge q; simp only [rcAdd1]; omega)
      (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hPin1 hle1 hSt1 hm2 => ?_
    refine lkAlgRc_dec_pin hFr hPinBase hPin1
      (fun q => Nat.le_trans (hRge q) (rc_le_add1 R body q))
      hSt1 hm2 fun _ H2 m3 hPin2 hle2 hSt2 hm3 => ?_
    refine lkAlgRc_dec_pin hFr hPinBase hPin2 hRge hSt2 hm3 fun _ H3 m4 hPin3 hle3 hSt3 hm4 => ?_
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
    exact hQ 0#64 H3 m4 hPin3 (hle02.trans hle3') (by rw [ite_eq_left rfl]; exact hSt3) hm4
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
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, hreal⟩

/-- Target #2 (`lk_expr_mk_lam`) lifted directly to `SfUnifiedTcInvAt`! -/
theorem sfu_exprMkLam_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k nm ty body nmN tyE bdE biE m} {Q : Post [i64]}
    (hSpec : Γ.Has "lk_expr_mk_lam" (lkExprMkBinderExtSpec 6 29#32))
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H
      (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) body, A, F) Δ lps k m)
    (hnm : LiveNameIn H nm nmN) (hty : LiveExprIn H ty tyE) (hbd : LiveExprIn H body bdE)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.lam nmN tyE bdE biE)) → Q (r, ()) m') :
    Γ "lk_expr_mk_lam" [i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, nm, ty, body, biE.toU8.setWidth 32, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨dyn, cs, R_pin, Frest, hFr, hSt, hmTZ, hRepack⟩ := sfUnifiedTcInvAt_unpack_algRc hm
  let R_tot : BitVec 64 → Nat :=
    fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) + rcFull cfg.R_env R p
  have hsum : (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) body) p) =
      rcAdd1 (rcAdd1 (rcAdd1 R_tot nm) ty) body := by
    funext p; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
  apply hSpec
  refine lkAlgRc_expr_mk_binder false hFr lkPinBase_empty (lkHeapPin_empty H)
    (fun _ => Nat.zero_le _) (hsum ▸ hSt) hnm hty hbd hmTZ
    fun r H' m' _ hle hSt' hm' hR => ?_
  have hleRc : LkHeapLeOn (sfRcReach cfg H R) H H' :=
    hle.anti (heapReach_mono_root fun q hq => by unfold rcSupp at *; dsimp only [R_tot]; omega)
  have hleLoc : LkHeapLeOn (HeapReach H (rcSupp (fun p =>
      (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) + cfg.R_env p))) H H' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at *; dsimp only [R_tot, rcFull] at *; omega)
  have hsum' : (if r = 0#64 then R_tot else rcAdd1 R_tot r) =
      (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) p) := by
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]; funext p
      dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
  exact hQ r H' m' hleRc (hRepack _ H' m' hleLoc (hsum' ▸ hSt') hm') hR

/-- Exact-RC `lk_expr_mk_let` (`lkExprMkLetExtSpec`) on `LkTwoZoneExtInv` + `LkAlgRcState`. -/
theorem lkAlgRc_expr_mk_let {M : Nat} {rt nm ty val body : BitVec 64}
    {nmN : LkName} {tyE valE bdE : LkExpr} {nd : Bool}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) val) body))
    (hnm : LiveNameIn H nm nmN) (hty : LiveExprIn H ty tyE)
    (hval : LiveExprIn H val valE) (hbd : LiveExprIn H body bdE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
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
  · have hm1TZ := hKeep regs m1 (sameRegionsGeom_refl_c regs) hm1
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) val) body =
        rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R body) val) ty) nm := by funext q; simp only [rcAdd1]; omega
    refine lkAlgRc_dec_pin hFr hPinBase hPin
      (fun q => by have := hRge q; simp only [rcAdd1]; omega)
      (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hPin1 hle1 hSt1 hm2 => ?_
    refine lkAlgRc_dec_pin hFr hPinBase hPin1
      (fun q => by have := hRge q; simp only [rcAdd1]; omega)
      hSt1 hm2 fun _ H2 m3 hPin2 hle2 hSt2 hm3 => ?_
    refine lkAlgRc_dec_pin hFr hPinBase hPin2
      (fun q => Nat.le_trans (hRge q) (rc_le_add1 R body q))
      hSt2 hm3 fun _ H3 m4 hPin3 hle3 hSt3 hm4 => ?_
    refine lkAlgRc_dec_pin hFr hPinBase hPin3 hRge hSt3 hm4 fun _ H4 m5 hPin4 hle4 hSt4 hm5 => ?_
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
    exact hQ 0#64 H4 m5 hPin4 (h03.trans h4) (by rw [ite_eq_left rfl]; exact hSt4) hm5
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
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, hreal⟩

/-- Exact-RC `lk_expr_mk_mdata` (`lkExprMkMDataExtSpec`) on `LkTwoZoneExtInv` + `LkAlgRcState`. -/
theorem lkAlgRc_expr_mk_mdata {M : Nat} {rt md e : BitVec 64} {mdV : LkMData} {eE : LkExpr}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 R md) e))
    (hmd : LkListRealizes H LkPersistMap.empty (LkMDataEntryRealizes H LkPersistMap.empty) mdV md)
    (he : LiveExprIn H e eE)
    (hmdEmpty : mdV = []) (hDepth : lkMDataDepth eE + 1 ≤ M)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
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
    refine lkAlgRc_dec_pin hFr hPinBase hPin (fun q => Nat.le_trans (hRge q) (rc_le_add1 R e q))
      (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hPin1 hle1 hSt1 hm2 => ?_
    refine lkAlgRc_dec_pin hFr hPinBase hPin1 hRge hSt1 hm2 fun _ H2 m3 hPin2 hle2 hSt2 hm3 => ?_
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have h1 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    have h2 : LkHeapLeOn (HeapReach H (rcSupp R)) H1 H2 :=
      hle2.anti fun q hq => heapReach_of_heapLeOn hfpR h1 (fun _ h => TwoZoneReach.root h) q hq
    exact hQ 0#64 H2 m3 hPin2 (h1.trans h2) (by rw [ite_eq_left rfl]; exact hSt2) hm3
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
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, hreal⟩

/-- Target #3 (`lk_expr_mk_proj`) on `LkTwoZoneExtInv` + `LkAlgRcState`:
works for BOTH small scalar `idx` and big `mpz` `idx` (`LiveNatIn H idx idxN`), stealing
`rcAdd1 (rcAdd1 (rcAdd1 R sn) idx) e` → `R` (OOM) / `rcAdd1 R r` (success)! -/
theorem lkAlgRc_expr_mk_proj {M : Nat} {rt sn idx e : BitVec 64}
    {snN : LkName} {idxN : Nat} {eE : LkExpr}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 (rcAdd1 R sn) idx) e))
    (hsn : LiveNameIn H sn snN) (hidx : LiveNatIn H idx idxN) (he : LiveExprIn H e eE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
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
    refine lkAlgRc_dec_pin hFr hPinBase hPin
      (fun q => by have := hRge q; simp only [rcAdd1]; omega)
      (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hPin1 hle1 hSt1 hm2 => ?_
    refine lkAlgRc_dec_pin hFr hPinBase hPin1
      (fun q => Nat.le_trans (hRge q) (rc_le_add1 R e q))
      hSt1 hm2 fun _ H2 m3 hPin2 hle2 hSt2 hm3 => ?_
    refine lkAlgRc_dec_pin hFr hPinBase hPin2 hRge hSt2 hm3 fun _ H3 m4 hPin3 hle3 hSt3 hm4 => ?_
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
    exact hQ 0#64 H3 m4 hPin3 (h02.trans h3) (by rw [ite_eq_left rfl]; exact hSt3) hm4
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
    exact hQ p (H.insert p eo) m' (lkHeapPin_insert_fresh hPin hfresh) hle.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, hreal⟩

/-- Target #3 (`lk_expr_mk_proj`) lifted directly to `SfUnifiedTcInvAt`! -/
theorem sfu_exprMkProj_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k sn idx e snN idxN eE m} {Q : Post [i64]}
    (hSpec : Γ.Has "lk_expr_mk_proj" lkExprMkProjExtSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H
      (rcAdd1 (rcAdd1 (rcAdd1 R sn) idx) e, A, F) Δ lps k m)
    (hsn : LiveNameIn H sn snN) (hidx : LiveNatIn H idx idxN) (he : LiveExprIn H e eE)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.proj snN idxN eE)) → Q (r, ()) m') :
    Γ "lk_expr_mk_proj" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, sn, idx, e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨dyn, cs, R_pin, Frest, hFr, hSt, hmTZ, hRepack⟩ := sfUnifiedTcInvAt_unpack_algRc hm
  let R_tot : BitVec 64 → Nat :=
    fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) + rcFull cfg.R_env R p
  have hsum : (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 R sn) idx) e) p) =
      rcAdd1 (rcAdd1 (rcAdd1 R_tot sn) idx) e := by
    funext p; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
  apply hSpec
  refine lkAlgRc_expr_mk_proj hFr lkPinBase_empty (lkHeapPin_empty H)
    (fun _ => Nat.zero_le _) (hsum ▸ hSt) hsn hidx he hmTZ fun r H' m' _ hle hSt' hm' hR => ?_
  have hleRc : LkHeapLeOn (sfRcReach cfg H R) H H' :=
    hle.anti (heapReach_mono_root fun q hq => by unfold rcSupp at *; dsimp only [R_tot]; omega)
  have hleLoc : LkHeapLeOn (HeapReach H (rcSupp (fun p =>
      (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) + cfg.R_env p))) H H' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at *; dsimp only [R_tot, rcFull] at *; omega)
  have hsum' : (if r = 0#64 then R_tot else rcAdd1 R_tot r) =
      (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) p) := by
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]; funext p
      dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
  exact hQ r H' m' hleRc (hRepack _ H' m' hleLoc (hsum' ▸ hSt') hm') hR

/-- Exact-RC `lk_level_mk_{max,imax}_raw` (`lkLevelMkBinExtSpec`) on `LkTwoZoneExtInv` +
`LkAlgRcState`: steals `rcAdd1 (rcAdd1 R u) v` → `R` (OOM/overflow) / `rcAdd1 R r` (success). -/
theorem lkAlgRc_level_mk_bin_raw (isIMax : Bool) {M : Nat} {rt u v : BitVec 64} {lu lv : LkLevel}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 R u) v))
    (hu : LiveLevelIn H u lu) (hv : LiveLevelIn H v lv)
    (hdbU : lu.DepthBounded) (hdbV : lv.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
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
    refine lkAlgRc_dec_pin hFr hPinBase hPin (fun q => Nat.le_trans (hRge q) (rc_le_add1 R v q))
      (hSwap ▸ hSt) hm1TZ fun _ H1 m2 hPin1 hle1 hSt1 hm2 => ?_
    refine lkAlgRc_dec_pin hFr hPinBase hPin1 hRge hSt1 hm2 fun _ H2 m3 hPin2 hle2 hSt2 hm3 => ?_
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have h1 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    have h2 : LkHeapLeOn (HeapReach H (rcSupp R)) H1 H2 :=
      hle2.anti fun q hq => heapReach_of_heapLeOn hfpR h1 (fun _ h => TwoZoneReach.root h) q hq
    exact hQ 0#64 H2 m3 hPin2 (h1.trans h2) (by rw [ite_eq_left rfl]; exact hSt2) hm3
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
    obtain ⟨hle, hSt'⟩ := lkAlgRc_insert_fresh_steal (hListEq ▸ hSt) hp0 hpNs hfresh heoRc1 rfl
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
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle, hreal, hdbRes⟩

/-- Exact-RC specification of `lk_level_mk_max` directly over `LkTwoZoneExtInv` + `LkAlgRcState`,
preserving `H ⊆_heap H'` unconditionally (including OOM!). -/
@[expose] def lkLevelMkMaxRcSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, u, v, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap) (F : Mem 64 → Prop)
      (lu lv : LkLevel),
      LkExtFramed ext F ∧ LkAlgRcState M H R ∧
      LiveLevelIn H u lu ∧ LiveLevelIn H v lv ∧ lu.DepthBounded ∧ lv.DepthBounded ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', H ⊆_heap H' →
        LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → LiveLevelIn H' r (LkLevel.mkMax lu lv) ∧
          (LkLevel.mkMax lu lv).DepthBounded) → Q (r, ()) m'

/-- Exact-RC specification of `lk_level_mk_imax` on `LkTwoZoneExtInv` + `LkAlgRcState`,
preserving `H ⊆_heap H'` unconditionally (including OOM!). -/
@[expose] def lkLevelMkIMaxRcSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, u, v, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap) (F : Mem 64 → Prop)
      (lu lv : LkLevel),
      LkExtFramed ext F ∧ LkAlgRcState M H R ∧
      LiveLevelIn H u lu ∧ LiveLevelIn H v lv ∧ lu.DepthBounded ∧ lv.DepthBounded ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', H ⊆_heap H' →
        LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → LiveLevelIn H' r (LkLevel.mkIMax lu lv) ∧
          (LkLevel.mkIMax lu lv).DepthBounded) → Q (r, ()) m'

private theorem level_rc_bool_branch_wp {Γ : Env} {M : Nat} {rt : BitVec 64} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {r : BitVec 32} {b : Bool} {lout : LkLevel}
    {onT onF : Expr Val Cont [i64]}
    (hSt : LkAlgRcState M H R) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hr : r = (if b then 1#32 else 0#32) ∨ r = 2#32)
    (hQ : ∀ res H' m', H ⊆_heap H' →
      LkAlgRcState M H' (if res = 0#64 then R else rcAdd1 R res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (res ≠ 0#64 → LiveLevelIn H' res lout ∧ lout.DepthBounded) → Q (res, ()) m')
    (hT : b = true → wp Γ Q X onT m) (hF : b = false → wp Γ Q X onF m) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (.var r, .imm 2, ())) fun c1 =>
       .jnz (.var c1.1) (.ret (.imm 0, ()))
         (.let_ (Op.mk (.cmp .ne i32 .bool (by decide)) (.var r, .imm 0, ())) fun c2 =>
          .jnz (.var c2.1) onT onF)) m := by
  rcases hr with rfl | rfl
  · cases hb : b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact FC.Head.head_wp_cmp_eq rfl rfl ⟨fun h => absurd h (by decide), fun _ =>
        FC.Head.head_wp_cmp_ne rfl rfl ⟨fun h => absurd h (by decide), fun _ => hF hb⟩⟩
    · simp only [↓reduceIte]
      exact FC.Head.head_wp_cmp_eq rfl rfl ⟨fun h => absurd h (by decide), fun _ =>
        FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => hT hb, fun h => absurd h (by decide)⟩⟩
  · exact FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ =>
      FC.Head.head_wp_ret rfl (hQ 0#64 H m (LkHeapLe.refl H)
        (by rw [ite_eq_left rfl]; exact hSt) hm fun h => absurd rfl h),
      fun h => absurd h (by decide)⟩

private theorem level_rc_inc_ret_wp {Γ : Env} {M : Nat} {rt p : BitVec 64} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {l1 l2 : LkLevel}
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hSt : LkAlgRcState M H R)
    (hp : LiveLevelIn H p l1) (hdb : l1.DepthBounded) (heq : l2 = l1)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ res H' m', H ⊆_heap H' →
      LkAlgRcState M H' (if res = 0#64 then R else rcAdd1 R res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (res ≠ 0#64 → LiveLevelIn H' res l2 ∧ l2.DepthBounded) → Q (res, ()) m') :
    wp Γ Q X (.call "lk_inc" (as := [i64]) (bs := []) (.var p, ())
      fun _ => .ret (.var p, ())) m := by
  subst heq
  have hpNe : p ≠ 0#64 := by
    cases l2 with
    | zero => dsimp only [LiveLevelIn, LkLevel.Realizes] at hp; rw [hp]; decide
    | succ _ | param _ | mvar _ => rcases hp with ⟨_, ⟨h0, _⟩, _⟩; exact h0
    | max _ _ | imax _ _ => rcases hp with ⟨_, _, ⟨h0, _⟩, _⟩; exact h0
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine lkAlgRc_inc hSt (liveLevelIn_liveObjAt hp) hm fun m1 hle hSt1 hm1 =>
    FC.Head.head_wp_ret rfl (hQ p _ m1 hle (by rw [ite_eq_right hpNe]; exact hSt1) hm1
      fun _ => ⟨liveLevelIn_mono hle hp, hdb⟩)

private theorem level_rc_inc2_bin_wp {Γ : Env} {M : Nat} {rt u v : BitVec 64} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {lu lv lout : LkLevel} (isIMax : Bool)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMk : Γ.Has (if isIMax then "lk_level_mk_imax_raw" else "lk_level_mk_max_raw")
      (lkLevelMkBinExtSpec (if isIMax then 3 else 2) (if isIMax then 2267#64 else 2251#64)))
    (hFr : LkExtFramed ext F) (hPinBase : LkPinBase H R) (hSt : LkAlgRcState M H R)
    (hu : LiveLevelIn H u lu) (hv : LiveLevelIn H v lv)
    (hdbU : lu.DepthBounded) (hdbV : lv.DepthBounded)
    (heq : lout = if isIMax then .imax lu lv else .max lu lv)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ res H' m', H ⊆_heap H' →
      LkAlgRcState M H' (if res = 0#64 then R else rcAdd1 R res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (res ≠ 0#64 → LiveLevelIn H' res lout ∧ lout.DepthBounded) → Q (res, ()) m') :
    wp Γ Q X (.call "lk_inc" (as := [i64]) (bs := []) (.var u, ()) fun _ =>
      .call "lk_inc" (as := [i64]) (bs := []) (.var v, ()) fun _ =>
      .call (if isIMax then "lk_level_mk_imax_raw" else "lk_level_mk_max_raw")
        (as := [i64, i64, i64]) (bs := [i64]) (.var rt, .var u, .var v, ()) fun r =>
        .ret (.var r.1, ())) m := by
  subst heq
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine lkAlgRc_inc hSt (liveLevelIn_liveObjAt hu) hm fun m1 hle1 hSt1 hm1 => ?_
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine lkAlgRc_inc hSt1 (liveLevelIn_liveObjAt (liveLevelIn_mono hle1 hv)) hm1
    fun m2 hle2 hSt2 hm2 => ?_
  have h12 := hle1.trans hle2
  have hPin2 : LkHeapPin H ((H.incAtN u 1).incAtN v 1) :=
    lkHeapPin_incAtN v (lkHeapPin_incAtN u (lkHeapPin_refl H))
  apply wp_call_of_spec; apply hMk; dsimp only [vals, Arg.val]
  refine lkAlgRc_level_mk_bin_raw isIMax hFr hPinBase hPin2 (fun _ => Nat.le_refl _) hSt2
    (liveLevelIn_mono h12 hu) (liveLevelIn_mono h12 hv) hdbU hdbV hm2
    fun r H3 m3 hPin3 _ hSt3 hm3 hr => ?_
  exact FC.Head.head_wp_ret rfl (hQ r H3 m3 hPin3.1 hSt3 hm3 fun hr0 =>
    let ⟨_, hrl, hdb⟩ := hr hr0; ⟨hrl, hdb⟩)

/-- Real compiled C0 WP for `lk_level_mk_max.body` on `LkTwoZoneExtInv` + `LkAlgRcState`! -/
theorem lk_level_mk_max_rc_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hSub : Γ.Has "lk_level_subsumes" lkLevelSubsumesSpec)
    (hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec)
    (hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetLiveSpec)
    (hMkMax : Γ.Has "lk_level_mk_max_raw" (lkLevelMkBinExtSpec 2 2251#64)) :
    ∀ xs m Q X, lkLevelMkMaxRcSpec xs m Q X → Func.wp Γ lk_level_mk_max.body xs m Q X := by
  dsimp [lk_level_mk_max]
  rintro ⟨rt, pool, u, v, ⟨⟩⟩ m0 Q X
    ⟨M, H, R0, ext, F, lu, lv, hFr, hSt0, hu, hv, hdbU, hdbV, hm0, hQ0'⟩
  obtain ⟨R, hR0Le, hPinBase, hSt, _⟩ := lkPinBase_of_algRc hSt0
  have hQ0 : ∀ res H' m', H ⊆_heap H' →
      LkAlgRcState M H' (if res = 0#64 then R else rcAdd1 R res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (res ≠ 0#64 → LiveLevelIn H' res (LkLevel.mkMax lu lv) ∧
        (LkLevel.mkMax lu lv).DepthBounded) → Q (res, ()) m' := fun res H' m' hle hSt' hm' hRes =>
    hQ0' res H' m' hle (lkAlgRcState_weaken_R (fun q => by
      by_cases hr : res = 0#64 <;> simp [hr, rcAdd1, hR0Le q]) hSt') hm' hRes
  unfold Func.wp lk_level_mk_max_body
  have hfu := liveLevel_depthBounded_offset_lt hdbU
  have hfv := liveLevel_depthBounded_offset_lt hdbV
  have callEq : ∀ {a b : BitVec 64} {la lb : LkLevel} {m : Mem 64} {Q' : Post [i32]},
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m →
      LiveLevelIn H a la → LiveLevelIn H b lb →
      (∀ res m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' →
        (res = (if la == lb then 1#32 else 0#32) ∨ res = 2#32) → Q' (res, ()) m') →
      lkLevelEqSpec (rt, pool, a, b, ()) m Q' X := by
    intro a b la lb m Q' hm ha hb hK
    obtain ⟨regs, live, addrs, mR, F0, hnd, hdom, hwfO, hLift, hR, hRep⟩ :=
      lkAlgRc_split_multiHeap hm
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hSt.1 hwfO hSt.2.2.1.1 hR
    exact ⟨LiveNatIn H, la, lb, regs, live, mR, hLift, hNC, lkLevelMemDet_of_nat_det hNC.2,
      lkHeapObjsMem_to_levelMemAt hdom hwfO hR ha, lkHeapObjsMem_to_levelMemAt hdom hwfO hR hb,
      fun res regs' m' _ hm' hr => hK res m' (hRep regs' m' hm') hr⟩
  have callSub : ∀ {a b : BitVec 64} {la lb : LkLevel} {m : Mem 64} {Q' : Post [i32]},
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m →
      LiveLevelIn H a la → LiveLevelIn H b lb → la.getOffset < 2 ^ 64 → lb.getOffset < 2 ^ 64 →
      (∀ res m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' →
        (res = (if la.subsumes lb then 1#32 else 0#32) ∨ res = 2#32) → Q' (res, ()) m') →
      lkLevelSubsumesSpec (rt, pool, a, b, ()) m Q' X := by
    intro a b la lb m Q' hm ha hb hfa hfb hK
    obtain ⟨regs, live, addrs, mR, F0, hnd, hdom, hwfO, hLift, hR, hRep⟩ :=
      lkAlgRc_split_multiHeap hm
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hSt.1 hwfO hSt.2.2.1.1 hR
    exact ⟨LiveNatIn H, la, lb, regs, live, mR, hfa, hfb, hLift, hNC,
      lkLevelMemDet_of_nat_det hNC.2, lkHeapObjsMem_to_levelMemAt hdom hwfO hR ha,
      lkHeapObjsMem_to_levelMemAt hdom hwfO hR hb,
      fun res regs' m' _ hm' hr => hK res m' (hRep regs' m' hm') hr⟩
  apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val]
  apply callEq hm0 hu hv; intro r0 m1 hm1 heq
  refine level_rc_bool_branch_wp hSt hm1 heq hQ0
      (fun h1 => level_rc_inc_ret_wp hInc hSt hu hdbU (by unfold LkLevel.mkMax; simp [h1]) hm1 hQ0)
      fun h1 => ?_
  by_cases huZ : u = 1#64
  · have hluZ := (liveLevel_zero_iff_c hu).1.mp huZ; subst huZ
    exact FC.Head.head_wp_cmp_eq rfl rfl
      ⟨fun _ => level_rc_inc_ret_wp hInc hSt hv hdbV (by unfold LkLevel.mkMax; simp [hluZ]) hm1 hQ0,
       fun h => absurd h (by decide)⟩
  · have hluNZ : (lu == .zero) = false :=
      beq_false_of_ne fun h => huZ ((liveLevel_zero_iff_c hu).1.mpr h)
    have hbfU : (u == 1#64) = false := beq_false_of_ne huZ
    refine FC.Head.head_wp_cmp_eq rfl rfl
      ⟨fun h => absurd (h.symm.trans hbfU) (by decide), fun _ => ?_⟩
    by_cases hvZ : v = 1#64
    · have hlvZ := (liveLevel_zero_iff_c hv).1.mp hvZ; subst hvZ
      exact FC.Head.head_wp_cmp_eq rfl rfl
        ⟨fun _ => level_rc_inc_ret_wp hInc hSt hu hdbU
            (by unfold LkLevel.mkMax; simp [hluNZ, hlvZ]) hm1 hQ0,
         fun h => absurd h (by decide)⟩
    · have hlvNZ : (lv == .zero) = false :=
        beq_false_of_ne fun h => hvZ ((liveLevel_zero_iff_c hv).1.mpr h)
      have hbfV : (v == 1#64) = false := beq_false_of_ne hvZ
      refine FC.Head.head_wp_cmp_eq rfl rfl
        ⟨fun h => absurd (h.symm.trans hbfV) (by decide), fun _ => ?_⟩
      apply wp_call_of_spec; apply hSub; dsimp only [vals, Arg.val]
      apply callSub hm1 hu hv hfu hfv; intro r1 m2 hm2 hs1r
      refine level_rc_bool_branch_wp hSt hm2 hs1r hQ0
          (fun hs1 => level_rc_inc_ret_wp hInc hSt hu hdbU
            (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1]) hm2 hQ0) fun hs1 => ?_
      apply wp_call_of_spec; apply hSub; dsimp only [vals, Arg.val]
      apply callSub hm2 hv hu hfv hfu; intro r2 m3 hm3 hs2r
      refine level_rc_bool_branch_wp hSt hm3 hs2r hQ0
          (fun hs2 => level_rc_inc_ret_wp hInc hSt hv hdbV
            (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1, hs2]) hm3 hQ0) fun hs2 => ?_
      have hinv3 := lkTwoZoneExt_to_liveHeapInv hm3 hSt.2.2.2.2.2.1
      apply wp_call_of_spec; apply hGLOff; dsimp only [vals, Arg.val, lkLevelGetLevelOffsetLiveSpec]
      refine ⟨rt, H, lu, hinv3, hu, fun bu hbu => ?_⟩
      apply wp_call_of_spec; apply hGLOff; dsimp only [vals, Arg.val, lkLevelGetLevelOffsetLiveSpec]
      refine ⟨rt, H, lv, hinv3, hv, fun bv hbv => ?_⟩
      apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val]
      apply callEq hm3 hbu hbv; intro r3 m4 hm4 hbeq
      refine level_rc_bool_branch_wp hSt hm4 hbeq hQ0 (fun hb => ?_) fun hb =>
          level_rc_inc2_bin_wp false hInc hMkMax hFr hPinBase hSt hu hv hdbU hdbV
            (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1, hs2, hb]) hm4 hQ0
      obtain ⟨addrs4, F4, _, hdom4, hwfO4, hObjs4⟩ := lkTwoZoneExt_objs_mem hm4
      apply wp_call_of_spec; apply hGOff; dsimp only [vals, Arg.val, lkLevelGetOffsetSpec]
      refine ⟨LiveNatIn H, lu, hfu, lkHeapObjsMem_to_levelMemAt hdom4 hwfO4 hObjs4 hu, ?_⟩
      apply wp_call_of_spec; apply hGOff; dsimp only [vals, Arg.val, lkLevelGetOffsetSpec]
      refine ⟨LiveNatIn H, lv, hfv, lkHeapObjsMem_to_levelMemAt hdom4 hwfO4 hObjs4 hv, ?_⟩
      by_cases hge : lv.getOffset ≤ lu.getOffset
      · have hule : (BitVec.ofNat 64 lv.getOffset).ule (BitVec.ofNat 64 lu.getOffset) = true := by
          unfold BitVec.ule; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hfu, Nat.mod_eq_of_lt hfv]; exact decide_eq_true hge
        exact FC.Head.head_wp_cmp_uge rfl rfl
          ⟨fun _ => level_rc_inc_ret_wp hInc hSt hu hdbU
              (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1, hs2, hb, hge]) hm4 hQ0,
           fun h => absurd (hule.symm.trans h) (by decide)⟩
      · have hule : (BitVec.ofNat 64 lv.getOffset).ule (BitVec.ofNat 64 lu.getOffset) = false := by
          unfold BitVec.ule; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hfu, Nat.mod_eq_of_lt hfv]; exact decide_eq_false hge
        exact FC.Head.head_wp_cmp_uge rfl rfl
          ⟨fun h => absurd (h.symm.trans hule) (by decide),
           fun _ => level_rc_inc_ret_wp hInc hSt hv hdbV
              (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1, hs2, hb, hge]) hm4 hQ0⟩

/-- Target #4 (`lk_level_mk_imax`): real compiled C0 WP for `lk_level_mk_imax.body` directly on
`LkTwoZoneExtInv` + `LkAlgRcState`! -/
theorem lk_level_mk_imax_rc_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hIsOne : Γ.Has "lk_level_is_one" lkLevelIsOneSpec)
    (hNZ : Γ.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec)
    (hMkMax : Γ.Has "lk_level_mk_max" lkLevelMkMaxRcSpec)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hMkIMax : Γ.Has "lk_level_mk_imax_raw" (lkLevelMkBinExtSpec 3 2267#64)) :
    ∀ xs m Q X, lkLevelMkIMaxRcSpec xs m Q X → Func.wp Γ lk_level_mk_imax.body xs m Q X := by
  dsimp [lk_level_mk_imax]
  rintro ⟨rt, pool, u, v, ⟨⟩⟩ m0 Q X
    ⟨M, H, R0, ext, F, lu, lv, hFr, hSt0, hu, hv, hdbU, hdbV, hm0, hQ0'⟩
  obtain ⟨R, hR0Le, hPinBase, hSt, _⟩ := lkPinBase_of_algRc hSt0
  have hQ0 : ∀ res H' m', H ⊆_heap H' →
      LkAlgRcState M H' (if res = 0#64 then R else rcAdd1 R res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (res ≠ 0#64 → LiveLevelIn H' res (LkLevel.mkIMax lu lv) ∧
        (LkLevel.mkIMax lu lv).DepthBounded) → Q (res, ()) m' := fun res H' m' hle hSt' hm' hRes =>
    hQ0' res H' m' hle (lkAlgRcState_weaken_R (fun q => by
      by_cases hr : res = 0#64 <;> simp [hr, rcAdd1, hR0Le q]) hSt') hm' hRes
  unfold Func.wp lk_level_mk_imax_body
  obtain ⟨regs0, live0, addrs0, mR0, F0, _, hdom0, hwfO0, hLift0, hR0, hRep0⟩ :=
    lkAlgRc_split_multiHeap hm0
  apply wp_call_of_spec; apply hNZ; dsimp only [vals, Arg.val, lkLevelIsNeverZeroSpec]
  refine ⟨LiveNatIn H, lv, regs0, live0, mR0, hLift0,
    lkHeapObjsMem_to_levelMemAt hdom0 hwfO0 hR0 hv, fun res regs1 m1 _ hm1 hnz => ?_⟩
  have hm1TZ := hRep0 regs1 m1 hm1
  refine level_rc_bool_branch_wp hSt hm1TZ hnz hQ0 (fun hnzv => ?_) fun hnzv => ?_
  · apply wp_call_of_spec; apply hMkMax; dsimp only [vals, Arg.val, lkLevelMkMaxRcSpec]
    exact ⟨M, H, R, ext, F, lu, lv, hFr, hSt, hu, hv, hdbU, hdbV, hm1TZ,
      (by unfold LkLevel.mkIMax; simp [hnzv] : LkLevel.mkIMax lu lv = LkLevel.mkMax lu lv) ▸ hQ0⟩
  · by_cases hvZ : v = 1#64
    · have hlvZ := (liveLevel_zero_iff_c hv).1.mp hvZ; subst hvZ
      exact FC.Head.head_wp_cmp_eq rfl rfl
        ⟨fun _ => FC.Head.head_wp_ret rfl
            (((by rw [hlvZ]; unfold LkLevel.mkIMax; simp [LkLevel.isNeverZero] :
                LkLevel.mkIMax lu lv = LkLevel.zero) ▸ hQ0) 1#64 H m1 (LkHeapLe.refl H)
              (by rw [ite_eq_right (by decide)]
                  exact lkAlgRcState_add_scalar (Or.inr (by decide)) hSt)
              hm1TZ fun _ => ⟨rfl, Nat.zero_le _⟩),
         fun h => absurd h (by decide)⟩
    · have hlvNZ : (lv == .zero) = false :=
        beq_false_of_ne fun h => hvZ ((liveLevel_zero_iff_c hv).1.mpr h)
      have hbfV : (v == 1#64) = false := beq_false_of_ne hvZ
      refine FC.Head.head_wp_cmp_eq rfl rfl
        ⟨fun h => absurd (h.symm.trans hbfV) (by decide), fun _ => ?_⟩
      refine wp_join_state0 (α := Unit)
        (fun _ m' => m' = m1 ∧ (lu == .zero || lu == .succ .zero) = true)
        (fun _ _ _ ⟨hmEq, hu01⟩ => by
          subst hmEq
          exact level_rc_inc_ret_wp hInc hSt hv hdbV
            (by unfold LkLevel.mkIMax; simp [hnzv, hlvNZ, hu01]) hm1TZ hQ0)
        fun Jret hJret => ?_
      by_cases huZ : u = 1#64
      · have hluZ := (liveLevel_zero_iff_c hu).1.mp huZ; subst huZ
        exact FC.Head.head_wp_cmp_eq rfl rfl
          ⟨fun _ => FC.Head.head_wp_jump rfl rfl (hJret () m1 ⟨rfl, by simp [hluZ]⟩),
           fun h => absurd h (by decide)⟩
      · have hluNZ : (lu == .zero) = false :=
          beq_false_of_ne fun h => huZ ((liveLevel_zero_iff_c hu).1.mpr h)
        have hbfU : (u == 1#64) = false := beq_false_of_ne huZ
        refine FC.Head.head_wp_cmp_eq rfl rfl
          ⟨fun h => absurd (h.symm.trans hbfU) (by decide), fun _ => ?_⟩
        obtain ⟨addrs1, F1, _, hdom1, hwfO1, hObjs1⟩ := lkTwoZoneExt_objs_mem hm1TZ
        apply wp_call_of_spec; apply hIsOne; dsimp only [vals, Arg.val, lkLevelIsOneSpec]
        refine ⟨LiveNatIn H, lu, lkHeapObjsMem_to_levelMemAt hdom1 hwfO1 hObjs1 hu, ?_⟩
        cases h1u : (lu == .succ .zero) with
        | true =>
          simp only [↓reduceIte]
          exact FC.Head.head_wp_cmp_ne rfl rfl
            ⟨fun _ => FC.Head.head_wp_jump rfl rfl (hJret () m1 ⟨rfl, by simp [h1u]⟩),
             fun h => absurd h (by decide)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          obtain ⟨regs1', live1', addrs1', mR1', F1', hnd1', hdom1', hwfO1', hLift1', hR1',
            hRep1'⟩ := lkAlgRc_split_multiHeap hm1TZ
          have hNC1 := lkHeapObjsMem_to_natPairCompat hnd1' hdom1' hSt.1 hwfO1' hSt.2.2.1.1 hR1'
          apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkLevelEqSpec]
          refine ⟨LiveNatIn H, lu, lv, regs1', live1', mR1', hLift1', hNC1,
            lkLevelMemDet_of_nat_det hNC1.2, lkHeapObjsMem_to_levelMemAt hdom1' hwfO1' hR1' hu,
            lkHeapObjsMem_to_levelMemAt hdom1' hwfO1' hR1' hv, fun res regs2 m2 _ hm2 heq => ?_⟩
          have hm2TZ := hRep1' regs2 m2 hm2
          exact level_rc_bool_branch_wp hSt hm2TZ heq hQ0
            (fun h1 => level_rc_inc_ret_wp hInc hSt hu hdbU
              (by unfold LkLevel.mkIMax; simp [hnzv, hlvNZ, hluNZ, h1u, h1]) hm2TZ hQ0)
            fun h1 => level_rc_inc2_bin_wp true hInc hMkIMax hFr hPinBase hSt hu hv hdbU hdbV
              (by unfold LkLevel.mkIMax; simp [hnzv, hlvNZ, hluNZ, h1u, h1]) hm2TZ hQ0

/-- Target #4 (`lk_level_mk_imax`) lifted directly to `SfUnifiedTcInvAt`, preserving
`H ⊆_heap H'` on all branches (including OOM!) and exact `LkLevel.eval` equivalence! -/
theorem sfu_levelMkIMax_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k uP vP uE vE m} {Q : Post [i64]}
    (hSpec : Γ.Has "lk_level_mk_imax" lkLevelMkIMaxRcSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hu : LiveLevelIn H uP uE) (hv : LiveLevelIn H vP vE)
    (hdbU : uE.DepthBounded) (hdbV : vE.DepthBounded)
    (hQ : ∀ r H' m', H ⊆_heap H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → LiveLevelIn H' r (LkLevel.mkIMax uE vE) ∧
        (LkLevel.mkIMax uE vE).DepthBounded ∧
        ∀ ρ, (LkLevel.mkIMax uE vE).eval ρ = (LkLevel.imax uE vE).eval ρ) → Q (r, ()) m') :
    Γ "lk_level_mk_imax" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, uP, vP, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨dyn, cs, R_pin, Frest, hFr, hSt, hmTZ, hRepack⟩ := sfUnifiedTcInvAt_unpack_algRc hm
  let R_tot : BitVec 64 → Nat :=
    fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) + rcFull cfg.R_env R p
  apply hSpec
  refine ⟨cfg.base.M, H, R_tot, allocMapUnion cs.bufLive A, Frest, uE, vE, hFr, hSt, hu, hv,
    hdbU, hdbV, hmTZ, fun r H' m' hle hSt' hm' hRes => ?_⟩
  have hsum' : (if r = 0#64 then R_tot else rcAdd1 R_tot r) =
      (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) p) := by
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]; funext p
      dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
  exact hQ r H' m' hle (hRepack _ H' m' hle.to_on (hsum' ▸ hSt') hm') fun hr0 =>
    let ⟨hrl, hdb⟩ := hRes hr0
    ⟨hrl, hdb, fun ρ => lkLevel_mkIMax_sem ρ uE vE⟩

/-! ## 2. Group 2 — Exact-RC TypeChecker Vec & Slice Helpers (`3` Targets) -/

/-- Target #5 (`lk_tc_mk_dont_care`): generalized `lkMkConstStr1ExtSpec` contract. -/
@[expose] def lkTcMkDontCareExtSpec : Spec [i64] [i64] :=
  fun (rt, ()) m Q X =>
    lkMkConstStr1ExtSpec (rt, 8#64, 0x65726163746E6F64#64, 1#64, ()) m Q X

theorem lkTcMkDontCareExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkTcMkDontCareExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkTcMkDontCareExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, ⟨⟩⟩; dsimp only [lkTcMkDontCareExtSpec] at h ⊢
  exact lkMkConstStr1ExtSpec_mono h himp

theorem lk_tc_mk_dont_care_ext_wp (Γ : Env)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec)
    (hMkC : Γ.Has "lk_mk_const_str1" lkMkConstStr1ExtSpec) :
    ∀ xs m Q X, lkTcMkDontCareExtSpec xs m Q X → Func.wp Γ lk_tc_mk_dont_care.body xs m Q X := by
  dsimp [lk_tc_mk_dont_care]; rintro ⟨rt, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_tc_mk_dont_care_body; dsimp only [lkTcMkDontCareExtSpec] at hspec
  apply wp_call_of_spec; apply hNil; dsimp only [vals, Arg.val, lkListNilSpec]
  apply wp_call_of_spec; apply hMkC; exact hspec

/-- Pure `LkExpr` constructed by `lk_tc_mk_dont_care`: `Expr.const `dontcare []`. -/
@[expose] def lkDontCareExpr : LkExpr :=
  .const (.str .anonymous (lkAsciiPackedBytes 8 0x65726163746E6F64#64)) []

/-- Target #5 (`lk_tc_mk_dont_care`) on `LkTwoZoneExtInv` + `LkAlgRcState` via `LkFreshRcOk`! -/
theorem lkAlgRc_tc_mk_dont_care {M : Nat} {rt : BitVec 64}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgRcState M H R)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', H ⊆_heap H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r lkDontCareExpr ∧ lkExprLC lkDontCareExpr) → Q (r, ()) m') :
    lkTcMkDontCareExtSpec (rt, ()) m Q X := by
  dsimp only [lkTcMkDontCareExtSpec]
  have hFr0 : LkFreshRcOk H H [1#64] :=
    lkFreshRcOk_add_scalar (Or.inr (by decide)) (lkFreshRcOk_init hm)
  refine lkFresh_mkConstStr1_step (by decide) hFr hSt.2.2.2.2.2.1 hFr0 (us := []) rfl
    (fun _ h => by cases h) hm fun p H' m' hres => ?_
  rcases hres with ⟨rfl, hFr', hm'⟩ | ⟨hp0, hle, hFr', hExpr, hm'⟩
  · have hle' := lkFreshRcOk_to_heapLe hFr'
    obtain ⟨hwf', hnd', hmpz', hmpzB', hrc', hRlive'⟩ :=
      lkFreshRcOk_to_lkRcAcc hSt.1 hSt.2.1 hSt.2.2.2.1 hSt.2.2.2.2.1 hSt.2.2.2.2.2.2.1
        hSt.2.2.2.2.2.2.2 hFr'
    have hR0 : (fun q => R q + ([] : List (BitVec 64)).count q) = R := by funext q; simp
    exact hQ 0#64 H' m' hle'
      (by rw [ite_eq_left rfl]; exact ⟨hwf', hnd', lkFreshRcOk_to_heapTcWf hSt.2.2.1 hFr',
            hmpz', hmpzB', lkFreshRcOk_to_csSzWf hSt.2.2.2.2.2.1 hFr', hR0 ▸ hrc', hR0 ▸ hRlive'⟩)
      hm' fun h => absurd rfl h
  · obtain ⟨hwf', hnd', hmpz', hmpzB', hrc', hRlive'⟩ :=
      lkFreshRcOk_to_lkRcAcc hSt.1 hSt.2.1 hSt.2.2.2.1 hSt.2.2.2.2.1 hSt.2.2.2.2.2.2.1
        hSt.2.2.2.2.2.2.2 hFr'
    have hR1 : (fun q => R q + ([p] : List (BitVec 64)).count q) = rcAdd1 R p := by
      funext q; simp only [rcAdd1, List.count_singleton, beq_iff_eq]
      by_cases hqp : q = p
      · subst hqp; simp
      · have hne : p ≠ q := Ne.symm hqp; simp [hqp, hne]
    exact hQ p H' m' hle
      (by rw [ite_eq_right hp0]; exact ⟨hwf', hnd', lkFreshRcOk_to_heapTcWf hSt.2.2.1 hFr',
            hmpz', hmpzB', lkFreshRcOk_to_csSzWf hSt.2.2.2.2.2.1 hFr', hR1 ▸ hrc', hR1 ▸ hRlive'⟩)
      hm' fun _ => ⟨hExpr, rfl⟩

/-- Target #5 (`lk_tc_mk_dont_care`) lifted directly to `SfUnifiedTcInvAt`! -/
theorem sfu_tcMkDontCare_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k m} {Q : Post [i64]}
    (hSpec : Γ.Has "lk_tc_mk_dont_care" lkTcMkDontCareExtSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hQ : ∀ r H' m', H ⊆_heap H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r lkDontCareExpr ∧ lkExprLC lkDontCareExpr) → Q (r, ()) m') :
    Γ "lk_tc_mk_dont_care" [i64] [i64] (cfg.base.rt, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨dyn, cs, R_pin, Frest, hFr, hSt, hmTZ, hRepack⟩ := sfUnifiedTcInvAt_unpack_algRc hm
  apply hSpec; refine lkAlgRc_tc_mk_dont_care hFr hSt hmTZ fun r H' m' hle hSt' hm' hRes => ?_
  have hsum : (if r = 0#64 then (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env R p)
      else rcAdd1 (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env R p) r) =
      (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) p) := by
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]; funext p; simp only [rcAdd1, rcFull]; omega
  exact hQ r H' m' hle (hRepack _ H' m' hle.to_on (hsum ▸ hSt') hm') hRes

/-- Target #6 (`lk_tc_obj_vec_free`): generalized `lkDecExtCoreSpec` loop spec. -/
@[expose] def lkTcObjVecDecExtLoop (rt data : BitVec 64) :
    Nat → Nat → (Mem 64 → Prop) → Mem 64 → Prop
  | _, 0, Q, m => Q m
  | i, n + 1, Q, m =>
    ∃ (v : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (data + BitVec.ofNat 64 (i * 8)) v ⋆ R) m ∧
      lkCps lkDecExtCoreSpec (rt, v, ()) (fun _ => lkTcObjVecDecExtLoop rt data (i + 1) n Q) m

@[expose] def lkTcObjVecFreeExtSpec : Spec [i64, i64, i64] [] :=
  fun (rt, data, size, ()) m Q _ =>
    if data = 0#64 then Q () m
    else
      size.toNat * 8 < 2 ^ 64 ∧
      lkTcObjVecDecExtLoop rt data 0 size.toNat (lkCps c0MheapFreeSpec (rt, data, ()) Q) m

private theorem lkTcObjVecDecExtLoop_mono {rt data : BitVec 64} {Q1 Q2 : Mem 64 → Prop}
    (himp : ∀ m, Q1 m → Q2 m) :
    ∀ {i n m}, lkTcObjVecDecExtLoop rt data i n Q1 m → lkTcObjVecDecExtLoop rt data i n Q2 m
  | _, 0, _, h => himp _ h
  | _, _ + 1, _, ⟨v, R, hm, hd⟩ =>
    ⟨v, R, hm, lkDecExtCoreSpec_mono hd fun _ _ h1 => lkTcObjVecDecExtLoop_mono himp h1⟩

theorem lkTcObjVecFreeExtSpec_mono {xs m} {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkTcObjVecFreeExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkTcObjVecFreeExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, data, size, ⟨⟩⟩; dsimp only [lkTcObjVecFreeExtSpec] at h ⊢
  by_cases hd : data = 0#64
  · rw [ite_eq_left hd] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hd] at h ⊢
    exact ⟨h.1, lkTcObjVecDecExtLoop_mono (fun _ hc => c0MheapFreeSpec_mono hc himp) h.2⟩
where
  c0MheapFreeSpec_mono {mh p : BitVec 64} {m : Mem 64} {Q1 Q2 : Post []} {X1 X2 : XPost}
      (h : c0MheapFreeSpec (mh, p, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
      c0MheapFreeSpec (mh, p, ()) m Q2 X2 := by
    dsimp only [c0MheapFreeSpec] at h ⊢; rcases h with ⟨regs, live, F, hbr⟩
    refine ⟨regs, live, F, ?_⟩
    by_cases hp0 : p = 0#64
    · rw [ite_eq_left hp0] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => himp _ _ (hbr.2 m' hm')⟩
    · rw [ite_eq_right hp0] at hbr ⊢; rcases hbr with ⟨c, hs, hm, hq⟩
      exact ⟨c, hs, hm, fun r' m' hg hm' => himp _ _ (hq r' m' hg hm')⟩

theorem lk_tc_obj_vec_free_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkTcObjVecFreeExtSpec xs m Q X → Func.wp Γ lk_tc_obj_vec_free.body xs m Q X := by
  dsimp [lk_tc_obj_vec_free]; rintro ⟨rt, data, size, ⟨⟩⟩ m Q X hpre
  unfold Func.wp lk_tc_obj_vec_free_body; dsimp only [lkTcObjVecFreeExtSpec] at hpre
  by_cases hd : data = 0#64
  · rw [ite_eq_left hd] at hpre; subst hd; sym => fsteps
  · rw [ite_eq_right hd] at hpre; rcases hpre with ⟨hszLt, hLoop⟩
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64]) (α := BitVec 64)
          (fun i => (i, ())) (fun i => size.toNat - i.toNat) (fun i => i.toNat ≤ size.toNat)
          (fun i m1 => lkTcObjVecDecExtLoop rt data i.toNat (size.toNat - i.toNat)
            (fun m2 => lkCps c0MheapFreeSpec (rt, data, ()) Q m2) m1)
          emp (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp] using hLoop))
          fun _L i m1 hile hInv ih => ?_
        rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
        by_cases hilt : i.toNat < size.toNat
        · have hult : i.ult size = true := by simp [BitVec.ult, hilt]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hrem : size.toNat - i.toNat = (size.toNat - (i.toNat + 1)) + 1 := by omega
          rw [hrem] at hInv; unfold lkTcObjVecDecExtLoop at hInv
          rcases hInv with ⟨v, R, hmC, hDecPre⟩
          have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
          rw [← hm8] at hmC
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecExtCoreSpec_mono hDecPre fun _ m2 hNext => ?_
            have hgo := ih (i + 1#64) m2 (by rw [hi1]; omega) (by rw [hi1]; omega)
              (by rw [sep_emp, hi1]; exact hNext)
            clear ih; sym => fsteps
        · have hult : i.ult size = false := by simp [BitVec.ult, hilt]
          have h0 : size.toNat - i.toNat = 0 := by omega
          rw [h0] at hInv; unfold lkTcObjVecDecExtLoop at hInv; clear ih
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
            exact lkTcObjVecFreeExtSpec_mono.c0MheapFreeSpec_mono hInv fun () m2 h => hJ () m2 h

/-- Target #6 (`lk_tc_obj_vec_free`) on `LkTwoZoneExtInv` + `LkAlgRcState`:
drops every pointer in `xs` (`rcAddList R xs → R`) unconditionally OOM-safe and frees `data`! -/
theorem lkAlgRc_tc_obj_vec_free {M : Nat} {rt data size : BitVec 64} {capB : Nat}
    {xs : List (BitVec 64)} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hSt : LkAlgRcState M H (rcAddList R xs))
    (hsz : size.toNat = xs.length)
    (hBuf : (data = 0#64 ∧ xs = [] ∧ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) ∨
      (data ≠ 0#64 ∧ ext data = none ∧ 8 * xs.length ≤ capB ∧ capB < 2 ^ 64 ∧ 0 < capB ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert data capB) ⋆
         array64 data xs ⋆ region (data + BitVec.ofNat 64 (8 * xs.length)) (capB - 8 * xs.length) ⋆
         F) m))
    (hQ : ∀ H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' → LkAlgRcState M H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q () m') :
    lkTcObjVecFreeExtSpec (rt, data, size, ()) m Q X := by
  dsimp only [lkTcObjVecFreeExtSpec]
  rcases hBuf with ⟨rfl, rfl, hm0⟩ | ⟨hd0, hExtNone, hcapGe, hcapLt, hcapPos, hm0⟩
  · rw [ite_eq_left rfl]; exact hQ H m (LkHeapLeOn.refl _ H) hSt hm0
  · rw [ite_eq_right hd0]; refine ⟨by omega, ?_⟩
    have hFrBuf : LkExtFramed (ext.insert data capB)
        (array64 data xs ⋆ region (data + BitVec.ofNat 64 (8 * xs.length)) (capB - 8 * xs.length) ⋆
         F) :=
      lkExtFramed_insert (fun m1 hm1 => by
        have hreg : (region data capB ⋆ emp) m1 := by
          have h1 := array64_to_region_c (p := data) (xs := xs) (by omega)
            (by fperm hm1 : (array64 data xs ⋆ _) m1)
          have hsp := region_split_at (p := data) (a := 8 * xs.length) (b := capB) hcapGe (by omega)
          rw [hsp]; fperm h1
        exact sep_mem_of_left hreg (fun _ => region_mem_base hcapPos)) hFr
    have hloop : ∀ (k : Nat) (Hk : LkHeapMap) (mk : Mem 64),
        k ≤ xs.length → LkAlgRcState M Hk (rcAddList R (xs.drop k)) →
        LkHeapLeOn (HeapReach H (rcSupp R)) H Hk →
        (LkTwoZoneExtInv rt Hk LkPersistMap.empty (ext.insert data capB) ⋆
         array64 data xs ⋆ region (data + BitVec.ofNat 64 (8 * xs.length)) (capB - 8 * xs.length) ⋆
         F) mk →
        lkTcObjVecDecExtLoop rt data k (xs.length - k)
          (lkCps c0MheapFreeSpec (rt, data, ()) Q) mk := by
      intro k; induction hn : xs.length - k generalizing k with
      | zero =>
        intro Hk mk hkle hStk hlek hmk
        have hkEq : k = xs.length := by omega
        rw [hkEq, List.drop_length, rcAddList_nil] at hStk
        unfold lkTcObjVecDecExtLoop lkCps
        have hmReg : (LkTwoZoneExtInv rt Hk LkPersistMap.empty (ext.insert data capB) ⋆
            region data capB ⋆ F) mk := by
          have h1 := array64_to_region_c (p := data) (xs := xs) (by omega)
            (by fperm hmk : (array64 data xs ⋆ _) mk)
          have hsp := region_split_at (p := data) (a := 8 * xs.length) (b := capB) hcapGe (by omega)
          rw [hsp]; fperm h1
        have hFrE : LkExtFramed ((ext.insert data capB).erase data) F := by
          rw [AllocMap.erase_insert_of_none hExtNone]; exact hFr
        refine lkTwoZoneExt_free_buf hd0 hcapPos (AllocMap.insert_self ext data capB) hFrE hmReg
          fun m' hm' => ?_
        rw [AllocMap.erase_insert_of_none hExtNone] at hm'
        exact hQ Hk m' hlek hStk hm'
      | succ rem ih =>
        intro Hk mk hkle hStk hlek hmk
        have hklt : k < xs.length := by omega
        unfold lkTcObjVecDecExtLoop
        obtain ⟨Rarr, hcell⟩ := array64_extract_cell_c (p := data) (xs := xs) hklt (by omega)
          (by fperm hmk : (array64 data xs ⋆ _) mk)
        have hdrop : xs.drop k = xs[k]'hklt :: xs.drop (k + 1) := List.drop_eq_getElem_cons hklt
        rw [hdrop, rcAddList_cons] at hStk
        refine ⟨xs[k]'hklt, Rarr, by rw [Nat.mul_comm] at hcell; exact hcell, ?_⟩
        refine lkAlgRc_dec hFrBuf hStk (by fperm hmk) fun _ H1 m1 hle1 hSt1 hm1 => ?_
        have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1
          fun q hq => hSt.2.2.2.2.2.2.2 q (Nat.lt_of_lt_of_le hq (rcAddList_ge_base R xs q))
        have hle1' : LkHeapLeOn (HeapReach H (rcSupp R)) Hk H1 :=
          hle1.anti fun q hq => heapReach_mono_root
            (fun _ h => Nat.lt_of_lt_of_le h (rcAddList_ge_base R _ _)) q
            (heapReach_of_heapLeOn hfpR hlek (fun _ h => TwoZoneReach.root h) q hq)
        exact ih (k + 1) (by omega) H1 m1 (by omega) hSt1 (hlek.trans hle1') (by fperm hm1)
    rw [hsz]; exact hloop 0 H m (Nat.zero_le _) (by simpa using hSt) (LkHeapLeOn.refl _ H) hm0

private theorem sfu_repack_tc_c {InBound bud env oc lkenv v okV cfg Ψ fvSt H H' R' A F Δ lps k m'}
    {dyn : UnivTcCicEnvWpInv.SfTcDyn} {cs : UnivTcCicEnvWpInv.SfTcCaches}
    {R_pin : BitVec 64 → Nat}
    (hFr : LkExtFramed A F) (hDisj : ∀ p, cs.bufLive p = none ∨ A p = none)
    (hndH : LkHeapNoDanglingH H)
    (hRlocLive : ∀ q, rcSupp (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
      cfg.R_env p) q → LkLiveObjAtH H q)
    (hleLoc : LkHeapLeOn (HeapReach H (rcSupp (fun p =>
      (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) + cfg.R_env p))) H H')
    (hSt' : LkAlgRcState cfg.base.M H' (fun p =>
      (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) + rcFull cfg.R_env R' p))
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs)
    (hfl : dyn.fl.toNat ≤ k) (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hrlp : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP)
    (hm' : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
       SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F) m') :
    SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H' (R', A, F) Δ lps k m' := by
  have hleCs : LkHeapLeOn (HeapReach H (rcSupp (fun q => sfTcCachesMapRc cs q + R_pin q))) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega) hleLoc
  have hcs' := sfUnifiedCachesWf_mono_on hndH
    (fun q hq => hRlocLive q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)) hleCs hcs
  have hheadR : HeapReach H (rcSupp (fun p =>
      (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) + cfg.R_env p)) dyn.head :=
    TwoZoneReach.root (by unfold rcSupp rcUnit; dsimp only; rw [ite_eq_left rfl]; omega)
  have hch' := liveVLCtxChainWfCastB_mono_on hleLoc (heapClosed_reach H _) hheadR hch
  have hlePinEnv : LkHeapLeOn (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega) hleLoc
  have hfpPinEnv : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
    liveFootprint_reach hndH fun q hq =>
      hRlocLive q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
  have hlp' : LiveLpsIn H' dyn.lpP lps := by
    rcases hrlp with h1 | hhr
    · cases lps with
      | nil => exact hlp
      | cons _ _ =>
        rcases hlp with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
    · exact liveLpsIn_mono_on hlePinEnv (heapClosed_reach H _) hhr hlp
  have hrlp' :
      dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun hhr =>
      heapReach_of_heapLeOn hfpPinEnv hlePinEnv (fun _ hp => TwoZoneReach.root hp) dyn.lpP hhr
  have hleEnv : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega) hleLoc
  have hmEnv : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ F)) m' :=
    sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
      (fun q hq => hRlocLive q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)) hleEnv hx)
      (by fperm hm')
  exact ⟨hFr, dyn, cs, R_pin, hDisj, hSt'.1, hSt'.2.1, hSt'.2.2.1, hSt'.2.2.2.1, hSt'.2.2.2.2.1,
    hSt'.2.2.2.2.2.1, hSt'.2.2.2.2.2.2.1, hSt'.2.2.2.2.2.2.2, hcs', hfl, hcompat, hndV, hch',
    hlp', hrlp', by fperm hmEnv⟩

/-- Target #6 (`lk_tc_obj_vec_free`) lifted directly to `SfUnifiedTcInvAt`! -/
theorem sfu_tcObjVecFree_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k data size capB xs m} {Q : Post []}
    (hSpec : Γ.Has "lk_tc_obj_vec_free" lkTcObjVecFreeExtSpec)
    (hsz : size.toNat = xs.length)
    (hcase :
      (data = 0#64 ∧ xs = [] ∧
        SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
          (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m) ∨
      (data ≠ 0#64 ∧ A data = none ∧ 8 * xs.length ≤ capB ∧ capB < 2 ^ 64 ∧ 0 < capB ∧
        LkExtFramed A F ∧
        SfUnifiedTcInvAt cfg Ψ fvSt H (rcAddList R xs, A.insert data capB,
          array64 data xs ⋆ region (data + BitVec.ofNat 64 (8 * xs.length)) (capB - 8 * xs.length) ⋆
          F) Δ lps k m))
    (hQ : ∀ H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' → Q () m') :
    Γ "lk_tc_obj_vec_free" [i64, i64, i64] [] (cfg.base.rt, data, size, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hSpec
  rcases hcase with ⟨rfl, rfl, hm⟩ | ⟨hd0, hAnone, hcapGe, hcapLt, hcapPos, hFrA, hm⟩
  · dsimp only [lkTcObjVecFreeExtSpec]; rw [ite_eq_left rfl]
    exact hQ H m (LkHeapLeOn.refl _ H) hm
  · rcases hm with ⟨_, dyn, cs, R_pin, hdisjA1, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
      hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
    have hBufDisj : cs.bufLive data = none := by
      rcases hdisjA1 data with h1 | h2
      · exact h1
      · dsimp only at h2; rw [AllocMap.insert_self] at h2; cases h2
    have hDisj0 : ∀ p, cs.bufLive p = none ∨ A p = none := fun p => by
      by_cases hp : p = data
      · subst hp; exact Or.inl hBufDisj
      · rcases hdisjA1 p with h1 | h2
        · exact Or.inl h1
        · dsimp only at h2; rw [AllocMap.insert_ne _ hp] at h2; exact Or.inr h2
    have hUnionEq : allocMapUnion cs.bufLive (A.insert data capB) =
        (allocMapUnion cs.bufLive A).insert data capB := by
      funext q; unfold allocMapUnion; by_cases hq : q = data
      · subst hq; rw [hBufDisj, AllocMap.insert_self, AllocMap.insert_self]
      · rw [AllocMap.insert_ne _ hq, AllocMap.insert_ne _ hq]
    have hExtNone : allocMapUnion cs.bufLive A data = none := by
      unfold allocMapUnion; rw [hBufDisj, hAnone]
    let R_loc : BitVec 64 → Nat := fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p
    let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
    have hsum : (fun p => R_loc p + rcFull cfg.R_env (rcAddList R xs) p) = rcAddList R_tot xs := by
      funext p; dsimp only [R_tot, R_loc]; simp only [rcFull, rcAddList_eval]; omega
    let Frest : Mem 64 → Prop :=
      (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
       SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
    have hFrRest : LkExtFramed (allocMapUnion cs.bufLive A) Frest := sfu_extFramed hFrA hcs
    have hSt0 : LkAlgRcState cfg.base.M H (rcAddList R_tot xs) :=
      ⟨hwfH, hndH, htc, hmpz, hmpzB, hcs0, hsum ▸ hrc, hsum ▸ hRlive⟩
    have hm0 : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
        ((allocMapUnion cs.bufLive A).insert data capB) ⋆
        array64 data xs ⋆ region (data + BitVec.ofNat 64 (8 * xs.length)) (capB - 8 * xs.length) ⋆
        Frest) m := by rw [← hUnionEq]; dsimp only [Frest]; fperm hmem
    refine lkAlgRc_tc_obj_vec_free hFrRest hSt0 hsz
      (Or.inr ⟨hd0, hExtNone, hcapGe, hcapLt, hcapPos, hm0⟩) fun H' m' hle hSt' hm' => ?_
    have hleRc : LkHeapLeOn (sfRcReach cfg H R) H H' :=
      hle.anti (heapReach_mono_root fun q hq => by unfold rcSupp at *; dsimp only [R_tot]; omega)
    have hleLoc : LkHeapLeOn (HeapReach H (rcSupp (fun p => R_loc p + cfg.R_env p))) H H' :=
      hle.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp at *; dsimp only [R_tot, rcFull] at *; omega)
    have hRlocLive : ∀ q, rcSupp (fun p => R_loc p + cfg.R_env p) q → LkLiveObjAtH H q :=
      fun q hq => hRlive q (by
        unfold rcSupp at hq ⊢; dsimp only [R_loc, rcFull] at hq ⊢; rw [rcAddList_eval]; omega)
    exact hQ H' m' hleRc (sfu_repack_tc_c hFrA hDisj0 hndH hRlocLive hleLoc hSt' hcs hfl hcompat
      hndV hch hlp hrlp (by dsimp only [Frest] at hm'; fperm hm'))

/-- Target #7 (`lk_tc_mk_app_slice`): generalized `lkExprMkAppExtSpec` loop spec. -/
@[expose] def lkTcMkAppSliceExtLoop (rt args start : BitVec 64) :
    Nat → Nat → BitVec 64 → Post [i64] → Mem 64 → Prop
  | _, 0, cur, Q, m => Q (cur, ()) m
  | i, n + 1, cur, Q, m =>
    ∃ (a : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (args + (start + BitVec.ofNat 64 i) * 8#64) a ⋆ R) m ∧
      lkCps lkIncSpec (a, ()) (fun () =>
        lkCps lkExprMkAppExtSpec (rt, cur, a, ()) (fun (nxt, ()) m2 =>
          if nxt = 0#64 then Q (0#64, ()) m2
          else lkTcMkAppSliceExtLoop rt args start (i + 1) n nxt Q m2)) m

@[expose] def lkTcMkAppSliceExtSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, fnOwned, args, start, count, ()) m Q _ =>
    count.toNat < 2 ^ 64 - 1 ∧
    lkTcMkAppSliceExtLoop rt args start 0 count.toNat fnOwned Q m

private theorem lkTcMkAppSliceExtLoop_mono {rt args start : BitVec 64} {Q1 Q2 : Post [i64]}
    (himp : ∀ r m, Q1 r m → Q2 r m) :
    ∀ {i n cur m}, lkTcMkAppSliceExtLoop rt args start i n cur Q1 m →
      lkTcMkAppSliceExtLoop rt args start i n cur Q2 m
  | _, 0, _, _, h => himp _ _ h
  | _, _ + 1, _, _, ⟨a, R, hm, hI⟩ =>
    ⟨a, R, hm, lkIncSpec_mono hI fun () _ hA =>
      lkExprMkAppExtSpec_mono hA fun (nxt, ()) m2 hbr => by
      dsimp only at hbr ⊢; by_cases h0 : nxt = 0#64
      · rw [ite_eq_left h0] at hbr ⊢; exact himp _ _ hbr
      · rw [ite_eq_right h0] at hbr ⊢; exact lkTcMkAppSliceExtLoop_mono himp hbr⟩

theorem lkTcMkAppSliceExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkTcMkAppSliceExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkTcMkAppSliceExtSpec xs m Q2 X2 :=
  ⟨h.1, lkTcMkAppSliceExtLoop_mono himp h.2⟩

theorem lk_tc_mk_app_slice_ext_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec) :
    ∀ xs m Q X, lkTcMkAppSliceExtSpec xs m Q X → Func.wp Γ lk_tc_mk_app_slice.body xs m Q X := by
  dsimp [lk_tc_mk_app_slice]
  rintro ⟨rt, fnOwned, args, start, count, ⟨⟩⟩ m Q X ⟨hcLt, hLoop⟩
  unfold Func.wp lk_tc_mk_app_slice_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
      (fun s => (s.1, s.2, ())) (fun s => count.toNat - s.2.toNat)
      (fun s => s.2.toNat ≤ count.toNat)
      (fun s m1 => lkTcMkAppSliceExtLoop rt args start s.2.toNat (count.toNat - s.2.toNat) s.1 Q m1)
      emp (fun _L hL => hL (fnOwned, 0#64) m (Nat.zero_le _) (by simpa [sep_emp] using hLoop))
      fun _L ⟨cur, i⟩ m1 hile hInv ih => ?_
    rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
    by_cases hilt : i.toNat < count.toNat
    · have hult : i.ult count = true := by simp [BitVec.ult, hilt]
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hrem : count.toNat - i.toNat = (count.toNat - (i.toNat + 1)) + 1 := by omega
      rw [hrem] at hInv; unfold lkTcMkAppSliceExtLoop at hInv
      rcases hInv with ⟨a, R, hmA, hIncPre⟩
      have hiBv : BitVec.ofNat 64 i.toNat = i := by simp
      rw [hiBv] at hmA
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono hIncPre fun () m2 hAppPre => ?_
        apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val]
        refine lkExprMkAppExtSpec_mono hAppPre fun (nxt, ()) m3 hbr => ?_
        dsimp only at hbr; by_cases h0 : nxt = 0#64
        · rw [ite_eq_left h0] at hbr; subst h0; clear ih; sym => fsteps
        · rw [ite_eq_right h0] at hbr
          have hgo := ih (nxt, i + 1#64) m3 (by dsimp only; rw [hi1]; omega)
            (by dsimp only; rw [hi1]; omega) (by rw [sep_emp, hi1]; exact hbr)
          clear ih; sym => fsteps
    · have hult : i.ult count = false := by simp [BitVec.ult, hilt]
      have h0 : count.toNat - i.toNat = 0 := by omega
      rw [h0] at hInv; unfold lkTcMkAppSliceExtLoop at hInv; clear ih; sym => fsteps

/-- Target #7 (`lk_tc_mk_app_slice`) on `LkTwoZoneExtInv` + `LkAlgRcState`:
steals `rcAdd1 R fnOwned` and folds `args[start .. start+count)` into `lkMkAppSpine fnE slice`,
preserving `LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r)` unconditionally! -/
theorem lkAlgRc_tc_mk_app_slice {M : Nat} {rt fnOwned args start count : BitVec 64}
    {fnE : LkExpr} {ptrs : List (BitVec 64)} {argEs : List LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext (array64 args ptrs ⋆ F))
    (hSt : LkAlgRcState M H (rcAdd1 R fnOwned))
    (hfn : LiveExprIn H fnOwned fnE) (hlen : ptrs.length = argEs.length)
    (hargs : ∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (argEs[i]'(hlen ▸ hi)))
    (hbound : start.toNat + count.toNat ≤ ptrs.length) (hfit : 8 * ptrs.length < 2 ^ 64)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 args ptrs ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ array64 args ptrs ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧
        LiveExprIn H' r (lkMkAppSpine fnE ((argEs.drop start.toNat).take count.toNat))) →
      Q (r, ()) m') :
    lkTcMkAppSliceExtSpec (rt, fnOwned, args, start, count, ()) m Q X := by
  refine ⟨by omega, ?_⟩
  have hloop : ∀ (k : Nat) (cur : BitVec 64) (Hk : LkHeapMap) (mk : Mem 64),
      k ≤ count.toNat → H ⊆_heap Hk → LkAlgRcState M Hk (rcAdd1 R cur) →
      LiveExprIn Hk cur (lkMkAppSpine fnE ((argEs.drop start.toNat).take k)) →
      (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ array64 args ptrs ⋆ F) mk →
      lkTcMkAppSliceExtLoop rt args start k (count.toNat - k) cur Q mk := by
    intro k; induction hn : count.toNat - k generalizing k with
    | zero =>
      intro cur Hk mk hkle hsub hStk hcur hmk
      have hkEq : k = count.toNat := by omega
      subst hkEq; unfold lkTcMkAppSliceExtLoop
      have hcurNe : cur ≠ 0#64 := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hcur).1
      exact hQ cur Hk mk hsub.to_on (by rw [ite_eq_right hcurNe]; exact hStk) hmk
        fun _ => ⟨hsub, hcur⟩
    | succ rem ih =>
      intro cur Hk mk hkle hsub hStk hcur hmk
      have hklt : k < count.toNat := by omega
      have hidxLt : start.toNat + k < ptrs.length := by omega
      have hidxEq : (start + BitVec.ofNat 64 k) * 8#64 =
          BitVec.ofNat 64 (8 * (start.toNat + k)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      obtain ⟨Rarr, hcell⟩ := array64_extract_cell_c (p := args) (xs := ptrs) hidxLt (by omega)
        (by fperm hmk : (array64 args ptrs ⋆ _) mk)
      unfold lkTcMkAppSliceExtLoop
      refine ⟨ptrs[start.toNat + k]'hidxLt, Rarr, by rw [hidxEq]; exact hcell, ?_⟩
      have haLive := liveExprIn_mono hsub (hargs (start.toNat + k) hidxLt)
      refine lkAlgRc_inc hStk (liveExprIn_liveObjAt haLive) (by fperm hmk)
        fun m1 hle1 hSt1 hm1 => ?_
      refine lkAlgRc_expr_mk_app hFr lkPinBase_empty (lkHeapPin_empty _) (fun _ => Nat.zero_le _)
        hSt1 (liveExprIn_mono hle1 hcur) (liveExprIn_mono hle1 haLive) hm1
        fun nxt H2 m2 _ hle2 hSt2 hm2 hres => ?_
      dsimp only; by_cases h0 : nxt = 0#64
      · rw [ite_eq_left h0]; subst h0
        have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1
          fun q hq => hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
        have h01 := hsub.trans hle1
        have hle02 : LkHeapLeOn (HeapReach H (rcSupp R)) H H2 :=
          h01.to_on.trans (hle2.anti fun q hq =>
            heapReach_of_heapLeOn hfpR h01.to_on (fun _ h => TwoZoneReach.root h) q hq)
        exact hQ 0#64 H2 m2 hle02 hSt2 (by fperm hm2) fun h => absurd rfl h
      · rw [ite_eq_right h0]
        obtain ⟨hle12, hApp⟩ := hres h0
        have htake : (argEs.drop start.toNat).take (k + 1) =
            (argEs.drop start.toNat).take k ++ [argEs[start.toNat + k]'(hlen ▸ hidxLt)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_drop]; omega),
            List.getElem_drop, Option.toList_some]
        have hsp : lkMkAppSpine fnE ((argEs.drop start.toNat).take (k + 1)) =
            .app (lkMkAppSpine fnE ((argEs.drop start.toNat).take k))
              (argEs[start.toNat + k]'(hlen ▸ hidxLt)) := by
          rw [htake]; unfold lkMkAppSpine; simp
        rw [ite_eq_right h0] at hSt2
        exact ih (k + 1) (by omega) nxt H2 m2 (by omega) ((hsub.trans hle1).trans hle12) hSt2
          (hsp ▸ hApp) (by fperm hm2)
  exact hloop 0 fnOwned H m (Nat.zero_le _) (LkHeapLe.refl H) hSt
    (by simpa [lkMkAppSpine] using hfn) hm

/-- Target #7 (`lk_tc_mk_app_slice`) lifted directly to `SfUnifiedTcInvAt`! -/
theorem sfu_tcMkAppSlice_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k fnOwned args start count fnE ptrs m} {argEs : List LkExpr}
    {Q : Post [i64]}
    (hSpec : Γ.Has "lk_tc_mk_app_slice" lkTcMkAppSliceExtSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H
      (rcAdd1 R fnOwned, A, array64 args ptrs ⋆ F) Δ lps k m)
    (hfn : LiveExprIn H fnOwned fnE) (hlen : ptrs.length = argEs.length)
    (hargs : ∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (argEs[i]'(hlen ▸ hi)))
    (hbound : start.toNat + count.toNat ≤ ptrs.length) (hfit : 8 * ptrs.length < 2 ^ 64)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H'
        (if r = 0#64 then R else rcAdd1 R r, A, array64 args ptrs ⋆ F) Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧
        LiveExprIn H' r (lkMkAppSpine fnE ((argEs.drop start.toNat).take count.toNat))) →
      Q (r, ()) m') :
    Γ "lk_tc_mk_app_slice" [i64, i64, i64, i64, i64] [i64]
      (cfg.base.rt, fnOwned, args, start, count, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  let R_loc : BitVec 64 → Nat := fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  have hsum : (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 R fnOwned) p) =
      rcAdd1 R_tot fnOwned := by
    funext p; dsimp only [R_tot, R_loc]; simp only [rcFull, rcAdd1]; omega
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
  have hFrExt : LkExtFramed (allocMapUnion cs.bufLive A) (array64 args ptrs ⋆ Frest) := by
    have h1 := sfu_extFramed (cfg := cfg) hFr hcs (G :=
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ)
    intro p c hp m1 hm1; exact h1 p c hp m1 (by dsimp only [Frest] at hm1; fperm hm1)
  have hSt0 : LkAlgRcState cfg.base.M H (rcAdd1 R_tot fnOwned) :=
    ⟨hwfH, hndH, htc, hmpz, hmpzB, hcs0, hsum ▸ hrc, hsum ▸ hRlive⟩
  apply hSpec
  refine lkAlgRc_tc_mk_app_slice hFrExt hSt0 hfn hlen hargs hbound hfit
    (by dsimp only [Frest]; fperm hmem) fun r H' m' hle hSt' hm' hRes => ?_
  have hleRc : LkHeapLeOn (sfRcReach cfg H R) H H' :=
    hle.anti (heapReach_mono_root fun q hq => by unfold rcSupp at *; dsimp only [R_tot]; omega)
  have hleLoc : LkHeapLeOn (HeapReach H (rcSupp (fun p => R_loc p + cfg.R_env p))) H H' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at *; dsimp only [R_tot, rcFull] at *; omega)
  have hsum' : (if r = 0#64 then R_tot else rcAdd1 R_tot r) =
      (fun p => R_loc p + rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) p) := by
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]; funext p; dsimp only [R_tot]
      simp only [rcFull, rcAdd1]; omega
  have hRlocLive : ∀ q, rcSupp (fun p => R_loc p + cfg.R_env p) q → LkLiveObjAtH H q :=
    fun q hq => hRlive q (by
      unfold rcSupp at hq ⊢; dsimp only [R_loc, rcFull, rcAdd1] at hq ⊢; omega)
  exact hQ r H' m' hleRc (sfu_repack_tc_c hFr hdisjA hndH hRlocLive hleLoc (hsum' ▸ hSt') hcs hfl
    hcompat hndV hch hlp hrlp (by dsimp only [Frest] at hm'; fperm hm')) hRes

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkLevelGetLevelOffsetLiveSpec
#assert_std3 lk_level_get_level_offset_live_wp
#assert_std3 lkAlgRc_expr_mk_bvar
#assert_std3 sfu_exprMkBVar_ok
#assert_std3 lkAlgRc_expr_mk_app
#assert_std3 lkAlgRc_expr_mk_binder
#assert_std3 sfu_exprMkLam_ok
#assert_std3 lkAlgRc_expr_mk_let
#assert_std3 lkAlgRc_expr_mk_mdata
#assert_std3 lkAlgRc_expr_mk_proj
#assert_std3 sfu_exprMkProj_ok
#assert_std3 lkAlgRc_level_mk_bin_raw
#assert_std3 lkLevelMkMaxRcSpec
#assert_std3 lkLevelMkIMaxRcSpec
#assert_std3 lk_level_mk_max_rc_wp
#assert_std3 lk_level_mk_imax_rc_wp
#assert_std3 sfu_levelMkIMax_ok
#assert_std3 lkTcMkDontCareExtSpec
#assert_std3 lkTcMkDontCareExtSpec_mono
#assert_std3 lk_tc_mk_dont_care_ext_wp
#assert_std3 lkDontCareExpr
#assert_std3 lkAlgRc_tc_mk_dont_care
#assert_std3 sfu_tcMkDontCare_ok
#assert_std3 lkTcObjVecDecExtLoop
#assert_std3 lkTcObjVecFreeExtSpec
#assert_std3 lkTcObjVecFreeExtSpec_mono
#assert_std3 lk_tc_obj_vec_free_ext_wp
#assert_std3 lkAlgRc_tc_obj_vec_free
#assert_std3 sfu_tcObjVecFree_ok
#assert_std3 lkTcMkAppSliceExtLoop
#assert_std3 lkTcMkAppSliceExtSpec
#assert_std3 lkTcMkAppSliceExtSpec_mono
#assert_std3 lk_tc_mk_app_slice_ext_wp
#assert_std3 lkAlgRc_tc_mk_app_slice
#assert_std3 sfu_tcMkAppSlice_ok
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
