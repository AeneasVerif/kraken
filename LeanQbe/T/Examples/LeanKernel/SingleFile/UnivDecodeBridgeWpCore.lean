/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpDec2
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Mock Real-C0 `Core/` Constructor WPs on `lkDecodeModel` (`UnivDecodeBridgeWpCore`)

Architecture-free (`0` ISA imports, `set_option framecalc.check true`, `XPost := False`,
`0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`, `#assert_std3` on 100% of
public declarations) Wave-C Track-1 (`SF-C1`) verification of all `19` allocating `Core/`
constructors called by `SingleFile/Decode.lean` directly on their compiled C0 `.body`s over
`lkDecodeModel` (handling `RawMap`-tolerant OOM `lk_dec` rollbacks via `lkDecObj_{1..4}_wp`):
- `lk_list_cons`, `lk_name_mk_{str,num}`, `lk_level_mk_{succ,max_raw,imax_raw,param}`,
- `lk_lit_mk_{nat,str}`,
- `lk_expr_mk_{bvar,sort,const,app,lam,forall,let,lit,mdata,proj}`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpCore

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpDec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpDec2
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDecodeBridgeWpCore leaked arch imports: {arch.toList}"

/-! ## 1. Pure Bit-Packing, `Expr.Data`, & Address-Offset Helpers -/

private theorem bytes_scalarToBytes_i64_eq (p v : BitVec 64) :
    bytes p (scalarToBytes i64 v) = cell64 p v := by
  unfold bytes cell64 scalarToBytes toBits; rfl

private theorem lkUnbox_lkBox_small_core {n : Nat} (hsm : n ≤ lkMaxSmallNat) :
    lkUnbox (lkBox (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  unfold lkMaxSmallNat at hsm
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold lkUnbox lkBox
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have h1bit : (1#64 : BitVec 64).getLsbD (1 + i) = false := by
    rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega : 1 + i ≠ 0))]
  rw [h1bit, Bool.or_false]
  by_cases h63 : i < 63
  · simp; omega
  · have h63eq : i = 63 := by omega
    have hlt63 : n < 2 ^ 63 := by omega
    rw [h63eq]; simp only [show ¬ (1 + 63 < 64) by decide]
    symm
    rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt63]

private theorem add_off0 (p : BitVec 64) : p + 8#64 + ((0 :
  BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
  change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
private theorem add_off1 (p : BitVec 64) : p + 8#64 + ((1 :
  BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
  rw [BitVec.add_assoc]; rfl
private theorem add_off2 (p : BitVec 64) : p + 8#64 + ((2 :
  BitVec 32).setWidth 64 <<< 3) = p + 24#64 := by
  rw [BitVec.add_assoc]; rfl
private theorem add_off3 (p : BitVec 64) : p + 8#64 + ((3 :
  BitVec 32).setWidth 64 <<< 3) = p + 32#64 := by
  rw [BitVec.add_assoc]; rfl
private theorem add_sc (p : BitVec 64) (off : BitVec 32) :
    p + 8#64 + off.setWidth 64 = p + (8#64 + off.setWidth 64) := BitVec.add_assoc p 8#64 _

private theorem bv64_depth_lt_256 (d : BitVec 64) : lkDataApproxDepth d < 256 := by
  unfold lkDataApproxDepth
  rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 255 from rfl]
  have := Nat.and_le_right (n := (d >>> (32 : Nat)).toNat) (m := 255); omega

private theorem bv64_depth_sw32_toNat (d : BitVec 64) :
    (((d >>> (32 : BitVec 64)) &&& 255#64).setWidth 32).toNat = lkDataApproxDepth d := by
  unfold lkDataApproxDepth
  have hle := bv64_depth_lt_256 d; unfold lkDataApproxDepth at hle
  change (((d >>> (32 : Nat)) &&& 255#64).setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_bit_and1_eq (d : BitVec 64) (k : Nat) (_hk : k < 64) :
    ((((d >>> k) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) = (((d >>> k) &&& 1#64) == 1#64) := by
  have hlt : ((d >>> k) &&& 1#64).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]; omega
  by_cases h1 : ((d >>> k) &&& 1#64) = 1#64
  · rw [h1]; decide
  · have h0 : ((d >>> k) &&& 1#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      have hne1 : ((d >>> k) &&& 1#64).toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
      have hz : (0#64 : BitVec 64).toNat = 0 := rfl; omega
    rw [h0]; decide

private theorem bv64_or_bit_and1 (u v : BitVec 64) (k : Nat) (hk : k < 64) :
    (((((u ||| v) >>> k) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) =
    ((((u >>> k) &&& 1#64) == 1#64) || (((v >>> k) &&& 1#64) == 1#64)) := by
  rw [bv64_bit_and1_eq (u ||| v) k hk]
  have bit1 : ∀ x : BitVec 64, (((x >>> k) &&& 1#64) == 1#64) = x.getLsbD k := by
    intro x; by_cases hb : x.getLsbD k = true
    · have h1 : ((x >>> k) &&& 1#64) = 1#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        cases i with
        | zero => simp [hk, hb]
        | succ j => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      rw [h1, hb]; rfl
    · have hbf : x.getLsbD k = false := Bool.eq_false_iff.mpr hb
      have h0 : ((x >>> k) &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        cases i with
        | zero => rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.add_zero, hbf,
          Bool.false_and]; rfl
        | succ j => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      rw [h0, hbf]; rfl
  rw [bit1 (u ||| v), bit1 u, bit1 v, BitVec.getLsbD_or]

private def pick4 (b0 b1 b2 b3 : Bool) : Nat → Bool
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => false

private theorem lkExprFlagsWord_bits :
    ∀ (b0 b1 b2 b3 : Bool) (j : Fin 32),
      (lkExprFlagsWord b0 b1 b2 b3).getLsbD j.val = pick4 b0 b1 b2 b3 j.val := by
  decide

private theorem bv64_flags_eq_word (d : BitVec 64) :
    (((d >>> 40) &&& 15#64).setWidth 32 &&& 15#32) =
      lkExprFlagsWord (lkDataHasFVar d) (lkDataHasExprMVar d) (lkDataHasLevelMVar d)
        (lkDataHasLevelParam d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have bit1 : ∀ k, k < 64 → (((d >>> k) &&& 1#64) == 1#64) = d.getLsbD k := by
    intro k hk; by_cases hb : d.getLsbD k = true
    · have h1 : ((d >>> k) &&& 1#64) = 1#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        cases j with
        | zero => simp [hk, hb]
        | succ _ => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      rw [h1, hb]; rfl
    · have hbf : d.getLsbD k = false := Bool.eq_false_iff.mpr hb
      have h0 : ((d >>> k) &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        cases j with
        | zero => rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.add_zero, hbf,
          Bool.false_and]; rfl
        | succ _ => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      rw [h0, hbf]; rfl
  unfold lkDataHasFVar lkDataHasExprMVar lkDataHasLevelMVar lkDataHasLevelParam
  rw [bit1 40 (by decide), bit1 41 (by decide), bit1 42 (by decide), bit1 43 (by decide)]
  have hfl := lkExprFlagsWord_bits (d.getLsbD 40) (d.getLsbD 41) (d.getLsbD 42) (d.getLsbD 43) ⟨i,
    hi⟩
  dsimp only at hfl; rw [hfl]
  by_cases h4 : i < 4
  · have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl <;> simp [pick4]
  · have h15 : (15#32 : BitVec 32).getLsbD i = false := by
      have : ∀ j : Fin 32, 4 ≤ j.val → (15#32 : BitVec 32).getLsbD j.val = false := by decide
      exact this ⟨i, hi⟩ (by dsimp only; omega)
    have hmatch : pick4 (d.getLsbD 40) (d.getLsbD 41) (d.getLsbD 42) (d.getLsbD 43) i = false := by
      cases i with
      | zero => omega
      | succ i1 =>
        cases i1 with
        | zero => omega
        | succ i2 =>
          cases i2 with
          | zero => omega
          | succ i3 =>
            cases i3 with
            | zero => omega
            | succ _ => rfl
    rw [BitVec.getLsbD_and, h15, Bool.and_false, hmatch]

private theorem lkExprMkDataFlags_eq_mkData (h : BitVec 32) (bvr dp : Nat) (d : BitVec 64) :
    lkExprMkDataFlags h bvr dp (((d >>> 40) &&& 15#64).setWidth 32) =
      lkExprMkData h bvr dp (lkDataHasFVar d) (lkDataHasExprMVar d) (lkDataHasLevelMVar d)
        (lkDataHasLevelParam d) := by
  unfold lkExprMkData lkExprMkDataFlags; rw [bv64_flags_eq_word d]
  have h15 : (lkExprFlagsWord (lkDataHasFVar d) (lkDataHasExprMVar d) (lkDataHasLevelMVar d)
      (lkDataHasLevelParam d) &&& 15#32) =
      lkExprFlagsWord (lkDataHasFVar d) (lkDataHasExprMVar d) (lkDataHasLevelMVar d)
        (lkDataHasLevelParam d) := by
    unfold lkExprFlagsWord
    cases lkDataHasFVar d <;> cases lkDataHasExprMVar d <;>
      cases lkDataHasLevelMVar d <;> cases lkDataHasLevelParam d <;> decide
  rw [h15]

private theorem lkDataHas_or (a b : BitVec 64) :
    lkDataHasFVar (a ||| b) = (lkDataHasFVar a || lkDataHasFVar b) ∧
    lkDataHasExprMVar (a ||| b) = (lkDataHasExprMVar a || lkDataHasExprMVar b) ∧
    lkDataHasLevelMVar (a ||| b) = (lkDataHasLevelMVar a || lkDataHasLevelMVar b) ∧
    lkDataHasLevelParam (a ||| b) = (lkDataHasLevelParam a || lkDataHasLevelParam b) := by
  have aux : ∀ k, k < 64 →
      ((((a ||| b) >>> k) &&& 1#64) == 1#64) =
      ((((a >>> k) &&& 1#64) == 1#64) || (((b >>> k) &&& 1#64) == 1#64)) := fun k hk => by
    have h := bv64_or_bit_and1 a b k hk; rwa [bv64_bit_and1_eq (a ||| b) k hk] at h
  exact ⟨aux 40 (by decide), aux 41 (by decide), aux 42 (by decide), aux 43 (by decide)⟩

private theorem lkListLevelHashAcc_eq :
    ∀ (us : List LkLevel) (acc : BitVec 64),
      lkLevelListHashAcc acc (us.map LkLevel.data) =
      us.foldl (fun a u => lkMixHash a (lkLvlDataHash u.data)) acc
  | [], _ => rfl
  | u :: us, acc => lkListLevelHashAcc_eq us (lkMixHash acc (lkLvlDataHash u.data))

private theorem bv32_or_flags4 (fl : BitVec 32) (a b c d : Bool) :
    (((if b = true then (if a = true then fl ||| 4#32 else fl) ||| 8#32
        else if a = true then fl ||| 4#32 else fl) |||
       (if c = true then 4#32 else 0#32)) |||
      (if d = true then 8#32 else 0#32)) =
    ((fl ||| (if (a || c) = true then 4#32 else 0#32)) |||
      (if (b || d) = true then 8#32 else 0#32)) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true] <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero];
     cases fl.getLsbD i <;>
       cases (4#32 : BitVec 32).getLsbD i <;> cases (8#32 : BitVec 32).getLsbD i <;> decide)

private theorem lkListLevelFlagsAcc_eq :
    ∀ (us : List LkLevel) (fl : BitVec 32),
      lkLevelListFlagsAcc fl (us.map LkLevel.data) =
      (fl ||| (if us.any (fun u => lkLvlDataHasMVar u.data) then 4#32 else 0#32) |||
        (if us.any (fun u => lkLvlDataHasParam u.data) then 8#32 else 0#32))
  | [], fl => by simp [lkLevelListFlagsAcc]
  | u :: us, fl => by
    simp only [List.map_cons, lkLevelListFlagsAcc, List.any_cons]
    rw [lkListLevelFlagsAcc_eq us]
    exact bv32_or_flags4 fl (lkLvlDataHasMVar u.data) (lkLvlDataHasParam u.data)
      (us.any fun u => lkLvlDataHasMVar u.data) (us.any fun u => lkLvlDataHasParam u.data)

private theorem lkExprConstData_eq (nm : LkName) (us : List LkLevel) :
    lkExprConstData nm.hash (us.map LkLevel.data) = (LkExpr.const nm us).data := by
  unfold lkExprConstData LkExpr.data lkExprMkData lkListLevelHash
  rw [lkListLevelHashAcc_eq, lkListLevelFlagsAcc_eq]
  have hfl : (0#32 ||| (if us.any (fun u => lkLvlDataHasMVar u.data) then 4#32 else 0#32) |||
      (if us.any (fun u => lkLvlDataHasParam u.data) then 8#32 else 0#32)) =
      lkExprFlagsWord false false (us.any (fun u => lkLvlDataHasMVar u.data))
        (us.any (fun u => lkLvlDataHasParam u.data)) := by
    unfold lkExprFlagsWord
    cases us.any (fun u => lkLvlDataHasMVar u.data) <;>
      cases us.any (fun u => lkLvlDataHasParam u.data) <;> decide
  rw [hfl]

private theorem lkExprSortData_eq (u : LkLevel) :
    lkExprSortData u.data = (LkExpr.sort u).data := by
  unfold lkExprSortData LkExpr.data lkExprMkData lkExprFlagsWord
  cases lkLvlDataHasMVar u.data <;> cases lkLvlDataHasParam u.data <;> rfl

private theorem lkExprBinderData_lam_eq (nm : LkName) (ty bd : LkExpr) (bi : LkBinderInfo) :
    lkExprBinderData 29#32 ty.data bd.data = (LkExpr.lam nm ty bd bi).data := by
  dsimp only [lkExprBinderData, LkExpr.data]
  rw [lkExprMkDataFlags_eq_mkData]; simp only [lkDataHas_or]

private theorem lkExprBinderData_forall_eq (nm : LkName) (ty bd : LkExpr) (bi : LkBinderInfo) :
    lkExprBinderData 31#32 ty.data bd.data = (LkExpr.forallE nm ty bd bi).data := by
  dsimp only [lkExprBinderData, LkExpr.data]
  rw [lkExprMkDataFlags_eq_mkData]; simp only [lkDataHas_or]

private theorem lkExprBinderData_eq (isForall : Bool) (nm : LkName) (ty bd : LkExpr)
    (bi : LkBinderInfo) :
    lkExprBinderData (if isForall then 31#32 else 29#32) ty.data bd.data =
      (if isForall then LkExpr.forallE nm ty bd bi else LkExpr.lam nm ty bd bi).data := by
  cases isForall
  · exact lkExprBinderData_lam_eq nm ty bd bi
  · exact lkExprBinderData_forall_eq nm ty bd bi

private theorem lkExprLetData_eq (nm : LkName) (ty val bd : LkExpr) (nd : BitVec 32) :
    lkExprLetData ty.data val.data bd.data nd = (LkExpr.letE nm ty val bd (nd ≠ 0#32)).data := by
  dsimp only [lkExprLetData, LkExpr.data]
  rw [lkExprMkDataFlags_eq_mkData]
  have hne : (nd != 0#32) = decide (nd ≠ 0#32) := by
    by_cases h : nd = 0#32 <;> simp [h]
  rw [hne]; simp only [lkDataHas_or]

private theorem lkExprMDataData_eq (md : LkMData) (e : LkExpr) :
    lkExprMDataData e.data = (LkExpr.mdata md e).data := by
  dsimp only [lkExprMDataData, LkExpr.data]; rw [lkExprMkDataFlags_eq_mkData]

private theorem lkExprProjData_eq (sn : LkName) (idx : Nat) (e : LkExpr) :
    lkExprProjData sn.hash (BitVec.ofNat 64 idx) e.data = (LkExpr.proj sn idx e).data := by
  dsimp only [lkExprProjData, LkExpr.data]; rw [lkExprMkDataFlags_eq_mkData]

private theorem bi_toU8_eq_and3 (bi : BitVec 32) :
    (univDecBinderInfo (bi.toNat % 4)).toU8.toNat.toUInt8 = UInt8.ofBitVec ((bi
      &&& 3#32).setWidth 8) := by
  have hmod : (bi &&& 3#32).toNat = bi.toNat % 4 := by
    rw [BitVec.toNat_and, show (3#32 : BitVec 32).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h4 : bi.toNat % 4 = 0 ∨ bi.toNat % 4 = 1 ∨ bi.toNat % 4 = 2 ∨ bi.toNat % 4 = 3 := by omega
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  rw [UInt8.toBitVec_ofBitVec, BitVec.toNat_setWidth, hmod]
  rcases h4 with h | h | h | h <;> rw [h] <;> decide

private theorem bv64_max_toNat (a b : BitVec 64) :
    (if b.toNat < a.toNat then a else b).toNat = Nat.max a.toNat b.toNat := by
  by_cases h : b.toNat < a.toNat
  · rw [ite_eq_left h]; unfold Nat.max; omega
  · rw [ite_eq_right h]; unfold Nat.max; omega

private theorem bv32_max_toNat (a b : BitVec 32) :
    (if b.toNat < a.toNat then a else b).toNat = Nat.max a.toNat b.toNat := by
  by_cases h : b.toNat < a.toNat
  · rw [ite_eq_left h]; unfold Nat.max; omega
  · rw [ite_eq_right h]; unfold Nat.max; omega

private theorem bv64_pred_toNat (x : BitVec 64) :
    (if 0 < x.toNat then x - 1#64 else 0#64).toNat = x.toNat - 1 := by
  by_cases h : 0 < x.toNat
  · rw [ite_eq_left h, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ x.toNat; omega)]
    rfl
  · rw [ite_eq_right h]; simp; omega

private theorem bv64_max_shift40 (ud vd : BitVec 64) :
    ((if (ud >>> (40 : BitVec 64)).toNat > (vd >>> (40 : BitVec 64)).toNat
      then ud >>> (40 : BitVec 64) else vd >>> (40 : BitVec 64)) + 1#64).toNat =
    Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1 := by
  have hu : (ud >>> (40 : BitVec 64)).toNat < 2 ^ 24 := by
    change (ud >>> (40 : Nat)).toNat < 2 ^ 24
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := ud.isLt; omega
  have hv : (vd >>> (40 : BitVec 64)).toNat < 2 ^ 24 := by
    change (vd >>> (40 : Nat)).toNat < 2 ^ 24
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := vd.isLt; omega
  unfold lkLvlDataDepth Nat.max
  by_cases h : (ud >>> (40 : BitVec 64)).toNat > (vd >>> (40 : BitVec 64)).toNat
  · rw [ite_eq_left h, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    change (ud >>> (40 : BitVec 64)).toNat + 1 =
      (if (ud >>> (40 : BitVec 64)).toNat ≤ (vd >>> (40 : BitVec 64)).toNat
       then (vd >>> (40 : BitVec 64)).toNat else (ud >>> (40 : BitVec 64)).toNat) + 1
    split <;> omega
  · rw [ite_eq_right h, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    change (vd >>> (40 : BitVec 64)).toNat + 1 =
      (if (ud >>> (40 : BitVec 64)).toNat ≤ (vd >>> (40 : BitVec 64)).toNat
       then (vd >>> (40 : BitVec 64)).toNat else (ud >>> (40 : BitVec 64)).toNat) + 1
    split <;> omega

private theorem list_realizes_level_forget {H : LkHeapMap} :
    ∀ {us : List LkLevel} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty (fun u q => LiveLevelIn H q u ∧ u.DepthBounded) us p →
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us p ∧
      ∀ u ∈ us, u.DepthBounded
  | [], p, h => ⟨h, fun _ hm => by cases hm⟩
  | u :: us, p, ⟨hp, tp, hc, hu, htl⟩ =>
    let ⟨htl', hall⟩ := list_realizes_level_forget htl
    ⟨⟨hp, tp, hc, hu.1, htl'⟩, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hu.2
      · exact hall x hx'⟩

private theorem finish_alloc_ctor {rt p : BitVec 64} {H H' : LkHeapMap} {raw : RawMap}
    {rest : Bag} {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [i64]} {v : LkDecVal}
    (hok : ∀ res st' m', res ≠ 0#64 → lkDecodeModel.PreservesRoots (H, raw) st' rest →
      lkDecodeModel.den st' res v →
      (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')
    (hp_ne : p ≠ 0#64) (hle : H ⊆_heap H') (hv : lkDecodeDenNz (H', raw) p v)
    (hm' : (lkDecodeInv rt (H', raw) (bagAdd (bagSingle p) rest) ⋆ R) m') :
    Q (p, ()) m' :=
  hok p (H', raw) m' hp_ne ⟨fun _ _ _ h => lkDecodeDenNz_mono hle h, fun _ _ _ h => h⟩ hv hm'

public section

/-! ## 2. `List`, `Name`, `Level`, & `Literal` Constructor WPs (`9` Functions) -/

theorem lk_list_cons_obj_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkCtor2ObjSpec lkDecodeModel LkDecListConsStep xs m Q X →
      Func.wp Γ lk_list_cons.body xs m Q X := by
  dsimp [lk_list_cons]
  rintro ⟨rt, hd, tl, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, v1, v2, outV, R, hrel, hd1, hd2, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_list_cons_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
    rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
    refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
      by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
         dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
      fun p m1' hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
    · sym => fsteps_nogrp; ftactic =>
        refine lkDecObj_2_wp hDec ?_ hoom
        have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
        exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
    · change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt _ ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
        region (p + 24#64) (cap - 24) ⋆ _) m1' at hm1
      simp only [array64, sep_emp, BitVec.add_assoc,
        show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm1
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [add_off0]; framecalc using hm1, fun m2' hm2 => ?_⟩
        rw [add_off0] at hm2
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [add_off1]; framecalc using hm2, fun m3' hm3 => ?_⟩
          rw [add_off1] at hm3
          have hbag : bagAdd (bagOfPtrList [hd, tl]) rest =
              bagAdd (bagSingle hd) (bagAdd (bagSingle tl) rest) := by
            funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
          have hres :=
            lkDecodeInv_alloc_ctor (m' := m3') (consumed := [hd, tl]) (objs := [hd, tl]) (sc := [])
            (tag := 1) (cap := cap) w (by rw [hbag]; exact hrl) hnd (by rw [hbag]; exact hrc)
            (by decide) (by simp [lkMaxCtorNumObjs]) (by decide) hp_ne hp_ns hp_al hal_le hnone
            (fun _ _ _ => rfl)
            (fun c hc => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl
              · exact lkDecodeDen_liveAt hd1.2
              · exact lkDecodeDen_liveAt hd2.2)
            (by
              simp only [List.length_cons, List.length_nil, Nat.add_zero, array64, bytes_nil,
                sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide]
              rw [show BitVec.ofNat 64 (8 + 2 * 8) = 24#64 by decide, show 8 + 2 * 8 = 24 by decide]
              framecalc using hm3)
          let H' := LkHeapMap.insert H p
            ({ hdr := lkMkCtorHdr 1 [hd, tl].length ([] : List UInt8).length, cap := cap,
               pay := .ctor [hd, tl] [] } : LkHeapObj)
          have hd1' : lkDecodeDenNz (H', raw) hd v1 := lkDecodeDenNz_mono hres.2.1 hd1
          have hd2' : lkDecodeDenNz (H', raw) tl v2 := lkDecodeDenNz_mono hres.2.1 hd2
          have hout : lkDecodeDenNz (H', raw) p outV := by
            cases hrel with
            | name _ _ => exact ⟨hp_ne, hd, tl, hres.2.2.1, hd1'.2, hd2'.2⟩
            | level _ _ => exact ⟨hp_ne, hd, tl, hres.2.2.1, hd1'.2, hd2'.2⟩
            | ctor _ _ => exact ⟨hp_ne, hd, tl, hres.2.2.1, hd1'.2, hd2'.2⟩
            | indType _ _ => exact ⟨hp_ne, hd, tl, hres.2.2.1, hd1'.2, hd2'.2⟩
          sym => fsteps; tactic =>
            exact finish_alloc_ctor hok hp_ne hres.2.1 hout hres.2.2.2

theorem lk_name_mk_str_obj_wp (Γ : Env)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hSH : Γ.Has "lk_string_hash" lkStringHashSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor2ObjSpec lkDecodeModel (fun a b c =>
        ∃ nm s, a = .name nm ∧ b = .str s ∧ c = .name (.str nm s)) xs m Q X →
      Func.wp Γ lk_name_mk_str.body xs m Q X := by
  dsimp [lk_name_mk_str]
  rintro ⟨rt, pre, s, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, _, R, ⟨nm, strBs, rfl, rfl, rfl⟩, hd1, hd2, hm, hoom, hok⟩
  have hNHAt := lkDecodeInv_nameHashAt hm hd1.2
  have hStrAt := lkDecodeInv_stringMemAt hm hd2.2
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_name_mk_str_body
  apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
  refine lkNameHashSpec_of_at hNHAt ?_
  apply wp_call_of_spec; apply hSH; dsimp only [vals, Arg.val, lkStringHashSpec]
  refine ⟨strBs, hStrAt, ?_⟩
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun p m1' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
    ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      refine lkDecObj_2_wp hDec ?_ hoom
      have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
      exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · have hcap32 : 32 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt _ ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
      region (p + 24#64) (cap - 24) ⋆ _) m1' at hm1
    obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24) (cap := cap)
      (by omega) (by omega) (by framecalc using hm1 : (region (p + 24#64) (cap - 24) ⋆ _) m1')
    simp only [array64, sep_emp, BitVec.add_assoc,
      show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm2
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [add_off0]; framecalc using hm2, fun m2' hm3 => ?_⟩
      rw [add_off0] at hm3
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [add_off1]; framecalc using hm3, fun m3' hm4 => ?_⟩
      rw [add_off1] at hm4
      apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
      refine ⟨wd, _, by rw [add_sc]; change (cell64 (p + 24#64) wd ⋆ _) m3'; framecalc using hm4,
        fun m4' hm5 => ?_⟩
      rw [add_sc] at hm5; change (cell64 (p + 24#64) _ ⋆ _) m4' at hm5
      have hbag : bagAdd (bagOfPtrList [pre, s]) rest =
          bagAdd (bagSingle pre) (bagAdd (bagSingle s) rest) := by
        funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
      have hscLen : (scalarToBytes i64 (LkName.str nm strBs).hash).length = 8 :=
        scalarToBytes_length i64 _
      have hres := lkDecodeInv_alloc_ctor (m' := m4') (consumed := [pre, s]) (objs := [pre, s])
        (sc := scalarToBytes i64 (LkName.str nm strBs).hash) (tag := 1) (cap := cap) w
        (by rw [hbag]; exact hrl) hnd (by rw [hbag]; exact hrc) (by decide)
          (by simp [lkMaxCtorNumObjs])
        (by rw [hscLen]; decide) hp_ne hp_ns hp_al
        (by rw [List.length_cons, List.length_singleton, hscLen]; exact hal_le)
        hnone (fun _ _ _ => rfl)
        (fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact lkDecodeDen_liveAt hd1.2
          · exact lkDecodeDen_liveAt hd2.2)
        (by
          simp only [List.length_cons, List.length_nil, hscLen, array64, sep_emp, BitVec.add_assoc,
            show (8#64 : BitVec 64) + 8 = 16#64 by decide, bytes_scalarToBytes_i64_eq]
          rw [show BitVec.ofNat 64 (8 + 2 * 8) = 24#64 by decide,
            show BitVec.ofNat 64 (8 + 2 * 8 + 8) = 32#64 by decide,
              show 8 + 2 * 8 + 8 = 32 by decide]
          dsimp only [LkName.hash]; framecalc using hm5)
      sym => fsteps; tactic =>
        exact finish_alloc_ctor hok hp_ne hres.2.1
          ⟨hp_ne, pre, s, hres.2.2.1, liveNameIn_mono hres.2.1 hd1.2, liveStrIn_mono hres.2.1 hd2.2⟩
          hres.2.2.2

theorem lk_name_mk_num_obj_wp (Γ : Env)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hNumH : Γ.Has "lk_name_num_hash_part" lkNameNumHashPartSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor2ObjSpec lkDecodeModel (fun a b c =>
        ∃ nm n, a = .name nm ∧ b = .nat n ∧ c = .name (.num nm n)) xs m Q X →
      Func.wp Γ lk_name_mk_num.body xs m Q X := by
  dsimp [lk_name_mk_num]
  rintro ⟨rt, pre, num, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, _, R, ⟨nm, nVal, rfl, rfl, rfl⟩, hd1, hd2, hm, hoom, hok⟩
  have hNHAt := lkDecodeInv_nameHashAt hm hd1.2
  have hNumAt := lkDecodeInv_nameNumHashPartAt hm hd2.2
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_name_mk_num_body
  apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
  refine lkNameHashSpec_of_at hNHAt ?_
  apply wp_call_of_spec; apply hNumH; dsimp only [vals, Arg.val]
  refine lkNameNumHashPartSpec_of_at hNumAt ?_
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun p m1' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
    ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      refine lkDecObj_2_wp hDec ?_ hoom
      have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
      exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · have hcap32 : 32 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt _ ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
      region (p + 24#64) (cap - 24) ⋆ _) m1' at hm1
    obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24) (cap := cap)
      (by omega) (by omega) (by framecalc using hm1 : (region (p + 24#64) (cap - 24) ⋆ _) m1')
    simp only [array64, sep_emp, BitVec.add_assoc,
      show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm2
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [add_off0]; framecalc using hm2, fun m2' hm3 => ?_⟩
      rw [add_off0] at hm3
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [add_off1]; framecalc using hm3, fun m3' hm4 => ?_⟩
      rw [add_off1] at hm4
      apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
      refine ⟨wd, _, by rw [add_sc]; change (cell64 (p + 24#64) wd ⋆ _) m3'; framecalc using hm4,
        fun m4' hm5 => ?_⟩
      rw [add_sc] at hm5; change (cell64 (p + 24#64) _ ⋆ _) m4' at hm5
      have hbag : bagAdd (bagOfPtrList [pre, num]) rest =
          bagAdd (bagSingle pre) (bagAdd (bagSingle num) rest) := by
        funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
      have hscLen : (scalarToBytes i64 (LkName.num nm nVal).hash).length = 8 :=
        scalarToBytes_length i64 _
      have hres := lkDecodeInv_alloc_ctor (m' := m4') (consumed := [pre, num]) (objs := [pre, num])
        (sc := scalarToBytes i64 (LkName.num nm nVal).hash) (tag := 2) (cap := cap) w
        (by rw [hbag]; exact hrl) hnd (by rw [hbag]; exact hrc) (by decide)
          (by simp [lkMaxCtorNumObjs])
        (by rw [hscLen]; decide) hp_ne hp_ns hp_al
        (by rw [List.length_cons, List.length_singleton, hscLen]; exact hal_le)
        hnone (fun _ _ _ => rfl)
        (fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact lkDecodeDen_liveAt hd1.2
          · exact lkDecodeDen_liveAt hd2.2)
        (by
          simp only [List.length_cons, List.length_nil, hscLen, array64, sep_emp, BitVec.add_assoc,
            show (8#64 : BitVec 64) + 8 = 16#64 by decide, bytes_scalarToBytes_i64_eq]
          rw [show BitVec.ofNat 64 (8 + 2 * 8) = 24#64 by decide,
            show BitVec.ofNat 64 (8 + 2 * 8 + 8) = 32#64 by decide,
              show 8 + 2 * 8 + 8 = 32 by decide]
          dsimp only [LkName.hash]; framecalc using hm5)
      sym => fsteps; tactic =>
        exact finish_alloc_ctor hok hp_ne hres.2.1
          ⟨hp_ne, pre, num, hres.2.2.1, liveNameIn_mono hres.2.1 hd1.2,
            liveNatIn_mono hres.2.1 hd2.2⟩
          hres.2.2.2

theorem lk_level_mk_succ_obj_wp (Γ : Env)
    (hLD : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor1ObjSpec lkDecodeModel (fun a b =>
        ∃ u, a = .level u ∧ b = .level (.succ u)) xs m Q X →
      Func.wp Γ lk_level_mk_succ.body xs m Q X := by
  dsimp [lk_level_mk_succ]
  rintro ⟨rt, u, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, _, _, R, ⟨uM, rfl, rfl⟩, hd1, hm, hoom, hok⟩
  have hAtU := lkDecodeInv_levelDataAt hm hd1.2.1
  have hdepU : lkLvlDataDepth uM.data = uM.structDepth :=
    (lkLevel_data_invariant uM hd1.2.2).2.2
  have hdp_tn : ((uM.data >>> (40 : BitVec 64)) + 1#64).toNat = uM.structDepth + 1 := by
    have hlt : (uM.data >>> (40 : BitVec 64)).toNat < 2 ^ 24 := by
      change (uM.data >>> (40 : Nat)).toNat < 2 ^ 24
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := uM.data.isLt; omega
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]; exact congrArg (· + 1) hdepU
  unfold Func.wp lk_level_mk_succ_body
  apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
  refine lkLevelDataSpec_of_at hAtU ?_
  by_cases hgt : lkLevelMaxDepth < uM.structDepth + 1
  · have hult : (0xFFFFFF#64 : BitVec 64).ult ((uM.data >>> (40 : BitVec 64)) + 1#64) = true := by
      simp only [BitVec.ult, hdp_tn]; unfold lkLevelMaxDepth at hgt; simp [hgt]
    sym => fsteps_nogrp; ftactic => exact lkDecObj_1_wp hDec hm hoom
  · have hult : (0xFFFFFF#64 : BitVec 64).ult ((uM.data >>> (40 : BitVec 64)) + 1#64) = false := by
      simp only [BitVec.ult, hdp_tn]; unfold lkLevelMaxDepth at hgt; simp [hgt]
    have hdb' : (LkLevel.succ uM).DepthBounded := by
      unfold LkLevel.DepthBounded LkLevel.structDepth; omega
    obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
    dsimp only at w hrl hnd hrc hwmem
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkLevelMkDataSpec]
        have hdata_eq :
            lkLevelMkData (lkMixHash 2243#64 (uM.data &&& 0xFFFFFFFF#64))
              ((uM.data >>> (40 : BitVec 64)) + 1#64).toNat
              ((((uM.data >>> (32 : BitVec 64)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32)
              ((((uM.data >>> (33 : BitVec 64)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) =
            (LkLevel.succ uM).data := by
          dsimp only [LkLevel.data, lkLvlDataHash, lkLvlDataHasMVar, lkLvlDataHasParam]
          rw [hdp_tn, ← hdepU]
          change lkLevelMkData _ _
            ((((uM.data >>> (32 : Nat)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32)
            ((((uM.data >>> (33 : Nat)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) = _
          rw [bv64_bit_and1_eq uM.data 32 (by decide), bv64_bit_and1_eq uM.data 33 (by decide)]
        apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
        rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
        refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
          by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
             dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
          fun p m1' hres => ?_⟩
        rcases hres with ⟨rfl, _, hm1⟩ |
          ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
        · sym => fsteps_nogrp; ftactic =>
            refine lkDecObj_1_wp hDec ?_ hoom
            have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
            exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
        · have hcap24 : 24 ≤ cap := hal_le
          change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt _ ⋆
            LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆
            region (p + 16#64) (cap - 16) ⋆ _) m1' at hm1
          obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 16) (cap := cap)
            (by omega) (by omega) (by framecalc using hm1 : (region (p + 16#64) (cap - 16) ⋆ _) m1')
          simp only [array64, sep_emp] at hm2
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, _, by rw [add_off0]; framecalc using hm2, fun m2' hm3 => ?_⟩
            rw [add_off0] at hm3
            apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
            refine ⟨wd, _,
              by rw [add_sc]; change (cell64 (p + 16#64) wd ⋆ _) m2'; framecalc using hm3,
              fun m3' hm4 => ?_⟩
            rw [add_sc] at hm4
            change (cell64 (p + 16#64) (lkLevelMkData (lkMixHash 2243#64 (uM.data
              &&& 0xFFFFFFFF#64))
              ((uM.data >>> (40 : BitVec 64)) + 1#64).toNat
              ((((uM.data >>> (32 : BitVec 64)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32)
              ((((uM.data >>> (33 : BitVec 64)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32)) ⋆ _) m3'
                at hm4
            rw [hdata_eq] at hm4
            have hbag : bagAdd (bagOfPtrList [u]) rest = bagAdd (bagSingle u) rest := by
              funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
            have hscLen : (scalarToBytes i64 (LkLevel.succ uM).data).length = 8 :=
              scalarToBytes_length i64 _
            have hres := lkDecodeInv_alloc_ctor (m' := m3') (consumed := [u]) (objs := [u])
              (sc := scalarToBytes i64 (LkLevel.succ uM).data) (tag := 1) (cap := cap) w
              (by rw [hbag]; exact hrl) hnd (by rw [hbag]; exact hrc) (by decide)
                (by simp [lkMaxCtorNumObjs])
              (by rw [hscLen]; decide) hp_ne hp_ns hp_al
              (by rw [List.length_singleton, hscLen]; exact hal_le)
              hnone (fun _ _ _ => rfl)
              (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hd1.2)
              (by
                simp only [List.length_singleton, hscLen, array64, sep_emp,
                  bytes_scalarToBytes_i64_eq]
                rw [show BitVec.ofNat 64 (8 + 1 * 8) = 16#64 by decide,
                  show BitVec.ofNat 64 (8 + 1 * 8 + 8) = 24#64 by decide,
                    show 8 + 1 * 8 + 8 = 24 by decide]
                exact (by framecalc using hm4))
            sym => fsteps; tactic =>
              exact finish_alloc_ctor hok hp_ne hres.2.1
                ⟨hp_ne, ⟨u, hres.2.2.1, liveLevelIn_mono hres.2.1 hd1.2.1⟩, hdb'⟩ hres.2.2.2

private theorem lk_level_mk_bin_obj_aux {Γ : Env}
    (hLD : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (isImax : Bool)
    {rt u v : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hspec : lkCtor2ObjSpec lkDecodeModel (fun a b c =>
        ∃ uM vM, a = .level uM ∧ b = .level vM ∧
          c = .level (if isImax then .imax uM vM else .max uM vM)) (rt, u, v, ()) m Q X) :
    Func.wp Γ (if isImax then lk_level_mk_imax_raw.body else lk_level_mk_max_raw.body)
      (rt, u, v, ()) m Q X := by
  rcases hspec with ⟨⟨H, raw⟩, rest, _, _, _, R, ⟨uM, vM, rfl, rfl, rfl⟩, hd1, hd2, hm, hoom, hok⟩
  have hAtU := lkDecodeInv_levelDataAt hm hd1.2.1
  have hAtV := lkDecodeInv_levelDataAt hm hd2.2.1
  have hdepU := (lkLevel_data_invariant uM hd1.2.2).2.2
  have hdepV := (lkLevel_data_invariant vM hd2.2.2).2.2
  let md := if (uM.data >>> (40 : BitVec 64)).toNat > (vM.data >>> (40 : BitVec 64)).toNat
            then uM.data >>> (40 : BitVec 64) else vM.data >>> (40 : BitVec 64)
  have hdp_tn : (md + 1#64).toNat = Nat.max uM.structDepth vM.structDepth + 1 := by
    rw [bv64_max_shift40, hdepU, hdepV]
  let outL : LkLevel := if isImax then .imax uM vM else .max uM vM
  let seedL : BitVec 64 := if isImax then 2267#64 else 2251#64
  let tagL : Nat := if isImax then 3 else 2
  cases isImax
  all_goals (
    first | dsimp [lk_level_mk_max_raw]; unfold Func.wp lk_level_mk_max_raw_body
          | dsimp [lk_level_mk_imax_raw]; unfold Func.wp lk_level_mk_imax_raw_body
    apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
    refine lkLevelDataSpec_of_at hAtU ?_
    apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
    refine lkLevelDataSpec_of_at hAtV ?_
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_state1 (α := BitVec 64) (t := i64) (fun x => x)
        (fun x m0 => x = md ∧ m = m0) ?_ ?_
      · rintro _J x _ ⟨rfl, rfl⟩
        by_cases hgt : lkLevelMaxDepth < Nat.max uM.structDepth vM.structDepth + 1
        · have hult : (0xFFFFFF#64 : BitVec 64).ult (md + 1#64) = true := by
            simp only [BitVec.ult, hdp_tn]; unfold lkLevelMaxDepth at hgt; simp [hgt]
          sym => fsteps_nogrp; ftactic => exact lkDecObj_2_wp hDec hm hoom
        · have hult : (0xFFFFFF#64 : BitVec 64).ult (md + 1#64) = false := by
            simp only [BitVec.ult, hdp_tn]; unfold lkLevelMaxDepth at hgt; simp [hgt]
          obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
          dsimp only at w hrl hnd hrc hwmem
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
            apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkLevelMkDataSpec]
              apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
              rw [ite_eq_right
                (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
              refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
                lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
                by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
                   dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
                fun p m1' hres => ?_⟩
              rcases hres with ⟨rfl, _, hm1⟩ |
                ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
              · sym => fsteps_nogrp; ftactic =>
                  refine lkDecObj_2_wp hDec ?_ hoom
                  have hm1' : (w.mem ⋆ R) m1' := by
                    dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
                  exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
              · have hcap32 : 32 ≤ cap := hal_le
                obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24) (cap := cap)
                  (by omega) (by omega) (by framecalc using hm1 : (region (p + 24#64) (cap - 24)
                    ⋆ _) m1')
                simp only [show (2 : BitVec 32).toNat = 2 from rfl, List.replicate, array64,
                  sep_emp, BitVec.add_assoc,
                  show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm2
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                  refine ⟨1#64, _, by rw [add_off0]; framecalc using hm2, fun m2' hm3 => ?_⟩
                  rw [add_off0] at hm3
                  apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                  refine ⟨1#64, _, by rw [add_off1]; framecalc using hm3, fun m3' hm4 => ?_⟩
                  rw [add_off1] at hm4
                  apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                  refine ⟨wd, _,
                    by rw [add_sc]; change (cell64 (p + 24#64) wd ⋆ _) m3'; framecalc using hm4,
                    fun m4' hm5 => ?_⟩
                  rw [add_sc] at hm5; change (cell64 (p + 24#64) _ ⋆ _) m4' at hm5
                  have hdata_eq :
                      lkLevelMkData (lkMixHash seedL (lkMixHash (uM.data &&& 0xFFFFFFFF#64)
                          (vM.data &&& 0xFFFFFFFF#64)))
                        (md + 1#64).toNat
                        (((((uM.data ||| vM.data) >>> (32 : BitVec 64)) &&& 1#64).setWidth 32
                          &&& 1#32) == 1#32)
                        (((((uM.data ||| vM.data) >>> (33 : BitVec 64)) &&& 1#64).setWidth 32
                          &&& 1#32) == 1#32) =
                      outL.data := by
                    simp only [outL, seedL, ↓reduceIte, Bool.false_eq_true]
                    dsimp only [LkLevel.data, lkLvlDataHash, lkLvlDataHasMVar, lkLvlDataHasParam]
                    rw [hdp_tn, ← hdepU, ← hdepV]
                    change lkLevelMkData _ _
                      (((((uM.data ||| vM.data) >>> (32 : Nat)) &&& 1#64).setWidth 32 &&& 1#32)
                        == 1#32)
                      (((((uM.data ||| vM.data) >>> (33 : Nat)) &&& 1#64).setWidth 32 &&& 1#32)
                        == 1#32) = _
                    rw [bv64_or_bit_and1 uM.data vM.data 32 (by decide),
                      bv64_or_bit_and1 uM.data vM.data 33 (by decide)]
                  have hbag : bagAdd (bagOfPtrList [u, v]) rest =
                      bagAdd (bagSingle u) (bagAdd (bagSingle v) rest) := by
                    funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
                  have hscLen : (scalarToBytes i64 outL.data).length = 8 :=
                    scalarToBytes_length i64 _
                  have hres :=
                    lkDecodeInv_alloc_ctor (m' := m4') (consumed := [u, v]) (objs := [u, v])
                    (sc := scalarToBytes i64 outL.data) (tag := tagL) (cap := cap) w
                    (by rw [hbag]; exact hrl) hnd (by rw [hbag]; exact hrc)
                    (by dsimp only [tagL]; decide) (by simp [lkMaxCtorNumObjs])
                    (by rw [hscLen]; decide)
                    hp_ne hp_ns hp_al
                    (by rw [List.length_cons, List.length_singleton, hscLen]; exact hal_le)
                    hnone (fun _ _ _ => rfl)
                    (fun c hc => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                      rcases hc with rfl | rfl
                      · exact lkDecodeDen_liveAt hd1.2
                      · exact lkDecodeDen_liveAt hd2.2)
                    (by
                      simp only [List.length_cons, List.length_nil, hscLen, array64, sep_emp,
                        BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
                        bytes_scalarToBytes_i64_eq]
                      rw [show BitVec.ofNat 64 (8 + 2 * 8) = 24#64 by decide,
                        show BitVec.ofNat 64 (8 + 2 * 8 + 8) = 32#64 by decide,
                        show 8 + 2 * 8 + 8 = 32 by decide, ← hdata_eq]
                      dsimp only [tagL, seedL]
                      exact (by framecalc using hm5))
                  sym => fsteps; tactic =>
                    exact finish_alloc_ctor hok hp_ne hres.2.1
                      ⟨hp_ne, ⟨u, v, hres.2.2.1, liveLevelIn_mono hres.2.1 hd1.2.1,
                        liveLevelIn_mono hres.2.1 hd2.2.1⟩, Nat.le_of_not_lt hgt⟩
                      hres.2.2.2
      · intro J hJ
        by_cases hcmp : (uM.data >>> (40 : BitVec 64)).toNat > (vM.data >>> (40 : BitVec 64)).toNat
        · have hgtBv : (vM.data >>> (40 : BitVec 64)).ult (uM.data >>> (40 : BitVec 64)) = true :=
          by
            change decide _ = true; exact decide_eq_true (by omega)
          have hbv : uM.data >>> (40 : BitVec 64) = md := by dsimp only [md]; rw [ite_eq_left hcmp]
          sym => fsteps; tactic => exact ⟨hbv, rfl⟩
        · have hgtBv : (vM.data >>> (40 : BitVec 64)).ult (uM.data >>> (40 : BitVec 64)) = false :=
          by
            change decide _ = false; exact decide_eq_false (by omega)
          have hbv : vM.data >>> (40 : BitVec 64) = md := by dsimp only [md]; rw [ite_eq_right hcmp]
          sym => fsteps; tactic => exact ⟨hbv, rfl⟩)

theorem lk_level_mk_max_raw_obj_wp (Γ : Env)
    (hLD : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor2ObjSpec lkDecodeModel (fun a b c =>
        ∃ u v, a = .level u ∧ b = .level v ∧ c = .level (.max u v)) xs m Q X →
      Func.wp Γ lk_level_mk_max_raw.body xs m Q X :=
  fun _ _ _ _ h => lk_level_mk_bin_obj_aux hLD hDec hMix hMkData hAlloc hSet hSetU64 false h

theorem lk_level_mk_imax_raw_obj_wp (Γ : Env)
    (hLD : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor2ObjSpec lkDecodeModel (fun a b c =>
        ∃ u v, a = .level u ∧ b = .level v ∧ c = .level (.imax u v)) xs m Q X →
      Func.wp Γ lk_level_mk_imax_raw.body xs m Q X :=
  fun _ _ _ _ h => lk_level_mk_bin_obj_aux hLD hDec hMix hMkData hAlloc hSet hSetU64 true h

theorem lk_level_mk_param_obj_wp (Γ : Env)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor1ObjSpec lkDecodeModel (fun a b =>
        ∃ nm, a = .name nm ∧ b = .level (.param nm)) xs m Q X →
      Func.wp Γ lk_level_mk_param.body xs m Q X := by
  dsimp [lk_level_mk_param]
  rintro ⟨rt, nmP, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, _, _, R, ⟨nm, rfl, rfl⟩, hd1, hm, hoom, hok⟩
  have hNHAt := lkDecodeInv_nameHashAt hm hd1.2
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_level_mk_param_body
  apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
  refine lkNameHashSpec_of_at hNHAt ?_
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkLevelMkDataSpec]
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun p m1' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
    ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      refine lkDecObj_1_wp hDec ?_ hoom
      have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
      exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · have hcap24 : 24 ≤ cap := hal_le
    obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 16) (cap := cap)
      (by omega) (by omega) (by framecalc using hm1 : (region (p + 16#64) (cap - 16) ⋆ _) m1')
    simp only [show (1 : BitVec 32).toNat = 1 from rfl, List.replicate, array64, sep_emp] at hm2
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [add_off0]; framecalc using hm2, fun m2' hm3 => ?_⟩
      rw [add_off0] at hm3
      apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
      refine ⟨wd, _, by rw [add_sc]; change (cell64 (p + 16#64) wd ⋆ _) m2'; framecalc using hm3,
        fun m3' hm4 => ?_⟩
      rw [add_sc] at hm4; change (cell64 (p + 16#64) _ ⋆ _) m3' at hm4
      have hbag : bagAdd (bagOfPtrList [nmP]) rest = bagAdd (bagSingle nmP) rest := by
        funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
      have hscLen : (scalarToBytes i64 (LkLevel.param nm).data).length = 8 :=
        scalarToBytes_length i64 _
      have hres := lkDecodeInv_alloc_ctor (m' := m3') (consumed := [nmP]) (objs := [nmP])
        (sc := scalarToBytes i64 (LkLevel.param nm).data) (tag := 4) (cap := cap) w
        (by rw [hbag]; exact hrl) hnd (by rw [hbag]; exact hrc) (by decide)
          (by simp [lkMaxCtorNumObjs])
        (by rw [hscLen]; decide) hp_ne hp_ns hp_al
        (by rw [List.length_singleton, hscLen]; exact hal_le)
        hnone (fun _ _ _ => rfl)
        (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hd1.2)
        (by
          simp only [List.length_singleton, hscLen, array64, sep_emp, bytes_scalarToBytes_i64_eq]
          rw [show BitVec.ofNat 64 (8 + 1 * 8) = 16#64 by decide,
            show BitVec.ofNat 64 (8 + 1 * 8 + 8) = 24#64 by decide,
              show 8 + 1 * 8 + 8 = 24 by decide]
          dsimp only [LkLevel.data, LkExpr.data]; framecalc using hm4)
      sym => fsteps; tactic =>
        exact finish_alloc_ctor hok hp_ne hres.2.1
          ⟨hp_ne, ⟨nmP, hres.2.2.1, liveNameIn_mono hres.2.1 hd1.2⟩,
            by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide⟩ hres.2.2.2

theorem lk_lit_mk_nat_obj_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkCtor1ObjSpec lkDecodeModel (fun a b =>
        ∃ n, a = .nat n ∧ b = .lit (.natVal n)) xs m Q X →
      Func.wp Γ lk_lit_mk_nat.body xs m Q X := by
  dsimp [lk_lit_mk_nat]
  rintro ⟨rt, nP, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, _, _, R, ⟨nVal, rfl, rfl⟩, hd1, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_lit_mk_nat_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun p m1' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
    ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      refine lkDecObj_1_wp hDec ?_ hoom
      have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
      exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · simp only [show (1 : BitVec 32).toNat = 1 from rfl, List.replicate, array64, sep_emp] at hm1
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [add_off0]; framecalc using hm1, fun m2' hm2 => ?_⟩
      rw [add_off0] at hm2
      have hbag : bagAdd (bagOfPtrList [nP]) rest = bagAdd (bagSingle nP) rest := by
        funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
      have hres := lkDecodeInv_alloc_ctor (m' := m2') (consumed := [nP]) (objs := [nP]) (sc := [])
        (tag := 0) (cap := cap) w (by rw [hbag]; exact hrl) hnd (by rw [hbag]; exact hrc)
        (by decide) (by simp [lkMaxCtorNumObjs]) (by decide) hp_ne hp_ns hp_al hal_le hnone
          (fun _ _ _ => rfl)
        (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hd1.2)
        (by
          simp only [List.length_singleton, List.length_nil, Nat.add_zero, array64, bytes_nil,
            sep_emp]
          rw [show BitVec.ofNat 64 (8 + 1 * 8) = 16#64 by decide, show 8 + 1 * 8 = 16 by decide]
          framecalc using hm2)
      sym => fsteps; tactic =>
        exact finish_alloc_ctor hok hp_ne hres.2.1
          ⟨hp_ne, nP, hres.2.2.1, liveNatIn_mono hres.2.1 hd1.2⟩ hres.2.2.2

theorem lk_lit_mk_str_obj_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkCtor1ObjSpec lkDecodeModel (fun a b =>
        ∃ s, a = .str s ∧ b = .lit (.strVal s)) xs m Q X →
      Func.wp Γ lk_lit_mk_str.body xs m Q X := by
  dsimp [lk_lit_mk_str]
  rintro ⟨rt, sP, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, _, _, R, ⟨sVal, rfl, rfl⟩, hd1, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_lit_mk_str_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun p m1' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
    ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      refine lkDecObj_1_wp hDec ?_ hoom
      have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
      exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · simp only [show (1 : BitVec 32).toNat = 1 from rfl, List.replicate, array64, sep_emp] at hm1
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [add_off0]; framecalc using hm1, fun m2' hm2 => ?_⟩
      rw [add_off0] at hm2
      have hbag : bagAdd (bagOfPtrList [sP]) rest = bagAdd (bagSingle sP) rest := by
        funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
      have hres := lkDecodeInv_alloc_ctor (m' := m2') (consumed := [sP]) (objs := [sP]) (sc := [])
        (tag := 1) (cap := cap) w (by rw [hbag]; exact hrl) hnd (by rw [hbag]; exact hrc)
        (by decide) (by simp [lkMaxCtorNumObjs]) (by decide) hp_ne hp_ns hp_al hal_le hnone
          (fun _ _ _ => rfl)
        (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hd1.2)
        (by
          simp only [List.length_singleton, List.length_nil, Nat.add_zero, array64, bytes_nil,
            sep_emp]
          rw [show BitVec.ofNat 64 (8 + 1 * 8) = 16#64 by decide, show 8 + 1 * 8 = 16 by decide]
          framecalc using hm2)
      sym => fsteps; tactic =>
        exact finish_alloc_ctor hok hp_ne hres.2.1
          ⟨hp_ne, sP, hres.2.2.1, liveStrIn_mono hres.2.1 hd1.2⟩ hres.2.2.2

/-! ## 3. All `10` `Expr` Constructor WPs (`lk_expr_mk_{bvar..proj}`) -/

theorem lk_expr_mk_bvar_obj_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor1ObjSpec lkDecodeModel (fun a b =>
        ∃ n, a = .nat n ∧ b = .expr (.bvar n)) xs m Q X →
      Func.wp Γ lk_expr_mk_bvar.body xs m Q X := by
  dsimp [lk_expr_mk_bvar]
  rintro ⟨rt, idx, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, _, _, R, ⟨nVal, rfl, rfl⟩, hd1, hm, hoom, hok⟩
  unfold Func.wp lk_expr_mk_bvar_body
  by_cases hsc : isTaggedScalar idx = false
  · have hand0 : (idx &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq idx).mp hsc
    sym => fsteps_nogrp; ftactic => exact lkDecObj_1_wp hDec hm hoom
  · have hscT : isTaggedScalar idx = true := by cases h : isTaggedScalar idx <;> simp_all
    have handNe : (idx &&& 1#64) ≠ 0#64 := (isTaggedScalar_iff_and1_ne idx).mp hscT
    have hnEq : (idx >>> (1 : BitVec 64)).toNat = nVal := by
      rcases hd1.2 with (⟨hsm, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, hns, _⟩
      · have h := congrArg BitVec.toNat (lkUnbox_lkBox_small_core hsm)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hsm; omega)] at h
        exact h
      · obtain ⟨_, _, _, _, ⟨w, _⟩, _⟩ := sep_iff.mp hm
        have hns := (w.objWf idx o (Or.inl ho)).2.1; rw [hscT] at hns; cases hns
      · rw [hscT] at hns; cases hns
    by_cases hge : lkExprMaxBvr ≤ nVal
    · have hule : (0xFFFFF#64 : BitVec 64).ule (idx >>> (1 : BitVec 64)) = true := by
        unfold BitVec.ule; rw [hnEq]; unfold lkExprMaxBvr at hge; simp [hge]
      sym => fsteps; tactic =>
        exact hoom (H, raw) (bagSingle idx) m (DecodeModel.PreservesRoots.refl _ _) hm
    · have hlt : nVal < lkExprMaxBvr := by omega
      have hule : (0xFFFFF#64 : BitVec 64).ule (idx >>> (1 : BitVec 64)) = false := by
        unfold BitVec.ule; rw [hnEq]; unfold lkExprMaxBvr at hlt
        simp [show ¬ 1048575 ≤ nVal by omega]
      obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
      dsimp only at w hrl hnd hrc hwmem
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
          have hivEq : idx >>> (1 : BitVec 64) = BitVec.ofNat 64 nVal :=
            BitVec.eq_of_toNat_eq (by rw [hnEq, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold lkExprMaxBvr at hlt; omega)])
          have hadd1 : ((idx >>> (1 : BitVec 64)) + 1#64).toNat = nVal + 1 := by
            rw [BitVec.toNat_add, hnEq, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by unfold lkExprMaxBvr at hlt; omega)]
          have hdata_eq : lkExprMkDataFlags ((lkMixHash 7#64 (idx >>> (1 : BitVec 64))).setWidth 32)
              ((idx >>> (1 : BitVec 64)) + 1#64).toNat 0 0#32 = (LkExpr.bvar nVal).data := by
            rw [hadd1, hivEq]; rfl
          apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
          rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
          refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
            lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
            by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
               dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
            fun p m1' hres => ?_⟩
          rcases hres with ⟨rfl, _, hm1⟩ |
            ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
          · sym => fsteps; tactic =>
              have hm1' : (w.mem ⋆ R) m1' := by
                dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
              exact hoom (H, raw) (bagSingle idx) m1' (DecodeModel.PreservesRoots.refl _ _)
                (sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1')
          · have hcap24 : 24 ≤ cap := hal_le
            obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 16) (cap := cap)
              (by omega) (by omega) (by framecalc using hm1 : (region (p + 16#64) (cap - 16)
                ⋆ _) m1')
            simp only [show (1 : BitVec 32).toNat = 1 from rfl, List.replicate, array64,
              sep_emp] at hm2
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
              refine ⟨1#64, _, by rw [add_off0]; framecalc using hm2, fun m2' hm3 => ?_⟩
              rw [add_off0] at hm3
              apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
              refine ⟨wd, _,
                by rw [add_sc]; change (cell64 (p + 16#64) wd ⋆ _) m2'; framecalc using hm3,
                fun m3' hm4 => ?_⟩
              rw [add_sc] at hm4
              change (cell64 (p + 16#64) (lkExprMkDataFlags
                ((lkMixHash 7#64 (idx >>> (1 : BitVec 64))).setWidth 32)
                ((idx >>> (1 : BitVec 64)) + 1#64).toNat 0 0#32) ⋆ _) m3' at hm4
              rw [hdata_eq] at hm4
              have hbag : bagAdd (bagOfPtrList [idx]) rest = bagAdd (bagSingle idx) rest := by
                funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
              have hscLen : (scalarToBytes i64 (LkExpr.bvar nVal).data).length = 8 :=
                scalarToBytes_length i64 _
              have hres := lkDecodeInv_alloc_ctor (m' := m3') (consumed := [idx]) (objs := [idx])
                (sc := scalarToBytes i64 (LkExpr.bvar nVal).data) (tag := 0) (cap := cap) w
                (by rw [hbag]; exact hrl) hnd (by rw [hbag]; exact hrc) (by decide)
                  (by simp [lkMaxCtorNumObjs])
                (by rw [hscLen]; decide) hp_ne hp_ns hp_al
                (by rw [List.length_singleton, hscLen]; exact hal_le) hnone (fun _ _ _ => rfl)
                (fun c hc => by simp at hc; subst hc; exact Or.inr (Or.inl hscT))
                (by
                  simp only [List.length_singleton, hscLen, array64, sep_emp,
                    bytes_scalarToBytes_i64_eq]
                  rw [show BitVec.ofNat 64 (8 + 1 * 8) = 16#64 by decide,
                    show BitVec.ofNat 64 (8 + 1 * 8 + 8) = 24#64 by decide,
                      show 8 + 1 * 8 + 8 = 24 by decide]
                  exact (by framecalc using hm4))
              sym => fsteps; tactic =>
                exact finish_alloc_ctor hok hp_ne hres.2.1
                  ⟨hp_ne, idx, hres.2.2.1, liveNatIn_mono hres.2.1 hd1.2, hlt⟩ hres.2.2.2

theorem lk_expr_mk_sort_obj_wp (Γ : Env)
    (hLH : Γ.Has "lk_level_hash" lkLevelHashSpec)
    (hLM : Γ.Has "lk_level_has_mvar" lkLevelHasMVarSpec)
    (hLP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor1ObjSpec lkDecodeModel (fun a b =>
        ∃ u, a = .level u ∧ b = .expr (.sort u)) xs m Q X →
      Func.wp Γ lk_expr_mk_sort.body xs m Q X := by
  dsimp [lk_expr_mk_sort]
  rintro ⟨rt, u, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, _, _, R, ⟨uM, rfl, rfl⟩, hd1, hm, hoom, hok⟩
  have hAtU := lkDecodeInv_levelDataAt hm hd1.2.1
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  let fl1 : BitVec 32 := if lkLvlDataHasMVar uM.data then 4#32 else 0#32
  let fl2 : BitVec 32 := if lkLvlDataHasParam uM.data then fl1 ||| 8#32 else fl1
  unfold Func.wp lk_expr_mk_sort_body
  apply wp_call_of_spec; apply hLH; dsimp only [vals, Arg.val, lkLevelHashSpec]
  refine lkLevelDataSpec_of_at hAtU ?_
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
      (fun v m0 => v = fl1 ∧ m = m0) ?_ ?_
    · rintro _J1 vfl1 _ ⟨rfl, rfl⟩
      refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
        (fun v m0 => v = fl2 ∧ m = m0) ?_ ?_
      · rintro _J2 vfl2 _ ⟨rfl, rfl⟩
        apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
        have hdata_eq : lkExprMkDataFlags ((lkMixHash 11#64
          (lkLvlDataHash uM.data)).setWidth 32) 0 0 fl2 =
            (LkExpr.sort uM).data := lkExprSortData_eq uM
        apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
        rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
        refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
          by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
             dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
          fun p m1' hres => ?_⟩
        rcases hres with ⟨rfl, _, hm1⟩ |
          ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
        · sym => fsteps_nogrp; ftactic =>
            refine lkDecObj_1_wp hDec ?_ hoom
            have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
            exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
        · have hcap24 : 24 ≤ cap := hal_le
          obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 16) (cap := cap)
            (by omega) (by omega) (by framecalc using hm1 : (region (p + 16#64) (cap - 16) ⋆ _) m1')
          simp only [show (1 : BitVec 32).toNat = 1 from rfl, List.replicate, array64,
            sep_emp] at hm2
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, _, by rw [add_off0]; framecalc using hm2, fun m2' hm3 => ?_⟩
            rw [add_off0] at hm3
            apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
            refine ⟨wd, _,
              by rw [add_sc]; change (cell64 (p + 16#64) wd ⋆ _) m2'; framecalc using hm3,
              fun m3' hm4 => ?_⟩
            rw [add_sc] at hm4
            change (cell64 (p + 16#64) (lkExprMkDataFlags
              ((lkMixHash 11#64 (lkLvlDataHash uM.data)).setWidth 32) 0 0 fl2) ⋆ _) m3' at hm4
            rw [hdata_eq] at hm4
            have hbag : bagAdd (bagOfPtrList [u]) rest = bagAdd (bagSingle u) rest := by
              funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
            have hscLen : (scalarToBytes i64 (LkExpr.sort uM).data).length = 8 :=
              scalarToBytes_length i64 _
            have hres := lkDecodeInv_alloc_ctor (m' := m3') (consumed := [u]) (objs := [u])
              (sc := scalarToBytes i64 (LkExpr.sort uM).data) (tag := 3) (cap := cap) w
              (by rw [hbag]; exact hrl) hnd (by rw [hbag]; exact hrc) (by decide)
                (by simp [lkMaxCtorNumObjs])
              (by rw [hscLen]; decide) hp_ne hp_ns hp_al
              (by rw [List.length_singleton, hscLen]; exact hal_le)
              hnone (fun _ _ _ => rfl)
              (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hd1.2)
              (by
                simp only [List.length_singleton, hscLen, array64, sep_emp,
                  bytes_scalarToBytes_i64_eq]
                rw [show BitVec.ofNat 64 (8 + 1 * 8) = 16#64 by decide,
                  show BitVec.ofNat 64 (8 + 1 * 8 + 8) = 24#64 by decide,
                    show 8 + 1 * 8 + 8 = 24 by decide]
                exact (by framecalc using hm4))
            sym => fsteps; tactic =>
              exact finish_alloc_ctor hok hp_ne hres.2.1
                ⟨hp_ne, u, hres.2.2.1, liveLevelIn_mono hres.2.1 hd1.2.1, hd1.2.2⟩ hres.2.2.2
      · intro J2 hJ2
        apply wp_call_of_spec; apply hLP; dsimp only [vals, Arg.val, lkLevelHasParamSpec]
        refine lkLevelDataSpec_of_at hAtU ?_
        cases hlp : lkLvlDataHasParam uM.data <;>
          (sym => fsteps; tactic => exact ⟨by dsimp only [fl2]; simp [hlp], rfl⟩)
    · intro J1 hJ1
      apply wp_call_of_spec; apply hLM; dsimp only [vals, Arg.val, lkLevelHasMVarSpec]
      refine lkLevelDataSpec_of_at hAtU ?_
      cases hlm : lkLvlDataHasMVar uM.data <;>
        (sym => fsteps; tactic => exact ⟨by dsimp only [fl1]; simp [hlm], rfl⟩)

theorem lk_expr_mk_const_obj_wp (Γ : Env)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hLLH : Γ.Has "lk_list_level_hash" lkListLevelHashSpec)
    (hLLF : Γ.Has "lk_list_level_flags" lkListLevelFlagsSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor2ObjSpec lkDecodeModel (fun a b c =>
        ∃ nm ls, a = .name nm ∧ b = .levelList ls ∧ c = .expr (.const nm ls)) xs m Q X →
      Func.wp Γ lk_expr_mk_const.body xs m Q X := by
  dsimp [lk_expr_mk_const]
  rintro ⟨rt, nmP, usP, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, _, R, ⟨nm, us, rfl, rfl, rfl⟩, hd1, hd2, hm, hoom, hok⟩
  have hNHAt := lkDecodeInv_nameHashAt hm hd1.2
  have hLLAt := lkDecodeInv_levelListMemAt hm hd2.2
  obtain ⟨hUsReal, hUsDb⟩ := list_realizes_level_forget hd2.2
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_expr_mk_const_body
  apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
  refine lkNameHashSpec_of_at hNHAt ?_
  apply wp_call_of_spec; apply hLLH; dsimp only [vals, Arg.val, lkListLevelHashSpec]
  refine ⟨us.map LkLevel.data, hLLAt, ?_⟩
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hLLF; dsimp only [vals, Arg.val, lkListLevelFlagsSpec]
    refine ⟨us.map LkLevel.data, hLLAt, ?_⟩
    apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
    have hdata_eq : lkExprMkDataFlags
        ((lkMixHash 5#64 (lkMixHash nm.hash (lkLevelListHashAcc 7#64
          (us.map LkLevel.data)))).setWidth 32)
        0 0 (lkLevelListFlagsAcc 0#32 (us.map LkLevel.data)) = (LkExpr.const nm us).data :=
      lkExprConstData_eq nm us
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
    rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
    refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
      by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
         dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
      fun p m1' hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
    · sym => fsteps_nogrp; ftactic =>
        refine lkDecObj_2_wp hDec ?_ hoom
        have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
        exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
    · have hcap32 : 32 ≤ cap := hal_le
      obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24) (cap := cap)
        (by omega) (by omega) (by framecalc using hm1 : (region (p + 24#64) (cap - 24) ⋆ _) m1')
      simp only [show (2 : BitVec 32).toNat = 2 from rfl, List.replicate, array64, sep_emp,
        BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [add_off0]; framecalc using hm2, fun m2' hm3 => ?_⟩
        rw [add_off0] at hm3
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [add_off1]; framecalc using hm3, fun m3' hm4 => ?_⟩
        rw [add_off1] at hm4
        apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
        refine ⟨wd, _, by rw [add_sc]; change (cell64 (p + 24#64) wd ⋆ _) m3'; framecalc using hm4,
          fun m4' hm5 => ?_⟩
        rw [add_sc] at hm5
        change (cell64 (p + 24#64) (lkExprMkDataFlags
          ((lkMixHash 5#64 (lkMixHash nm.hash
            (lkLevelListHashAcc 7#64 (us.map LkLevel.data)))).setWidth 32)
          0 0 (lkLevelListFlagsAcc 0#32 (us.map LkLevel.data))) ⋆ _) m4' at hm5
        rw [hdata_eq] at hm5
        have hbag : bagAdd (bagOfPtrList [nmP, usP]) rest =
            bagAdd (bagSingle nmP) (bagAdd (bagSingle usP) rest) := by
          funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
        have hscLen : (scalarToBytes i64 (LkExpr.const nm us).data).length = 8 :=
          scalarToBytes_length i64 _
        have hres :=
          lkDecodeInv_alloc_ctor (m' := m4') (consumed := [nmP, usP]) (objs := [nmP, usP])
          (sc := scalarToBytes i64 (LkExpr.const nm us).data) (tag := 4) (cap := cap) w
          (by rw [hbag]; exact hrl) hnd (by rw [hbag]; exact hrc) (by decide)
            (by simp [lkMaxCtorNumObjs])
          (by rw [hscLen]; decide) hp_ne hp_ns hp_al
          (by rw [List.length_cons, List.length_singleton, hscLen]; exact hal_le) hnone
          (fun _ _ _ => rfl)
          (fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact lkDecodeDen_liveAt hd1.2
            · exact lkDecodeDen_liveAt hd2.2)
          (by
            simp only [List.length_cons, List.length_nil, hscLen, array64, sep_emp,
              BitVec.add_assoc,
              show (8#64 : BitVec 64) + 8 = 16#64 by decide, bytes_scalarToBytes_i64_eq]
            rw [show BitVec.ofNat 64 (8 + 2 * 8) = 24#64 by decide,
              show BitVec.ofNat 64 (8 + 2 * 8 + 8) = 32#64 by decide,
                show 8 + 2 * 8 + 8 = 32 by decide]
            framecalc using hm5)
        sym => fsteps; tactic =>
          exact finish_alloc_ctor hok hp_ne hres.2.1
            ⟨hp_ne, nmP, usP, hres.2.2.1, liveNameIn_mono hres.2.1 hd1.2,
              Core.ProofsTwoZone.lkListRealizes_mono
                (fun p e h => let ⟨o', h1, h2, h3, h4, _⟩ := hres.2.1 p e trivial h
                  ⟨o', h1, h3, h4, h2⟩)
                (fun _ _ h => liveLevelIn_mono hres.2.1 h) hUsReal, hUsDb⟩
            hres.2.2.2

theorem lk_expr_mk_app_obj_wp (Γ : Env)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hAppD : Γ.Has "lk_expr_mk_app_data" lkExprMkAppDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor2ObjSpec lkDecodeModel (fun a b c =>
        ∃ f e, a = .expr f ∧ b = .expr e ∧ c = .expr (.app f e)) xs m Q X →
      Func.wp Γ lk_expr_mk_app.body xs m Q X := by
  dsimp [lk_expr_mk_app]
  rintro ⟨rt, fP, aP, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, _, R, ⟨fM, aM, rfl, rfl, rfl⟩, hd1, hd2, hm, hoom, hok⟩
  obtain ⟨fHdr, Ff, hmF⟩ := lkDecodeInv_exprObjDataAt hm hd1.2
  obtain ⟨aHdr, Fa, hmA⟩ := lkDecodeInv_exprObjDataAt hm hd2.2
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_expr_mk_app_body
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨fHdr, fM.data, Ff, hmF, ?_⟩
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨aHdr, aM.data, Fa, hmA, ?_⟩
  apply wp_call_of_spec; apply hAppD; dsimp only [vals, Arg.val, lkExprMkAppDataSpec]
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun p m1' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
    ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      refine lkDecObj_2_wp hDec ?_ hoom
      have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
      exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · have hcap32 : 32 ≤ cap := hal_le
    obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24) (cap := cap)
      (by omega) (by omega) (by framecalc using hm1 : (region (p + 24#64) (cap - 24) ⋆ _) m1')
    simp only [show (2 : BitVec 32).toNat = 2 from rfl, List.replicate, array64, sep_emp,
      BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm2
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [add_off0]; framecalc using hm2, fun m2' hm3 => ?_⟩
      rw [add_off0] at hm3
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [add_off1]; framecalc using hm3, fun m3' hm4 => ?_⟩
      rw [add_off1] at hm4
      apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
      refine ⟨wd, _, by rw [add_sc]; change (cell64 (p + 24#64) wd ⋆ _) m3'; framecalc using hm4,
        fun m4' hm5 => ?_⟩
      rw [add_sc] at hm5; change (cell64 (p + 24#64) _ ⋆ _) m4' at hm5
      have hbag : bagAdd (bagOfPtrList [fP, aP]) rest =
          bagAdd (bagSingle fP) (bagAdd (bagSingle aP) rest) := by
        funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
      have hscLen : (scalarToBytes i64 (LkExpr.app fM aM).data).length = 8 :=
        scalarToBytes_length i64 _
      have hres := lkDecodeInv_alloc_ctor (m' := m4') (consumed := [fP, aP]) (objs := [fP, aP])
        (sc := scalarToBytes i64 (LkExpr.app fM aM).data) (tag := 5) (cap := cap) w
        (by rw [hbag]; exact hrl) hnd (by rw [hbag]; exact hrc) (by decide)
          (by simp [lkMaxCtorNumObjs])
        (by rw [hscLen]; decide) hp_ne hp_ns hp_al
        (by rw [List.length_cons, List.length_singleton, hscLen]; exact hal_le) hnone
        (fun _ _ _ => rfl)
        (fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact lkDecodeDen_liveAt hd1.2
          · exact lkDecodeDen_liveAt hd2.2)
        (by
          simp only [List.length_cons, List.length_nil, hscLen, array64, sep_emp, BitVec.add_assoc,
            show (8#64 : BitVec 64) + 8 = 16#64 by decide, bytes_scalarToBytes_i64_eq]
          rw [show BitVec.ofNat 64 (8 + 2 * 8) = 24#64 by decide,
            show BitVec.ofNat 64 (8 + 2 * 8 + 8) = 32#64 by decide,
              show 8 + 2 * 8 + 8 = 32 by decide]
          dsimp only [LkExpr.data]; framecalc using hm5)
      sym => fsteps; tactic =>
        exact finish_alloc_ctor hok hp_ne hres.2.1
          ⟨hp_ne, fP, aP, hres.2.2.1, liveExprIn_mono hres.2.1 hd1.2,
            liveExprIn_mono hres.2.1 hd2.2⟩
          hres.2.2.2

private theorem lk_expr_mk_binder_obj_aux {Γ : Env}
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec)
    (isForall : Bool)
    {rt nmP tyP bdP : BitVec 64} {bi : BitVec 32} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hspec : lkCtor3U32ObjSpec lkDecodeModel (fun a b c bi0 out =>
        ∃ nm ty bd, a = .name nm ∧ b = .expr ty ∧ c = .expr bd ∧
          out = .expr (if isForall then .forallE nm ty bd (univDecBinderInfo (bi0.toNat % 4))
                       else .lam nm ty bd (univDecBinderInfo (bi0.toNat % 4))))
      (rt, nmP, tyP, bdP, bi, ()) m Q X) :
    Func.wp Γ (if isForall then lk_expr_mk_forall.body else lk_expr_mk_lam.body)
      (rt, nmP, tyP, bdP, bi, ()) m Q X := by
  rcases hspec with ⟨⟨H, raw⟩, rest, _, _, _, _, R, ⟨nm, tyM, bdM, rfl, rfl, rfl, rfl⟩,
    hd1, hd2, hd3, hm, hoom, hok⟩
  obtain ⟨tHdr, Ft, hmT⟩ := lkDecodeInv_exprObjDataAt hm hd2.2
  obtain ⟨bHdr, Fb, hmB⟩ := lkDecodeInv_exprObjDataAt hm hd3.2
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  let td := tyM.data; let bd := bdM.data
  let bbBv : BitVec 64 :=
    if 0 < (bd >>> (44 : BitVec 64)).toNat then (bd >>> (44 : BitVec 64)) - 1#64 else 0#64
  let bvrBv : BitVec 64 :=
    if bbBv.toNat < (td >>> (44 : BitVec 64)).toNat then td >>> (44 : BitVec 64) else bbBv
  let tdd : BitVec 32 := ((td >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let bdd : BitVec 32 := ((bd >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let mdBv : BitVec 32 := if bdd.toNat < tdd.toNat then tdd else bdd
  have hbvr_tn : bvrBv.toNat = Nat.max (lkDataLooseBVarRange td) (lkDataLooseBVarRange bd - 1) := by
    dsimp only [bvrBv, bbBv]; rw [bv64_max_toNat, bv64_pred_toNat]; rfl
  have hdp_tn : (mdBv + 1#32).toNat = Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) + 1 :=
    by
    have hlt1 := bv64_depth_lt_256 td; have hlt2 := bv64_depth_lt_256 bd
    have hm_tn : mdBv.toNat = Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) := by
      dsimp only [mdBv, tdd, bdd]; rw [bv32_max_toNat, bv64_depth_sw32_toNat, bv64_depth_sw32_toNat]
    rw [BitVec.toNat_add, hm_tn, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by simp only [Nat.max_def]; split <;> omega)]
  let outE : LkExpr :=
    if isForall then .forallE nm tyM bdM (univDecBinderInfo (bi.toNat % 4))
    else .lam nm tyM bdM (univDecBinderInfo (bi.toNat % 4))
  let seedB : BitVec 32 := if isForall then 31#32 else 29#32
  let tagB : Nat := if isForall then 7 else 6
  cases isForall
  all_goals (
    first | dsimp [lk_expr_mk_lam]; unfold Func.wp lk_expr_mk_lam_body
          | dsimp [lk_expr_mk_forall]; unfold Func.wp lk_expr_mk_forall_body
    apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
    refine ⟨tHdr, td, Ft, hmT, ?_⟩
    apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
    refine ⟨bHdr, bd, Fb, hmB, ?_⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
            (fun v m1 => v = bbBv ∧ m = m1) ?_ ?_
          · rintro _J1 vbb _ ⟨rfl, rfl⟩
            refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
              (fun v m2 => v = bvrBv ∧ m = m2) ?_ ?_
            · rintro _J2 vbvr _ ⟨rfl, rfl⟩
              sym => fsteps_nogrp; ftactic =>
                refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                  (fun v m3 => v = mdBv ∧ m = m3) ?_ ?_
                · rintro _J3 vmd _ ⟨rfl, rfl⟩
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hMkData
                    dsimp only [vals, Arg.val, lkExprMkDataSpec]
                    apply wp_call_of_spec; apply hAlloc
                    dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
                    rw [ite_eq_right
                      (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
                    refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
                      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
                      by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
                         dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
                      fun p m1' hres => ?_⟩
                    rcases hres with ⟨rfl, _, hm1⟩ |
                      ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
                    · sym => fsteps_nogrp; ftactic =>
                        refine lkDecObj_3_wp hDec ?_ hoom
                        have hm1' : (w.mem ⋆ R) m1' := by
                          dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
                        exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
                    · have hcap48 : 48 ≤ cap := hal_le
                      obtain ⟨wd, b8, hm2⟩ := lkCtorRegion_split9 (p := p) (off := 32) (cap := cap)
                        (by omega) (by omega) (by framecalc using hm1 : (region (p + 32#64)
                          (cap - 32) ⋆ _) m1')
                      simp only [show (3 : BitVec 32).toNat = 3 from rfl, List.replicate, array64,
                        sep_emp, BitVec.add_assoc,
                        show (8#64 : BitVec 64) + 8 = 16#64 by decide,
                        show (16#64 : BitVec 64) + 8 = 24#64 by decide] at hm2
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                        refine ⟨1#64, _, by rw [add_off0]; framecalc using hm2, fun m2' hm3 => ?_⟩
                        rw [add_off0] at hm3
                        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                        refine ⟨1#64, _, by rw [add_off1]; framecalc using hm3, fun m3' hm4 => ?_⟩
                        rw [add_off1] at hm4
                        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                        refine ⟨1#64, _, by rw [add_off2]; framecalc using hm4, fun m4' hm5 => ?_⟩
                        rw [add_off2] at hm5
                        apply wp_call_of_spec; apply hSetU64
                        dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                        refine ⟨wd, _,
                          by rw [add_sc]; change (cell64 (p + 32#64) wd ⋆ _) m4'
                             framecalc using hm5,
                          fun m5' hm6 => ?_⟩
                        rw [add_sc] at hm6; change (cell64 (p + 32#64) _ ⋆ _) m5' at hm6
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hSetU8
                          dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                          refine ⟨b8, _,
                            by rw [add_sc]; change (cell (t := i8) (p + 40#64) b8 ⋆ _) m5'
                               framecalc using hm6,
                            fun m6' hm7 => ?_⟩
                          rw [add_sc] at hm7; change (cell (t := i8) (p + 40#64) _ ⋆ _) m6' at hm7
                          have hdata_eq :
                              lkExprMkDataFlags
                                (lkMixHash32 (lkMixHash32 seedB (td.setWidth 32)) (bd.setWidth 32))
                                bvrBv.toNat (mdBv + 1#32).toNat
                                (((td ||| bd) >>> (40 : BitVec 64) &&& 15#64).setWidth 32) =
                              outE.data := by
                            rw [hbvr_tn, hdp_tn]
                            exact lkExprBinderData_eq _ nm tyM bdM _
                          let biByte := (univDecBinderInfo (bi.toNat % 4)).toU8.toNat.toUInt8
                          have hbiCell : cell (t := i8) (p + 40#64) ((bi &&& 3#32).setWidth 8) =
                              bytes (p + 40#64) [biByte] := by
                            rw [univ_bytes_singleton_eq_cell,
                              show biByte = _ from bi_toU8_eq_and3 bi]
                          have hbag : bagAdd (bagOfPtrList [nmP, tyP, bdP]) rest =
                              bagAdd (bagSingle nmP) (bagAdd (bagSingle tyP) (bagAdd
                                (bagSingle bdP) rest)) := by
                            funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
                          have hsl8 : (scalarToBytes i64 outE.data).length = 8 :=
                            scalarToBytes_length i64 _
                          have hscLen : (scalarToBytes i64 outE.data ++ [biByte]).length = 9 := by
                            rw [List.length_append, hsl8]; rfl
                          have hres :=
                            lkDecodeInv_alloc_ctor (m' := m6') (consumed := [nmP, tyP, bdP])
                            (objs := [nmP, tyP,
                              bdP]) (sc := scalarToBytes i64 outE.data ++ [biByte])
                            (tag := tagB) (cap := cap) w (by rw [hbag]; exact hrl) hnd (by
                              rw [hbag]; exact hrc)
                            (by dsimp only [tagB]; decide) (by simp [lkMaxCtorNumObjs]) (by
                              rw [hscLen]; decide)
                            hp_ne hp_ns hp_al
                            (by rw [List.length_cons, List.length_cons, List.length_singleton,
                              hscLen]; exact hal_le)
                            hnone (fun _ _ _ => rfl)
                            (fun c hc => by
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                              rcases hc with rfl | rfl | rfl
                              · exact lkDecodeDen_liveAt hd1.2
                              · exact lkDecodeDen_liveAt hd2.2
                              · exact lkDecodeDen_liveAt hd3.2)
                            (by
                              simp only [List.length_cons, List.length_nil, hscLen, array64,
                                sep_emp,
                                BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
                                show (16#64 : BitVec 64) + 8 = 24#64 by decide]
                              rw [show BitVec.ofNat 64 (8 + 3 * 8) = 32#64 by decide,
                                show BitVec.ofNat 64 (8 + 3 * 8 + 9) = 41#64 by decide,
                                show 8 + 3 * 8 + 9 = 41 by decide]
                              rw [univ_bytes_split_at (p + 32#64) _ 8 (by rw [hscLen]; decide) (by
                                rw [hscLen]; decide),
                                List.take_left' hsl8, List.drop_left' hsl8,
                                bytes_scalarToBytes_i64_eq, BitVec.add_assoc,
                                show (32#64 : BitVec 64) + 8#64 = 40#64 by decide, ← hbiCell,
                                  ← hdata_eq]
                              dsimp only [tagB, seedB]
                              exact (by framecalc using hm7))
                          sym => fsteps; tactic =>
                            exact finish_alloc_ctor hok hp_ne hres.2.1
                              ⟨hp_ne, nmP, tyP, bdP, hres.2.2.1, liveNameIn_mono hres.2.1 hd1.2,
                                liveExprIn_mono hres.2.1 hd2.2, liveExprIn_mono hres.2.1 hd3.2⟩
                              hres.2.2.2
                · intro J3 hJ3
                  by_cases hcmp3 : bdd.toNat < tdd.toNat
                  · have hgt : bdd.ult tdd = true := by
                      change decide _ = true; exact decide_eq_true hcmp3
                    have hbv : tdd = mdBv := by dsimp only [mdBv]; rw [ite_eq_left hcmp3]
                    sym => fsteps; tactic => exact ⟨hbv, rfl⟩
                  · have hgt : bdd.ult tdd = false := by
                      change decide _ = false; exact decide_eq_false hcmp3
                    have hbv : bdd = mdBv := by dsimp only [mdBv]; rw [ite_eq_right hcmp3]
                    sym => fsteps; tactic => exact ⟨hbv, rfl⟩
            · intro J2 hJ2
              by_cases hcmp2 : bbBv.toNat < (td >>> (44 : BitVec 64)).toNat
              · have hgt : bbBv.ult (td >>> (44 : BitVec 64)) = true := by
                  change decide _ = true; exact decide_eq_true hcmp2
                have hbv : td >>> (44 : BitVec 64) = bvrBv := by
                  dsimp only [bvrBv]; rw [ite_eq_left hcmp2]
                sym => fsteps; tactic => exact ⟨hbv, rfl⟩
              · have hgt : bbBv.ult (td >>> (44 : BitVec 64)) = false := by
                  change decide _ = false; exact decide_eq_false hcmp2
                have hbv : bbBv = bvrBv := by dsimp only [bvrBv]; rw [ite_eq_right hcmp2]
                sym => fsteps; tactic => exact ⟨hbv, rfl⟩
          · intro J1 hJ1
            by_cases hcmp1 : 0 < (bd >>> (44 : BitVec 64)).toNat
            · have hgt : (0#64 : BitVec 64).ult (bd >>> (44 : BitVec 64)) = true := by
                change decide _ = true; exact decide_eq_true hcmp1
              have hbv : (bd >>> (44 : BitVec 64)) - 1#64 = bbBv := by
                dsimp only [bbBv]; rw [ite_eq_left hcmp1]
              sym => fsteps; tactic => exact ⟨hbv, rfl⟩
            · have hgt : (0#64 : BitVec 64).ult (bd >>> (44 : BitVec 64)) = false := by
                change decide _ = false; exact decide_eq_false hcmp1
              have hbv : 0#64 = bbBv := by dsimp only [bbBv]; rw [ite_eq_right hcmp1]
              sym => fsteps; tactic => exact ⟨hbv, rfl⟩)

theorem lk_expr_mk_lam_obj_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkCtor3U32ObjSpec lkDecodeModel (fun a b c bi out =>
        ∃ nm ty bd, a = .name nm ∧ b = .expr ty ∧ c = .expr bd ∧
          out = .expr (.lam nm ty bd (univDecBinderInfo (bi.toNat % 4)))) xs m Q X →
      Func.wp Γ lk_expr_mk_lam.body xs m Q X :=
  fun _ _ _ _ h => lk_expr_mk_binder_obj_aux hDec hAlloc hSet hSetU8 hSetU64 hED hMix32
    hMkData false h

theorem lk_expr_mk_forall_obj_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkCtor3U32ObjSpec lkDecodeModel (fun a b c bi out =>
        ∃ nm ty bd, a = .name nm ∧ b = .expr ty ∧ c = .expr bd ∧
          out = .expr (.forallE nm ty bd (univDecBinderInfo (bi.toNat % 4)))) xs m Q X →
      Func.wp Γ lk_expr_mk_forall.body xs m Q X :=
  fun _ _ _ _ h => lk_expr_mk_binder_obj_aux hDec hAlloc hSet hSetU8 hSetU64 hED hMix32 hMkData true
    h

theorem lk_expr_mk_let_obj_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkCtor4U32ObjSpec lkDecodeModel (fun a b c d nd out =>
        ∃ nm ty val bd, a = .name nm ∧ b = .expr ty ∧ c = .expr val ∧ d = .expr bd ∧
          out = .expr (.letE nm ty val bd (nd ≠ 0#32))) xs m Q X →
      Func.wp Γ lk_expr_mk_let.body xs m Q X := by
  dsimp [lk_expr_mk_let]
  rintro ⟨rt, nmP, tyP, valP, bdP, nondep, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, _, _, _, R, ⟨nm, tyM, valM, bdM, rfl, rfl, rfl, rfl, rfl⟩,
     hd1, hd2, hd3, hd4, hm, hoom, hok⟩
  obtain ⟨tHdr, Ft, hmT⟩ := lkDecodeInv_exprObjDataAt hm hd2.2
  obtain ⟨vHdr, Fv, hmV⟩ := lkDecodeInv_exprObjDataAt hm hd3.2
  obtain ⟨bHdr, Fb, hmB⟩ := lkDecodeInv_exprObjDataAt hm hd4.2
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  let td := tyM.data; let vd := valM.data; let bd := bdM.data
  let ndBv : BitVec 32 := if nondep != 0#32 then 1#32 else 0#32
  let seedBv : BitVec 32 := if nondep != 0#32 then 41#32 else 37#32
  let bbBv : BitVec 64 :=
    if 0 < (bd >>> (44 : BitVec 64)).toNat then (bd >>> (44 : BitVec 64)) - 1#64 else 0#64
  let m1Bv : BitVec 64 := if (vd >>> (44 : BitVec 64)).toNat < (td >>> (44 : BitVec 64)).toNat
    then td >>> (44 : BitVec 64) else vd >>> (44 : BitVec 64)
  let bvrBv : BitVec 64 := if bbBv.toNat < m1Bv.toNat then m1Bv else bbBv
  let tdd : BitVec 32 := ((td >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let vdd : BitVec 32 := ((vd >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let bdd : BitVec 32 := ((bd >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let d1Bv : BitVec 32 := if vdd.toNat < tdd.toNat then tdd else vdd
  let mdBv : BitVec 32 := if bdd.toNat < d1Bv.toNat then d1Bv else bdd
  have hbvr_tn : bvrBv.toNat =
      Nat.max (Nat.max (lkDataLooseBVarRange td) (lkDataLooseBVarRange vd))
        (lkDataLooseBVarRange bd - 1) := by
    dsimp only [bvrBv, m1Bv, bbBv]; rw [bv64_max_toNat, bv64_max_toNat, bv64_pred_toNat]; rfl
  have hdp_tn : (mdBv + 1#32).toNat =
      Nat.max (Nat.max (lkDataApproxDepth td) (lkDataApproxDepth vd))
        (lkDataApproxDepth bd) + 1 := by
    have hlt1 := bv64_depth_lt_256 td; have hlt2 := bv64_depth_lt_256 vd
    have hlt3 := bv64_depth_lt_256 bd
    have hm_tn : mdBv.toNat =
        Nat.max (Nat.max (lkDataApproxDepth td) (lkDataApproxDepth vd)) (lkDataApproxDepth bd) := by
      dsimp only [mdBv, d1Bv, tdd, vdd, bdd]
      rw [bv32_max_toNat, bv32_max_toNat, bv64_depth_sw32_toNat, bv64_depth_sw32_toNat,
        bv64_depth_sw32_toNat]
    rw [BitVec.toNat_add, hm_tn, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by simp only [Nat.max_def]; split <;> (try split) <;> omega)]
  unfold Func.wp lk_expr_mk_let_body
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨tHdr, td, Ft, hmT, ?_⟩
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨vHdr, vd, Fv, hmV, ?_⟩
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨bHdr, bd, Fb, hmB, ?_⟩
  refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
    (fun v m0 => v = ndBv ∧ m = m0) ?_ ?_
  · rintro _J0 vnd _ ⟨rfl, rfl⟩
    refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
      (fun v m0 => v = seedBv ∧ m = m0) ?_ ?_
    · rintro _Js vseed _ ⟨rfl, rfl⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                (fun v m0 => v = bbBv ∧ m = m0) ?_ ?_
              · rintro _J1 vbb _ ⟨rfl, rfl⟩
                refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                  (fun v m0 => v = m1Bv ∧ m = m0) ?_ ?_
                · rintro _J2 vm1 _ ⟨rfl, rfl⟩
                  refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                    (fun v m0 => v = bvrBv ∧ m = m0) ?_ ?_
                  · rintro _J3 vbvr _ ⟨rfl, rfl⟩
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                        (fun v m0 => v = d1Bv ∧ m = m0) ?_ ?_
                      · rintro _J4 vd1 _ ⟨rfl, rfl⟩
                        refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                          (fun v m0 => v = mdBv ∧ m = m0) ?_ ?_
                        · rintro _J5 vmd _ ⟨rfl, rfl⟩
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hMkData
                            dsimp only [vals, Arg.val, lkExprMkDataSpec]
                            apply wp_call_of_spec; apply hAlloc
                            dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
                            rw [ite_eq_right (by
                              unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize
                              decide)]
                            refine ⟨w.regs, w.live, w.rm,
                              lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
                              lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
                              by have hcomb : (w.mem ⋆ R) m :=
                                sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
                                 dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
                              fun p m1' hres => ?_⟩
                            rcases hres with ⟨rfl, _, hm1⟩ |
                              ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone,
                                hm1⟩
                            · sym => fsteps_nogrp; ftactic =>
                                refine lkDecObj_4_wp hDec ?_ hoom
                                have hm1' : (w.mem ⋆ R) m1' := by
                                  dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
                                exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
                            · have hcap56 : 56 ≤ cap := hal_le
                              obtain ⟨wd, b8, hm2⟩ :=
                                lkCtorRegion_split9 (p := p) (off := 40) (cap := cap)
                                (by omega) (by omega) (by framecalc using hm1 : (region (p + 40#64)
                                  (cap - 40) ⋆ _) m1')
                              simp only [show (4 : BitVec 32).toNat = 4 from rfl, List.replicate,
                                array64, sep_emp, BitVec.add_assoc,
                                show (8#64 : BitVec 64) + 8 = 16#64 by decide,
                                show (16#64 : BitVec 64) + 8 = 24#64 by decide,
                                show (24#64 : BitVec 64) + 8 = 32#64 by decide] at hm2
                              sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; apply hSet
                                dsimp only [vals, Arg.val, lkCtorSetSpec]
                                refine ⟨1#64, _, by rw [add_off0]; framecalc using hm2,
                                  fun m2' hm3 => ?_⟩
                                rw [add_off0] at hm3
                                apply wp_call_of_spec; apply hSet
                                dsimp only [vals, Arg.val, lkCtorSetSpec]
                                refine ⟨1#64, _, by rw [add_off1]; framecalc using hm3,
                                  fun m3' hm4 => ?_⟩
                                rw [add_off1] at hm4
                                apply wp_call_of_spec; apply hSet
                                dsimp only [vals, Arg.val, lkCtorSetSpec]
                                refine ⟨1#64, _, by rw [add_off2]; framecalc using hm4,
                                  fun m4' hm5 => ?_⟩
                                rw [add_off2] at hm5
                                apply wp_call_of_spec; apply hSet
                                dsimp only [vals, Arg.val, lkCtorSetSpec]
                                refine ⟨1#64, _, by rw [add_off3]; framecalc using hm5,
                                  fun m5' hm6 => ?_⟩
                                rw [add_off3] at hm6
                                apply wp_call_of_spec; apply hSetU64
                                dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                                refine ⟨wd, _,
                                  by rw [add_sc]; change (cell64 (p + 40#64) wd ⋆ _) m5'
                                     framecalc using hm6,
                                  fun m6' hm7 => ?_⟩
                                rw [add_sc] at hm7; change (cell64 (p + 40#64) _ ⋆ _) m6' at hm7
                                apply wp_call_of_spec; apply hSetU8
                                dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                                refine ⟨b8, _,
                                  by rw [add_sc]; change (cell (t := i8) (p + 48#64) b8 ⋆ _) m6'
                                     framecalc using hm7,
                                  fun m7' hm8 => ?_⟩
                                rw [add_sc] at hm8
                                change (cell (t := i8) (p + 48#64) _ ⋆ _) m7' at hm8
                                have hdata_eq :
                                    lkExprMkDataFlags
                                      (lkMixHash32 (lkMixHash32 (lkMixHash32 seedBv
                                        (td.setWidth 32))
                                        (vd.setWidth 32)) (bd.setWidth 32))
                                      bvrBv.toNat (mdBv + 1#32).toNat
                                      (((td ||| vd ||| bd) >>> (40 : BitVec 64)
                                        &&& 15#64).setWidth 32) =
                                    (LkExpr.letE nm tyM valM bdM (nondep ≠ 0#32)).data := by
                                  rw [hbvr_tn, hdp_tn]
                                  exact lkExprLetData_eq nm tyM valM bdM nondep
                                let ndByte : UInt8 := if decide (nondep ≠ 0#32) then 1 else 0
                                have hndCell : cell (t := i8) (p + 48#64) (ndBv.setWidth 8) =
                                    bytes (p + 48#64) [ndByte] := by
                                  rw [univ_bytes_singleton_eq_cell]; congr 1
                                  by_cases h : nondep = 0#32 <;> simp [ndBv, ndByte, h]
                                have hbag : bagAdd (bagOfPtrList [nmP, tyP, valP, bdP]) rest =
                                    bagAdd (bagSingle nmP) (bagAdd (bagSingle tyP)
                                      (bagAdd (bagSingle valP) (bagAdd (bagSingle bdP) rest))) := by
                                  funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
                                have hsl8 : (scalarToBytes i64
                                    (LkExpr.letE nm tyM valM bdM
                                      (nondep ≠ 0#32)).data).length = 8 :=
                                  scalarToBytes_length i64 _
                                have hscLen : (scalarToBytes i64
                                    (LkExpr.letE nm tyM valM bdM
                                      (nondep ≠ 0#32)).data ++ [ndByte]).length = 9 := by
                                  rw [List.length_append, hsl8]; rfl
                                have hres :=
                                  lkDecodeInv_alloc_ctor (m' := m7') (consumed := [nmP, tyP, valP,
                                  bdP])
                                  (objs := [nmP, tyP, valP, bdP])
                                  (sc := scalarToBytes i64 (LkExpr.letE nm tyM valM bdM
                                    (nondep ≠ 0#32)).data ++ [ndByte])
                                  (tag := 8) (cap := cap) w (by rw [hbag]; exact hrl) hnd
                                  (by rw [hbag]; exact hrc) (by decide) (by simp [lkMaxCtorNumObjs])
                                    (by rw [hscLen]; decide)
                                  hp_ne hp_ns hp_al
                                  (by rw [List.length_cons, List.length_cons, List.length_cons,
                                        List.length_singleton, hscLen]; exact hal_le)
                                  hnone (fun _ _ _ => rfl)
                                  (fun c hc => by
                                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                                    rcases hc with rfl | rfl | rfl | rfl
                                    · exact lkDecodeDen_liveAt hd1.2
                                    · exact lkDecodeDen_liveAt hd2.2
                                    · exact lkDecodeDen_liveAt hd3.2
                                    · exact lkDecodeDen_liveAt hd4.2)
                                  (by
                                    simp only [List.length_cons, List.length_nil, hscLen, array64,
                                      sep_emp,
                                      BitVec.add_assoc,
                                        show (8#64 : BitVec 64) + 8 = 16#64 by decide,
                                      show (16#64 : BitVec 64) + 8 = 24#64 by decide,
                                      show (24#64 : BitVec 64) + 8 = 32#64 by decide]
                                    rw [show BitVec.ofNat 64 (8 + 4 * 8) = 40#64 by decide,
                                      show BitVec.ofNat 64 (8 + 4 * 8 + 9) = 49#64 by decide,
                                      show 8 + 4 * 8 + 9 = 49 by decide]
                                    rw [univ_bytes_split_at (p + 40#64) _ 8 (by rw [hscLen]; decide)
                                      (by rw [hscLen]; decide),
                                      List.take_left' hsl8, List.drop_left' hsl8,
                                      bytes_scalarToBytes_i64_eq, BitVec.add_assoc,
                                      show (40#64 : BitVec 64) + 8#64 = 48#64 by decide, ← hndCell,
                                        ← hdata_eq]
                                    exact (by framecalc using hm8))
                                sym => fsteps; tactic =>
                                  exact finish_alloc_ctor hok hp_ne hres.2.1
                                    ⟨hp_ne, nmP, tyP, valP, bdP, hres.2.2.1,
                                      liveNameIn_mono hres.2.1 hd1.2,
                                        liveExprIn_mono hres.2.1 hd2.2,
                                      liveExprIn_mono hres.2.1 hd3.2,
                                        liveExprIn_mono hres.2.1 hd4.2⟩
                                    hres.2.2.2
                        · intro J5 hJ5; by_cases hcmp : bdd.toNat < d1Bv.toNat
                          · have hgt : bdd.ult d1Bv = true := by
                              change decide _ = true; exact decide_eq_true hcmp
                            have hbv : d1Bv = mdBv := by dsimp only [mdBv]; rw [ite_eq_left hcmp]
                            sym => fsteps; tactic => exact ⟨hbv, rfl⟩
                          · have hgt : bdd.ult d1Bv = false := by
                              change decide _ = false; exact decide_eq_false hcmp
                            have hbv : bdd = mdBv := by dsimp only [mdBv]; rw [ite_eq_right hcmp]
                            sym => fsteps; tactic => exact ⟨hbv, rfl⟩
                      · intro J4 hJ4; by_cases hcmp : vdd.toNat < tdd.toNat
                        · have hgt : vdd.ult tdd = true := by
                            change decide _ = true; exact decide_eq_true hcmp
                          have hbv : tdd = d1Bv := by dsimp only [d1Bv]; rw [ite_eq_left hcmp]
                          sym => fsteps; tactic => exact ⟨hbv, rfl⟩
                        · have hgt : vdd.ult tdd = false := by
                            change decide _ = false; exact decide_eq_false hcmp
                          have hbv : vdd = d1Bv := by dsimp only [d1Bv]; rw [ite_eq_right hcmp]
                          sym => fsteps; tactic => exact ⟨hbv, rfl⟩
                  · intro J3 hJ3; by_cases hcmp : bbBv.toNat < m1Bv.toNat
                    · have hgt : bbBv.ult m1Bv = true := by
                        change decide _ = true; exact decide_eq_true hcmp
                      have hbv : m1Bv = bvrBv := by dsimp only [bvrBv]; rw [ite_eq_left hcmp]
                      sym => fsteps; tactic => exact ⟨hbv, rfl⟩
                    · have hgt : bbBv.ult m1Bv = false := by
                        change decide _ = false; exact decide_eq_false hcmp
                      have hbv : bbBv = bvrBv := by dsimp only [bvrBv]; rw [ite_eq_right hcmp]
                      sym => fsteps; tactic => exact ⟨hbv, rfl⟩
                · intro J2 hJ2
                  by_cases hcmp : (vd >>> (44 : BitVec 64)).toNat < (td >>> (44 : BitVec 64)).toNat
                  · have hgt : (vd >>> (44 : BitVec 64)).ult (td >>> (44 : BitVec 64)) = true := by
                      change decide _ = true; exact decide_eq_true hcmp
                    have hbv : td >>> (44 : BitVec 64) = m1Bv := by
                      dsimp only [m1Bv]; rw [ite_eq_left hcmp]
                    sym => fsteps; tactic => exact ⟨hbv, rfl⟩
                  · have hgt : (vd >>> (44 : BitVec 64)).ult (td >>> (44 : BitVec 64)) = false := by
                      change decide _ = false; exact decide_eq_false hcmp
                    have hbv : vd >>> (44 : BitVec 64) = m1Bv := by
                      dsimp only [m1Bv]; rw [ite_eq_right hcmp]
                    sym => fsteps; tactic => exact ⟨hbv, rfl⟩
              · intro J1 hJ1; by_cases hcmp : 0 < (bd >>> (44 : BitVec 64)).toNat
                · have hgt : (0#64 : BitVec 64).ult (bd >>> (44 : BitVec 64)) = true := by
                    change decide _ = true; exact decide_eq_true hcmp
                  have hbv : (bd >>> (44 : BitVec 64)) - 1#64 = bbBv := by
                    dsimp only [bbBv]; rw [ite_eq_left hcmp]
                  sym => fsteps; tactic => exact ⟨hbv, rfl⟩
                · have hgt : (0#64 : BitVec 64).ult (bd >>> (44 : BitVec 64)) = false := by
                    change decide _ = false; exact decide_eq_false hcmp
                  have hbv : 0#64 = bbBv := by dsimp only [bbBv]; rw [ite_eq_right hcmp]
                  sym => fsteps; tactic => exact ⟨hbv, rfl⟩
    · intro Js hJs; by_cases hc : nondep = 0#32
      · subst hc; sym => fsteps; tactic => exact ⟨rfl, rfl⟩
      · have hne : (nondep != 0#32) = true := bne_iff_ne.mpr hc
        have hnd1 : ndBv = 1#32 := by simp [ndBv, hne]
        sym => fsteps; tactic => exact ⟨by dsimp only [seedBv]; simp [hne], rfl⟩
  · intro J0 hJ0; by_cases hc : nondep = 0#32
    · subst hc; sym => fsteps; tactic => exact ⟨rfl, rfl⟩
    · have hne : (nondep != 0#32) = true := bne_iff_ne.mpr hc
      sym => fsteps; tactic => exact ⟨by dsimp only [ndBv]; simp [hne], rfl⟩

theorem lk_expr_mk_lit_obj_wp (Γ : Env)
    (hLH : Γ.Has "lk_lit_hash" lkLitHashSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor1ObjSpec lkDecodeModel (fun a b =>
        ∃ l, a = .lit l ∧ b = .expr (.lit l)) xs m Q X →
      Func.wp Γ lk_expr_mk_lit.body xs m Q X := by
  dsimp [lk_expr_mk_lit]
  rintro ⟨rt, lP, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, _, _, R, ⟨lM, rfl, rfl⟩, hd1, hm, hoom, hok⟩
  have hLHAt := lkDecodeInv_litHashAt hm hd1.2
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_expr_mk_lit_body
  apply wp_call_of_spec; apply hLH; dsimp only [vals, Arg.val, lkLitHashSpec]
  refine ⟨lM.hash, hLHAt, ?_⟩
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
    rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
    refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
      by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
         dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
      fun p m1' hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
    · sym => fsteps_nogrp; ftactic =>
        refine lkDecObj_1_wp hDec ?_ hoom
        have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
        exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
    · have hcap24 : 24 ≤ cap := hal_le
      obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 16) (cap := cap)
        (by omega) (by omega) (by framecalc using hm1 : (region (p + 16#64) (cap - 16) ⋆ _) m1')
      simp only [show (1 : BitVec 32).toNat = 1 from rfl, List.replicate, array64, sep_emp] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [add_off0]; framecalc using hm2, fun m2' hm3 => ?_⟩
        rw [add_off0] at hm3
        apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
        refine ⟨wd, _, by rw [add_sc]; change (cell64 (p + 16#64) wd ⋆ _) m2'; framecalc using hm3,
          fun m3' hm4 => ?_⟩
        rw [add_sc] at hm4; change (cell64 (p + 16#64) _ ⋆ _) m3' at hm4
        have hbag : bagAdd (bagOfPtrList [lP]) rest = bagAdd (bagSingle lP) rest := by
          funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
        have hscLen : (scalarToBytes i64 (LkExpr.lit lM).data).length = 8 :=
          scalarToBytes_length i64 _
        have hres := lkDecodeInv_alloc_ctor (m' := m3') (consumed := [lP]) (objs := [lP])
          (sc := scalarToBytes i64 (LkExpr.lit lM).data) (tag := 9) (cap := cap) w
          (by rw [hbag]; exact hrl) hnd (by rw [hbag]; exact hrc) (by decide)
            (by simp [lkMaxCtorNumObjs])
          (by rw [hscLen]; decide) hp_ne hp_ns hp_al
          (by rw [List.length_singleton, hscLen]; exact hal_le)
          hnone (fun _ _ _ => rfl)
          (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hd1.2)
          (by
            simp only [List.length_singleton, hscLen, array64, sep_emp, bytes_scalarToBytes_i64_eq]
            rw [show BitVec.ofNat 64 (8 + 1 * 8) = 16#64 by decide,
              show BitVec.ofNat 64 (8 + 1 * 8 + 8) = 24#64 by decide,
                show 8 + 1 * 8 + 8 = 24 by decide]
            dsimp only [LkExpr.data, lkExprMkData, lkExprFlagsWord]; framecalc using hm4)
        sym => fsteps; tactic =>
          exact finish_alloc_ctor hok hp_ne hres.2.1
            ⟨hp_ne, lP, hres.2.2.1, liveLitIn_mono hres.2.1 hd1.2⟩ hres.2.2.2

theorem lk_expr_mk_mdata_obj_wp (Γ : Env)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor2ObjSpec lkDecodeModel (fun a b c =>
        ∃ e, a = .mdataNil ∧ b = .expr e ∧ c = .expr (.mdata [] e)) xs m Q X →
      Func.wp Γ lk_expr_mk_mdata.body xs m Q X := by
  dsimp [lk_expr_mk_mdata]
  rintro ⟨rt, mdP, eP, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, _, R, ⟨eM, rfl, rfl, rfl⟩, hd1, hd2, hm, hoom, hok⟩
  have hmd1 : mdP = 1#64 := hd1.2
  obtain ⟨eHdr, Fe, hmE⟩ := lkDecodeInv_exprObjDataAt hm hd2.2
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_expr_mk_mdata_body
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨eHdr, eM.data, Fe, hmE, ?_⟩
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
      have hdata_eq :
          lkExprMkDataFlags (lkMixHash32 19#32 (eM.data.setWidth 32))
            (eM.data >>> (44 : BitVec 64)).toNat
            ((((eM.data >>> (32 : BitVec 64)) &&& 255#64).setWidth 32) + 1#32).toNat
            (((eM.data >>> (40 : BitVec 64)) &&& 15#64).setWidth 32) =
          (LkExpr.mdata [] eM).data := by
        have hdlt := bv64_depth_lt_256 eM.data
        have hdp : ((((eM.data >>> (32 : BitVec 64)) &&& 255#64).setWidth 32) + 1#32).toNat =
            lkDataApproxDepth eM.data + 1 := by
          rw [BitVec.toNat_add, bv64_depth_sw32_toNat eM.data,
            show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        rw [hdp]; exact lkExprMDataData_eq [] eM
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
      rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
      refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
        by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
           dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
        fun p m1' hres => ?_⟩
      rcases hres with ⟨rfl, _, hm1⟩ |
        ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
      · sym => fsteps_nogrp; ftactic =>
          refine lkDecObj_2_wp hDec ?_ hoom
          have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
          exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
      · have hcap32 : 32 ≤ cap := hal_le
        obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24) (cap := cap)
          (by omega) (by omega) (by framecalc using hm1 : (region (p + 24#64) (cap - 24) ⋆ _) m1')
        simp only [show (2 : BitVec 32).toNat = 2 from rfl, List.replicate, array64, sep_emp,
          BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm2
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [add_off0]; framecalc using hm2, fun m2' hm3 => ?_⟩
          rw [add_off0] at hm3
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [add_off1]; framecalc using hm3, fun m3' hm4 => ?_⟩
          rw [add_off1] at hm4
          apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
          refine ⟨wd, _,
            by rw [add_sc]; change (cell64 (p + 24#64) wd ⋆ _) m3'; framecalc using hm4,
            fun m4' hm5 => ?_⟩
          rw [add_sc] at hm5
          change (cell64 (p + 24#64) (lkExprMkDataFlags
            (lkMixHash32 19#32 (eM.data.setWidth 32))
            (eM.data >>> (44 : BitVec 64)).toNat
            ((((eM.data >>> (32 : BitVec 64)) &&& 255#64).setWidth 32) + 1#32).toNat
            (((eM.data >>> (40 : BitVec 64)) &&& 15#64).setWidth 32)) ⋆ _) m4' at hm5
          rw [hdata_eq] at hm5
          have hbag : bagAdd (bagOfPtrList [mdP, eP]) rest =
              bagAdd (bagSingle mdP) (bagAdd (bagSingle eP) rest) := by
            funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
          have hscLen : (scalarToBytes i64 (LkExpr.mdata [] eM).data).length = 8 :=
            scalarToBytes_length i64 _
          have hres :=
            lkDecodeInv_alloc_ctor (m' := m4') (consumed := [mdP, eP]) (objs := [mdP, eP])
            (sc := scalarToBytes i64 (LkExpr.mdata [] eM).data) (tag := 10) (cap := cap) w
            (by rw [hbag]; exact hrl) hnd (by rw [hbag]; exact hrc) (by decide)
              (by simp [lkMaxCtorNumObjs])
            (by rw [hscLen]; decide) hp_ne hp_ns hp_al
            (by rw [List.length_cons, List.length_singleton, hscLen]; exact hal_le) hnone
            (fun _ _ _ => rfl)
            (fun c hc => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl
              · exact lkDecodeDen_liveAt hd1.2
              · exact lkDecodeDen_liveAt hd2.2)
            (by
              simp only [List.length_cons, List.length_nil, hscLen, array64, sep_emp,
                BitVec.add_assoc,
                show (8#64 : BitVec 64) + 8 = 16#64 by decide, bytes_scalarToBytes_i64_eq]
              rw [show BitVec.ofNat 64 (8 + 2 * 8) = 24#64 by decide,
                show BitVec.ofNat 64 (8 + 2 * 8 + 8) = 32#64 by decide,
                  show 8 + 2 * 8 + 8 = 32 by decide]
              exact (by framecalc using hm5))
          sym => fsteps; tactic =>
            exact finish_alloc_ctor hok hp_ne hres.2.1
              ⟨hp_ne, mdP, eP, hres.2.2.1, hmd1, liveExprIn_mono hres.2.1 hd2.2⟩ hres.2.2.2

theorem lk_expr_mk_proj_obj_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkCtor3ObjSpec lkDecodeModel (fun a b c out =>
        ∃ sn idx e, a = .name sn ∧ b = .nat idx ∧ c = .expr e ∧ out = .expr (.proj sn idx e))
      xs m Q X → Func.wp Γ lk_expr_mk_proj.body xs m Q X := by
  dsimp [lk_expr_mk_proj]
  rintro ⟨rt, snP, idxP, eP, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, _, _, R, ⟨sn, idx, eM, rfl, rfl, rfl, rfl⟩, hd1, hd2, hd3, hm, hoom, hok⟩
  have hSnAt := lkDecodeInv_nameHashAt hm hd1.2
  have hIdxAt := lkDecodeInv_natModU64At hm hd2.2
  obtain ⟨eHdr, Fe, hmE⟩ := lkDecodeInv_exprObjDataAt hm hd3.2
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_expr_mk_proj_body
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨eHdr, eM.data, Fe, hmE, ?_⟩
  refine wp_join_state1 (t := i64) (α := Unit) (fun _ => BitVec.ofNat 64 idx)
    (fun _ m0 => m = m0) ?_ ?_
  · rintro _ _ _ rfl
    apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
    refine lkNameHashSpec_of_at hSnAt ?_
    apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
    apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
        have hdata_eq :
            lkExprMkDataFlags
              (lkMixHash32 ((lkMixHash 23#64 (lkMixHash sn.hash (BitVec.ofNat 64 idx))).setWidth 32)
                (eM.data.setWidth 32))
              (eM.data >>> (44 : BitVec 64)).toNat
              ((((eM.data >>> (32 : BitVec 64)) &&& 255#64).setWidth 32) + 1#32).toNat
              (((eM.data >>> (40 : BitVec 64)) &&& 15#64).setWidth 32) =
            (LkExpr.proj sn idx eM).data := by
          have hdlt := bv64_depth_lt_256 eM.data
          have hdp : ((((eM.data >>> (32 : BitVec 64)) &&& 255#64).setWidth 32) + 1#32).toNat =
              lkDataApproxDepth eM.data + 1 := by
            rw [BitVec.toNat_add, bv64_depth_sw32_toNat eM.data,
              show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
          rw [hdp]; exact lkExprProjData_eq sn idx eM
        apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
        rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
        refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
          by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
             dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
          fun p m1' hres => ?_⟩
        rcases hres with ⟨rfl, _, hm1⟩ |
          ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
        · sym => fsteps_nogrp; ftactic =>
            refine lkDecObj_3_wp hDec ?_ hoom
            have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
            exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
        · have hcap40 : 40 ≤ cap := hal_le
          obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 32) (cap := cap)
            (by omega) (by omega) (by framecalc using hm1 : (region (p + 32#64) (cap - 32) ⋆ _) m1')
          simp only [show (3 : BitVec 32).toNat = 3 from rfl, List.replicate, array64, sep_emp,
            BitVec.add_assoc,
            show (8#64 : BitVec 64) + 8 = 16#64 by decide,
            show (16#64 : BitVec 64) + 8 = 24#64 by decide] at hm2
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, _, by rw [add_off0]; framecalc using hm2, fun m2' hm3 => ?_⟩
            rw [add_off0] at hm3
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, _, by rw [add_off1]; framecalc using hm3, fun m3' hm4 => ?_⟩
            rw [add_off1] at hm4
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, _, by rw [add_off2]; framecalc using hm4, fun m4' hm5 => ?_⟩
            rw [add_off2] at hm5
            apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
            refine ⟨wd, _,
              by rw [add_sc]; change (cell64 (p + 32#64) wd ⋆ _) m4'; framecalc using hm5,
              fun m5' hm6 => ?_⟩
            rw [add_sc] at hm6
            change (cell64 (p + 32#64) (lkExprMkDataFlags
              (lkMixHash32 ((lkMixHash 23#64 (lkMixHash sn.hash (BitVec.ofNat 64 idx))).setWidth 32)
                (eM.data.setWidth 32))
              (eM.data >>> (44 : BitVec 64)).toNat
              ((((eM.data >>> (32 : BitVec 64)) &&& 255#64).setWidth 32) + 1#32).toNat
              (((eM.data >>> (40 : BitVec 64)) &&& 15#64).setWidth 32)) ⋆ _) m5' at hm6
            rw [hdata_eq] at hm6
            have hbag : bagAdd (bagOfPtrList [snP, idxP, eP]) rest =
                bagAdd (bagSingle snP) (bagAdd (bagSingle idxP) (bagAdd (bagSingle eP) rest)) := by
              funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
            have hscLen : (scalarToBytes i64 (LkExpr.proj sn idx eM).data).length = 8 :=
              scalarToBytes_length i64 _
            have hres := lkDecodeInv_alloc_ctor (m' := m5') (consumed := [snP, idxP, eP])
              (objs := [snP, idxP, eP]) (sc := scalarToBytes i64 (LkExpr.proj sn idx eM).data)
              (tag := 11) (cap := cap) w (by rw [hbag]; exact hrl) hnd (by rw [hbag]; exact hrc)
              (by decide) (by simp [lkMaxCtorNumObjs]) (by rw [hscLen]; decide) hp_ne hp_ns hp_al
              (by rw [List.length_cons, List.length_cons, List.length_singleton,
                hscLen]; exact hal_le)
              hnone (fun _ _ _ => rfl)
              (fun c hc => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl | rfl
                · exact lkDecodeDen_liveAt hd1.2
                · exact lkDecodeDen_liveAt hd2.2
                · exact lkDecodeDen_liveAt hd3.2)
              (by
                simp only [List.length_cons, List.length_nil, hscLen, array64, sep_emp,
                  BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
                  show (16#64 : BitVec 64) + 8 = 24#64 by decide, bytes_scalarToBytes_i64_eq]
                rw [show BitVec.ofNat 64 (8 + 3 * 8) = 32#64 by decide,
                  show BitVec.ofNat 64 (8 + 3 * 8 + 8) = 40#64 by decide,
                    show 8 + 3 * 8 + 8 = 40 by decide]
                exact (by framecalc using hm6))
            sym => fsteps; tactic =>
              exact finish_alloc_ctor hok hp_ne hres.2.1
                ⟨hp_ne, snP, idxP, eP, hres.2.2.1, liveNameIn_mono hres.2.1 hd1.2,
                  liveNatIn_mono hres.2.1 hd2.2, liveExprIn_mono hres.2.1 hd3.2⟩ hres.2.2.2
  · intro Jidx hJidx
    dsimp only [lkNatModU64At] at hIdxAt
    by_cases hsc : isTaggedScalar idxP = true
    · rw [ite_eq_left hsc] at hIdxAt
      have hand := (isTaggedScalar_iff_and1_ne idxP).mp hsc
      sym => fsteps; tactic => change Jidx (lkUnbox idxP, ()) m; rw [← hIdxAt]; exact hJidx () m rfl
    · rw [ite_eq_right hsc] at hIdxAt
      have hand := (isTaggedScalar_false_iff_and1_eq idxP).mp (Bool.eq_false_iff.mpr hsc)
      rcases hIdxAt with ⟨mpSize, mpD, Fidx, hbr⟩
      by_cases hsz0 : mpSize = 0#32
      · rw [ite_eq_left hsz0] at hbr; subst hsz0
        have hmSz := hbr.1; have h0 := hbr.2
        sym => fsteps; tactic => change Jidx (0#64, ()) m; rw [← h0]; exact hJidx () m rfl
      · rw [ite_eq_right hsz0] at hbr
        sym => fsteps; tactic => exact hJidx () m rfl

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lk_list_cons_obj_wp
#assert_std3 lk_name_mk_str_obj_wp
#assert_std3 lk_name_mk_num_obj_wp
#assert_std3 lk_level_mk_succ_obj_wp
#assert_std3 lk_level_mk_max_raw_obj_wp
#assert_std3 lk_level_mk_imax_raw_obj_wp
#assert_std3 lk_level_mk_param_obj_wp
#assert_std3 lk_lit_mk_nat_obj_wp
#assert_std3 lk_lit_mk_str_obj_wp
#assert_std3 lk_expr_mk_bvar_obj_wp
#assert_std3 lk_expr_mk_sort_obj_wp
#assert_std3 lk_expr_mk_const_obj_wp
#assert_std3 lk_expr_mk_app_obj_wp
#assert_std3 lk_expr_mk_lam_obj_wp
#assert_std3 lk_expr_mk_forall_obj_wp
#assert_std3 lk_expr_mk_let_obj_wp
#assert_std3 lk_expr_mk_lit_obj_wp
#assert_std3 lk_expr_mk_mdata_obj_wp
#assert_std3 lk_expr_mk_proj_obj_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpCore
