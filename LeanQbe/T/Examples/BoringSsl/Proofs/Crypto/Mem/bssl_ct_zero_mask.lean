/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional & DOIT CT Proofs for `bssl_ct_zero_mask`

Proves `bssl_ct_zero_mask_wp` against `Spec.Crypto.Mem.bsslCtZeroMaskSpec`, plus
`bssl_ct_zero_mask_ct` (`Func.IsCTRo`) and `bssl_ct_zero_mask_nonvacuous`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- `bssl_ct_zero_mask(buf, n, keep)` zeroes `buf` iff `keep = 0`, preserving `buf` iff `keep ≠ 0`,
branchlessly. -/
public theorem bssl_ct_zero_mask_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslCtZeroMaskSpec a m Q X → Func.wpRoInd ro Γ Ψ bssl_ct_zero_mask_body a m Q X := by
  rintro ⟨bufPtr, n, keep, ⟨⟩⟩ m Q X ⟨buf, R, hlen, hm, hQ⟩
  have hfit : buf.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt n.isLt
  unfold Func.wpRoInd bssl_ct_zero_mask_body
  let maskF : UInt8 → UInt8 := fun b => if keep = 0#64 then 0 else b
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
    i.toNat ≤ n.toNat ∧ ((buf.take i.toNat).map maskF ++ buf.drop i.toNat).length = n.toNat ∧
    (Eq (((buf.take i.toNat).map maskF ++ buf.drop i.toNat).At bufPtr) ⋆ R) m'
  sym =>
    fsteps_nogrp; ftactic =>
      refine wpRoInd_loop_inv Inv (fun (i, ()) _ => n.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) m' hInv ih => ?_)
    · fsteps; tactic =>
        simp only [show (0 : BitVec 32) = 0#32 from rfl, bv64_signExtend_zero]
        refine ⟨Nat.zero_le _, by simp [hlen], ?_⟩
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.map_nil,
          List.drop_zero, List.nil_append]; framecalc
    · ftactic => rename_i hile hcurL hm'
      fsteps
      · tactic =>
          simp only [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          exact (bv_step_lt ‹i < n›).2.2.2
      · tactic =>
          obtain ⟨hiLt, hi1Eq, hi1Le, _⟩ := bv_step_lt ‹i < n›
          simp only [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          have hiB : i.toNat < buf.length := by omega
          refine ⟨hi1Le, by
            rw [List.length_append, List.length_map, List.length_take_of_le (by omega),
              List.length_drop, hlen, hi1Eq]; omega, ?_⟩
          refine sep_eq_target (by framecalc) ?_; fold_pk
          have hcurTake : (((buf.take i.toNat).map maskF ++ buf.drop i.toNat).drop i.toNat).take 1 =
              [buf[i.toNat]'hiB] := by
            rw [List.drop_left' (by rw [List.length_map, List.length_take_of_le (by omega)]),
              drop_take_1_getElem buf i.toNat hiB]
          have h0 := FC.ofInt_ofBytes_singleton (buf[i.toNat]'hiB)
          simp (config := { zetaDelta := true }) only [hcurTake, h0, toBytes_1_bv8]
          have hbyte : UInt8.ofNat
              ((BitVec.setWidth 32 (buf[i.toNat]'hiB).toBitVec &&&
                BitVec.setWidth 32 (BitVec.setWidth 8
                  ((0#64 - ((keep ||| 0#64 - keep) >>> 63)) &&& 255#64))).setWidth 8).toNat =
              maskF (buf[i.toNat]'hiB) := by
            rw [ct_nz_mask_spec keep]
            by_cases hk : keep = 0#64
            · simp [maskF, hk]
            · simp only [maskF, hk, ↓reduceIte, bv8_and_ff_eq]; simp [UInt8.toNat_toBitVec]
          rw [hbyte, hi1Eq]; exact list_map_splice maskF buf i.toNat hiB
      · tactic =>
          have hiEq := bv_eq_of_le_not_lt hile ‹¬ (i < n)›
          rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega),
            List.append_nil] at hm'
          have hmEq := map_if_keep_eq keep buf; rw [hlen] at hmEq; exact hmEq ▸ hm'

/-- `bssl_ct_zero_mask(buf, n, keep)` is DOIT constant-time (`Func.IsCTRo`) with trace independent
of BOTH secret buffer contents AND secret condition `keep`. -/
public theorem bssl_ct_zero_mask_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ bssl_ct_zero_mask_body
      (Pub := BitVec 64 × BitVec 64) (Sec := BitVec 64 × List UInt8 × Mem 64)
      (fun pub sec => (pub.1, pub.2, sec.1, ())) (fun _ sec => sec.2.2)
      (fun pub sec => sec.2.1.length = pub.2.toNat ∧ pub.2.toNat < 2 ^ 64 ∧
        (Eq (sec.2.1.At pub.1) ⋆ fun _ => True) sec.2.2)
      (fun pub => (List.range pub.2.toNat).flatMap (fun k =>
        [.branch true, .load i8 (pub.1 + BitVec.ofNat 64 k),
         .store i8 (pub.1 + BitVec.ofNat 64 k)]) ++ [.branch false]) := by
  intro ⟨bufPtr, n⟩ ⟨keep, buf, m⟩ tr₀ ⟨hlen_eq, hn_lt, hm⟩; dsimp only at hlen_eq hn_lt hm
  dsimp only [Func.wpGenRo, bssl_ct_zero_mask_body]
  repeat
    rw [wpGenRo_ct_let_eq]
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64, Ty.hasFloat]
    refine ⟨rfl, ?_⟩
  let mask8 : BitVec 8 := BitVec.setWidth 8 ((0#64 - ((keep ||| (0#64 - keep)) >>> 63)) &&& 255#64)
  let maskF : UInt8 → UInt8 := fun b =>
    UInt8.ofNat ((BitVec.setWidth 32 b.toBitVec &&& BitVec.setWidth 32 mask8).setWidth 8).toNat
  let stepEv : Nat → LeakTrace := fun k =>
    [.branch true, .load i8 (bufPtr + BitVec.ofNat 64 k), .store i8 (bufPtr + BitVec.ofNat 64 k)]
  let Inv : Nat → Tup Val [i64] → Mem 64 → LeakTrace → Prop := fun rem (i, ()) m' tr =>
    i.toNat ≤ buf.length ∧ rem = buf.length - i.toNat ∧
      tr = tr₀ ++ (List.range i.toNat).flatMap stepEv ∧
      (Eq (((buf.take i.toNat).map maskF ++ buf.drop i.toNat).At bufPtr) ⋆ fun _ => True) m'
  dsimp only [wpGenRo]; intro ⟨J, ⟨⟩⟩ hc
  have hJ : ∀ k xs m' tr', Inv k xs m' tr' → J xs m' tr' := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      rintro ⟨i, ⟨⟩⟩ m' tr ⟨hile, hrem, rfl, hm'⟩; refine hc.1 (i, ()) m' _ ?_
      dsimp only [wpGenRo, ObsSem.ct, Op.wp, op1, op2, OpCode.wp, OpCode.isDoitSafe,
        vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64, Ty.hasFloat]
      simp only [Bool.not_false, true_and]; constructor
      · intro hlt
        have hi_lt : i.toNat < buf.length := by have := bv_ult_true_lt hlt; omega
        have hcurL : ((buf.take i.toNat).map maskF ++ buf.drop i.toNat).length = buf.length := by
          simp [List.length_map, List.length_drop]; omega
        have hcurG : ((buf.take i.toNat).map maskF ++ buf.drop i.toNat)[i.toNat]'(hcurL ▸ hi_lt) =
            buf[i.toNat]'hi_lt := by
          rw [List.getElem_append_right (by simp [List.length_map, Nat.min_le_left])]
          simp [List.length_map, Nat.min_eq_left (Nat.le_of_lt hi_lt)]
        have hld := load_byte_off_ro ro bufPtr ((buf.take i.toNat).map maskF ++ buf.drop i.toNat)
          buf.length i.toNat (fun _ => True) m' hcurL hi_lt (by omega) hm'
        have hof : BitVec.ofNat 64 i.toNat = i := by simp
        rw [hof, hcurG] at hld; refine ⟨(buf[i.toNat]'hi_lt).toBitVec, hld, ?_⟩
        obtain ⟨hs, hm_st⟩ := store_byte_off bufPtr
          ((buf.take i.toNat).map maskF ++ buf.drop i.toNat) buf.length i.toNat
          (maskF (buf[i.toNat]'hi_lt)).toBitVec (fun _ => True) m' hcurL hi_lt (by omega) hm'
        rw [hof] at hs hm_st; refine ⟨hs, ?_⟩
        simp only [UInt8.toNat_toBitVec, UInt8.ofNat_toNat] at hm_st
        rw [list_prefix_map_step maskF buf hi_lt] at hm_st
        have hvalEq : (maskF (buf[i.toNat]'hi_lt)).toBitVec =
            BitVec.setWidth 8 (BitVec.setWidth 32 (buf[i.toNat]'hi_lt).toBitVec &&&
              BitVec.setWidth 32 mask8) := by simp [maskF]
        have hi1 := bv64_add_sext1_toNat (by omega : i.toNat < n.toNat)
        refine ih (buf.length - (i.toNat + 1)) (by omega) _ _ _ ⟨by omega, by rw [hi1], ?_, ?_⟩
        · rw [hi1, List.range_succ, List.flatMap_append, List.flatMap_singleton]
          simp only [stepEv, hof, hlt, i8, List.append_assoc, List.cons_append, List.nil_append]
        · rw [hi1]; exact Eq.mp (congrArg _ (congrArg (storeMem m' i8 (bufPtr + i)) hvalEq)) hm_st
      · intro hge
        have hieq : i.toNat = n.toNat := by have := bv_ult_false_le hge; omega
        rw [hge]; simp [hieq, List.append_assoc, stepEv]
  dsimp only [vals, Arg.val]
  exact hJ buf.length (BitVec.signExtend 64 (0 : BitVec 32), ()) m tr₀
    ⟨Nat.zero_le _, rfl, by simp, by simpa using hm⟩

/-- Non-vacuous witness: `bssl_ct_zero_mask` wipes `[0xaa, 0xbb]` on `keep = 0`. -/
public theorem bssl_ct_zero_mask_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    let sec : List UInt8 := [0xaa, 0xbb]
    Func.wpRoInd ro Γ Ψ bssl_ct_zero_mask_body (0x20000#64, 2#64, 0#64, ()) (sec.At 0x20000#64)
      (fun () m' => m' = ([0, 0] : List UInt8).At 0x20000#64) (fun _ _ _ _ => False) := by
  refine bssl_ct_zero_mask_wp ro Γ Ψ _ _ _ _
    ⟨[0xaa, 0xbb], emp, rfl, by rw [sep_emp],
      fun m' hm' => by simp only [↓reduceIte, sep_emp] at hm'; exact hm'.symm⟩

#assert_std3 bssl_ct_zero_mask_wp
#assert_std3 bssl_ct_zero_mask_ct
#assert_std3 bssl_ct_zero_mask_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
