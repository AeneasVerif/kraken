/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib.sl_consume_read_buf
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.WnfSyntax
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfSyntax
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `sl_consume_read_buf`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
open scoped LeanQbe.T.FC

private theorem shift_cur_len (rbBs : List UInt8) (n i : Nat) (hni : n + i ≤ rbBs.length) :
    ((rbBs.drop n).take i ++ rbBs.drop i).length = rbBs.length := by
  rw [List.length_append, List.length_take_of_le (by rw [List.length_drop]; omega),
    List.length_drop]
  omega

private theorem shift_cur_getD (rbBs : List UInt8) (n i : Nat) (hnPos : 0 < n)
    (hni : n + i < rbBs.length) :
    ((rbBs.drop n).take i ++ rbBs.drop i).getD (n + i) 0 = rbBs.getD (n + i) 0 := by
  have htkL : ((rbBs.drop n).take i).length = i :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hlt1 : n + i < ((rbBs.drop n).take i ++ rbBs.drop i).length := by
    rw [shift_cur_len rbBs n i (by omega)]; exact hni
  simp only [List.getD, List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hni,
    Option.getD_some, List.getElem_append_right (by omega : ((rbBs.drop n).take i).length ≤ n + i),
    htkL, List.getElem_drop]
  congr 1; omega

private theorem shift_cur_step (rbBs : List UInt8) (n i : Nat) (hni : n + i < rbBs.length) :
    let cur := (rbBs.drop n).take i ++ rbBs.drop i
    cur.take i ++ [rbBs.getD (n + i) 0] ++ cur.drop (i + 1) =
      (rbBs.drop n).take (i + 1) ++ rbBs.drop (i + 1) := by
  intro cur
  have htkL : ((rbBs.drop n).take i).length = i :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have htake : cur.take i = (rbBs.drop n).take i := by
    dsimp only [cur]; rw [List.take_left' htkL]
  have hdrop : cur.drop (i + 1) = rbBs.drop (i + 1) := by
    dsimp only [cur]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, htkL,
      show i + 1 - i = 1 by omega, List.drop_drop, Nat.add_comm]
  have hget : rbBs.getD (n + i) 0 = (rbBs.drop n)[i]'(by rw [List.length_drop]; omega) := by
    simp [List.getD, List.getElem?_eq_getElem hni, List.getElem_drop]
  rw [htake, hdrop, hget, List.take_succ_eq_append_getElem (by rw [List.length_drop]; omega)]

/-- WP soundness proof for `sl_consume_read_buf` against `slConsumeReadBufSpec`. -/
public theorem sl_consume_read_buf_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, slConsumeReadBufSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ sl_consume_read_buf_body xs m Q X := by
  rintro ⟨hsPtr, n, ⟨⟩⟩ m Q X ⟨hs, rbBs, R, hnLe, hlenLe, hmax, hm, hQ⟩
  dsimp only [Func.wpRoInd, sl_consume_read_buf_body]
  let remBv : BitVec 64 := hs.read_buf_len - n
  have hremN : remBv.toNat = hs.read_buf_len.toNat - n.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hnLe)
  have hfit : rbBs.length ≤ 2 ^ 64 := Nat.le_of_lt hmax
  by_cases hrun : remBv ≠ 0#64 ∧ n ≠ 0#64
  · rcases hrun with ⟨hremNe, hnNe⟩
    have hremPos : 0 < remBv.toNat :=
      Classical.byContradiction fun h => hremNe (BitVec.eq_of_toNat_eq (by simp; omega))
    have hnPos : 0 < n.toNat :=
      Classical.byContradiction fun h => hnNe (BitVec.eq_of_toNat_eq (by simp; omega))
    have hremGt : (0#64 : BitVec 64).ult remBv = true := by
      simp only [BitVec.ult, BitVec.toNat_zero, decide_eq_true_eq]; exact hremPos
    have hnGt : (0#64 : BitVec 64).ult n = true := by
      simp only [BitVec.ult, BitVec.toNat_zero, decide_eq_true_eq]; exact hnPos
    sym =>
      fsteps; ftactic =>
        refine aead_wpRoInd_loop1 (ts := [i64])
          (fun k xs ml =>
            xs.1.toNat ≤ remBv.toNat ∧ k = remBv.toNat - xs.1.toNat ∧
            (Eq (hs.At hsPtr) ⋆
              Eq (((rbBs.drop n.toNat).take xs.1.toNat ++ rbBs.drop xs.1.toNat).At
                hs.read_buf) ⋆ R) ml) ?_ ?_
        · rintro JL k ⟨i, ⟨⟩⟩ ml ih ⟨hiLe, hk, hml⟩
          dsimp only at hiLe hk hml
          by_cases hiLt : i.toNat < remBv.toNat
          · let cur := (rbBs.drop n.toNat).take i.toNat ++ rbBs.drop i.toNat
            have hniLt : n.toNat + i.toNat < rbBs.length := by omega
            have hcurL : cur.length = rbBs.length :=
              shift_cur_len rbBs n.toNat i.toNat (by omega)
            have hcurFit : cur.length ≤ 2 ^ 64 := by omega
            have hniBv : hs.read_buf + (n + i) =
                hs.read_buf + BitVec.ofNat 64 (n.toNat + i.toNat) := by
              rw [BitVec.ofNat_add]; simp
            have hiBv : hs.read_buf + i = hs.read_buf + BitVec.ofNat 64 i.toNat := by simp
            have hmlCur : (bytes hs.read_buf cur ⋆ (Eq (hs.At hsPtr) ⋆ R)) ml := by
              change (Eq (cur.At hs.read_buf) ⋆ (Eq (hs.At hsPtr) ⋆ R)) ml
              dsimp only [cur]; fperm hml
            have hld : loadVal (roLoadMem ro.mem ml) i8 (hs.read_buf + (n + i)) =
                some (cur.getD (n.toNat + i.toNat) 0).toBitVec :=
              loadVal_roLoadMem_of_mem
                (bytes_load_u8 (bs := cur) (k := n.toNat + i.toNat) (by omega) hcurFit hniBv hmlCur)
            have hgetEq : cur.getD (n.toNat + i.toNat) 0 = rbBs.getD (n.toNat + i.toNat) 0 :=
              shift_cur_getD rbBs n.toNat i.toNat hnPos hniLt
            rw [hgetEq] at hld
            obtain ⟨hst, hmSt⟩ := bytes_store_u8 (bs := cur) (k := i.toNat)
              (rbBs.getD (n.toNat + i.toNat) 0).toBitVec (by omega) hcurFit hiBv hmlCur
            have hstepEq : cur.take i.toNat ++
                [UInt8.ofBitVec (rbBs.getD (n.toNat + i.toNat) 0).toBitVec] ++
                cur.drop (i.toNat + 1) =
                (rbBs.drop n.toNat).take (i.toNat + 1) ++ rbBs.drop (i.toNat + 1) := by
              simpa using shift_cur_step rbBs n.toNat i.toNat hniLt
            rw [hstepEq] at hmSt
            have hi1N : (i + 1#64).toNat = i.toNat + 1 := by wnf; omega
            clear hmlCur
            sym =>
              fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
              ftactic => refine FC.Head.head_wpRoInd_load rfl hld ?_
              ftactic => refine FC.Head.head_wpRoInd_store rfl rfl ⟨hst, hmSt⟩ fun mSt hmSt' => ?_
              fsteps_nogrp; ftactic =>
                refine ih (remBv.toNat - (i.toNat + 1)) (i + 1#64, ()) mSt (by omega)
                  ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
                dsimp only; rw [hi1N]
                change (Eq (hs.At hsPtr) ⋆ bytes hs.read_buf _ ⋆ R) mSt
                fperm hmSt'
          · have hiEq : i.toNat = remBv.toNat := by omega
            sym =>
              fsteps_nogrp; ftactic =>
                rename_i m' pk hpk _ hm'
                rw [hpk, hiEq, hremN] at hm'
                framecalc using hm'
        · intro JL hJL
          sym => fsteps_nogrp; ftactic =>
            refine hJL remBv.toNat (0#64, ()) m ⟨Nat.zero_le _, by simp, ?_⟩
            simpa using hm
  · by_cases hrem0 : remBv = 0#64
    · have hremZ : remBv.toNat = 0 := by rw [hrem0]; rfl
      have hremEq : hs.read_buf_len - n = 0#64 := hrem0
      sym =>
        fsteps; ftactic =>
          rename_i m' hm'
          rw [← hremN, hremZ]
          simpa using (by framecalc using hm' :
            (Eq (({ hs with read_buf_len := remBv }).toBytes.At hsPtr) ⋆
              Eq (rbBs.At hs.read_buf) ⋆ R) m')
    · have hn0 : n = 0#64 := Classical.byContradiction fun hne => hrun ⟨hrem0, hne⟩
      have hnZ : n.toNat = 0 := by rw [hn0]; rfl
      have hremPos : 0 < remBv.toNat :=
        Classical.byContradiction fun h => hrem0 (BitVec.eq_of_toNat_eq (by simp; omega))
      sym =>
        fsteps; ftactic =>
          rename_i m' hm'
          rw [hnZ]
          simpa [List.take_append_drop] using (by framecalc using hm' :
            (Eq (({ hs with read_buf_len := remBv }).toBytes.At hsPtr) ⋆
              Eq (rbBs.At hs.read_buf) ⋆ R) m')

#assert_std3 sl_consume_read_buf_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
