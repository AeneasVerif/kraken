/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_int_from_limbs
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_nat_alloc
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_copy
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ProofKit

/-!
# WP Soundness Proof for `bn_int_from_limbs` (`Runtime.Proofs.BigNum.bn_int_from_limbs`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.ProofKit
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem int_from_limbs_copy_ret (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (rt neg buf n p : BitVec 64) (st st' : RtC0State) (bufXs : List (BitVec 64))
    (objs : List LcnfObj) (obj1 : LcnfObj)
    (R : Mem 64 → Prop) (Q : Post [Ty.bits 64]) (X : XPost) (m1 : Mem 64)
    (hnLen : n.toNat ≤ bufXs.length) (hnMax : n.toNat ≤ mpzMaxLimbs)
    (htnPos : 0 < trimLenLoop bufXs n.toNat) (hpEven : p &&& 1#64 = 0#64)
    (hMeta : st'.PreservesMeta st) (hRem : st'.rem ≤ st.rem) (hb48' : st'.Bounded48)
    (hObj1Wf : obj1.Wf) (hObj1Tag : obj1.tag = mpzTag) (hAddr : obj1.addr = p)
    (hOth : obj1.other = if neg = 0#64 then 0 else 1)
    (hCap : obj1.cap = trimLenLoop bufXs n.toNat)
    (hArrSz : obj1.arrSize = trimLenLoop bufXs n.toNat)
    (hLimbsLen : obj1.limbs.length = trimLenLoop bufXs n.toNat)
    (hBig : let mag := limbsVal (List.take n.toNat bufXs);
      let val : Int := if trimLenLoop bufXs n.toNat = 0 then 0
        else if neg = 0#64 then ↑mag else -↑mag;
      val < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ val)
    (hm1 : (rtC0Inv rt st' ⋆ cell64 p obj1.header ⋆ cell64 (p + 8#64) obj1.mpzMeta ⋆
      array64 (p + 16#64) obj1.limbs ⋆ array64 buf bufXs ⋆ lcnfHeap objs ⋆ R) m1)
    (hQ : ∀ (p' : BitVec 64) (st'' : RtC0State) (objs' : List LcnfObj) (m' : Mem 64),
      st''.PreservesMeta st → st''.rem ≤ st.rem → st''.Bounded48 →
      intRep p' (if trimLenLoop bufXs n.toNat = 0 then 0
        else if neg = 0#64 then ↑(limbsVal (List.take n.toNat bufXs))
        else -↑(limbsVal (List.take n.toNat bufXs))) objs' →
      ((-(2 ^ 62 : Int) ≤ if trimLenLoop bufXs n.toNat = 0 then 0
          else if neg = 0#64 then ↑(limbsVal (List.take n.toNat bufXs))
          else -↑(limbsVal (List.take n.toNat bufXs))) ∧
        (if trimLenLoop bufXs n.toNat = 0 then 0
          else if neg = 0#64 then ↑(limbsVal (List.take n.toNat bufXs))
          else -↑(limbsVal (List.take n.toNat bufXs))) < (2 ^ 62 : Int) → objs' = objs) →
      ((if trimLenLoop bufXs n.toNat = 0 then 0
          else if neg = 0#64 then ↑(limbsVal (List.take n.toNat bufXs))
          else -↑(limbsVal (List.take n.toNat bufXs))) < -(2 ^ 62 : Int) ∨
        (2 ^ 62 : Int) ≤ (if trimLenLoop bufXs n.toNat = 0 then 0
          else if neg = 0#64 then ↑(limbsVal (List.take n.toNat bufXs))
          else -↑(limbsVal (List.take n.toNat bufXs))) →
        ∃ newObj, newObj.addr = p' ∧
          mpzIntCanon newObj (if trimLenLoop bufXs n.toNat = 0 then 0
            else if neg = 0#64 then ↑(limbsVal (List.take n.toNat bufXs))
            else -↑(limbsVal (List.take n.toNat bufXs))) ∧
          objs' = newObj :: objs) →
      (rtC0Inv rt st'' ⋆ array64 buf bufXs ⋆ lcnfHeap objs' ⋆ R) m' → Q (p', PUnit.unit) m') :
    wp Γ Q X
      ((Blocks.cons (ts := []) (rs := [Ty.bits 64])
            (fun (_ : Tup Val []) =>
              Expr.let_
                { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                  args := (Arg.var p, Arg.imm 16, PUnit.unit) } fun p_5 =>
                Expr.call (as := [Ty.bits 64, Ty.bits 64, Ty.bits 64]) (bs := [])
                  "bn_copy"
                  (Arg.var p_5.fst, Arg.var buf,
                    Arg.var (BitVec.ofNat 64 (trimLenLoop bufXs n.toNat)), PUnit.unit)
                  fun _ => Expr.ret (Arg.var p, PUnit.unit))
            Blocks.nil).get
        Member.here PUnit.unit) m1 := by
  let tn := trimLenLoop bufXs n.toNat
  have htnLeN : tn ≤ n.toNat := trimLenLoop_le bufXs n.toNat
  have htnLeBuf : tn ≤ bufXs.length := Nat.le_trans htnLeN hnLen
  have htnLeMax : tn ≤ mpzMaxLimbs := Nat.le_trans htnLeN hnMax
  have htnLt64 : tn < 2 ^ 64 := Nat.lt_of_le_of_lt htnLeN n.isLt
  have htnMod : (BitVec.ofNat 64 tn).toNat = tn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64]
  sym =>
    ftactic => simp only [Blocks.get]
    fsteps
    fcall hCopy
    ftactic =>
      rename_i mCopy
      let newLimbs := List.take tn bufXs
      let newObj : LcnfObj := {
        addr := p, rc := obj1.rc, csSz := obj1.csSz, other := obj1.other, tag := mpzTag,
        cap := tn, arrSize := tn, limbs := newLimbs
      }
      have hNewLen : newLimbs.length = tn := by simp [newLimbs, htnLeBuf]
      have hLimbsEq : List.take tn bufXs ++ List.drop tn obj1.limbs = newLimbs := by
        have hdl : List.drop tn obj1.limbs = [] :=
          List.drop_eq_nil_of_le (Nat.le_of_eq hLimbsLen)
        simp [hdl, newLimbs]
      have hOth256 : newObj.other < 256 := by
        dsimp [newObj]; rw [hOth]; split <;> decide
      have hNewWf : newObj.Wf := mpz_wf_of_limbs hObj1Wf hObj1Tag rfl hAddr.symm rfl rfl
        hOth256 hCap.symm hArrSz.symm hNewLen
      have hLastNz : newObj.limbs.getLast! ≠ 0#64 :=
        getLast_take_ne_zero bufXs n.toNat htnPos hnLen
      have hValEq : limbsVal newObj.limbs = limbsVal (List.take n.toNat bufXs) :=
        limbsVal_trimLenLoop bufXs n.toNat hnLen
      have htnNz : tn ≠ 0 := Nat.ne_of_gt htnPos
      let mag := limbsVal (List.take n.toNat bufXs)
      let val : Int := if tn = 0 then 0 else if neg = 0#64 then ↑mag else -↑mag
      have hBigVal : val < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ val := hBig
      have hMagPos : 0 < mag := by
        by_cases hneg : neg = 0#64 <;> simp only [val, htnNz, hneg, ↓reduceIte] at hBigVal <;>
          omega
      have hNatAbs : limbsVal newObj.limbs = val.natAbs := by
        rw [hValEq]
        by_cases hneg : neg = 0#64
        · simp [val, mag, htnNz, hneg]
        · simp [val, mag, htnNz, hneg]
      have hOthCases : newObj.other = 0 ∨ newObj.other = 1 := by
        dsimp [newObj]; rw [hOth]; split <;> simp
      have hOthNeg : newObj.other = 1 ↔ val < 0 := by
        dsimp [newObj]
        rw [hOth]
        by_cases hneg : neg = 0#64
        · simp [val, mag, htnNz, hneg]
        · simp only [hneg, ↓reduceIte, val, htnNz, true_iff]
          omega
      have hCanon : mpzIntCanon newObj val :=
        ⟨hNewWf, rfl, hOthCases, hNewLen.symm, hNewLen ▸ htnPos, hNewLen ▸ htnLeMax,
          hLastNz, hNatAbs, hOthNeg, hBigVal⟩
      have hNotIn : ¬ (-(2 ^ 62 : Int) ≤ val ∧ val < (2 ^ 62 : Int)) := by omega
      have hIntRep : intRep p val (newObj :: objs) := by
        simp only [intRep, hNotIn, ↓reduceIte]
        exact ⟨hpEven, newObj, List.mem_cons_self, rfl, hCanon⟩
      have hmOut :
          (rtC0Inv rt st' ⋆ array64 buf bufXs ⋆ lcnfHeap (newObj :: objs) ⋆ R) mCopy := by
        have hhEq : newObj.header = obj1.header := by
          simp only [LcnfObj.header, newObj, hObj1Tag]
        have hmEq : newObj.mpzMeta = obj1.mpzMeta := by
          simp only [LcnfObj.mpzMeta, newObj, hCap, hArrSz]; rfl
        have hmObj : (lcnfObjMem newObj ⋆
            (rtC0Inv rt st' ⋆ array64 buf bufXs ⋆ lcnfHeap objs ⋆ R)) mCopy := by
          apply lcnfObjMem_mpz_intro (o := newObj) rfl
          rw [hhEq, hmEq]
          change (cell64 p obj1.header ⋆ cell64 (p + 8#64) obj1.mpzMeta ⋆
            array64 (p + 16#64) newLimbs ⋆ _) mCopy
          rw [← hLimbsEq, ← htnMod]
          framecalc using hm
        rw [lcnfHeap_cons_eq]
        framecalc using hmObj
      exact hQ p st' (newObj :: objs) mCopy hMeta hRem hb48' hIntRep
        (fun hIn => absurd hIn hNotIn)
        (fun _ => ⟨newObj, rfl, hCanon, rfl⟩) hmOut

private theorem int_from_limbs_mpz (Γ : Env)
    (hNatAlloc : Γ.Has "lcnf_nat_alloc" lcnfNatAllocSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (rt neg buf n : BitVec 64) (st : RtC0State) (bufXs : List (BitVec 64))
    (objs : List LcnfObj) (R : Mem 64 → Prop) (Q : Post [Ty.bits 64]) (X : XPost) (m : Mem 64)
    (hnLen : n.toNat ≤ bufXs.length) (hnMax : n.toNat ≤ mpzMaxLimbs) (hb48 : st.Bounded48)
    (htnPos : 0 < trimLenLoop bufXs n.toNat)
    (hBig : let mag := limbsVal (List.take n.toNat bufXs);
      let val : Int := if trimLenLoop bufXs n.toNat = 0 then 0
        else if neg = 0#64 then ↑mag else -↑mag;
      val < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ val)
    (hfree : st.hasFree (16 + 8 * trimLenLoop bufXs n.toNat) ∨
      16 + 8 * trimLenLoop bufXs n.toNat ≤ st.rem)
    (hm : (rtC0Inv rt st ⋆ array64 buf bufXs ⋆ lcnfHeap objs ⋆ R) m)
    (hQ : ∀ (p : BitVec 64) (st' : RtC0State) (objs' : List LcnfObj) (m' : Mem 64),
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      intRep p (if trimLenLoop bufXs n.toNat = 0 then 0
        else if neg = 0#64 then ↑(limbsVal (List.take n.toNat bufXs))
        else -↑(limbsVal (List.take n.toNat bufXs))) objs' →
      ((-(2 ^ 62 : Int) ≤ if trimLenLoop bufXs n.toNat = 0 then 0
          else if neg = 0#64 then ↑(limbsVal (List.take n.toNat bufXs))
          else -↑(limbsVal (List.take n.toNat bufXs))) ∧
        (if trimLenLoop bufXs n.toNat = 0 then 0
          else if neg = 0#64 then ↑(limbsVal (List.take n.toNat bufXs))
          else -↑(limbsVal (List.take n.toNat bufXs))) < (2 ^ 62 : Int) → objs' = objs) →
      ((if trimLenLoop bufXs n.toNat = 0 then 0
          else if neg = 0#64 then ↑(limbsVal (List.take n.toNat bufXs))
          else -↑(limbsVal (List.take n.toNat bufXs))) < -(2 ^ 62 : Int) ∨
        (2 ^ 62 : Int) ≤ (if trimLenLoop bufXs n.toNat = 0 then 0
          else if neg = 0#64 then ↑(limbsVal (List.take n.toNat bufXs))
          else -↑(limbsVal (List.take n.toNat bufXs))) →
        ∃ newObj, newObj.addr = p ∧
          mpzIntCanon newObj (if trimLenLoop bufXs n.toNat = 0 then 0
            else if neg = 0#64 then ↑(limbsVal (List.take n.toNat bufXs))
            else -↑(limbsVal (List.take n.toNat bufXs))) ∧
          objs' = newObj :: objs) →
      (rtC0Inv rt st' ⋆ array64 buf bufXs ⋆ lcnfHeap objs' ⋆ R) m' → Q (p, PUnit.unit) m') :
    wp Γ Q X
      ((Blocks.cons (ts := []) (rs := [Ty.bits 64])
            (fun (_ : Tup Val []) =>
              Expr.call (as := [Ty.bits 64, Ty.bits 64]) (bs := [Ty.bits 64])
                "lcnf_nat_alloc"
                (Arg.var rt, Arg.var (BitVec.ofNat 64 (trimLenLoop bufXs n.toNat)), PUnit.unit)
                fun (p_3 : Tup Val [Ty.bits 64]) =>
                Expr.group
                  (fun _ =>
                    Blocks.cons (ts := []) (rs := [Ty.bits 64])
                      (fun (_ : Tup Val []) =>
                        Expr.let_
                          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                            args := (Arg.var p_3.fst, Arg.imm 16, PUnit.unit) } fun p_5 =>
                          Expr.call (as := [Ty.bits 64, Ty.bits 64, Ty.bits 64]) (bs := [])
                            "bn_copy"
                            (Arg.var p_5.fst, Arg.var buf,
                              Arg.var (BitVec.ofNat 64 (trimLenLoop bufXs n.toNat)), PUnit.unit)
                            fun _ => Expr.ret (Arg.var p_3.fst, PUnit.unit))
                      Blocks.nil)
                  fun Js =>
                  Expr.let_
                    { sig := [Ty.bits 64, Ty.bits 64],
                      code := OpCode.cmp CmpOp.ne (Ty.bits 64) Ty.bool (by decide),
                      args := (Arg.var neg, Arg.imm 0, PUnit.unit) } fun p =>
                    Expr.jnz (Arg.var p.fst)
                      (Expr.load (Ty.bits 64) (Arg.var p_3.fst) fun ld =>
                        Expr.let_
                          { sig := [Ty.bits 32], code := OpCode.sext 32 64,
                            args := (Arg.imm 48, PUnit.unit) } fun p =>
                          Expr.let_
                            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.shl (Ty.bits 64),
                              args := (Arg.imm 1, Arg.var p.fst, PUnit.unit) } fun p =>
                            Expr.let_
                              { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.or (Ty.bits 64),
                                args := (Arg.var ld, Arg.var p.fst, PUnit.unit) } fun p =>
                              Expr.store (Arg.var p.fst) (Arg.var p_3.fst)
                                (Expr.jump Js.fst PUnit.unit))
                      (Expr.jump Js.fst PUnit.unit))
            Blocks.nil).get
        Member.here PUnit.unit) m := by
  let tn := trimLenLoop bufXs n.toNat
  have htnLeN : tn ≤ n.toNat := trimLenLoop_le bufXs n.toNat
  have htnLt64 : tn < 2 ^ 64 := Nat.lt_of_le_of_lt htnLeN n.isLt
  have htnMod : (BitVec.ofNat 64 tn).toNat = tn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64]
  have hmax1 : max 1 tn = tn := Nat.max_eq_right htnPos
  sym =>
    ftactic => simp only [Blocks.get]
    fcall hNatAlloc
    ftactic =>
      rename_i p st' m' hwf hpEven hMeta hRem hb48'
      let allocObj : LcnfObj := {
        addr := p, rc := 1#32,
        csSz := if 16 + 8 * max 1 (BitVec.ofNat 64 tn).toNat < 65536 then
          16 + 8 * max 1 (BitVec.ofNat 64 tn).toNat else 0,
        other := 0, tag := mpzTag,
        cap := max 1 (BitVec.ofNat 64 tn).toNat,
        arrSize := max 1 (BitVec.ofNat 64 tn).toNat,
        limbs := List.replicate (max 1 (BitVec.ofNat 64 tn).toNat) 0#64
      }
      replace hm : (rtC0Inv rt st' ⋆ cell64 p allocObj.header ⋆
          cell64 (p + 8#64) allocObj.mpzMeta ⋆ array64 (p + 16#64) allocObj.limbs ⋆
          array64 buf bufXs ⋆ lcnfHeap objs ⋆ R) m' := by
        have hmPre : (lcnfObjMem allocObj ⋆
            (rtC0Inv rt st' ⋆ array64 buf bufXs ⋆ lcnfHeap objs ⋆ R)) m' := by
          framecalc using hm
        have hmL := lcnfObjMem_mpz_elim (o := allocObj) rfl hmPre
        framecalc using hmL
    fstep
    fsteps_nogrp
    · ftactic =>
        rename_i mStore hmS
        have hnegNz : neg ≠ 0#64 := hc
        let obj1 : LcnfObj := {
          addr := p, rc := 1#32, csSz := allocObj.csSz, other := 1, tag := mpzTag,
          cap := tn, arrSize := tn, limbs := allocObj.limbs
        }
        have hObj1Wf : obj1.Wf := mpz_wf_of_limbs hwf rfl rfl rfl rfl rfl
          (by dsimp [obj1]; decide)
          (by dsimp [obj1, allocObj]; rw [htnMod, hmax1])
          (by dsimp [obj1, allocObj]; rw [htnMod, hmax1])
          (by dsimp [obj1, allocObj]; rw [List.length_replicate, htnMod, hmax1])
        have hHdr : (allocObj.header ||| (1#64 <<< (BitVec.signExtend 64 48#32 : BitVec 64))) =
            obj1.header := by
          have hsh : (BitVec.signExtend 64 48#32 : BitVec 64) = 48#64 := rfl
          rw [hsh]
          exact LcnfObj.header_or_other_one allocObj hwf.2.2.2.1 rfl
        have hmEq : allocObj.mpzMeta = obj1.mpzMeta := by
          simp only [LcnfObj.mpzMeta, allocObj, obj1, htnMod, hmax1]
        replace hm : (rtC0Inv rt st' ⋆ cell64 p obj1.header ⋆
            cell64 (p + 8#64) obj1.mpzMeta ⋆ array64 (p + 16#64) obj1.limbs ⋆
            array64 buf bufXs ⋆ lcnfHeap objs ⋆ R) mStore := by
          rw [← hHdr, ← hmEq]
          framecalc using hmS
        exact int_from_limbs_copy_ret Γ hCopy rt neg buf n p st st' bufXs objs obj1 R Q X mStore
          hnLen hnMax htnPos hpEven hMeta hRem hb48' hObj1Wf rfl rfl
          (by simp [obj1, hnegNz]) rfl rfl
          (by dsimp [obj1, allocObj]; rw [List.length_replicate, htnMod, hmax1])
          hBig hm hQ
    · ftactic =>
        have hnegZ : neg = 0#64 := hc
        let obj1 : LcnfObj := {
          addr := p, rc := 1#32, csSz := allocObj.csSz, other := 0, tag := mpzTag,
          cap := tn, arrSize := tn, limbs := allocObj.limbs
        }
        have hObj1Wf : obj1.Wf := mpz_wf_of_limbs hwf rfl rfl rfl rfl rfl
          (by dsimp [obj1]; decide)
          (by dsimp [obj1, allocObj]; rw [htnMod, hmax1])
          (by dsimp [obj1, allocObj]; rw [htnMod, hmax1])
          (by dsimp [obj1, allocObj]; rw [List.length_replicate, htnMod, hmax1])
        have hHdr : allocObj.header = obj1.header := by
          simp only [LcnfObj.header, allocObj, obj1]
        have hmEq : allocObj.mpzMeta = obj1.mpzMeta := by
          simp only [LcnfObj.mpzMeta, allocObj, obj1, htnMod, hmax1]
        replace hm : (rtC0Inv rt st' ⋆ cell64 p obj1.header ⋆
            cell64 (p + 8#64) obj1.mpzMeta ⋆ array64 (p + 16#64) obj1.limbs ⋆
            array64 buf bufXs ⋆ lcnfHeap objs ⋆ R) m' := by
          rw [← hHdr, ← hmEq]
          framecalc using hm
        exact int_from_limbs_copy_ret Γ hCopy rt neg buf n p st st' bufXs objs obj1 R Q X m'
          hnLen hnMax htnPos hpEven hMeta hRem hb48' hObj1Wf rfl rfl
          (by simp [obj1, hnegZ]) rfl rfl
          (by dsimp [obj1, allocObj]; rw [List.length_replicate, htnMod, hmax1])
          hBig hm hQ

/-- `Γ`-parametric WP soundness proof for `bn_int_from_limbs` against `bnIntFromLimbsSpec`. -/
public theorem bn_int_from_limbs_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hNatAlloc : Γ.Has "lcnf_nat_alloc" lcnfNatAllocSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, bnIntFromLimbsSpec xs m Q X → Func.wp Γ bn_int_from_limbs.body xs m Q X := by
  rintro ⟨rt, neg, buf, n, ⟨⟩⟩ m Q X ⟨st, bufXs, objs, R, hnLen, hnMax, hb48, hfree, hm, hQ⟩
  dsimp only [Func.wp, bn_int_from_limbs, bn_int_from_limbs_body]
  let tn := trimLenLoop bufXs n.toNat
  have htnLeN : tn ≤ n.toNat := trimLenLoop_le bufXs n.toNat
  have htnLt64 : tn < 2 ^ 64 := Nat.lt_of_le_of_lt htnLeN n.isLt
  have htnMod : (BitVec.ofNat 64 tn).toNat = tn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64]
  sym =>
    fcall hTrim
    · fsteps_nogrp
      · ftactic =>
          have htzBit : BitVec.ofNat 64 tn = 0#64 := hc
          have htz : tn = 0 := by
            have := congrArg BitVec.toNat htzBit
            rwa [htnMod] at this
          have hVal0 : (if trimLenLoop bufXs n.toNat = 0 then (0 : Int)
              else if neg = 0#64 then ↑(limbsVal (List.take n.toNat bufXs))
              else -↑(limbsVal (List.take n.toNat bufXs))) = 0 := by
            change (if tn = 0 then (0 : Int) else _) = 0
            simp [htz]
          have hIn0 : -(2 ^ 62 : Int) ≤ 0 ∧ (0 : Int) < 2 ^ 62 := by decide
          have hIntRep : intRep 1#64 (if trimLenLoop bufXs n.toNat = 0 then 0
              else if neg = 0#64 then ↑(limbsVal (List.take n.toNat bufXs))
              else -↑(limbsVal (List.take n.toNat bufXs))) objs := by
            rw [hVal0, intRep]
            split
            · decide
            · rename_i hNot; exact absurd hIn0 hNot
          exact hQ 1#64 st objs m (by simp [RtC0State.PreservesMeta]) (Nat.le_refl _) hb48 hIntRep
            (fun _ => rfl) (fun h => by rw [hVal0] at h; omega) hm
      · fstep
        fsteps_nogrp
        · fstep
          fsteps_nogrp
          · ftactic =>
              rename_i _ _ _ htn1Bit hnegZ
              change neg = 0#64 at hnegZ
              have htn1 : tn = 1 := by
                have := congrArg BitVec.toNat htn1Bit
                rwa [htnMod] at this
              have hpow62 : (1#64).toNat * 2 ^ (62 : Nat) % 2 ^ 64 = 2 ^ 62 := by decide
              have hlt62 : bufXs[0 / 8].toNat < 2 ^ 62 := hpow62 ▸ hc
              have h1LeBuf : 1 ≤ bufXs.length := htn1 ▸ Nat.le_trans htnLeN hnLen
              have hGet : ∃ x0 xs, bufXs = x0 :: xs := match hxs : bufXs with
                | [] => absurd h1LeBuf (by simp [hxs])
                | x0 :: xs => ⟨x0, xs, rfl⟩
              rcases hGet with ⟨x0, xs, hcons⟩
              have hx0 : bufXs[0 / 8] = x0 := by subst hcons; simp
              have hltX0 : x0.toNat < 2 ^ 62 := hx0 ▸ hlt62
              have hValEq : limbsVal (List.take n.toNat bufXs) = x0.toNat := by
                rw [← limbsVal_trimLenLoop bufXs n.toNat hnLen,
                  show trimLenLoop bufXs n.toNat = 1 from htn1, hcons]
                simp [limbsVal]
              have hValZ : (if tn = 0 then 0
                  else if neg = 0#64 then (limbsVal (List.take n.toNat bufXs) : Int)
                  else -(limbsVal (List.take n.toNat bufXs) : Int)) = ↑x0.toNat := by
                simp [htn1, hnegZ, hValEq]
              have hInRange : -(2 ^ 62 : Int) ≤ ↑x0.toNat ∧ (x0.toNat : Int) < 2 ^ 62 := by omega
              have hSmall : (x0 <<< 1 ||| 1#64) = BitVec.ofInt 64 (2 * ↑x0.toNat + 1) :=
                bv64_ofInt_pos_enc hltX0
              have hIntRep : intRep (x0 <<< 1 ||| 1#64)
                  (if tn = 0 then 0
                  else if neg = 0#64 then ↑(limbsVal (List.take n.toNat bufXs))
                  else -↑(limbsVal (List.take n.toNat bufXs))) objs := by
                rw [hValZ, intRep]
                split
                · exact hSmall
                · rename_i hNot; exact absurd hInRange hNot
              rw [hx0]
              change Q (x0 <<< 1 ||| 1#64, PUnit.unit) m
              exact hQ _ st objs m (by simp [RtC0State.PreservesMeta])
                (Nat.le_refl _) hb48 hIntRep (fun _ => rfl)
                (fun h => by rw [hValZ] at h; omega) hm
          · ftactic =>
              rename_i _ _ _ htn1Bit hnegZ
              change neg = 0#64 at hnegZ
              have htn1 : tn = 1 := by
                have := congrArg BitVec.toNat htn1Bit
                rwa [htnMod] at this
              have hpow62 : (1#64).toNat * 2 ^ (62 : Nat) % 2 ^ 64 = 2 ^ 62 := by decide
              have hnlt62 : ¬ bufXs[0 / 8].toNat < 2 ^ 62 := fun h => hc (hpow62.symm ▸ h)
              have h1LeBuf : 1 ≤ bufXs.length := htn1 ▸ Nat.le_trans htnLeN hnLen
              have hValEq : limbsVal (List.take n.toNat bufXs) = bufXs[0 / 8].toNat := by
                rw [← limbsVal_trimLenLoop bufXs n.toNat hnLen,
                  show trimLenLoop bufXs n.toNat = 1 from htn1]
                rcases bufXs with _ | ⟨x0, _⟩
                · exact absurd h1LeBuf (by decide)
                · simp [limbsVal]
              have hBig : (if tn = 0 then 0
                  else if neg = 0#64 then (limbsVal (List.take n.toNat bufXs) : Int)
                  else -(limbsVal (List.take n.toNat bufXs) : Int)) < -(2 ^ 62 : Int) ∨
                  (2 ^ 62 : Int) ≤ (if tn = 0 then 0
                  else if neg = 0#64 then (limbsVal (List.take n.toNat bufXs) : Int)
                  else -(limbsVal (List.take n.toNat bufXs) : Int)) := by
                simp only [htn1, hnegZ, ↓reduceIte, hValEq]
                omega
              exact int_from_limbs_mpz Γ hNatAlloc hCopy rt neg buf n st bufXs objs R Q X m
                hnLen hnMax hb48 (by omega) hBig (hfree hBig) hm hQ
          · ftactic =>
              rename_i _ _ _ htn1Bit hnegNz
              change neg ≠ 0#64 at hnegNz
              have htn1 : tn = 1 := by
                have := congrArg BitVec.toNat htn1Bit
                rwa [htnMod] at this
              have hpow62 : (1#64).toNat * 2 ^ (62 : Nat) % 2 ^ 64 = 2 ^ 62 := by decide
              have hle62 : bufXs[0 / 8].toNat ≤ 2 ^ 62 := hpow62 ▸ hc
              have h1LeBuf : 1 ≤ bufXs.length := htn1 ▸ Nat.le_trans htnLeN hnLen
              have hGet : ∃ x0 xs, bufXs = x0 :: xs := match hxs : bufXs with
                | [] => absurd h1LeBuf (by simp [hxs])
                | x0 :: xs => ⟨x0, xs, rfl⟩
              rcases hGet with ⟨x0, xs, hcons⟩
              have hx0 : bufXs[0 / 8] = x0 := by subst hcons; simp
              have hleX0 : x0.toNat ≤ 2 ^ 62 := hx0 ▸ hle62
              have hValEq : limbsVal (List.take n.toNat bufXs) = x0.toNat := by
                rw [← limbsVal_trimLenLoop bufXs n.toNat hnLen,
                  show trimLenLoop bufXs n.toNat = 1 from htn1, hcons]
                simp [limbsVal]
              have hValZ : (if tn = 0 then 0
                  else if neg = 0#64 then (limbsVal (List.take n.toNat bufXs) : Int)
                  else -(limbsVal (List.take n.toNat bufXs) : Int)) = -↑x0.toNat := by
                simp [htn1, hnegNz, hValEq]
              have hInRange : -(2 ^ 62 : Int) ≤ -↑x0.toNat ∧ (-↑x0.toNat : Int) < 2 ^ 62 := by
                omega
              have hSmall : ((0#64 - x0) <<< 1 ||| 1#64) = BitVec.ofInt 64 (2 * -↑x0.toNat + 1) :=
                bv64_ofInt_neg_enc hleX0
              have hIntRep : intRep ((0#64 - x0) <<< 1 ||| 1#64)
                  (if tn = 0 then 0
                  else if neg = 0#64 then ↑(limbsVal (List.take n.toNat bufXs))
                  else -↑(limbsVal (List.take n.toNat bufXs))) objs := by
                rw [hValZ, intRep]
                split
                · exact hSmall
                · rename_i hNot; exact absurd hInRange hNot
              rw [hx0]
              change Q ((0#64 - x0) <<< 1 ||| 1#64, PUnit.unit) m
              exact hQ _ st objs m (by simp [RtC0State.PreservesMeta])
                (Nat.le_refl _) hb48 hIntRep (fun _ => rfl)
                (fun h => by rw [hValZ] at h; omega) hm
          · ftactic =>
              rename_i _ _ _ htn1Bit hnegNz
              change neg ≠ 0#64 at hnegNz
              have htn1 : tn = 1 := by
                have := congrArg BitVec.toNat htn1Bit
                rwa [htnMod] at this
              have hpow62 : (1#64).toNat * 2 ^ (62 : Nat) % 2 ^ 64 = 2 ^ 62 := by decide
              have hnle62 : ¬ bufXs[0 / 8].toNat ≤ 2 ^ 62 := fun h => hc (hpow62.symm ▸ h)
              have h1LeBuf : 1 ≤ bufXs.length := htn1 ▸ Nat.le_trans htnLeN hnLen
              have hValEq : limbsVal (List.take n.toNat bufXs) = bufXs[0 / 8].toNat := by
                rw [← limbsVal_trimLenLoop bufXs n.toNat hnLen,
                  show trimLenLoop bufXs n.toNat = 1 from htn1]
                rcases bufXs with _ | ⟨x0, _⟩
                · exact absurd h1LeBuf (by decide)
                · simp [limbsVal]
              have hBig : (if tn = 0 then 0
                  else if neg = 0#64 then (limbsVal (List.take n.toNat bufXs) : Int)
                  else -(limbsVal (List.take n.toNat bufXs) : Int)) < -(2 ^ 62 : Int) ∨
                  (2 ^ 62 : Int) ≤ (if tn = 0 then 0
                  else if neg = 0#64 then (limbsVal (List.take n.toNat bufXs) : Int)
                  else -(limbsVal (List.take n.toNat bufXs) : Int)) := by
                simp only [htn1, hnegNz, ↓reduceIte, hValEq]
                omega
              exact int_from_limbs_mpz Γ hNatAlloc hCopy rt neg buf n st bufXs objs R Q X m
                hnLen hnMax hb48 (by omega) hBig (hfree hBig) hm hQ
        · ftactic =>
            rename_i htnNz
            have htnPos : 0 < tn := Nat.pos_of_ne_zero fun h =>
              htnNz (by change BitVec.ofNat 64 tn = 0#64; rw [h])
            have htnNe1N : tn ≠ 1 := fun h =>
              hc (by change BitVec.ofNat 64 tn = 1#64; rw [h])
            have h2Le : 2 ≤ tn := by omega
            have hValGe : 2 ^ 64 ≤ limbsVal (List.take n.toNat bufXs) := by
              rw [← limbsVal_trimLenLoop bufXs n.toNat hnLen]
              exact limbsVal_take_ge_pow64 hnLen rfl h2Le
            have hBig : (if tn = 0 then 0
                else if neg = 0#64 then (limbsVal (List.take n.toNat bufXs) : Int)
                else -(limbsVal (List.take n.toNat bufXs) : Int)) < -(2 ^ 62 : Int) ∨
                (2 ^ 62 : Int) ≤ (if tn = 0 then 0
                else if neg = 0#64 then (limbsVal (List.take n.toNat bufXs) : Int)
                else -(limbsVal (List.take n.toNat bufXs) : Int)) := by
              by_cases hneg : neg = 0#64 <;> simp only [Nat.ne_of_gt htnPos, hneg, ↓reduceIte] <;>
                omega
            exact int_from_limbs_mpz Γ hNatAlloc hCopy rt neg buf n st bufXs objs R Q X m
              hnLen hnMax hb48 htnPos hBig (hfree hBig) hm hQ

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
