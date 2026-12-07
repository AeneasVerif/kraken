/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_nat_alloc
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Lib.AllocCompat
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ProofKit

/-!
# WP Soundness Proof for `lcnf_nat_alloc` (`Runtime.Proofs.BigNum.lcnf_nat_alloc`)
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
open LeanQbe.T.LeanLCNF.Runtime.Spec.Lib
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem mpz_alloc_header (csSz p : BitVec 64) (cap : Nat) (limbs : List (BitVec 64)) :
    ((1#64 ||| (csSz <<< (32#32).signExtend 64)) ||| ((250#64) <<< (56#32).signExtend 64)) =
      ({ addr := p, rc := 1#32, csSz := csSz.toNat, other := 0, tag := mpzTag,
         cap := cap, arrSize := cap, limbs := limbs } : LcnfObj).header := by
  simp only [LcnfObj.header, mpzTag]
  have h1 : (BitVec.signExtend 64 32#32 : BitVec 64) = 32#64 := rfl
  have h2 : (BitVec.signExtend 64 56#32 : BitVec 64) = 56#64 := rfl
  have h3 : (BitVec.ofNat 64 (1#32).toNat : BitVec 64) = 1#64 := rfl
  have h4 : (0#64 <<< 48 : BitVec 64) = 0#64 := rfl
  rw [h1, h2, h3, h4, BitVec.or_zero, BitVec.ofNat_toNat]
  rfl

private theorem mpz_alloc_meta (cap p : BitVec 64) (csSz : Nat) (limbs : List (BitVec 64)) :
    (cap ||| (cap <<< (32#32).signExtend 64)) =
      ({ addr := p, rc := 1#32, csSz := csSz, other := 0, tag := mpzTag,
         cap := cap.toNat, arrSize := cap.toNat, limbs := limbs } : LcnfObj).mpzMeta := by
  simp only [LcnfObj.mpzMeta]
  have h1 : (BitVec.signExtend 64 32#32 : BitVec 64) = 32#64 := rfl
  rw [h1, BitVec.ofNat_toNat]
  rfl

private theorem mpz_alloc_obj_wf (p : BitVec 64) (csSz cap : Nat)
    (hpNz : p ≠ 0#64) (hpAlign : p.toNat % 8 = 0)
    (hCsSz : csSz < 65536) (hCapGe : 1 ≤ cap) (hCapLe : cap ≤ 33554429) :
    ({ addr := p, rc := 1#32, csSz := csSz, other := 0, tag := mpzTag,
       cap := cap, arrSize := cap, limbs := List.replicate cap 0#64 } : LcnfObj).Wf := by
  refine ⟨hpNz, hpAlign, ?_, hCsSz, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [mpzTag]
  · simp [LcnfObj.totalBytes, mpzTag, arrayTag, sarrayTag, stringTag, rtMinObjBytes]
  · simp [LcnfObj.totalBytes, mpzTag, arrayTag, sarrayTag, stringTag, rtMaxObjBytes]; omega
  · simp [LcnfObj.totalBytes, mpzTag, arrayTag, sarrayTag, stringTag]
  · simp only [mpzTag, closureTag, arrayTag, sarrayTag, stringTag]
    refine ⟨?_, hCapLe, by omega⟩
    simp

private theorem zero_loop_idx_addr (p : BitVec 64) (idx : Nat) :
    p + (2#64 + BitVec.ofNat 64 idx) * 8#64 = (p + 16#64) + BitVec.ofNat 64 (8 * idx) := by
  rw [BitVec.add_mul, show (2#64 * 8#64 : BitVec 64) = 16#64 from rfl, BitVec.add_assoc]
  congr 1
  congr 1
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

private theorem outsideSliceAgrees_zeroPrefix (idx : Nat) (limbs : List (BitVec 64)) :
    OutsideSliceAgrees 0 idx limbs (List.replicate idx 0#64 ++ List.drop idx limbs) := by
  intro i hi
  rcases hi with h0 | hle
  · omega
  · rw [List.getElem?_append_right (by simp only [List.length_replicate]; exact hle),
      List.length_replicate, List.getElem?_drop, Nat.add_sub_cancel' hle]

private theorem replicate_append_one (n : Nat) (x : BitVec 64) :
    List.replicate n x ++ [x] = List.replicate (n + 1) x := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    by_cases h : i < n
    · simp [h]
    · have : i = n := by simp at hi; omega
      subst this; simp

private theorem alloc_nat_body (Γ : Env)
    (hAlloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec)
    (rt capVal csSzVal : BitVec 64) (st : RtC0State) (R : Mem 64 → Prop)
    (Q : Val i64 × PUnit → Mem 64 → Prop)
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop) (m : Mem 64)
    (hCapGe : 1 ≤ capVal.toNat) (hCapLe : capVal.toNat ≤ 33554429) (hCsSz : csSzVal.toNat < 65536)
    (hb48 : st.Bounded48)
    (hfree : st.hasFree (16 + 8 * capVal.toNat) ∨ 16 + 8 * capVal.toNat ≤ st.rem)
    (hm : (rtC0Inv rt st ⋆ R) m)
    (hQ : ∀ (p : BitVec 64) (st' : RtC0State) (m' : Mem 64),
      let obj : LcnfObj := {
        addr := p, rc := 1#32, csSz := csSzVal.toNat, other := 0, tag := mpzTag,
        cap := capVal.toNat, arrSize := capVal.toNat,
        limbs := List.replicate capVal.toNat 0#64
      }
      obj.Wf → p &&& 1#64 = 0#64 → st'.PreservesMeta st → st'.rem ≤ st.rem →
      st.rem - (16 + 8 * capVal.toNat) ≤ st'.rem →
      st'.Bounded48 → (rtC0Inv rt st' ⋆ lcnfObjMem obj ⋆ R) m' → Q (p, ()) m') :
    wp Γ Q X
      ((Blocks.cons (rs := [Ty.bits 64])
            (fun (p : Tup Val [Ty.bits 64]) =>
              Expr.call (as := [Ty.bits 64, Ty.bits 64]) (bs := [Ty.bits 64]) "lcnf_alloc"
                (Arg.var rt, Arg.var (16#64 + 8#64 * capVal), PUnit.unit)
                fun (p_1 : Tup Val [Ty.bits 64]) =>
                Expr.let_
                  { sig := [Ty.bits 32], code := OpCode.sext 32 64,
                    args := (Arg.imm 32, ()) } fun p_2 =>
                  Expr.let_
                    { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.shl (Ty.bits 64),
                      args := (Arg.var p.fst, Arg.var p_2.fst, ()) } fun p =>
                    Expr.let_
                      { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.or (Ty.bits 64),
                        args := (Arg.imm 1, Arg.var p.fst, ()) } fun p =>
                      Expr.let_
                        { sig := [Ty.bits 32], code := OpCode.sext 32 64,
                          args := (Arg.imm 56, ()) } fun p_3 =>
                        Expr.let_
                          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.shl (Ty.bits 64),
                            args := (Arg.imm 250, Arg.var p_3.fst, ()) } fun p_4 =>
                          Expr.let_
                            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.or (Ty.bits 64),
                              args := (Arg.var p.fst, Arg.var p_4.fst, ()) } fun p =>
                            Expr.store (Arg.var p.fst) (Arg.var p_1.fst)
                              (Expr.let_
                                { sig := [Ty.bits 64, Ty.bits 64],
                                  code := OpCode.add (Ty.bits 64),
                                  args := (Arg.var p_1.fst, Arg.imm 8, ()) } fun p =>
                                Expr.let_
                                  { sig := [Ty.bits 32], code := OpCode.sext 32 64,
                                    args := (Arg.imm 32, ()) } fun p_5 =>
                                  Expr.let_
                                    { sig := [Ty.bits 64, Ty.bits 64],
                                      code := OpCode.shl (Ty.bits 64),
                                      args := (Arg.var capVal, Arg.var p_5.fst, ()) } fun p_6 =>
                                    Expr.let_
                                      { sig := [Ty.bits 64, Ty.bits 64],
                                        code := OpCode.or (Ty.bits 64),
                                        args := (Arg.var capVal, Arg.var p_6.fst, ()) } fun p_7 =>
                                      Expr.store (Arg.var p_7.fst) (Arg.var p.fst)
                                        (Expr.group
                                          (fun (Js : Tup Cont [[Ty.bits 64]]) =>
                                            Blocks.cons (rs := [Ty.bits 64])
                                              (fun (p : Tup Val [Ty.bits 64]) =>
                                                Expr.let_
                                                  { sig := [Ty.bits 64, Ty.bits 64],
                                                    code := OpCode.cmp CmpOp.ult
                                                      (Ty.bits 64) Ty.bool,
                                                    args := (Arg.var p.fst,
                                                      Arg.var capVal, ()) }
                                                  fun p_8 =>
                                                  Expr.jnz (Arg.var p_8.fst)
                                                    (Expr.let_
                                                      { sig := [Ty.bits 64, Ty.bits 64],
                                                        code := OpCode.add (Ty.bits 64),
                                                        args := (Arg.imm 2,
                                                          Arg.var p.fst, ()) }
                                                      fun p_9 =>
                                                      Expr.let_
                                                        { sig := [Ty.bits 64, Ty.bits 64],
                                                          code := OpCode.mul (Ty.bits 64),
                                                          args := (Arg.var p_9.fst,
                                                            Arg.imm 8, ()) }
                                                        fun p_10 =>
                                                        Expr.let_
                                                          { sig := [Ty.bits 64, Ty.bits 64],
                                                            code := OpCode.add (Ty.bits 64),
                                                            args := (Arg.var p_1.fst,
                                                              Arg.var p_10.fst, ()) } fun p_11 =>
                                                          Expr.store (t := Ty.bits 64)
                                                            (Arg.imm 0) (Arg.var p_11.fst)
                                                            (Expr.let_
                                                              { sig := [Ty.bits 64, Ty.bits 64],
                                                                code := OpCode.add (Ty.bits 64),
                                                                args := (Arg.var p.fst,
                                                                  Arg.imm 1, ()) } fun p =>
                                                              Expr.jump Js.fst (Arg.var p.fst, ())))
                                                    (Expr.ret
                                                      (Arg.var p_1.fst, PUnit.unit)))
                                              Blocks.nil)
                                          fun Js => Expr.jump Js.fst (Arg.imm 0, ()))))
            Blocks.nil).get
        Member.here (csSzVal, ())) m := by
  have hszNat : (16#64 + 8#64 * capVal).toNat = 16 + 8 * capVal.toNat := by
    simp [BitVec.toNat_add, BitVec.toNat_mul]
  have hszAlign : align8 (16#64 + 8#64 * capVal).toNat = 16 + 8 * capVal.toNat := by
    rw [hszNat]; exact align8_of_mul8_add16 capVal.toNat
  sym =>
    ftactic => simp only [Blocks.get]
    fcall hAlloc
    · ftactic =>
        rename_i p st' m' hpNz hpAlign hMeta hRem hRemLo
        have hb48' : st'.Bounded48 := by
          simp only [RtC0State.PreservesMeta, RtC0State.Bounded48] at hMeta hb48 ⊢; simp_all
        rw [hszAlign] at hm
        have hmReg : (region p (16 + 8 * capVal.toNat) ⋆ (rtC0Inv rt st' ⋆ R)) m' := by
          framecalc
        obtain ⟨w0, w1, limbs, hLimbsLen, hmParts⟩ :=
          region_to_mpz_parts hCapGe hCapLe hmReg
        replace hm :
            (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ array64 (p + 16#64) limbs ⋆
              rtC0Inv rt st' ⋆ R) m' := by framecalc
      fsteps
      ftactic =>
        refine wp_while_mut_cursor64 0 capVal.toNat limbs
          (fun (_ : Unit) => ())
          (fun idx xs (_ : Unit) => xs = List.replicate idx 0#64 ++ List.drop idx limbs)
          (fun _ xs (_ : Unit) => array64 (p + 16#64) xs)
          (cell64 p ((1#64 ||| (csSzVal <<< (32#32).signExtend 64)) |||
              ((250#64) <<< (56#32).signExtend 64)) ⋆
            cell64 (p + 8#64) (capVal ||| (capVal <<< (32#32).signExtend 64)) ⋆
            rtC0Inv rt st' ⋆ R) ?_ ?_
        · intro J hJ
          sym =>
            fstep
            ftactic =>
              apply hJ 0 limbs () _
              · exact ⟨Nat.le_refl 0, Nat.zero_le _, Nat.le_of_eq hLimbsLen.symm, rfl,
                  outsideSliceAgrees_zeroPrefix 0 limbs, by simp⟩
              · framecalc
        · intro J idx xs _ ml hInv hmLoop hRec
          rcases hInv with ⟨_, hidxLe, _, hxsLen, _, hInvEq⟩
          sym =>
            fsteps_nogrp
            · fsteps
              ftactic =>
                have hlt : BitVec.toNat (BitVec.ofNat 64 idx) < capVal.toNat := by assumption
                have hidx : idx < capVal.toNat := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
                have hxsCap : xs.length = capVal.toNat := hxsLen.trans hLimbsLen
                clear hm
                replace hmLoop :
                    (array64 (p + 16#64) (List.take idx xs) ⋆
                      cell64 (p + (2#64 + BitVec.ofNat 64 idx) * 8#64) xs[idx] ⋆
                      array64 (p + 16#64 + BitVec.ofNat 64 (8 * (idx + 1)))
                        (List.drop (idx + 1) xs) ⋆
                      (cell64 p ((1#64 ||| (csSzVal <<< (32#32).signExtend 64)) |||
                          ((250#64) <<< (56#32).signExtend 64)) ⋆
                        cell64 (p + 8#64) (capVal ||| (capVal <<< (32#32).signExtend 64)) ⋆
                        rtC0Inv rt st' ⋆ R)) ml := by
                  rw [array64_split3 (p + 16#64) xs idx 1 (by omega)] at hmLoop
                  rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero,
                    show array64 (p + 16#64 + BitVec.ofNat 64 (8 * idx)) [xs[idx]] =
                      cell64 (p + 16#64 + BitVec.ofNat 64 (8 * idx)) xs[idx] by
                      simp only [array64, Std.ExtHashMap.sep_emp],
                    ← zero_loop_idx_addr p idx] at hmLoop
                  framecalc
              fstep
              fsteps
              ftactic =>
                have hlt : BitVec.toNat (BitVec.ofNat 64 idx) < capVal.toNat := by assumption
                have hidx : idx < capVal.toNat := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
                have htake : List.take idx xs = List.replicate idx 0#64 := by
                  rw [hInvEq, List.take_left' (by simp only [List.length_replicate])]
                have hdrop : List.drop (idx + 1) xs = List.drop (idx + 1) limbs := by
                  rw [hInvEq, List.drop_append,
                    show List.drop (idx + 1) (List.replicate idx 0#64) = [] from
                      List.drop_eq_nil_of_le
                        (by simp only [List.length_replicate]; exact Nat.le_succ idx),
                    List.nil_append, List.length_replicate,
                    show idx + 1 - idx = 1 by omega, List.drop_drop]
                  try rw [Nat.add_comm 1 idx]
                have hidx1 : BitVec.ofNat 64 idx + 1 = BitVec.ofNat 64 (idx + 1) := by
                  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
                rw [hidx1]
                refine hRec (idx + 1)
                  (List.replicate (idx + 1) 0#64 ++ List.drop (idx + 1) limbs)
                  () _ (by omega)
                  ⟨Nat.zero_le _, by omega, Nat.le_of_eq hLimbsLen.symm,
                    by simp [hLimbsLen]; omega,
                    outsideSliceAgrees_zeroPrefix (idx + 1) limbs, rfl⟩ ?_
                have hjoin := array64_join3 (p + 16#64) (List.replicate idx 0#64) [0#64]
                  (List.drop (idx + 1) limbs) idx 1 (by simp) (by simp)
                rw [replicate_append_one] at hjoin
                rw [← hjoin, show array64 (p + 16#64 + BitVec.ofNat 64 (8 * idx)) [0#64] =
                  cell64 (p + (2#64 + BitVec.ofNat 64 idx) * 8#64) 0#64 by
                  simp only [array64, Std.ExtHashMap.sep_emp, zero_loop_idx_addr],
                  ← htake, ← hdrop]
                framecalc
            · fsteps
              ftactic =>
                clear hm
                have hnlt : ¬ BitVec.toNat (BitVec.ofNat 64 idx) < capVal.toNat := by assumption
                have hidxEq : idx = capVal.toNat := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnlt
                  omega
                have hxsRep : xs = List.replicate capVal.toNat 0#64 := by
                  rw [hInvEq, hidxEq,
                    show List.drop capVal.toNat limbs = [] from
                      List.drop_eq_nil_of_le (Nat.le_of_eq hLimbsLen),
                    List.append_nil]
                rw [hxsRep] at hmLoop
                let obj : LcnfObj := {
                  addr := p, rc := 1#32, csSz := csSzVal.toNat, other := 0, tag := mpzTag,
                  cap := capVal.toNat, arrSize := capVal.toNat,
                  limbs := List.replicate capVal.toNat 0#64
                }
                have hObjMem : (rtC0Inv rt st' ⋆ lcnfObjMem obj ⋆ R) ml := by
                  have hh := mpz_alloc_header csSzVal p capVal.toNat
                    (List.replicate capVal.toNat 0#64)
                  have hm' := mpz_alloc_meta capVal p csSzVal.toNat
                    (List.replicate capVal.toNat 0#64)
                  change _ = obj.header at hh
                  change _ = obj.mpzMeta at hm'
                  have hmObj : (lcnfObjMem obj ⋆ (rtC0Inv rt st' ⋆ R)) ml := by
                    apply lcnfObjMem_mpz_intro (o := obj) rfl
                    rw [← hh, ← hm']
                    framecalc
                  framecalc
                have hwf : obj.Wf := mpz_alloc_obj_wf p csSzVal.toNat capVal.toNat hpNz hpAlign
                  hCsSz hCapGe hCapLe
                have hpEven : p &&& 1#64 = 0#64 := by
                  apply BitVec.eq_of_toNat_eq
                  simp [BitVec.toNat_and]
                  omega
                exact hQ p st' ml hwf hpEven hMeta hRem
                  (by rw [hszAlign] at hRemLo; exact hRemLo) hb48' hObjMem
    · ftactic => rw [hszAlign]; simp only [rtMinObjBytes]; omega
    · ftactic => rw [hszAlign]; simp only [rtMaxObjBytes]; omega

/-- `Γ`-parametric WP soundness proof for `lcnf_nat_alloc` against `lcnfNatAllocFullSpec`. -/
public theorem lcnf_nat_alloc_wp (Γ : Env)
    (hAlloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec) :
    ∀ xs m Q X, lcnfNatAllocFullSpec xs m Q X → Func.wp Γ lcnf_nat_alloc.body xs m Q X := by
  rintro ⟨rt, nlimbs, ⟨⟩⟩ m Q X ⟨st, R, hlim, hb48, hfree, hm, hQ⟩
  dsimp only [Func.wp, lcnf_nat_alloc, lcnf_nat_alloc_body]
  have hmax : nlimbs.toNat ≤ 33554429 := hlim
  have hcapGe : 1 ≤ max 1 nlimbs.toNat := Nat.le_max_left 1 _
  have hcapLe : max 1 nlimbs.toNat ≤ 33554429 := by omega
  sym =>
    fstep
    fsteps_nogrp
    · fsteps
      ftactic =>
        have hn0 : nlimbs = 0#64 := by assumption
        have hcap1 : max 1 nlimbs.toNat = 1 := by simp only [hn0]; decide
        have hto1 : (1#64 : BitVec 64).toNat = 1 := rfl
        have hcs1 : (16#64 + 8#64 * 1#64).toNat = 24 := rfl
        have hite1 : (if 16 + 8 * 1 < 65536 then 16 + 8 * 1 else 0) = 24 := by decide
        refine alloc_nat_body Γ hAlloc rt 1#64 (16#64 + 8#64 * 1#64) st R Q X m
          (by decide) (by decide) (by decide) hb48 ?_ hm ?_
        · rw [hto1]; simpa only [hcap1] using hfree
        · intro p st' m' obj hwf hpEven hMeta hRem hRemLo hB48 hmOut
          have hobjEq : obj = {
              addr := p, rc := 1#32,
              csSz := if 16 + 8 * max 1 nlimbs.toNat < 65536 then
                16 + 8 * max 1 nlimbs.toNat else 0,
              other := 0, tag := mpzTag, cap := max 1 nlimbs.toNat,
              arrSize := max 1 nlimbs.toNat,
              limbs := List.replicate (max 1 nlimbs.toNat) 0#64 } := by
            simp only [obj, hto1, hcs1, hcap1, hite1]
          rw [hobjEq] at hwf hmOut
          exact hQ p st' m' hwf hpEven hMeta hRem (by simpa [hto1, hcap1] using hRemLo) hB48 hmOut
    · fsteps
      · ftactic =>
          have hnNe : nlimbs ≠ 0#64 := by assumption
          have hlt65 : (BitVec.toNat 16#64 + BitVec.toNat 8#64 * nlimbs.toNat) % 2 ^ 64 <
              BitVec.toNat 65536#64 := by assumption
          have h1le : 1 ≤ nlimbs.toNat := Nat.pos_of_ne_zero fun h =>
            hnNe (BitVec.eq_of_toNat_eq h)
          have hmaxC : max 1 nlimbs.toNat = nlimbs.toNat := Nat.max_eq_right h1le
          have hszNat : (16#64 + 8#64 * nlimbs).toNat = 16 + 8 * nlimbs.toNat := by
            simp [BitVec.toNat_add, BitVec.toNat_mul]
          have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
          have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
          have h65 : (65536#64 : BitVec 64).toNat = 65536 := rfl
          rw [h16, h8, h65] at hlt65
          have hltNat : 16 + 8 * nlimbs.toNat < 65536 := by omega
          refine alloc_nat_body Γ hAlloc rt nlimbs (16#64 + 8#64 * nlimbs) st R Q X m
            h1le hmax (by omega) hb48 ?_ hm ?_
          · simpa only [hmaxC] using hfree
          · intro p st' m' obj hwf hpEven hMeta hRem hRemLo hB48 hmOut
            have hobjEq : obj = {
                addr := p, rc := 1#32,
                csSz := if 16 + 8 * max 1 nlimbs.toNat < 65536 then
                  16 + 8 * max 1 nlimbs.toNat else 0,
                other := 0, tag := mpzTag, cap := max 1 nlimbs.toNat,
                arrSize := max 1 nlimbs.toNat,
                limbs := List.replicate (max 1 nlimbs.toNat) 0#64 } := by
              simp only [obj, hmaxC, hszNat, hltNat, ite_true]
            rw [hobjEq] at hwf hmOut
            exact hQ p st' m' hwf hpEven hMeta hRem (by simpa [hmaxC] using hRemLo) hB48 hmOut
      · ftactic =>
          have hnNe : nlimbs ≠ 0#64 := by assumption
          have hge65 : ¬ (BitVec.toNat 16#64 + BitVec.toNat 8#64 * nlimbs.toNat) % 2 ^ 64 <
              BitVec.toNat 65536#64 := by assumption
          have h1le : 1 ≤ nlimbs.toNat := Nat.pos_of_ne_zero fun h =>
            hnNe (BitVec.eq_of_toNat_eq h)
          have hmaxC : max 1 nlimbs.toNat = nlimbs.toNat := Nat.max_eq_right h1le
          have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
          have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
          have h65 : (65536#64 : BitVec 64).toNat = 65536 := rfl
          rw [h16, h8, h65] at hge65
          have hgeNat : ¬ 16 + 8 * nlimbs.toNat < 65536 := by omega
          have hzero : (0#64 : BitVec 64).toNat = 0 := rfl
          refine alloc_nat_body Γ hAlloc rt nlimbs 0#64 st R Q X m
            h1le hmax (by decide) hb48 ?_ hm ?_
          · simpa only [hmaxC] using hfree
          · intro p st' m' obj hwf hpEven hMeta hRem hRemLo hB48 hmOut
            have hobjEq : obj = {
                addr := p, rc := 1#32,
                csSz := if 16 + 8 * max 1 nlimbs.toNat < 65536 then
                  16 + 8 * max 1 nlimbs.toNat else 0,
                other := 0, tag := mpzTag, cap := max 1 nlimbs.toNat,
                arrSize := max 1 nlimbs.toNat,
                limbs := List.replicate (max 1 nlimbs.toNat) 0#64 } := by
              simp only [obj, hmaxC, hzero, hgeNat, ite_false]
            rw [hobjEq] at hwf hmOut
            exact hQ p st' m' hwf hpEven hMeta hRem (by simpa [hmaxC] using hRemLo) hB48 hmOut

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
