/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- c0-scc: rt_scratch rt_scratch_cap bn_require_scratch lcnf_nat_alloc bn_dec_nat
-- c0-scc: bn_nat_from_limbs bn_nat_len bn_int_len bn_load_nat bn_load_int bn_sub_one

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Lib.AllocCompat
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Scratch, MPZ Allocation, Limb Accessor & `bn_sub_one` WP Proofs (`ScratchLoad`)

Coalesces the 11 leaf WP proofs for scratch-buffer accessors (`rt_scratch`, `rt_scratch_cap`,
`bn_require_scratch`), MPZ allocation/deallocation/packing (`lcnf_nat_alloc`, `bn_dec_nat`,
`bn_nat_from_limbs`), Nat/Int limb length & loading (`bn_nat_len`, `bn_int_len`, `bn_load_nat`,
`bn_load_int`), and single-limb decrement (`bn_sub_one`).

Zero `public section`, zero `public meta import`, zero legacy/hub imports, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Lib
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 1. Scratch Accessors (`rt_scratch`, `rt_scratch_cap`, `bn_require_scratch`) -/

/-- `Γ`-parametric WP soundness proof for `rt_scratch` against `rtScratchSpec`. -/
public theorem rt_scratch_wp (Γ : Env) :
    ∀ xs m Q X, rtScratchSpec xs m Q X → Func.wp Γ rt_scratch.body xs m Q X := by
  rintro ⟨rt, ⟨⟩⟩ m Q X ⟨scr, R, hm, hQ⟩
  dsimp only [Func.wp, rt_scratch, rt_scratch_body]
  sym => fsteps

/-- `Γ`-parametric WP soundness proof for `rt_scratch_cap` against `rtScratchCapSpec`. -/
public theorem rt_scratch_cap_wp (Γ : Env) :
    ∀ xs m Q X, rtScratchCapSpec xs m Q X → Func.wp Γ rt_scratch_cap.body xs m Q X := by
  rintro ⟨rt, ⟨⟩⟩ m Q X ⟨cap, R, hm, hQ⟩
  dsimp only [Func.wp, rt_scratch_cap, rt_scratch_cap_body]
  sym => fsteps

/-- `Γ`-parametric WP soundness proof for `bn_require_scratch` against `bnRequireScratchSpec`. -/
public theorem bn_require_scratch_wp (Γ : Env) :
    ∀ xs m Q X, bnRequireScratchSpec xs m Q X →
      Func.wp Γ bn_require_scratch.body xs m Q X := by
  rintro ⟨rt, need, ⟨⟩⟩ m Q X ⟨scr, cap, R, hscr, hneed, hm, hQ⟩
  dsimp only [Func.wp, bn_require_scratch, bn_require_scratch_body]
  sym => fsteps

/-! ## 2. MPZ Allocation (`lcnf_nat_alloc`) -/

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
       cap := cap, arrSize := cap, limbs := List.replicate cap 0#64 } : LcnfObj).Wf :=
  ⟨hpNz, hpAlign, by simp, hCsSz, by simp, by simp [mpzTag],
    by simp [LcnfObj.totalBytes, mpzTag, arrayTag, sarrayTag, stringTag, rtMinObjBytes],
    by simp [LcnfObj.totalBytes, mpzTag, arrayTag, sarrayTag, stringTag, rtMaxObjBytes]; omega,
    by simp [LcnfObj.totalBytes, mpzTag, arrayTag, sarrayTag, stringTag],
    by simp only [mpzTag, closureTag, arrayTag, sarrayTag, stringTag]
       exact ⟨by simp, hCapLe, by omega⟩⟩

private theorem zero_loop_idx_addr (p : BitVec 64) (idx : Nat) :
    p + (2#64 + BitVec.ofNat 64 idx) * 8#64 = (p + 16#64) + BitVec.ofNat 64 (8 * idx) := by
  rw [BitVec.add_mul, show (2#64 * 8#64 : BitVec 64) = 16#64 from rfl, BitVec.add_assoc]
  congr 1
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

private theorem replicate_append_one (n : Nat) (x : BitVec 64) :
    List.replicate n x ++ [x] = List.replicate (n + 1) x := by
  rw [List.replicate_succ', List.append_cancel_left_eq]

private theorem bounded48_of_preservesMeta {st st' : RtC0State}
    (hMeta : st'.PreservesMeta st) (hb48 : st.Bounded48) : st'.Bounded48 := by
  dsimp only [RtC0State.Bounded48] at hb48 ⊢
  rwa [← hMeta.2.2.2.1]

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
    rw [BitVec.toNat_add, BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
  have hszAlign : align8 (16#64 + 8#64 * capVal).toNat = 16 + 8 * capVal.toNat := by
    rw [hszNat]; exact align8_of_mul8_add16 capVal.toNat
  sym =>
    ftactic => simp only [Blocks.get_here]
    fcall hAlloc
    · ftactic =>
        rename_i p st' m' hpNz hpAlign hMeta hRem hRemLo
        have hb48' : st'.Bounded48 := bounded48_of_preservesMeta hMeta hb48
        rw [hszAlign] at hm
        have hmReg : (region p (16 + 8 * capVal.toNat) ⋆ (rtC0Inv rt st' ⋆ R)) m' := by fperm
        obtain ⟨w0, w1, limbs, hLimbsLen, hmParts⟩ :=
          region_to_mpz_parts hCapGe hCapLe hmReg
        replace hm :
            (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ array64 (p + 16#64) limbs ⋆
              rtC0Inv rt st' ⋆ R) m' := by fperm hmParts
      fsteps
      ftactic =>
        refine wp_while_record (α := Nat × List (BitVec 64))
          (fun q => (BitVec.ofNat 64 q.1, ()))
          (fun q => capVal.toNat - q.1)
          (fun q => q.1 ≤ capVal.toNat ∧ q.2.length = limbs.length ∧
            q.2 = List.replicate q.1 0#64 ++ List.drop q.1 limbs)
          (fun q => array64 (p + 16#64) q.2)
          (cell64 p ((1#64 ||| (csSzVal <<< (32#32).signExtend 64)) |||
              ((250#64) <<< (56#32).signExtend 64)) ⋆
            cell64 (p + 8#64) (capVal ||| (capVal <<< (32#32).signExtend 64)) ⋆
            rtC0Inv rt st' ⋆ R) ?_ ?_
        · intro J hJ
          sym =>
            fstep
            ftactic => exact hJ (0, limbs) _ ⟨Nat.zero_le _, rfl, by simp⟩ (by framecalc)
        · rintro J ⟨idx, xs⟩ ml ⟨hidxLe, hxsLen, hInvEq⟩ hmLoop hRec
          dsimp only at hidxLe hxsLen hInvEq hmLoop ⊢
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
                  rw [array64_split3 (p + 16#64) xs idx 1 (by omega),
                    List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero,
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
                    List.drop_eq_nil_of_le
                      (by simp only [List.length_replicate]; exact Nat.le_succ idx),
                    List.nil_append, List.length_replicate,
                    show idx + 1 - idx = 1 by omega, List.drop_drop]
                  try rw [Nat.add_comm 1 idx]
                rw [show BitVec.ofNat 64 idx + 1 = BitVec.ofNat 64 (idx + 1) from
                  (BitVec.ofNat_add idx 1).symm]
                refine hRec (idx + 1,
                    List.replicate (idx + 1) 0#64 ++ List.drop (idx + 1) limbs)
                  _ (by omega) ⟨by omega, by simp [hLimbsLen]; omega, rfl⟩ ?_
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
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnlt; omega
                have hxsRep : xs = List.replicate capVal.toNat 0#64 := by
                  rw [hInvEq, hidxEq, List.drop_eq_nil_of_le (Nat.le_of_eq hLimbsLen),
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
                  have hmObj : (lcnfObjMem obj ⋆ (rtC0Inv rt st' ⋆ R)) ml := by
                    apply lcnfObjMem_mpz_intro (o := obj) rfl
                    change _ = obj.header at hh
                    change _ = obj.mpzMeta at hm'
                    rw [← hh, ← hm']
                    framecalc
                  framecalc
                exact hQ p st' ml
                  (mpz_alloc_obj_wf p csSzVal.toNat capVal.toNat hpNz hpAlign hCsSz hCapGe hCapLe)
                  (bv64_and1_eq_zero_of_mod8 hpAlign) hMeta hRem (hszAlign ▸ hRemLo) hb48' hObjMem
    · ftactic => rw [hszAlign]; simp only [rtMinObjBytes]; omega
    · ftactic => rw [hszAlign]; simp only [rtMaxObjBytes]; omega

/-- `Γ`-parametric WP soundness proof for `lcnf_nat_alloc` against `lcnfNatAllocFullSpec`. -/
public theorem lcnf_nat_alloc_wp (Γ : Env)
    (hAlloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec) :
    ∀ xs m Q X, lcnfNatAllocFullSpec xs m Q X → Func.wp Γ lcnf_nat_alloc.body xs m Q X := by
  rintro ⟨rt, nlimbs, ⟨⟩⟩ m Q X ⟨st, R, hlim, hb48, hfree, hm, hQ⟩
  dsimp only [Func.wp, lcnf_nat_alloc, lcnf_nat_alloc_body]
  have hmax : nlimbs.toNat ≤ 33554429 := hlim
  let targetObj (p : BitVec 64) : LcnfObj := {
    addr := p, rc := 1#32,
    csSz := if 16 + 8 * max 1 nlimbs.toNat < 65536 then 16 + 8 * max 1 nlimbs.toNat else 0,
    other := 0, tag := mpzTag, cap := max 1 nlimbs.toNat, arrSize := max 1 nlimbs.toNat,
    limbs := List.replicate (max 1 nlimbs.toNat) 0#64 }
  sym =>
    fstep
    fsteps_nogrp
    · fsteps
      ftactic =>
        have hn0 : nlimbs = 0#64 := by assumption
        have hcap1 : max 1 nlimbs.toNat = 1 := by simp only [hn0]; decide
        have hto1 : (1#64 : BitVec 64).toNat = 1 := rfl
        refine alloc_nat_body Γ hAlloc rt 1#64 (16#64 + 8#64 * 1#64) st R Q X m
          (by decide) (by decide) (by decide) hb48 (by rw [hto1]; simpa only [hcap1] using hfree)
          hm ?_
        intro p st' m' obj hwf hpEven hMeta hRem hRemLo hB48 hmOut
        have hobjEq : obj = targetObj p := by
          simp only [obj, targetObj, hcap1, hto1]; rfl
        rw [hobjEq] at hwf hmOut
        exact hQ p st' m' hwf hpEven hMeta hRem (by simpa [hto1, hcap1] using hRemLo) hB48 hmOut
    · fsteps
      · ftactic =>
          have hnNe : ¬ nlimbs = 0#64 := by assumption
          have hlt65 : (BitVec.toNat 16#64 + BitVec.toNat 8#64 * nlimbs.toNat) % 2 ^ 64 <
              BitVec.toNat 65536#64 := by assumption
          have h1le : 1 ≤ nlimbs.toNat :=
            Nat.pos_of_ne_zero fun h => hnNe (BitVec.eq_of_toNat_eq h)
          have hmaxC : max 1 nlimbs.toNat = nlimbs.toNat := Nat.max_eq_right h1le
          have hszNat : (16#64 + 8#64 * nlimbs).toNat = 16 + 8 * nlimbs.toNat := by
            rw [BitVec.toNat_add, BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
          have hltNat : 16 + 8 * nlimbs.toNat < 65536 := by
            change (16 + 8 * nlimbs.toNat) % 2 ^ 64 < 65536 at hlt65; omega
          refine alloc_nat_body Γ hAlloc rt nlimbs (16#64 + 8#64 * nlimbs) st R Q X m
            h1le hmax (by omega) hb48 (by simpa only [hmaxC] using hfree) hm ?_
          intro p st' m' obj hwf hpEven hMeta hRem hRemLo hB48 hmOut
          have hobjEq : obj = targetObj p := by
            simp only [obj, targetObj, hmaxC, hszNat, hltNat, ↓reduceIte]
          rw [hobjEq] at hwf hmOut
          exact hQ p st' m' hwf hpEven hMeta hRem (by simpa [hmaxC] using hRemLo) hB48 hmOut
      · ftactic =>
          have hnNe : ¬ nlimbs = 0#64 := by assumption
          have hge65 : ¬ (BitVec.toNat 16#64 + BitVec.toNat 8#64 * nlimbs.toNat) % 2 ^ 64 <
              BitVec.toNat 65536#64 := by assumption
          have h1le : 1 ≤ nlimbs.toNat :=
            Nat.pos_of_ne_zero fun h => hnNe (BitVec.eq_of_toNat_eq h)
          have hmaxC : max 1 nlimbs.toNat = nlimbs.toNat := Nat.max_eq_right h1le
          have hgeNat : ¬ 16 + 8 * nlimbs.toNat < 65536 := by
            change ¬ (16 + 8 * nlimbs.toNat) % 2 ^ 64 < 65536 at hge65; omega
          refine alloc_nat_body Γ hAlloc rt nlimbs 0#64 st R Q X m
            h1le hmax (by decide) hb48 (by simpa only [hmaxC] using hfree) hm ?_
          intro p st' m' obj hwf hpEven hMeta hRem hRemLo hB48 hmOut
          have hobjEq : obj = targetObj p := by
            simp only [obj, targetObj, hmaxC, hgeNat, ↓reduceIte]; rfl
          rw [hobjEq] at hwf hmOut
          exact hQ p st' m' hwf hpEven hMeta hRem (by simpa [hmaxC] using hRemLo) hB48 hmOut

/-! ## 3. MPZ Decrement & Packing (`bn_dec_nat`, `bn_nat_from_limbs`) -/

private theorem rc_signExtend_toInt (rc : BitVec 32) :
    (BitVec.signExtend 64 rc).toInt = rc.toInt := by
  rw [BitVec.toInt_signExtend]
  simp only [Nat.min_eq_right (by decide : 32 ≤ 64)]
  have hge : -2 ^ (32 - 1) ≤ rc.toInt := BitVec.le_toInt rc
  have hlt : rc.toInt < 2 ^ (32 - 1) := BitVec.toInt_lt
  have hpow31 : (2 : Int) ^ (32 - 1) = 2147483648 := by decide
  rw [hpow31] at hge hlt
  rw [Int.bmod, show (↑(2 ^ 32 : Nat) : Int) = 4294967296 from by decide]
  dsimp only
  split <;> omega

/-- `Γ`-parametric WP soundness proof for `bn_dec_nat` against `bnDecNatSpec`. -/
public theorem bn_dec_nat_wp (Γ : Env)
    (hDecCold : Γ.Has "lcnf_dec_ref_cold" lcnfDecRefColdSpec) :
    ∀ xs m Q X, bnDecNatSpec xs m Q X → Func.wp Γ bn_dec_nat.body xs m Q X := by
  rintro ⟨rt, x, ⟨⟩⟩ m Q X h
  dsimp only [Func.wp, bn_dec_nat, bn_dec_nat_body]
  dsimp only [bnDecNatSpec] at h
  split at h
  · sym => fstep; fsteps_nogrp
  · rename_i hx1
    have hx0 : (x &&& 1#64) = 0#64 := Classical.not_not.mp hx1
    obtain ⟨st, objs, R, hcap, hm, ⟨obj, hIn, haddr⟩, hwf, hclosed, hrc, hQ⟩ := h
    obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hIn
    have hwfObj : obj.Wf := hwf obj hIn
    have hrc32 : obj.header.setWidth 32 = obj.rc := LcnfObj.header_setWidth32 obj hwfObj
    rw [lcnfHeap_focus objs hlt, heq, RtCommon.lcnfObjMem_eq_header_body, haddr] at hm
    sym =>
      fsteps
      · ftactic =>
          have hgt1 : 1 < obj.rc.toInt := by
            have hc1 : (BitVec.ofNat 64 1).slt (BitVec.signExtend 64 obj.rc) = true := by
              rw [← hrc32]; assumption
            rw [BitVec.slt] at hc1
            simp only [decide_eq_true_eq, rc_signExtend_toInt] at hc1
            exact hc1
          have hsw : BitVec.setWidth 32 (BitVec.signExtend 64
              (BitVec.setWidth 32 obj.header) - 1#64) =
              BitVec.ofNat 32 (obj.rc.toNat - 1) := by
            rw [hrc32]
            apply BitVec.eq_of_toNat_eq
            have hmsb : obj.rc.msb = false := by
              have hc := BitVec.toInt_eq_msb_cond obj.rc
              cases hm0 : obj.rc.msb <;> rw [hm0] at hc <;> simp at hc <;> omega
            have hc := BitVec.toInt_eq_msb_cond obj.rc
            rw [hmsb] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
            have hltRc := obj.rc.isLt
            have hse : (BitVec.signExtend 64 obj.rc).toNat = obj.rc.toNat := by
              have hcon := BitVec.toInt_eq_msb_cond (BitVec.signExtend 64 obj.rc)
              rw [rc_signExtend_toInt] at hcon
              have h64 := (BitVec.signExtend 64 obj.rc).isLt
              cases hms : (BitVec.signExtend 64 obj.rc).msb <;>
                (rw [hms] at hcon; simp only [Bool.false_eq_true, ↓reduceIte] at hcon; omega)
            rw [BitVec.toNat_setWidth, BitVec.toNat_sub, hse, BitVec.toNat_ofNat,
              BitVec.toNat_ofNat,
              show (2 ^ 64 - 1 % 2 ^ 64 + obj.rc.toNat) % 2 ^ 64 = obj.rc.toNat - 1 by omega,
              Nat.mod_eq_of_lt (by omega)]
          have hhdr : (obj.header &&& 18446744069414584320#64 |||
              BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.signExtend 64
                (BitVec.setWidth 32 obj.header) - 1#64))) =
              (obj.withRc (obj.rc - 1#32)).header := by
            rw [hsw]; exact LcnfObj.header_dec_rc obj hwfObj hgt1
          refine hQ st (objs.set idx (obj.withRc (obj.rc - 1#32))) _
            (Or.inr (Or.inr (Or.inl ⟨hx0, idx, hlt, heq ▸ haddr, heq ▸ hgt1, rfl, by rw [heq]⟩)))
            ?_
          have hlt' : idx < (objs.set idx (obj.withRc (obj.rc - 1#32))).length := by simp [hlt]
          rw [lcnfHeap_focus (objs.set idx (obj.withRc (obj.rc - 1#32))) hlt',
            List.getElem_set_self hlt', List.take_set_of_le (Nat.le_refl _),
            List.drop_set_of_lt (Nat.lt_succ_self _), RtCommon.lcnfObjMem_eq_header_body,
            show (obj.withRc (obj.rc - 1#32)).addr = obj.addr from rfl,
            RtCommon.lcnfObjBody_withRc, haddr, ← hhdr]
          fperm
      · ftactic =>
          rw [← haddr, ← RtCommon.lcnfObjMem_eq_header_body, ← heq,
            ← lcnfHeap_focus objs hlt] at hm
          have hrc1 : obj.rc = 1#32 := by
            have hc1 : BitVec.signExtend 64 (BitVec.setWidth 32 obj.header) =
                BitVec.ofNat 64 1 := by assumption
            rw [hrc32] at hc1
            exact BitVec.eq_of_toInt_eq (by rw [← rc_signExtend_toInt, hc1]; rfl)
          apply wp_call_of
          apply hDecCold
          exact ⟨hx0, st, objs, R, hcap, hm, ⟨obj, hIn, haddr, hrc1⟩, hwf, hclosed,
            hrc obj hIn haddr hrc1, fun st' objs' m' h1 h2 h3 hm' => by
              sym =>
                fsteps
                ftactic => exact hQ st' objs' m' (Or.inr (Or.inr (Or.inr ⟨hx0, h1, h2, h3⟩))) hm'⟩
      · ftactic =>
          rw [← haddr, ← RtCommon.lcnfObjMem_eq_header_body, ← heq,
            ← lcnfHeap_focus objs hlt] at hm
          have hnn : 0 ≤ obj.rc.toInt := hwfObj.2.2.1
          have hle1 : obj.rc.toInt ≤ 1 := by
            have hns : (BitVec.ofNat 64 1).slt (BitVec.signExtend 64
                (BitVec.setWidth 32 obj.header)) = false := by assumption
            rw [hrc32, BitVec.slt] at hns
            simp only [decide_eq_false_iff_not, rc_signExtend_toInt] at hns
            change ¬ ((1 : Int) < obj.rc.toInt) at hns
            omega
          have hne1 : obj.rc ≠ 1#32 := fun h1 => by
            have hne : ¬ BitVec.signExtend 64 (BitVec.setWidth 32 obj.header) =
                BitVec.ofNat 64 1 := by assumption
            rw [hrc32, h1] at hne; exact hne rfl
          have hrc0 : obj.rc = 0#32 := BitVec.eq_of_toInt_eq (by
            have hneI : obj.rc.toInt ≠ 1 := fun h1 => hne1 (BitVec.eq_of_toInt_eq h1)
            change obj.rc.toInt = 0; omega)
          exact hQ st objs m (Or.inr (Or.inl ⟨hx0, obj, hIn, haddr, hrc0, rfl, rfl⟩)) hm

private theorem trimLenLoop_last_nz (xs : List (BitVec 64)) (n : Nat) :
    0 < trimLenLoop xs n → xs[trimLenLoop xs n - 1]! ≠ 0#64 := by
  induction n with
  | zero => simp [trimLenLoop]
  | succ k ih =>
    intro hpos
    unfold trimLenLoop at hpos ⊢
    split at hpos <;> split
    · exact ih hpos
    · contradiction
    · contradiction
    · rename_i hne _; simpa using hne

private theorem nat_from_limbs_mpz (Γ : Env)
    (hNatAlloc : Γ.Has "lcnf_nat_alloc" lcnfNatAllocSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (rt buf n : BitVec 64) (st : RtC0State) (bufXs : List (BitVec 64))
    (objs : List LcnfObj) (R : Mem 64 → Prop) (Q : Post [Ty.bits 64]) (X : XPost) (m : Mem 64)
    (hnLen : n.toNat ≤ bufXs.length) (hnMax : n.toNat ≤ mpzMaxLimbs) (hb48 : st.Bounded48)
    (htnPos : 0 < trimLenLoop bufXs n.toNat)
    (hBig : 2 ^ 63 ≤ limbsVal (List.take n.toNat bufXs))
    (hfree : st.hasFree (16 + 8 * trimLenLoop bufXs n.toNat) ∨
      16 + 8 * trimLenLoop bufXs n.toNat ≤ st.rem)
    (hm : (rtC0Inv rt st ⋆ array64 buf bufXs ⋆ lcnfHeap objs ⋆ R) m)
    (hQ : ∀ (p : BitVec 64) (st' : RtC0State) (objs' : List LcnfObj) (m' : Mem 64),
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      natRep p (limbsVal (List.take n.toNat bufXs)) objs' →
      (limbsVal (List.take n.toNat bufXs) < 2 ^ 63 → objs' = objs) →
      (2 ^ 63 ≤ limbsVal (List.take n.toNat bufXs) →
        ∃ newObj, newObj.addr = p ∧
          mpzNatCanon newObj (limbsVal (List.take n.toNat bufXs)) ∧ objs' = newObj :: objs) →
      (rtC0Inv rt st' ⋆ array64 buf bufXs ⋆ lcnfHeap objs' ⋆ R) m' → Q (p, PUnit.unit) m') :
    wp Γ Q X
      ((Blocks.cons (ts := []) (rs := [Ty.bits 64])
            (fun (_ : Tup Val []) =>
              Expr.call (as := [Ty.bits 64, Ty.bits 64]) (bs := [Ty.bits 64])
                "lcnf_nat_alloc"
                (Arg.var rt, Arg.var (BitVec.ofNat 64 (trimLenLoop bufXs n.toNat)), PUnit.unit)
                fun (p_3 : Tup Val [Ty.bits 64]) =>
                Expr.let_
                  { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                    args := (Arg.var p_3.fst, Arg.imm 16, PUnit.unit) } fun p_4 =>
                  Expr.call (as := [Ty.bits 64, Ty.bits 64, Ty.bits 64]) (bs := [])
                    "bn_copy"
                    (Arg.var p_4.fst, Arg.var buf,
                      Arg.var (BitVec.ofNat 64 (trimLenLoop bufXs n.toNat)), PUnit.unit)
                    fun _ => Expr.ret (Arg.var p_3.fst, PUnit.unit))
            Blocks.nil).get
        Member.here PUnit.unit) m := by
  let tn := trimLenLoop bufXs n.toNat
  have htnLeN : tn ≤ n.toNat := trimLenLoop_le bufXs n.toNat
  have htnLeBuf : tn ≤ bufXs.length := Nat.le_trans htnLeN hnLen
  have htnLeMax : tn ≤ mpzMaxLimbs := Nat.le_trans htnLeN hnMax
  have htnLt64 : tn < 2 ^ 64 := Nat.lt_of_le_of_lt htnLeN n.isLt
  have htnMod : (BitVec.ofNat 64 tn).toNat = tn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64]
  have hmax1 : max 1 tn = tn := Nat.max_eq_right htnPos
  sym =>
    ftactic => simp only [Blocks.get_here]
    fcall hNatAlloc
    · ftactic =>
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
      fsteps
      fcall hCopy
      ftactic =>
        rename_i mCopy
        let newLimbs := List.take tn bufXs
        let newObj : LcnfObj := {
          addr := p, rc := allocObj.rc, csSz := allocObj.csSz, other := 0, tag := mpzTag,
          cap := tn, arrSize := tn, limbs := newLimbs
        }
        have hNewLen : newLimbs.length = tn := by simp [newLimbs, htnLeBuf]
        have hLimbsEq : List.take tn bufXs ++ List.drop tn allocObj.limbs = newLimbs := by
          rw [List.drop_eq_nil_of_le (by simp [allocObj, htnMod, hmax1]), List.append_nil]
        have hNewWf : newObj.Wf := mpz_wf_of_limbs hwf rfl rfl rfl rfl rfl
          (by dsimp [newObj]; decide)
          (by dsimp [newObj, allocObj]; rw [htnMod, hmax1])
          (by dsimp [newObj, allocObj]; rw [htnMod, hmax1]) hNewLen
        have hLastNz : newObj.limbs.getLast! ≠ 0#64 := by
          have hne : newLimbs ≠ [] := fun he => by
            have := congrArg List.length he; simp [hNewLen] at this; omega
          rw [list_getLast!_eq_getLast _ hne]
          have hgl : newLimbs.getLast hne = newLimbs[tn - 1] := by
            rw [List.getLast_eq_getElem]; congr 1; simp [hNewLen]
          change newLimbs.getLast hne ≠ 0#64
          rw [hgl, show newLimbs[tn - 1] = bufXs[tn - 1]! by
            simp only [newLimbs, List.getElem_take]
            exact (getElem!_pos bufXs (tn - 1) (by omega)).symm]
          exact trimLenLoop_last_nz bufXs n.toNat htnPos
        have hValEq : limbsVal newObj.limbs = limbsVal (List.take n.toNat bufXs) :=
          limbsVal_trimLenLoop bufXs n.toNat hnLen
        have hCanon : mpzNatCanon newObj (limbsVal (List.take n.toNat bufXs)) :=
          ⟨hNewWf, rfl, rfl, hNewLen.symm, hNewLen ▸ htnPos, hNewLen ▸ htnLeMax,
            hLastNz, hValEq, hBig⟩
        have hNotLt : ¬ limbsVal (List.take n.toNat bufXs) < 2 ^ 63 := by omega
        have hNatRep : natRep p (limbsVal (List.take n.toNat bufXs)) (newObj :: objs) := by
          simp only [natRep, hNotLt, ↓reduceIte]
          exact ⟨hpEven, newObj, List.mem_cons_self, rfl, hCanon⟩
        have hmOut :
            (rtC0Inv rt st' ⋆ array64 buf bufXs ⋆ lcnfHeap (newObj :: objs) ⋆ R) mCopy := by
          have hhEq : newObj.header = allocObj.header := rfl
          have hmEq : newObj.mpzMeta = allocObj.mpzMeta := by
            simp only [LcnfObj.mpzMeta, newObj, allocObj, htnMod, hmax1]
          have hmObj : (lcnfObjMem newObj ⋆
              (rtC0Inv rt st' ⋆ array64 buf bufXs ⋆ lcnfHeap objs ⋆ R)) mCopy := by
            apply lcnfObjMem_mpz_intro (o := newObj) rfl
            rw [hhEq, hmEq]
            change (cell64 p allocObj.header ⋆ cell64 (p + 8#64) allocObj.mpzMeta ⋆
              array64 (p + 16#64) newLimbs ⋆ _) mCopy
            rw [← hLimbsEq, ← htnMod]
            framecalc using hm
          rw [lcnfHeap_cons_eq]
          framecalc using hmObj
        exact hQ p st' (newObj :: objs) mCopy hMeta hRem hb48' hNatRep
          (fun hlt => absurd hlt hNotLt)
          (fun _ => ⟨newObj, rfl, hCanon, rfl⟩) hmOut

/-- `Γ`-parametric WP soundness proof for `bn_nat_from_limbs` against `bnNatFromLimbsSpec`. -/
public theorem bn_nat_from_limbs_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hNatAlloc : Γ.Has "lcnf_nat_alloc" lcnfNatAllocSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, bnNatFromLimbsSpec xs m Q X → Func.wp Γ bn_nat_from_limbs.body xs m Q X := by
  rintro ⟨rt, buf, n, ⟨⟩⟩ m Q X ⟨st, bufXs, objs, R, hnLen, hnMax, hb48, hfree, hm, hQ⟩
  dsimp only [Func.wp, bn_nat_from_limbs, bn_nat_from_limbs_body]
  let tn := trimLenLoop bufXs n.toNat
  have htnLeN : tn ≤ n.toNat := trimLenLoop_le bufXs n.toNat
  have htnLt64 : tn < 2 ^ 64 := Nat.lt_of_le_of_lt htnLeN n.isLt
  have htnMod : (BitVec.ofNat 64 tn).toNat = tn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64]
  sym =>
    fcall hTrim
    · fsteps_nogrp
      · fsteps
        ftactic =>
          have htzBit : BitVec.ofNat 64 tn = 0#64 := by assumption
          have htz : tn = 0 := htnMod ▸ congrArg BitVec.toNat htzBit
          have hVal0 : limbsVal (List.take n.toNat bufXs) = 0 := by
            rw [← limbsVal_trimLenLoop bufXs n.toNat hnLen,
              show trimLenLoop bufXs n.toNat = 0 from htz]; rfl
          have hNatRep : natRep 1#64 (limbsVal (List.take n.toNat bufXs)) objs := by
            rw [hVal0]; simp only [natRep, show (0 : Nat) < 2 ^ 63 by decide, ↓reduceIte]
          exact hQ 1#64 st objs m (preservesMeta_refl st) (Nat.le_refl _) hb48 hNatRep
            (fun _ => rfl) (fun h => by omega) hm
      · fstep
        fsteps_nogrp
        · ftactic =>
            rename_i htnNz htn1Bit
            have htn1 : tn = 1 := htnMod ▸ congrArg BitVec.toNat htn1Bit
            have hpow63 : (1#64).toNat * 2 ^ (63 : Nat) % 2 ^ 64 = 2 ^ 63 := by decide
            have hlt63 : bufXs[0 / 8].toNat < 2 ^ 63 := hpow63 ▸ hc
            have h1LeBuf : 1 ≤ bufXs.length := htn1 ▸ Nat.le_trans htnLeN hnLen
            have hGet : ∃ x0 xs, bufXs = x0 :: xs := match hxs : bufXs with
              | [] => absurd h1LeBuf (by simp [hxs])
              | x0 :: xs => ⟨x0, xs, rfl⟩
            rcases hGet with ⟨x0, xs, hcons⟩
            have hx0 : bufXs[0 / 8] = x0 := by subst hcons; simp
            have hltX0 : x0.toNat < 2 ^ 63 := hx0 ▸ hlt63
            have hValEq : limbsVal (List.take n.toNat bufXs) = x0.toNat := by
              rw [← limbsVal_trimLenLoop bufXs n.toNat hnLen,
                show trimLenLoop bufXs n.toNat = 1 from htn1, hcons]
              simp [limbsVal]
            have hValLt : limbsVal (List.take n.toNat bufXs) < 2 ^ 63 := hValEq ▸ hltX0
            have hNatRep : natRep (x0 <<< 1 ||| 1#64)
                (limbsVal (List.take n.toNat bufXs)) objs := by
              simp only [natRep, hValLt, ↓reduceIte]
              rw [hValEq]
              exact bv64_ofNat_small_enc hltX0
            rw [hx0]
            exact hQ (x0 <<< 1 ||| 1#64) st objs m (preservesMeta_refl st)
              (Nat.le_refl _) hb48 hNatRep (fun _ => rfl)
              (fun h => absurd h (Nat.not_le_of_lt hValLt)) hm
        · ftactic =>
            rename_i htnNz htn1Bit
            have htn1 : tn = 1 := htnMod ▸ congrArg BitVec.toNat htn1Bit
            have hnlt63 : ¬ bufXs[0 / 8].toNat < 2 ^ 63 := by wnf_omega
            have h1LeBuf : 1 ≤ bufXs.length := htn1 ▸ Nat.le_trans htnLeN hnLen
            have hValEq : limbsVal (List.take n.toNat bufXs) = bufXs[0 / 8].toNat := by
              rw [← limbsVal_trimLenLoop bufXs n.toNat hnLen,
                show trimLenLoop bufXs n.toNat = 1 from htn1]
              rcases bufXs with _ | ⟨x0, _⟩
              · exact absurd h1LeBuf (by decide)
              · simp [limbsVal]
            have hBig : 2 ^ 63 ≤ limbsVal (List.take n.toNat bufXs) := by omega
            exact nat_from_limbs_mpz Γ hNatAlloc hCopy rt buf n st bufXs objs R Q X m
              hnLen hnMax hb48 (by omega) hBig (hfree hBig) hm hQ
        · ftactic =>
            rename_i htnNz
            have htnPos : 0 < tn := Nat.pos_of_ne_zero fun h =>
              htnNz (by change BitVec.ofNat 64 tn = 0#64; rw [h])
            have htnNe1N : tn ≠ 1 := fun h =>
              hc (by change BitVec.ofNat 64 tn = 1#64; rw [h])
            have hValGe : 2 ^ 64 ≤ limbsVal (List.take n.toNat bufXs) := by
              rw [← limbsVal_trimLenLoop bufXs n.toNat hnLen]
              exact limbsVal_take_ge_pow64 hnLen rfl (by omega)
            have hBig : 2 ^ 63 ≤ limbsVal (List.take n.toNat bufXs) :=
              Nat.le_trans (by decide) hValGe
            exact nat_from_limbs_mpz Γ hNatAlloc hCopy rt buf n st bufXs objs R Q X m
              hnLen hnMax hb48 htnPos hBig (hfree hBig) hm hQ

/-! ## 4. Limb Lengths & Loading (`bn_nat_len`, `bn_int_len`, `bn_load_nat`, `bn_load_int`) -/

/-- `Γ`-parametric WP soundness proof for `bn_nat_len` against `bnNatLenSpec`. -/
public theorem bn_nat_len_wp (Γ : Env) :
    ∀ xs m Q X, bnNatLenSpec xs m Q X → Func.wp Γ bn_nat_len.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X ⟨val, objs, R, hrep, hm, hQ⟩
  dsimp only [Func.wp, bn_nat_len, bn_nat_len_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hne : (a &&& 1#64) ≠ 0#64 := by wnf_omega
        obtain ⟨hsm, rfl⟩ := natRep_small_of_odd hrep hne
        by_cases hv0 : val = 0
        · subst hv0; sym => fsteps
        · have hnz : BitVec.ofNat 64 (2 * val + 1) >>> (1#32).signExtend 64 ≠ 0#64 := by
            have hsh : BitVec.ofNat 64 (2 * val + 1) >>> (1#32).signExtend 64 =
                BitVec.ofNat 64 val := by
              simpa [BitVec.signExtend] using natSmallEnc_ushiftRight1 hsm
            rw [hsh]; intro h0
            have h1 := congrArg BitVec.toNat h0
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
            exact hv0 h1
          rw [limbLenNat_eq_one (by omega) (Nat.lt_trans hsm (by decide))] at hQ
          sym => fsteps
    · ftactic =>
        have hev : (a &&& 1#64) = 0#64 := by wnf_omega
        have hbig : ¬ val < 2 ^ 63 := natRep_big_of_even hrep hev
        simp only [natRep, hbig, ↓reduceIte] at hrep
        obtain ⟨_, obj, hIn, haddr, hwf, htag, _, hsz, hpos, _, htrim, hval, _⟩ := hrep
        obtain ⟨idx, hlt, heq, hlen, hlt64, hmeta, hmF⟩ :=
          mpz_focus_meta hIn haddr hwf htag hsz.symm (by omega) htrim hval hm
        sym =>
          fsteps
          ftactic =>
            change Q (obj.mpzMeta >>> 32#64, ()) m
            rw [hmeta, ← hlen]; exact hQ

/-- `Γ`-parametric WP soundness proof for `bn_int_len` against `bnIntLenSpec`. -/
public theorem bn_int_len_wp (Γ : Env) :
    ∀ xs m Q X, bnIntLenSpec xs m Q X → Func.wp Γ bn_int_len.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X ⟨val, objs, R, hrep, hm, hQ⟩
  dsimp only [Func.wp, bn_int_len, bn_int_len_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hne : (a &&& 1#64) ≠ 0#64 := by wnf_omega
        obtain ⟨hsm, rfl⟩ := intRep_small_of_odd hrep hne
        by_cases hv0 : val = 0
        · subst hv0; sym => fsteps
        · have hs1 := (intSmallEnc_sshiftRight1 hsm.1 hsm.2).2
          have hna : val.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hv0
          rw [limbLenNat_eq_one (by omega) (by omega)] at hQ
          have hnz : BitVec.ofInt 64 val ≠ 0#64 := fun h0 => by
            have h1 := congrArg BitVec.toInt h0
            rw [BitVec.toInt_ofInt, show (0#64 : BitVec 64).toInt = 0 from rfl] at h1
            unfold Int.bmod at h1
            rw [show (↑(2 ^ 64 : Nat) : Int) = 18446744073709551616 from by decide] at h1
            dsimp only at h1; split at h1 <;> omega
          rw [hs1]
          sym => fsteps
    · ftactic =>
        have hev : (a &&& 1#64) = 0#64 := by wnf_omega
        have hbig : ¬ (-2 ^ 62 ≤ val ∧ val < 2 ^ 62) := intRep_big_of_even hrep hev
        simp only [intRep, hbig, ↓reduceIte] at hrep
        obtain ⟨_, obj, hIn, haddr, hwf, htag, _, hsz, hpos, _, htrim, hval, _⟩ := hrep
        obtain ⟨idx, hlt, heq, hlen, hlt64, hmeta, hmF⟩ :=
          mpz_focus_meta hIn haddr hwf htag hsz.symm (by omega) htrim hval hm
        sym =>
          fsteps
          ftactic =>
            change Q (obj.mpzMeta >>> 32#64, ()) m
            rw [hmeta, ← hlen]; exact hQ

private theorem ushift1_eq (w : BitVec 64) :
    w >>> (BitVec.signExtend 64 1#32 : BitVec 64) = w >>> 1 := rfl

private theorem toInt_ofInt_small {z : Int} (h1 : -2 ^ 62 ≤ z) (h2 : z < 2 ^ 62) :
    (BitVec.ofInt 64 z).toInt = z := by
  rw [BitVec.toInt_ofInt]; simp only [Int.bmod]; omega

private theorem load_single_limb_props {mag : Nat} {dstXs : List (BitVec 64)}
    (hpos : 0 < mag) (hlt : mag < 2 ^ 64) (hlen : limbLenNat mag ≤ dstXs.length) :
    let dstXs' := BitVec.ofNat 64 mag :: dstXs.drop 1
    limbLenNat mag = 1 ∧ dstXs'.length = dstXs.length ∧
      limbsVal (List.take (limbLenNat mag) dstXs') = mag ∧
      List.drop (limbLenNat mag) dstXs' = List.drop (limbLenNat mag) dstXs := by
  have hll1 : limbLenNat mag = 1 := limbLenNat_eq_one hpos hlt
  have hdst1 : 1 ≤ dstXs.length := hll1 ▸ hlen
  refine ⟨hll1, by simp; omega, ?_, by rw [hll1]; simp⟩
  rw [hll1]; simp [limbsVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem load_mpz_restore_post {x buf : BitVec 64} {mag : Nat}
    {objs : List LcnfObj} {o : LcnfObj} {idx : Nat}
    (hlt : idx < objs.length) (hidxEq : objs[idx] = o)
    (hoAddr : o.addr = x) (hoTag : o.tag = mpzTag) (hoArrLen : o.arrSize = o.limbs.length)
    (hllEq : limbLenNat mag = o.arrSize) (hArrLt64 : o.arrSize < 2 ^ 64)
    (hMetaShift : o.mpzMeta >>> 32#64 = BitVec.ofNat 64 o.arrSize)
    (hoVal : limbsVal o.limbs = mag) {dstXs : List (BitVec 64)}
    (hlen : limbLenNat mag ≤ dstXs.length) {R : Mem 64 → Prop} {m' : Mem 64}
    (hm : (array64 buf (List.take (o.mpzMeta >>> (32 : Nat)).toNat o.limbs ++
        List.drop (o.mpzMeta >>> (32 : Nat)).toNat dstXs) ⋆
      array64 (x + 16#64) o.limbs ⋆ cell64 (x + 8#64) o.mpzMeta ⋆ cell64 x o.header ⋆
      lcnfHeap (List.take idx objs) ⋆ lcnfHeap (List.drop (idx + 1) objs) ⋆ R) m') :
    let dstXs' := List.take o.arrSize o.limbs ++ List.drop o.arrSize dstXs
    o.mpzMeta >>> (32 : Nat) = BitVec.ofNat 64 (limbLenNat mag) ∧
      dstXs'.length = dstXs.length ∧
      limbsVal (List.take (limbLenNat mag) dstXs') = mag ∧
      List.drop (limbLenNat mag) dstXs' = List.drop (limbLenNat mag) dstXs ∧
      (lcnfHeap objs ⋆ array64 buf dstXs' ⋆ R) m' := by
  have hMetaN : o.mpzMeta >>> (32 : Nat) = BitVec.ofNat 64 o.arrSize := hMetaShift
  have hArrMod : (BitVec.ofNat 64 o.arrSize).toNat = o.arrSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hArrLt64]
  let dstXs' := List.take o.arrSize o.limbs ++ List.drop o.arrSize dstXs
  have hlen' : dstXs'.length = dstXs.length := by
    have : o.arrSize ≤ dstXs.length := hllEq ▸ hlen
    simp [dstXs', hoArrLen]; omega
  have htake' : limbsVal (List.take (limbLenNat mag) dstXs') = mag := by
    rw [hllEq, show List.take o.arrSize dstXs' = o.limbs by simp [dstXs', hoArrLen], hoVal]
  have hdrop' : List.drop (limbLenNat mag) dstXs' = List.drop (limbLenNat mag) dstXs := by
    rw [hllEq]; simp [dstXs', hoArrLen]
  refine ⟨by rw [hMetaN, hllEq], hlen', htake', hdrop', ?_⟩
  have hmR : (lcnfHeap objs ⋆ (array64 buf dstXs' ⋆ R)) m' := by
    apply lcnfHeap_mpz_restore (R := array64 buf dstXs' ⋆ R) hlt hidxEq hoTag
    rw [hoAddr]; rw [hMetaN, hArrMod] at hm
    framecalc using hm
  fperm hmR

/-- `Γ`-parametric WP soundness proof for `bn_load_nat` against `bnLoadNatSpec`. -/
public theorem bn_load_nat_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, bnLoadNatSpec xs m Q X → Func.wp Γ bn_load_nat.body xs m Q X := by
  rintro ⟨x, buf, ⟨⟩⟩ m Q X ⟨val, objs, dstXs, R, hRep, hlen, hm, hQ⟩
  dsimp only [Func.wp, bn_load_nat, bn_load_nat_body]
  sym =>
    fsteps_nogrp
    · fsteps
      ftactic =>
        have hodd : x &&& 1#64 ≠ 0#64 := by assumption
        have hshr : x >>> (BitVec.signExtend 64 1#32 : BitVec 64) = 0#64 := by assumption
        obtain ⟨hvlt, hxEq⟩ := natRep_small_of_odd hRep hodd
        rw [ushift1_eq, hxEq, natSmallEnc_ushiftRight1 hvlt] at hshr
        have hv0 : val = 0 := by
          have h1 : (BitVec.ofNat 64 val).toNat = 0 := by rw [hshr]; rfl
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
        subst hv0
        simpa [show BitVec.ofNat 64 (limbLenNat 0) = 0#64 from rfl] using
          hQ dstXs m rfl (by simp [limbLenNat]) rfl hm
    · ftactic =>
        have hodd : x &&& 1#64 ≠ 0#64 := by assumption
        have hnz : x >>> (BitVec.signExtend 64 1#32 : BitVec 64) ≠ 0#64 := by assumption
        obtain ⟨hvlt, hxEq⟩ := natRep_small_of_odd hRep hodd
        have hv0 : 0 < val := Nat.pos_of_ne_zero fun hvz => by
          subst hvz; apply hnz; rw [ushift1_eq, hxEq]; decide
        obtain ⟨hll1, hlen', htake', hdrop'⟩ := load_single_limb_props hv0 (by omega) hlen
        have hdst1 : 1 ≤ dstXs.length := hll1 ▸ hlen
        have hcons : dstXs = dstXs[0]! :: dstXs.drop 1 := match dstXs with
          | [] => absurd hdst1 (by decide) | _ :: _ => rfl
        rw [hcons] at hm; simp only [array64] at hm
        have hsVal : x >>> (BitVec.signExtend 64 1#32 : BitVec 64) = BitVec.ofNat 64 val := by
          rw [ushift1_eq, hxEq]; exact natSmallEnc_ushiftRight1 hvlt
        sym =>
          fsteps
          ftactic =>
            rw [show (1 : BitVec 64) = BitVec.ofNat 64 (limbLenNat val) by simp [hll1]]
            refine hQ (BitVec.ofNat 64 val :: dstXs.drop 1) _ hlen' htake' hdrop' ?_
            have har : array64 buf (BitVec.ofNat 64 val :: dstXs.drop 1) =
                cell64 buf (x >>> (BitVec.signExtend 64 1#32 : BitVec 64)) ⋆
                  array64 (buf + 8#64) (dstXs.drop 1) := by
              rw [hsVal]; simp only [array64]; rfl
            rw [har]; framecalc
    · ftactic =>
        have heven : x &&& 1#64 = 0#64 := by assumption
        have hbig : ¬ val < 2 ^ 63 := natRep_big_of_even hRep heven
        have hrepBig := hRep
        simp only [natRep, hbig, ↓reduceIte] at hrepBig
        rcases hrepBig with ⟨_, o, hoMem, hoAddr, hoWf, hoTag, _, hoArrLen, hoGe1, _,
          hoLast, hoVal, _⟩
        obtain ⟨idx, hlt, hidxEq, hllEq, hArrLt64, hMetaShift, hmFocus⟩ :=
          mpz_focus_meta hoMem hoAddr hoWf hoTag hoArrLen.symm (hoArrLen ▸ hoGe1) hoLast hoVal
            (by framecalc using hm : (lcnfHeap objs ⋆ (array64 buf dstXs ⋆ R)) m)
        replace hm := hmFocus
      fsteps
      fcall hCopy
      · fsteps
        ftactic =>
          rename_i mCopy
          obtain ⟨hMetaEq, hlen', htake', hdrop', hmOut⟩ :=
            load_mpz_restore_post (buf := buf) (R := R) (m' := mCopy) hlt hidxEq hoAddr hoTag
              hoArrLen hllEq hArrLt64 hMetaShift hoVal hlen (by framecalc using hm)
          rw [hMetaEq]
          exact hQ _ _ hlen' htake' hdrop' hmOut

/-- `Γ`-parametric WP soundness proof for `bn_load_int` against `bnLoadIntSpec`. -/
public theorem bn_load_int_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, bnLoadIntSpec xs m Q X → Func.wp Γ bn_load_int.body xs m Q X := by
  rintro ⟨x, buf, ⟨⟩⟩ m Q X ⟨val, objs, dstXs, R, hRep, hlen, hm, hQ⟩
  dsimp only [Func.wp, bn_load_int, bn_load_int_body]
  sym =>
    fsteps_nogrp
    · fsteps
      ftactic =>
        have hodd : ¬ x &&& 1#64 = 0#64 := by assumption
        have hzero : x.sshiftRight 1 = 0#64 := by assumption
        obtain ⟨⟨hvlo, hvhi⟩, hxEq⟩ := intRep_small_of_odd hRep hodd
        rw [hxEq, (intSmallEnc_sshiftRight1 hvlo hvhi).2] at hzero
        have hvz : val = 0 := by
          have hti : (BitVec.ofInt 64 val).toInt = 0 := by rw [hzero]; rfl
          rwa [toInt_ofInt_small hvlo hvhi] at hti
        subst hvz
        have hret := hQ dstXs m rfl (by simp [limbLenNat]) rfl hm
        have hres : (BitVec.ofNat 64 (limbLenNat (0 : Int).natAbs) <<< 1 |||
            if (0 : Int) < 0 then 1#64 else 0#64) = 0#64 := by decide
        rwa [hres] at hret
    · ftactic =>
        have hodd : ¬ x &&& 1#64 = 0#64 := by assumption
        have hpos : (0#64 : BitVec 64).slt (x.sshiftRight 1) = true := by assumption
        obtain ⟨⟨hvlo, hvhi⟩, hxEq⟩ := intRep_small_of_odd hRep hodd
        have hssh := (intSmallEnc_sshiftRight1 hvlo hvhi).2
        rw [hxEq, hssh] at hpos
        have hvpos : 0 < val := by
          have hlt := BitVec.slt_iff_toInt_lt.mp hpos
          rwa [toInt_ofInt_small hvlo hvhi] at hlt
        obtain ⟨hll1, hlen', htake', hdrop'⟩ :=
          load_single_limb_props (mag := val.natAbs) (by omega) (by omega) hlen
        have hdst1 : 1 ≤ dstXs.length := hll1 ▸ hlen
        have hcons : dstXs = dstXs[0]! :: dstXs.drop 1 := match dstXs with
          | [] => absurd hdst1 (by decide) | _ :: _ => rfl
        rw [hcons] at hm; simp only [array64] at hm
        have hvalLimb : x.sshiftRight 1 = BitVec.ofNat 64 val.natAbs := by
          rw [hxEq, hssh]; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
        sym =>
          fsteps
          ftactic =>
            have hnotneg : ¬ val < 0 := by omega
            rw [show (2 : BitVec 64) = BitVec.ofNat 64 (limbLenNat val.natAbs) <<< 1 |||
                if val < 0 then 1#64 else 0#64 by simp [hll1, hnotneg]]
            refine hQ (BitVec.ofNat 64 val.natAbs :: dstXs.drop 1) _ hlen' htake' hdrop' ?_
            have har : array64 buf (BitVec.ofNat 64 val.natAbs :: dstXs.drop 1) =
                cell64 buf (x.sshiftRight (BitVec.signExtend 64 1#32 : BitVec 64).toNat) ⋆
                  array64 (buf + 8#64) (dstXs.drop 1) := by
              change _ = cell64 buf (x.sshiftRight 1) ⋆ _
              rw [hvalLimb]; simp only [array64]; rfl
            rw [har]; framecalc
    · ftactic =>
        have hodd : ¬ x &&& 1#64 = 0#64 := by assumption
        have hnz : ¬ x.sshiftRight 1 = 0#64 := by assumption
        have hnpos : (0#64 : BitVec 64).slt (x.sshiftRight 1) = false := by assumption
        obtain ⟨⟨hvlo, hvhi⟩, hxEq⟩ := intRep_small_of_odd hRep hodd
        have hssh := (intSmallEnc_sshiftRight1 hvlo hvhi).2
        rw [hxEq, hssh] at hnz hnpos
        have hvneg : val < 0 := Classical.byContradiction fun hge => by
          have hval0 : val ≠ 0 := fun hz => by subst hz; exact hnz rfl
          have hlt0 : (0#64 : BitVec 64).slt (BitVec.ofInt 64 val) = true := by
            rw [BitVec.slt_iff_toInt_lt, toInt_ofInt_small hvlo hvhi]
            change (0 : Int) < val; omega
          rw [hlt0] at hnpos; exact Bool.noConfusion hnpos
        obtain ⟨hll1, hlen', htake', hdrop'⟩ :=
          load_single_limb_props (mag := val.natAbs) (by omega) (by omega) hlen
        have hdst1 : 1 ≤ dstXs.length := hll1 ▸ hlen
        have hcons : dstXs = dstXs[0]! :: dstXs.drop 1 := match dstXs with
          | [] => absurd hdst1 (by decide) | _ :: _ => rfl
        rw [hcons] at hm; simp only [array64] at hm
        have hvalLimb : 0#64 - x.sshiftRight 1 = BitVec.ofNat 64 val.natAbs := by
          rw [hxEq, hssh]; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
        sym =>
          fsteps
          ftactic =>
            rw [show (3 : BitVec 64) = BitVec.ofNat 64 (limbLenNat val.natAbs) <<< 1 |||
                if val < 0 then 1#64 else 0#64 by simp [hll1, hvneg]]
            refine hQ (BitVec.ofNat 64 val.natAbs :: dstXs.drop 1) _ hlen' htake' hdrop' ?_
            have har : array64 buf (BitVec.ofNat 64 val.natAbs :: dstXs.drop 1) =
                cell64 buf (0#64 - x.sshiftRight (BitVec.signExtend 64 1#32 : BitVec 64).toNat) ⋆
                  array64 (buf + 8#64) (dstXs.drop 1) := by
              change _ = cell64 buf (0#64 - x.sshiftRight 1) ⋆ _
              rw [hvalLimb]; simp only [array64]; rfl
            rw [har]; framecalc
    · ftactic =>
        have heven : x &&& 1#64 = 0#64 := by assumption
        have hbig : ¬ (-2 ^ 62 ≤ val ∧ val < 2 ^ 62) := intRep_big_of_even hRep heven
        have hrepBig := hRep
        simp only [intRep, hbig, ↓reduceIte] at hrepBig
        rcases hrepBig with ⟨_, o, hoMem, hoAddr, hoWf, hoTag, hoOther, hoArrLen, hoGe1, _,
          hoLast, hoVal, hoSign, _⟩
        obtain ⟨idx, hlt, hidxEq, hllEq, hArrLt64, hMetaShift, hmFocus⟩ :=
          mpz_focus_meta hoMem hoAddr hoWf hoTag hoArrLen.symm (hoArrLen ▸ hoGe1) hoLast hoVal
            (by framecalc using hm : (lcnfHeap objs ⋆ (array64 buf dstXs ⋆ R)) m)
        replace hm := hmFocus
      fsteps
      · fcall hCopy
        · fsteps
          ftactic =>
            rename_i mCopy
            have hothNz : (o.header >>> (48 : Nat) &&& 255#64) ≠ 0#64 := by assumption
            have ho48 : o.header >>> (48 : Nat) &&& 255#64 = BitVec.ofNat 64 o.other :=
              LcnfObj.header_other_byte o hoWf
            rw [ho48] at hothNz
            have ho1 : o.other = 1 :=
              hoOther.elim (fun h0 => absurd (by simp [h0]) hothNz) id
            have hvneg : val < 0 := hoSign.mp ho1
            obtain ⟨hMetaEq, hlen', htake', hdrop', hmOut⟩ :=
              load_mpz_restore_post (buf := buf) (R := R) (m' := mCopy) hlt hidxEq hoAddr hoTag
                hoArrLen hllEq hArrLt64 hMetaShift hoVal hlen (by framecalc using hm)
            rw [hMetaEq,
              show (1 : BitVec 64) = if val < 0 then 1#64 else 0#64 by simp [hvneg]]
            exact hQ _ _ hlen' htake' hdrop' hmOut
      · fcall hCopy
        · fsteps
          ftactic =>
            rename_i mCopy
            have hothZ : o.header >>> (48 : Nat) &&& 255#64 = 0#64 := by assumption
            have ho48 : o.header >>> (48 : Nat) &&& 255#64 = BitVec.ofNat 64 o.other :=
              LcnfObj.header_other_byte o hoWf
            rw [ho48] at hothZ
            have ho0 : o.other = 0 :=
              hoOther.elim id (fun h1 => absurd (h1 ▸ hothZ) (by decide))
            have hvnneg : ¬ val < 0 := fun hv => by have := hoSign.mpr hv; omega
            obtain ⟨hMetaEq, hlen', htake', hdrop', hmOut⟩ :=
              load_mpz_restore_post (buf := buf) (R := R) (m' := mCopy) hlt hidxEq hoAddr hoTag
                hoArrLen hllEq hArrLt64 hMetaShift hoVal hlen (by framecalc using hm)
            rw [hMetaEq,
              show (0 : BitVec 64) = if val < 0 then 1#64 else 0#64 by simp [hvnneg]]
            exact hQ _ _ hlen' htake' hdrop' hmOut

/-! ## 5. Single-Limb Decrement (`bn_sub_one`) -/

/-- WP soundness proof for `bn_sub_one` against `bnSubOneSpec`. -/
public theorem bn_sub_one_wp (Γ : Env) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, bnSubOneSpec xs m Q X → Func.wp Γ bn_sub_one_body xs m Q X := by
  intro ⟨a, na, out, ⟨⟩⟩ m Q X ⟨aXs, outXs, R, hna, hnout, hposOrZero, hm, hQ⟩
  have haLenMax : aXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (a := a) (by fperm hm)
  have hoLenMax : outXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (a := out) (by fperm hm)
  unfold Func.wp bn_sub_one_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hna0 : na.toNat = 0 := by wnf_omega
        have hdiff0 : limbsVal (aXs.take na.toNat) - 1 = 0 := by rw [hna0, limbsVal_take_zero]
        simpa [hdiff0, limbLenNat_zero, limbsVal_take_zero] using
          hQ outXs m rfl (by rw [hdiff0, limbLenNat_zero]; exact Nat.zero_le _)
            (by rw [hdiff0, limbLenNat_zero, limbsVal_take_zero]) hm
    · tactic =>
        have hnaPos : 0 < na.toNat := by wnf_omega
        have haGe1 : 1 ≤ limbsVal (aXs.take na.toNat) := by
          rcases hposOrZero with h0 | h1 <;> omega
        refine wp_pair_up_loop 0 na.toNat na.isLt (α := List (BitVec 64))
          (fun i borrow outXs' mL => outXs'.length = outXs.length ∧
            limbsVal (outXs'.take i) + 1 =
              limbsVal (aXs.take i) + (if borrow then 1 else 0) * 2 ^ (64 * i) ∧
            (array64 out outXs' ⋆ (array64 a aXs ⋆ R)) mL)
          (fun J hJ => by
            sym =>
              fsteps
              tactic =>
                exact hJ true outXs m (Nat.zero_le _)
                  ⟨rfl, by rw [limbsVal_take_zero]; rfl, by fperm hm⟩)
          ?_
        intro J i borrow outXs' mL hiLe _ hiToNat ⟨hlenOut', hDiffInv, hmL⟩ hRec
        simp only [Blocks.get_here]
        sym =>
          fsteps
          · tactic =>
              have hlt : i < na.toNat := by wnf_omega
              have hi8 : (BitVec.ofNat 64 i * 8#64).toNat / 8 = i := by
                rw [FC.Index64.bv64_mul8_div8 (by omega), hiToNat]
              let va := aXs[i]'(Nat.lt_of_lt_of_le hlt hna)
              let d := va - 0#64 - BitVec.ofNat 64 (Bool.toNat borrow)
              rename_i mPost pk hpk_eq _ hmPost
              rw [hpk_eq] at hmPost
              simp only [hi8] at hmPost ⊢
              rw [show BitVec.toNat 0 = 0 from rfl]
              refine hRec _ (outXs'.set i d) mPost hlt ⟨by simp [hlenOut'], ?_, hmPost⟩
              rw [limbsVal_take_set_succ outXs' d (by omega),
                limbsVal_take_succ (Nat.lt_of_lt_of_le hlt hna)]
              have hstep := subb_limbs_step hDiffInv (bv64_subb_eq va 0#64 borrow)
              rwa [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hstep
          · tactic =>
              have hiEq : i = na.toNat := by wnf_omega
              subst hiEq
              rw [show (if borrow = true then 1 else 0) * 2 ^ (64 * na.toNat) =
                if borrow = true then 2 ^ (64 * na.toNat) else 0 by
                  cases borrow <;> simp] at hDiffInv
              have hDiffExact : limbsVal (outXs'.take na.toNat) =
                  limbsVal (aXs.take na.toNat) - 1 :=
                (sub_one_borrow_false_of_pos (limbsVal_take_lt_pow outXs' na.toNat)
                  haGe1 hDiffInv).2
              rw [← bv64_ofNat_toNat na]
              exact bn_trim_tail_wp hTrim na.isLt (by omega) hmL hDiffExact fun hLenLe hTakeEq =>
                hQ outXs' mL hlenOut' (hlenOut' ▸ hLenLe) hTakeEq (by fperm hmL)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
