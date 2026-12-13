/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_move_to_front
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof for `kitten_move_to_front` (`Proofs.Kitten.kitten_move_to_front`)

Zero `Proof.*` imports, zero `public section`, `set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

private def K1MtfMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
        (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
          (kittenMtfRest E kPtr ks ⋆ R)))))

private def K1MtfSt (E : KittenSub) (ks ks' : KittenState) : Prop :=
  ks'.ShapesOk E ∧ ∃ qf ql qs qst qp qn qsa,
    ks' = { ks with qfirst := qf, qlast := ql, qsearch := qs, qstamp := qst,
                    qprev := qp, qnext := qn, qstampArr := qsa }

private theorem K1MtfSt.base {E : KittenSub} {ks : KittenState} (hsh : ks.ShapesOk E) :
    K1MtfSt E ks ks :=
  ⟨hsh, ks.qfirst, ks.qlast, ks.qsearch, ks.qstamp, ks.qprev, ks.qnext, ks.qstampArr,
    by cases ks; rfl⟩

private theorem K1MtfSt.nv_eq {E : KittenSub} {ks ks' : KittenState} (r : K1MtfSt E ks ks') :
    ks'.nv = ks.nv := by rcases r.2 with ⟨_, _, _, _, _, _, _, rfl⟩; rfl

private theorem K1MtfSt.mv_eq {E : KittenSub} {ks ks' : KittenState} (r : K1MtfSt E ks ks') :
    ks'.max_v = ks.max_v := by rcases r.2 with ⟨_, _, _, _, _, _, _, rfl⟩; rfl

private theorem K1MtfSt.vals_eq {E : KittenSub} {ks ks' : KittenState} (r : K1MtfSt E ks ks') :
    ks'.vals = ks.vals := by rcases r.2 with ⟨_, _, _, _, _, _, _, rfl⟩; rfl

private theorem K1MtfSt.rest_eq {E : KittenSub} {kPtr : BitVec 64} {ks ks' : KittenState}
    (r : K1MtfSt E ks ks') : kittenMtfRest E kPtr ks' = kittenMtfRest E kPtr ks := by
  rcases r.2 with ⟨_, _, _, _, _, _, _, rfl⟩; rfl

private theorem K1MtfSt.setQFirst {E : KittenSub} {ks ks' : KittenState} (r : K1MtfSt E ks ks')
    (x : BitVec 32) : K1MtfSt E ks { ks' with qfirst := x } := by
  rcases r with ⟨hsh, _, ql, qs, qst, qp, qn, qsa, rfl⟩
  exact ⟨{ hsh with }, x, ql, qs, qst, qp, qn, qsa, rfl⟩

private theorem K1MtfSt.setQLast {E : KittenSub} {ks ks' : KittenState} (r : K1MtfSt E ks ks')
    (x : BitVec 32) : K1MtfSt E ks { ks' with qlast := x } := by
  rcases r with ⟨hsh, qf, _, qs, qst, qp, qn, qsa, rfl⟩
  exact ⟨{ hsh with }, qf, x, qs, qst, qp, qn, qsa, rfl⟩

private theorem K1MtfSt.setQSearch {E : KittenSub} {ks ks' : KittenState} (r : K1MtfSt E ks ks')
    (x : BitVec 32) : K1MtfSt E ks { ks' with qsearch := x } := by
  rcases r with ⟨hsh, qf, ql, _, qst, qp, qn, qsa, rfl⟩
  exact ⟨{ hsh with }, qf, ql, x, qst, qp, qn, qsa, rfl⟩

private theorem K1MtfSt.setQPrev {E : KittenSub} {ks ks' : KittenState} (r : K1MtfSt E ks ks')
    (i : Nat) (x : BitVec 32) : K1MtfSt E ks { ks' with qprev := ks'.qprev.set i x } := by
  rcases r with ⟨hsh, qf, ql, qs, qst, qp, qn, qsa, rfl⟩
  exact ⟨{ hsh with qprev_len := by simp [hsh.qprev_len] },
    qf, ql, qs, qst, qp.set i x, qn, qsa, rfl⟩

private theorem K1MtfSt.setQNext {E : KittenSub} {ks ks' : KittenState} (r : K1MtfSt E ks ks')
    (i : Nat) (x : BitVec 32) : K1MtfSt E ks { ks' with qnext := ks'.qnext.set i x } := by
  rcases r with ⟨hsh, qf, ql, qs, qst, qp, qn, qsa, rfl⟩
  exact ⟨{ hsh with qnext_len := by simp [hsh.qnext_len] },
    qf, ql, qs, qst, qp, qn.set i x, qsa, rfl⟩

private theorem K1MtfSt.setQStamp2 {E : KittenSub} {ks ks' : KittenState} (r : K1MtfSt E ks ks')
    (i : Nat) (x : BitVec 32) :
    K1MtfSt E ks { ks' with qstamp := x, qstampArr := ks'.qstampArr.set i x } := by
  rcases r with ⟨hsh, qf, ql, qs, _, qp, qn, qsa, rfl⟩
  exact ⟨{ hsh with qstampArr_len := by simp [hsh.qstampArr_len] },
    qf, ql, qs, x, qp, qn, qsa.set i x, rfl⟩

private theorem K1MtfSt.setStep3First {E : KittenSub} {ks ks' : KittenState} (r : K1MtfSt E ks ks')
    (v : BitVec 32) (ol : BitVec 32) :
    K1MtfSt E ks { ks' with qfirst := v, qlast := v, qprev := ks'.qprev.set v.toNat ol,
                            qnext := ks'.qnext.set v.toNat 0xFFFFFFFF#32 } := by
  rcases r with ⟨hsh, _, _, qs, qst, qp, qn, qsa, rfl⟩
  exact ⟨{ hsh with qprev_len := by simp [hsh.qprev_len]
                    qnext_len := by simp [hsh.qnext_len] },
    v, v, qs, qst, qp.set v.toNat ol, qn.set v.toNat 0xFFFFFFFF#32, qsa, rfl⟩

private theorem K1MtfSt.setStep3Next {E : KittenSub} {ks ks' : KittenState} (r : K1MtfSt E ks ks')
    (v : BitVec 32) (ol : BitVec 32) :
    K1MtfSt E ks { ks' with qlast := v, qprev := ks'.qprev.set v.toNat ol,
                            qnext := (ks'.qnext.set v.toNat 0xFFFFFFFF#32).set ol.toNat v } := by
  rcases r with ⟨hsh, qf, _, qs, qst, qp, qn, qsa, rfl⟩
  exact ⟨{ hsh with qprev_len := by simp [hsh.qprev_len]
                    qnext_len := by simp [hsh.qnext_len] },
    qf, v, qs, qst, qp.set v.toNat ol, (qn.set v.toNat 0xFFFFFFFF#32).set ol.toNat v, qsa, rfl⟩

private theorem K1MtfSt.finish {E : KittenSub} {ks ks' : KittenState} {kPtr : BitVec 64}
    {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post []}
    (hQ : ∀ qf' ql' qs' qst' qp' qn' qsa' m',
      let ks' : KittenState := { ks with qfirst := qf', qlast := ql', qsearch := qs',
                                         qstamp := qst', qprev := qp', qnext := qn',
                                         qstampArr := qsa' }
      ks'.ShapesOk E → (kittenMem E kPtr ks' ⋆ R) m' → Q () m')
    (r : K1MtfSt E ks ks') (hm' : K1MtfMem E kPtr ks' R m') : Q () m' := by
  rcases r with ⟨hsh, qf, ql, qs, qst, qp, qn, qsa, rfl⟩
  exact hQ qf ql qs qst qp qn qsa m' hsh (by fperm [kittenMem, kittenMtfRest, K1MtfMem] hm')

private theorem k1_mtf_hdr_set7 (ks : KittenState) (x : BitVec 32) :
    (kittenHdrWords ks).set (28 / 4) x = kittenHdrWords { ks with qfirst := x } := rfl

private theorem k1_mtf_hdr_set8 (ks : KittenState) (x : BitVec 32) :
    (kittenHdrWords ks).set (32 / 4) x = kittenHdrWords { ks with qlast := x } := rfl

private theorem k1_mtf_hdr_set9 (ks : KittenState) (x : BitVec 32) :
    (kittenHdrWords ks).set (36 / 4) x = kittenHdrWords { ks with qsearch := x } := rfl

private theorem k1_mtf_hdr_set10 (ks : KittenState) (x : BitVec 32) :
    (kittenHdrWords ks).set (40 / 4) x = kittenHdrWords { ks with qstamp := x } := rfl

private theorem k1_mtf_shl1_lt {v : BitVec 32} {nv ev : Nat} (hv : v.toNat < nv) (hnv : nv ≤ ev)
    (hev : ev ≤ 8192) : (v <<< (1 : Nat)).toNat < 2 * ev := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat * 2 ^ 1 < 2 ^ 32)]
  omega

private theorem k1_mtf_stage1 (Γ : Env) (kPtr : BitVec 64) (v : BitVec 32) (m : Mem 64)
    (Q : Post []) (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (E : KittenSub) (ks : KittenState) (R : Mem 64 → Prop)
    (hsh : ks.ShapesOk E) (hkh : (kittenHdrWords ks).length = 32)
    (_h0 : (kittenHdrWords ks)[0] = ks.nv)
    (hv_lt : v.toNat < ks.nv.toNat) (hev : 256 ≤ E.effV ∧ E.effV ≤ 8192 ∧ E.effV % 2 = 0)
    (hnv : ks.nv.toNat ≤ E.effV)
    (hv2_len : (v <<< (1 : Nat)).toNat < 2 * E.effV)
    (hqp_len : ks.qprev.length = E.effV) (hqn_len : ks.qnext.length = E.effV)
    (hvl_len : ks.vals.length = 2 * E.effV)
    (hm : (array (t := i32) kPtr (kittenHdrWords ks) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
            (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
              (kittenMtfRest E kPtr ks ⋆ R)))))) m)
    (J1 : Cont [])
    (hJ1 : ∀ st m', K1MtfSt E ks st ∧ K1MtfMem E kPtr st R m' → J1 () m') :
    let pv := ks.qprev[v.toNat]'(by omega)
    let nxt := ks.qnext[v.toNat]'(by omega)
    wp Γ Q X
      (Expr.let_
        { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.shl (Ty.bits 32),
          args := (Arg.var v, Arg.imm 1, PUnit.unit) }
        fun p =>
        Expr.let_
          { sig := [Ty.bits 32], code := OpCode.zext 32 64, args := (Arg.var p.fst, PUnit.unit) }
          fun p =>
          Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)),
                Arg.var p.fst, PUnit.unit) }
            fun p =>
            Expr.load (Ty.bits 8) (Arg.var p.fst) fun ld =>
              Expr.let_
                { sig := [Ty.bits 32], code := OpCode.trunc 32 8, args := (Arg.imm 0, PUnit.unit) }
                fun p =>
                Expr.let_
                  { sig := [Ty.bits 8], code := OpCode.zext 8 32,
                    args := (Arg.var ld, PUnit.unit) }
                  fun p_1 =>
                  Expr.let_
                    { sig := [Ty.bits 8], code := OpCode.zext 8 32,
                      args := (Arg.var p.fst, PUnit.unit) }
                    fun p =>
                    Expr.let_
                      { sig := [Ty.bits 32, Ty.bits 32],
                        code := OpCode.cmp CmpOp.ne (Ty.bits 32) Ty.bool (by decide),
                        args := (Arg.var p_1.fst, Arg.var p.fst, PUnit.unit) }
                      fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (Expr.let_
                          { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                            args := (Arg.imm 9, PUnit.unit) }
                          fun p =>
                          Expr.let_
                            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                              args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                            fun p =>
                            Expr.let_
                              { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                                args := (Arg.var kPtr, Arg.var p.fst, PUnit.unit) }
                              fun p =>
                              Expr.load (Ty.bits 32) (Arg.var p.fst) fun ld =>
                                Expr.let_
                                  { sig := [Ty.bits 32, Ty.bits 32],
                                    code := OpCode.cmp CmpOp.eq (Ty.bits 32) Ty.bool (by decide),
                                    args := (Arg.var v, Arg.var ld, PUnit.unit) }
                                  fun p =>
                                  Expr.jnz (Arg.var p.fst)
                                    (Expr.group
                                      (fun _ =>
                                        Blocks.cons
                                          (fun (_ : Tup Val []) =>
                                            Expr.jump J1 PUnit.unit)
                                          Blocks.nil)
                                      fun Js =>
                                      Expr.let_
                                        { sig := [Ty.bits 32, Ty.bits 32],
                                          code :=
                                            OpCode.cmp CmpOp.ult (Ty.bits 32) Ty.bool (by decide),
                                          args := (Arg.var pv,
                                            Arg.var (kittenHdrWords ks)[0 / 4], PUnit.unit) }
                                        fun p =>
                                        Expr.jnz (Arg.var p.fst)
                                          (Expr.let_
                                            { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                                              args := (Arg.imm 9, PUnit.unit) }
                                            fun p =>
                                            Expr.let_
                                              { sig := [Ty.bits 64, Ty.bits 64],
                                                code := OpCode.mul (Ty.bits 64),
                                                args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                                              fun p =>
                                              Expr.let_
                                                { sig := [Ty.bits 64, Ty.bits 64],
                                                  code := OpCode.add (Ty.bits 64),
                                                  args := (Arg.var kPtr,
                                                    Arg.var p.fst, PUnit.unit) }
                                                fun p =>
                                                Expr.store (t := i32) (Arg.var pv) (Arg.var p.fst)
                                                  (Expr.jump Js.fst PUnit.unit))
                                          (Expr.group
                                            (fun _ =>
                                              Blocks.cons
                                                (fun (_ : Tup Val []) =>
                                                  Expr.jump Js.fst PUnit.unit)
                                                Blocks.nil)
                                            fun Js =>
                                            Expr.let_
                                              { sig := [Ty.bits 32, Ty.bits 32],
                                                code :=
                                                  OpCode.cmp CmpOp.ult (Ty.bits 32) Ty.bool
                                                    (by decide),
                                                args := (Arg.var nxt,
                                                  Arg.var (kittenHdrWords ks)[0 / 4], PUnit.unit) }
                                              fun p =>
                                              Expr.jnz (Arg.var p.fst)
                                                (Expr.let_
                                                  { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                                                    args := (Arg.imm 9, PUnit.unit) }
                                                  fun p =>
                                                  Expr.let_
                                                    { sig := [Ty.bits 64, Ty.bits 64],
                                                      code := OpCode.mul (Ty.bits 64),
                                                      args :=
                                                        (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                                                    fun p =>
                                                    Expr.let_
                                                      { sig := [Ty.bits 64, Ty.bits 64],
                                                        code := OpCode.add (Ty.bits 64),
                                                        args := (Arg.var kPtr,
                                                          Arg.var p.fst, PUnit.unit) }
                                                      fun p =>
                                                      Expr.store (t := i32) (Arg.var nxt)
                                                        (Arg.var p.fst)
                                                        (Expr.jump Js.fst PUnit.unit))
                                                (Expr.jump Js.fst PUnit.unit)))
                                    (Expr.jump J1 PUnit.unit))
                        (Expr.jump J1 PUnit.unit))
      m := by
  intro pv nxt
  have hm_init : K1MtfMem E kPtr ks R m := hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join0 (fun m' => J1 () m')
          (fun _ m' hm' => by rw [Blocks.get_here]; t_wp_unfold; exact hm') ?_
        intro J' hJ'
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i _ p9 p9_h _ hm'
              have hr0' := (K1MtfSt.base hsh).setQSearch pv
              rw [p9_h, k1_mtf_hdr_set9] at hm'
              exact hJ1 _ _ ⟨hr0', hm'⟩
          · ftactic =>
              refine wp_join0 (fun m' => J' () m')
                (fun _ m' hm' => by rw [Blocks.get_here]; t_wp_unfold; exact hm') ?_
              intro J'' hJ''
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i _ p9 p9_h _ hm'
                    have hr0' := (K1MtfSt.base hsh).setQSearch nxt
                    rw [p9_h, k1_mtf_hdr_set9] at hm'
                    exact hJ1 _ _ ⟨hr0', hm'⟩
                · ftactic =>
                    exact hJ1 _ _ ⟨K1MtfSt.base hsh, hm_init⟩
    · ftactic => exact hJ1 _ _ ⟨K1MtfSt.base hsh, hm_init⟩
    · ftactic => exact hJ1 _ _ ⟨K1MtfSt.base hsh, hm_init⟩

/-- FrameCalc `Func.wp` proof for `kitten_move_to_front`. -/
public theorem kitten_move_to_front_wp (Γ : Env) :
    ∀ args m Q X, kittenMoveToFrontSpec args m Q X →
      Func.wp Γ kitten_move_to_front_body args m Q X := by
  rintro ⟨kPtr, v, ⟨⟩⟩ m Q X ⟨E, ks, R, hE, hsh, hmv, hnv, hm, hQ⟩
  have hev := kittenSub_effV_bounds hE
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h0 : (kittenHdrWords ks)[0] = ks.nv := rfl
  have h8 : (kittenHdrWords ks)[32 / 4]'(by omega) = ks.qlast := rfl
  have h21 : (kittenHdrWords ks)[84 / 4]'(by omega) = E.mv32 := by rw [← hmv]; rfl
  have hptr_qp := k1_ptr_qprev kPtr hE
  have hptr_qn := k1_ptr_qnext kPtr hE
  have hptr_qs := k1_ptr_qstamp kPtr hE
  have hptr_vl := k1_ptr_vals kPtr hE
  unfold Func.wp kitten_move_to_front_body
  have hm : K1MtfMem E kPtr ks R m := by fperm [kittenMem, kittenMtfRest, K1MtfMem] hm
  dsimp only [K1MtfMem] at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ ks.qfirst ks.qlast ks.qsearch ks.qstamp ks.qprev ks.qnext ks.qstampArr m hsh
          (by fperm [kittenMem, kittenMtfRest, K1MtfMem] hm)
    · ftactic =>
        exact hQ ks.qfirst ks.qlast ks.qsearch ks.qstamp ks.qprev ks.qnext ks.qstampArr m hsh
          (by fperm [kittenMem, kittenMtfRest, K1MtfMem] hm)
    · ftactic =>
        have hv_lt : v.toNat < ks.nv.toNat := by
          have hc : ¬ (kittenHdrWords ks)[0 / 4].toNat ≤ v.toNat := by assumption
          exact Nat.lt_of_not_le hc
        have hv_len : v.toNat < E.effV := by omega
        have hv2_len : (v <<< (1 : Nat)).toNat < 2 * E.effV := k1_mtf_shl1_lt hv_lt hnv hev.2.1
        have hqp_len := hsh.qprev_len
        have hqn_len := hsh.qnext_len
        have hvl_len := hsh.vals_len
        rw [h21, hptr_qp, hptr_qn, hptr_qs, hptr_vl]
        sym =>
          fsteps_nogrp
          ftactic =>
            let pv := ks.qprev[v.toNat]' (by omega)
            let nxt := ks.qnext[v.toNat]' (by omega)
            have hm_init : K1MtfMem E kPtr ks R m := hm
            refine wp_join_state0 (α := KittenState)
              (fun st m' => K1MtfSt E ks st ∧ K1MtfMem E kPtr st R m') ?_ ?_
            · intro J1 ks1 m1 ⟨hr1, hm1⟩
              have hkh1 : (kittenHdrWords ks1).length = 32 :=
                kittenHdrWords_length hr1.1.hdrTail_len
              have hnv1 : ks1.nv = ks.nv := hr1.nv_eq
              have h0_1 : (kittenHdrWords ks1)[0] = ks.nv := by rw [← hnv1]; rfl
              have hqp1_len := hr1.1.qprev_len
              have hqn1_len := hr1.1.qnext_len
              dsimp only [K1MtfMem] at hm1
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_state0 (α := KittenState)
                    (fun st m' => K1MtfSt E ks st ∧ K1MtfMem E kPtr st R m') ?_ ?_
                  · intro J2 ks2 m2 ⟨hr2, hm2⟩
                    have hkh2 : (kittenHdrWords ks2).length = 32 :=
                      kittenHdrWords_length hr2.1.hdrTail_len
                    have hnv2 : ks2.nv = ks.nv := hr2.nv_eq
                    have h0_2 : (kittenHdrWords ks2)[0] = ks.nv := by rw [← hnv2]; rfl
                    have hqp2_len := hr2.1.qprev_len
                    have hqn2_len := hr2.1.qnext_len
                    dsimp only [K1MtfMem] at hm2
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_state0 (α := KittenState)
                          (fun st m' => K1MtfSt E ks st ∧ K1MtfMem E kPtr st R m') ?_ ?_
                        · intro J3 ks3 m3 ⟨hr3, hm3⟩
                          have hkh3 : (kittenHdrWords ks3).length = 32 :=
                            kittenHdrWords_length hr3.1.hdrTail_len
                          have hnv3 : ks3.nv = ks.nv := hr3.nv_eq
                          have h0_3 : (kittenHdrWords ks3)[0] = ks.nv := by rw [← hnv3]; rfl
                          have h8_3 : (kittenHdrWords ks3)[32 / 4]'(by omega) = ks3.qlast := rfl
                          have hqp3_len := hr3.1.qprev_len
                          have hqn3_len := hr3.1.qnext_len
                          let ol := ks3.qlast
                          dsimp only [K1MtfMem] at hm3
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i
                                m_1 pqv pqv_h _ _
                                m_2 pnx pnx_h _ _
                                m_3 p8 p8_h _ _
                              clear_value m_1 m_2 m_3
                              refine wp_join_state0 (α := KittenState)
                                (fun st m' => K1MtfSt E ks st ∧ K1MtfMem E kPtr st R m') ?_ ?_
                              · intro J4 ks4 m4 ⟨hr4, hm4⟩
                                clear hm1 hm2 hm3 hr1 hr2 hr3
                                have hkh4 : (kittenHdrWords ks4).length = 32 :=
                                  kittenHdrWords_length hr4.1.hdrTail_len
                                have hqs4_len := hr4.1.qstampArr_len
                                dsimp only [K1MtfMem] at hm4
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_join_state0 (α := KittenState)
                                      (fun st m' => K1MtfSt E ks st ∧ K1MtfMem E kPtr st R m') ?_ ?_
                                    · intro J5 ks5 m5 ⟨hr5, hm5⟩
                                      clear hm4 hr4
                                      have hkh5 : (kittenHdrWords ks5).length = 32 :=
                                        kittenHdrWords_length hr5.1.hdrTail_len
                                      have hvl5_len := hr5.1.vals_len
                                      dsimp only [K1MtfMem] at hm5
                                      rw [Blocks.get_here]
                                      refine wp_join0 (fun m' => Q () m')
                                        (fun _ m' hm' => by
                                          rw [Blocks.get_here]; t_wp_unfold; exact hm') ?_
                                      intro Jf hJf
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            rename_i _ pk pk_h _ hm'
                                            have hr5' := hr5.setQSearch v
                                            rw [pk_h, k1_mtf_hdr_set9] at hm'
                                            exact hr5'.finish hQ hm'
                                        · ftactic =>
                                            exact hr5.finish hQ hm5
                                    · intro J5 hJ5
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            rename_i
                                              _ p10 p10_h _ _
                                              _ pqs pqs_h _ hm'
                                            have hr4' := hr4.setQStamp2 v.toNat (ks4.qstamp + 1#32)
                                            simp only [p10_h, k1_mtf_hdr_set10] at pqs_h hm'
                                            have hpqs : pqs = ks4.qstampArr.set v.toNat
                                                (ks4.qstamp + 1#32) := by
                                              rw [pqs_h]; rfl
                                            rw [hpqs] at hm'
                                            exact hJ5 _ _ ⟨hr4', hm'⟩
                                        · ftactic =>
                                            exact hJ5 _ _ ⟨hr4, hm4⟩
                              · intro J4 hJ4
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      rename_i _ p7 p7_h _ hm'
                                      have hr3' := hr3.setStep3First v ol
                                      rw [p7_h, p8_h, pnx_h, pqv_h, k1_mtf_hdr_set8,
                                        k1_mtf_hdr_set7] at hm'
                                      exact hJ4 _ _ ⟨hr3', hm'⟩
                                  · ftactic =>
                                      have hol_lt : ol.toNat < E.effV := by
                                        have hc : ¬ (kittenHdrWords ks)[0 / 4].toNat ≤
                                            ol.toNat := by
                                          assumption
                                        rw [h0] at hc; omega
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          rename_i _ pqol pqol_h _ hm'
                                          have hr3' := hr3.setStep3Next v ol
                                          rw [pqol_h, p8_h, pnx_h, pqv_h, k1_mtf_hdr_set8] at hm'
                                          exact hJ4 _ _ ⟨hr3', hm'⟩
                        · intro J3 hJ3
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i _ p8 p8_h _ hm'
                                have hr2' := hr2.setQLast pv
                                rw [p8_h, k1_mtf_hdr_set8] at hm'
                                exact hJ3 _ _ ⟨hr2', hm'⟩
                            · ftactic =>
                                have hn_lt : nxt.toNat < E.effV := by
                                  have hc : ¬ (kittenHdrWords ks)[0 / 4].toNat ≤ nxt.toNat := by
                                    assumption
                                  rw [h0] at hc; omega
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i _ pqn pqn_h _ hm'
                                    have hr2' := hr2.setQPrev nxt.toNat pv
                                    rw [pqn_h] at hm'
                                    exact hJ3 _ _ ⟨hr2', hm'⟩
                  · intro J2 hJ2
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i _ p7 p7_h _ hm'
                          have hr1' := hr1.setQFirst nxt
                          rw [p7_h, k1_mtf_hdr_set7] at hm'
                          exact hJ2 _ _ ⟨hr1', hm'⟩
                      · ftactic =>
                          have hp_lt : pv.toNat < E.effV := by
                            have hc : ¬ (kittenHdrWords ks)[0 / 4].toNat ≤ pv.toNat := by
                              assumption
                            rw [h0] at hc; omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i _ pqn pqn_h _ hm'
                              have hr1' := hr1.setQNext pv.toNat nxt
                              rw [pqn_h] at hm'
                              exact hJ2 _ _ ⟨hr1', hm'⟩
            · intro J1 hJ1
              exact k1_mtf_stage1 Γ kPtr v m Q X E ks R hsh hkh h0 hv_lt hev hnv hv2_len
                hqp_len hqn_len hvl_len hm J1 hJ1

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
