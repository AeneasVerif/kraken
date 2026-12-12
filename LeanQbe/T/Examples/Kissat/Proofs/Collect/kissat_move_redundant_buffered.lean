/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_buffered
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_pass2
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Collect.MoveRedBufferedHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_move_redundant_buffered`
(`Proofs.Collect.kissat_move_redundant_buffered`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Classical
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

private def MbufHdr (h : FullHdr) (hp : BitVec 64) : Mem 64 → Prop := Eq (h.At hp)

private theorem mbufHdr_eq (h : FullHdr) (hp : BitVec 64) : MbufHdr h hp = Eq (h.At hp) := rfl

private theorem mbuf_ofNat64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem mbuf_ofNat32 {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem mbuf_idx_lshr1_mod_lt {x lit : BitVec 32} {cv : Nat}
    (hx : x = lit) (h : (x >>> (1 : BitVec 32)).toNat % 2 ^ 64 < cv) :
    (lit >>> 1#32).toNat < cv := by
  subst hx
  change (x >>> 1#32).toNat % 2 ^ 64 < cv at h
  rwa [Nat.mod_eq_of_lt (Nat.lt_trans (x >>> 1#32).isLt (by decide))] at h

private theorem mbuf_lshr1_mod_lt {lit : BitVec 32} {cv : Nat}
    (h : (lit >>> (1 : BitVec 32)).toNat % 2 ^ 64 < cv) :
    (lit >>> 1#32).toNat < cv :=
  mbuf_idx_lshr1_mod_lt rfl h

private theorem mbuf_lshr1_mod_ge {lit : BitVec 32} {cv : Nat}
    (h : ¬ (lit >>> (1 : BitVec 32)).toNat % 2 ^ 64 < cv) :
    ¬ (lit >>> 1#32).toNat < cv := by
  change ¬ (lit >>> 1#32).toNat % 2 ^ 64 < cv at h
  rwa [Nat.mod_eq_of_lt (Nat.lt_trans (lit >>> 1#32).isLt (by decide))] at h

private theorem mbuf_m4 {n : Nat} (h : n < 2 ^ 29) :
    (BitVec.ofNat 64 n * 4#64).toNat / 4 = n := by
  have hn := mbuf_ofNat64 (Nat.lt_trans h (by decide))
  rw [bv64_mul4_div4 (by rw [hn]; pruned_omega), hn]

private theorem mbuf_add_m4 {a b : Nat} (h : a + b < 2 ^ 29) :
    ((BitVec.ofNat 64 a + BitVec.ofNat 64 b) * 4#64).toNat / 4 = a + b := by
  rw [← BitVec.ofNat_add (n := 64) a b, mbuf_m4 h]

private theorem mbuf_add3_zext32_m4 {a j : Nat} (hj : j < 2 ^ 32) (h : a + 3 + j < 2 ^ 29) :
    ((BitVec.ofNat 64 a + 3#64 + BitVec.setWidth 64 (BitVec.ofNat 32 j)) * 4#64).toNat / 4 =
      a + 3 + j := by
  have hz : BitVec.setWidth 64 (BitVec.ofNat 32 j) = BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    rw [bv32_zext64_toNat, mbuf_ofNat32 hj, mbuf_ofNat64 (Nat.lt_trans hj (by decide))]
  rw [hz, ← BitVec.ofNat_add (n := 64) a 3, ← BitVec.ofNat_add (n := 64) (a + 3) j, mbuf_m4 h]

private theorem mbuf_add_sz3_64 {a : Nat} (sz : BitVec 32) :
    BitVec.ofNat 64 a + (3 + BitVec.setWidth 64 sz) = BitVec.ofNat 64 (a + (3 + sz.toNat)) := by
  rw [show (3 : BitVec 64) + BitVec.setWidth 64 sz = BitVec.ofNat 64 (3 + sz.toNat) by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_add3_zext_toNat, mbuf_ofNat64 (by have := sz.isLt; omega)]]
  exact (BitVec.ofNat_add (n := 64) a (3 + sz.toNat)).symm

private noncomputable abbrev scanAstCore (h : FullHdr) (base r : Nat)
    (sz : BitVec 32) {rs : List Ty}
    (Js_scan : Cont rs) (onHit : Val i32 → Val i32 → Expr Val Cont [])
    (onDone : Val i32 → Tup (Arg Val) rs) : Expr Val Cont [] :=
  Expr.group
    (fun (Js : Tup Cont [[i32]]) =>
      Blocks.cons
        (fun (p : Tup Val [i32]) =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
              args := (Arg.var p.fst, Arg.var sz, ()) }
            fun p_1 =>
            Expr.jnz (Arg.var p_1.fst)
              (Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (BitVec.ofNat 64 base), Arg.imm 3, ()) }
                fun p_2 =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                  fun p_3 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p_2.fst, Arg.var p_3.fst, ()) }
                    fun p_4 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_4.fst, Arg.imm 4, ()) }
                      fun p_5 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var h.arena, Arg.var p_5.fst, ()) }
                        fun p_6 =>
                        Expr.load i32 (Arg.var p_6.fst) fun ld =>
                          Expr.let_
                            { sig := [i32, i32], code := OpCode.lshr i32,
                              args := (Arg.var ld, Arg.imm 1, ()) }
                            fun p_7 =>
                            Expr.group
                              (fun (_Js_1 : Tup Cont [[]]) =>
                                Blocks.cons
                                  (fun (_p_8 : Tup Val []) =>
                                    Expr.let_
                                      { sig := [i32, i32], code := OpCode.add i32,
                                        args := (Arg.var p.fst, Arg.imm 1, ()) }
                                      fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
                                  Blocks.nil)
                              fun (Js : Tup Cont [[]]) =>
                              Expr.let_
                                { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var p_7.fst, ()) }
                                fun p_8 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                                    args := (Arg.var p_8.fst, Arg.var h.cur_vars, ()) }
                                  fun p_9 =>
                                  Expr.jnz (Arg.var p_9.fst)
                                    (Expr.let_
                                      { sig := [i32], code := OpCode.zext 32 64,
                                        args := (Arg.var ld, ()) }
                                      fun p_10 =>
                                      Expr.let_
                                        { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var h.values, Arg.var p_10.fst, ()) }
                                        fun p_11 =>
                                        Expr.load i8 (Arg.var p_11.fst) fun ld =>
                                          Expr.let_
                                            { sig := [i32], code := OpCode.trunc 32 8,
                                              args := (Arg.imm 0, ()) }
                                            fun p_12 =>
                                            Expr.let_
                                              { sig := [i8], code := OpCode.sext 8 32,
                                                args := (Arg.var ld, ()) }
                                              fun p_13 =>
                                              Expr.let_
                                                { sig := [i8], code := OpCode.sext 8 32,
                                                  args := (Arg.var p_12.fst, ()) }
                                                fun p_14 =>
                                                Expr.let_
                                                  { sig := [i32, i32],
                                                    code := OpCode.cmp .sgt i32 Ty.bool rfl,
                                                    args :=
                                                      (Arg.var p_13.fst, Arg.var p_14.fst, ()) }
                                                  fun p_15 =>
                                                  Expr.jnz (Arg.var p_15.fst)
                                                    (Expr.let_
                                                      { sig := [i32], code := OpCode.zext 32 64,
                                                        args := (Arg.var p_7.fst, ()) }
                                                      fun p_16 =>
                                                      Expr.let_
                                                        { sig := [i64, i64],
                                                          code := OpCode.mul i64,
                                                          args :=
                                                            (Arg.var p_16.fst, Arg.imm 4, ()) }
                                                        fun p_17 =>
                                                        Expr.let_
                                                          { sig := [i64, i64],
                                                            code := OpCode.add i64,
                                                            args :=
                                                              (Arg.var h.reason,
                                                               Arg.var p_17.fst, ()) }
                                                          fun p_18 =>
                                                          Expr.load i32 (Arg.var p_18.fst) fun ld =>
                                                            Expr.let_
                                                              { sig := [i32],
                                                                code := OpCode.zext 32 64,
                                                                args := (Arg.var ld, ()) }
                                                              fun p_19 =>
                                                              Expr.let_
                                                                { sig := [i64, i64],
                                                                  code :=
                                                                    OpCode.cmp .eq i64 Ty.bool rfl,
                                                                  args :=
                                                                    (Arg.var p_19.fst,
                                                                     Arg.var (BitVec.ofNat 64 r),
                                                                     ()) }
                                                                fun p_20 =>
                                                                Expr.jnz (Arg.var p_20.fst)
                                                                  (onHit p.fst p_7.fst)
                                                                  (Expr.jump Js.fst ()))
                                                    (Expr.jump Js.fst ()))
                                    (Expr.jump Js.fst ()))
              (Expr.jump (Js_scan, ()).fst (onDone p.fst)))
        Blocks.nil)
    fun (Js : Tup Cont [[i32]]) => Expr.jump Js.fst (Arg.imm 0, ())

private noncomputable def redScanAst (h : FullHdr) (r blen : Nat)
    (bufPtr : BitVec 64)
    (sz : BitVec 32) (Js_scan : Cont [i32, Ty.bool]) : Expr Val Cont [] :=
  scanAstCore h r r sz Js_scan
    (fun pf p7 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (BitVec.ofNat 64 blen), Arg.imm 1, ()) }
        fun p_21 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_21.fst, Arg.imm 4, ()) }
          fun p_22 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var bufPtr, Arg.var p_22.fst, ()) }
            fun p_23 =>
            Expr.store (Arg.var p7) (Arg.var p_23.fst)
              (Expr.jump (Js_scan, ()).fst (Arg.var pf, Arg.imm true, ())))
    (fun pf => (Arg.var pf, Arg.imm false, ()))

private theorem end_buf_red_scan_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (arPre arCurr bufCurr rsns rsnsCurr bufC : List (BitVec 32))
    (vals : List (BitVec 8)) (hp bufPtr : BitVec 64)
    (first_red r mid dst blen bufLen : Nat) (hdr sz : BitVec 32) (R : Mem 64 → Prop)
    (mJ : Mem 64) (Js_scan : Cont [i32, Ty.bool])
    (_hcv_bd : h.cur_vars.toNat < 2 * dimacsBound) (hcv_vals : 2 * h.cur_vars.toNat ≤ vals.length)
    (hcv_rsn : h.cur_vars.toNat ≤ rsns.length) (hrsn_len : rsnsCurr.length = rsns.length)
    (hdst_bd : dst < 2 * dimacsBound) (hbuf_bd : bufLen < 2 * dimacsBound)
    (har_len : arCurr.length = dst) (hsuf : ∀ i, r ≤ i → i < dst → arCurr[i]? = arPre[i]?)
    (hbufC_len : bufC.length = bufLen) (hbufC_pre : ∀ k < blen, bufC[k]? = bufCurr[k]?)
    (hbufC_hdr : bufC[blen]? = some hdr)
    (hbufC_cp : ∀ k < 3 + sz.toNat, bufC[blen + k]? = arPre[r + k]?)
    (hmv_pre : MoveRangeChain arPre first_red r blen)
    (hvals_tri : ∀ l < 2 * h.cur_vars.toNat,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 255#8)
    (hrsn_map : ∀ v < h.cur_vars.toNat,
      let r0 := rsns[v]?.getD 0xFFFFFFFF#32
      if MoveLiveRsn arPre vals rsns first_red dst v ∧
          r0.toNat < r ∧ (arPre[r0.toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32 then
        let r' := (rsnsCurr[v]?.getD 0xFFFFFFFF#32).toNat
        first_red ≤ r' ∧ r' < mid ∧ r' < 0x80000000 ∧
        RefInChain arCurr first_red mid r' ∧
        (arCurr[r' + 2]?.getD 0#32).toNat = (arPre[r0.toNat + 2]?.getD 0#32).toNat ∧
        ∀ j < (arPre[r0.toNat + 2]?.getD 0#32).toNat, arCurr[r' + 3 + j]? = arPre[r0.toNat + 3 + j]?
      else rsnsCurr[v]?.getD 0xFFFFFFFF#32 = r0)
    (hmid_le : mid ≤ r) (hfr_le_r : first_red ≤ r) (hr_lt : r < dst) (hsz3 : 3 ≤ sz.toNat)
    (hfit : r + 3 + sz.toNat ≤ dst) (hbl_lt : blen < bufC.length)
    (hbl_fit : blen + (3 + sz.toNat) ≤ bufLen) (hr_bd : r < 2 ^ 32)
    (hhdr_ar : arPre[r]? = some hdr) (hsz_ar : arPre[r + 2]? = some sz)
    (hclean : (hdr &&& 0x00880000#32) = 0#32) (hfl_ne : (hdr &&& 0x00200000#32) ≠ 0#32)
    (hmJ : (Eq (h.At hp) ⋆ array (t := i32) h.arena arCurr ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufC ⋆ R) mJ)
    (hJs_scan : ∀ xs m,
      RedScanPost h arPre arCurr bufCurr rsns rsnsCurr vals hp bufPtr first_red r dst blen bufLen
        (3 + sz.toNat) hdr R xs m → Js_scan xs m) :
    wp Γ Q X (redScanAst h r blen bufPtr sz Js_scan) mJ := by
  unfold redScanAst scanAstCore
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hdst29 : dst < 2 ^ 29 := by rw [hdb] at hdst_bd; exact hdst_bd
  have hbuf29 : bufLen < 2 ^ 29 := by rw [hdb] at hbuf_bd; exact hbuf_bd
  have hrsns_eq_r : ∀ v < h.cur_vars.toNat,
      (rsnsCurr[v]?.getD 0xFFFFFFFF#32).toNat = r →
      (rsns[v]?.getD 0xFFFFFFFF#32).toNat = r := by
    intro v hv hcurr
    have hrm := hrsn_map v hv
    dsimp only at hrm
    by_cases hc : MoveLiveRsn arPre vals rsns first_red dst v ∧
        (rsns[v]?.getD 0xFFFFFFFF#32).toNat < r ∧
        (arPre[(rsns[v]?.getD 0xFFFFFFFF#32).toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32
    · rw [ite_eq_left hc] at hrm
      exfalso; omega
    · rw [ite_eq_right hc] at hrm
      rw [← hrm, hcurr]
  have hrsns_ne_r : ∀ v < h.cur_vars.toNat,
      (rsnsCurr[v]?.getD 0xFFFFFFFF#32).toNat ≠ r →
      (rsns[v]?.getD 0xFFFFFFFF#32).toNat ≠ r := by
    intro v hv hcurr h0
    have hrm := hrsn_map v hv
    dsimp only at hrm
    have hnot : ¬ (MoveLiveRsn arPre vals rsns first_red dst v ∧
        (rsns[v]?.getD 0xFFFFFFFF#32).toNat < r ∧
        (arPre[(rsns[v]?.getD 0xFFFFFFFF#32).toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32) := by
      intro h1; omega
    rw [ite_eq_right hnot] at hrm
    exact hcurr (by rw [hrm, h0])
  rw [← mbufHdr_eq] at hmJ
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (fun j => BitVec.ofNat 32 j) (fun j => sz.toNat - j)
        (ScanLoopInv h arPre rsns vals r sz.toNat mJ) ?_ ?_
      · intro Jsc hSc
        exact hSc 0 mJ ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
      · intro Jsc j mS ⟨hmS, hj_le, hno_k⟩ hSc
        subst mS
        have hj32 : (BitVec.ofNat 32 j).toNat = j :=
          mbuf_ofNat32 (Nat.lt_of_le_of_lt hj_le sz.isLt)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj_lt : j < sz.toNat := by bv_arith
              have hrj3_lt : r + 3 + j < arCurr.length := by rw [har_len]; omega
              obtain ⟨lit, hlit_eq⟩ : ∃ lit : BitVec 32, arCurr[r + 3 + j] = lit := ⟨_, rfl⟩
              have hlit_ar : arPre[r + 3 + j]? = some lit := by
                rw [← hlit_eq, ← hsuf (r + 3 + j) (by omega) (by omega)]
                exact List.getElem?_eq_getElem hrj3_lt
              have hlit_any : ∀ idx (hi : idx < arCurr.length), idx = r + 3 + j →
                  arCurr[idx]'hi = lit := fun idx hi h => by subst h; exact hlit_eq
              clear hlit_eq
              let v32 := lit >>> 1#32
              have hv_nat : v32.toNat = lit.toNat / 2 := lit_ushiftRight_one lit
              have hbl1_lt : blen + 1 < bufC.length := by rw [hbufC_len]; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join0
                    (fun mNext => mNext = mJ ∧
                      LitNotHitRsn arPre rsns vals h.cur_vars.toNat r (r + 3 + j))
                    ?_ ?_
                  · intro Js_n mN ⟨hmN, hmiss⟩
                    subst mN
                    have hj1 : (BitVec.ofNat 32 j).toNat + (1 : BitVec 32).toNat = j + 1 := by
                      rw [hj32]; rfl
                    sym =>
                      fsteps_nogrp
                      · ftactic => rw [hj1]; omega
                      · ftactic => rw [hj1]; exact scanLoopInv_succ hj_lt hno_k hmiss
                  · intro Js_nxt hJs_nxt
                    have hlt_j : j < 2 ^ 32 := Nat.lt_trans hj_lt sz.isLt
                    have hmod_rj : (r + 3 + j % 2 ^ 32) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                        r + 3 + j := by
                      rw [Nat.mod_eq_of_lt hlt_j]; pruned_omega
                    have hm4_rj := mbuf_add3_zext32_m4 (a := r) hlt_j (by pruned_omega)
                    have har_rj : ∀ (hi : (r + 3 + j % 2 ^ 32) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 /
                        4 < arCurr.length),
                        arCurr[(r + 3 + j % 2 ^ 32) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hi =
                        lit := fun hi => hlit_any _ hi hmod_rj
                    have har_rj2 : ∀ (hi : ((BitVec.ofNat 64 r + 3#64 +
                        BitVec.setWidth 64 (BitVec.ofNat 32 j)) * 4#64).toNat / 4 < arCurr.length),
                        arCurr[((BitVec.ofNat 64 r + 3#64 +
                        BitVec.setWidth 64 (BitVec.ofNat 32 j)) * 4#64).toNat / 4]'hi = lit :=
                      fun hi => hlit_any _ hi hm4_rj
                    have hbl1_idx :
                        ((BitVec.ofNat 64 blen + 1#64) * 4#64).toNat / 4 = blen + 1 :=
                      mbuf_add_m4 (a := blen) (b := 1) (by pruned_omega)
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          dsimp only [Val] at *
                          simp only [har_rj, har_rj2, hbl1_idx] at *
                          have hv_lt : v32.toNat < h.cur_vars.toNat := by
                            first
                            | exact mbuf_lshr1_mod_lt (by assumption)
                            | exact mbuf_idx_lshr1_mod_lt (har_rj _) (by assumption)
                          have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := lit_div2_lt hv_lt
                          have hb_1 : vals[lit.toNat]? = some 1#8 :=
                            end_buf_val_eq_one hcv_vals hlit_lt hvals_tri (by assumption)
                          have hc_div : (rsnsCurr[lit.toNat / 2]'(by
                              rw [hrsn_len, ← hv_nat]; omega)).setWidth 64 =
                              BitVec.ofNat 64 r := by
                            have h1 := ‹BitVec.setWidth 64 (rsnsCurr[(lit >>> 1).toNat]'(by
                              rw [hrsn_len]; change v32.toNat < rsns.length; omega)) =
                              BitVec.ofNat 64 r›
                            simpa only [show (lit >>> 1).toNat = lit.toNat / 2 from
                              lit_ushiftRight_one lit] using h1
                          obtain ⟨r0s, hr0s_eq, hr0s_n⟩ :=
                            end_buf_rsn_hit_curr_hc hv_lt hcv_rsn hrsn_len hmid_le
                              hc_div (by omega) hrsn_map
                          refine end_buf_red_hit_buf (by omega) hsz3 hfit hfr_le_r hr_lt (by omega)
                            hhdr_ar hsz_ar hclean hfl_ne hj_lt hlit_ar hv_nat hv_lt hb_1
                            hr0s_eq hr0s_n hmv_pre hbufC_len hbufC_pre hbufC_hdr hbufC_cp ?_
                          rw [show v32 = lit >>> 1 from rfl, ← mbufHdr_eq]
                          framecalc
                      · ftactic =>
                          dsimp only [Val] at *
                          simp only [har_rj] at *
                          have hv_lt : v32.toNat < h.cur_vars.toNat := by
                            first
                            | exact mbuf_lshr1_mod_lt (by assumption)
                            | exact mbuf_idx_lshr1_mod_lt (har_rj _) (by assumption)
                          have hc_ne : (rsnsCurr[lit.toNat / 2]'(by
                              rw [hrsn_len, ← hv_nat]; omega)).setWidth 64 ≠
                              BitVec.ofNat 64 r := by
                            have h1 := ‹BitVec.setWidth 64 (rsnsCurr[(lit >>> 1).toNat]'(by
                              rw [hrsn_len]; change v32.toNat < rsns.length; omega)) ≠
                              BitVec.ofNat 64 r›
                            simpa only [show (lit >>> 1).toNat = lit.toNat / 2 from
                              lit_ushiftRight_one lit] using h1
                          exact ⟨trivial, end_buf_rsn_miss_curr_hc hlit_ar hv_lt hcv_rsn hrsn_len
                            hc_ne (by omega) hrsn_map⟩
                      · ftactic =>
                          dsimp only [Val] at *
                          simp only [har_rj] at *
                          have hv_lt : v32.toNat < h.cur_vars.toNat := by
                            first
                            | exact mbuf_lshr1_mod_lt (by assumption)
                            | exact mbuf_idx_lshr1_mod_lt (har_rj _) (by assumption)
                          have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := lit_div2_lt hv_lt
                          exact ⟨trivial,
                            end_buf_val_litNotHit hlit_ar hcv_vals hlit_lt hvals_tri
                              (by assumption)⟩
                      · ftactic =>
                          dsimp only [Val] at *
                          simp only [har_rj] at *
                          have hv_ge : ¬ v32.toNat < h.cur_vars.toNat :=
                            mbuf_lshr1_mod_ge (by assumption)
                          exact ⟨trivial, litNotHit_of_ge hlit_ar hv_nat hv_ge⟩
          · ftactic =>
              have hj_ge : sz.toNat ≤ j := by bv_arith
              have hj_eq : j = sz.toNat := by omega
              exact end_buf_red_none_scan hj_eq hsz_ar hno_k hbufC_len hbufC_pre hbufC_hdr
                hbufC_cp hmJ

private theorem end_buf_red_copy_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (arPre arCurr bufCurr rsnsCurr : List (BitVec 32))
    (vals : List (BitVec 8)) (hp bufPtr : BitVec 64)
    (r blen bufLen dst : Nat) (sz : BitVec 32) (R : Mem 64 → Prop) (mL : Mem 64)
    (cont : Expr Val Cont [])
    (har_len : arCurr.length = dst) (hbuf_len : bufCurr.length = bufLen)
    (hdst_bd : dst < 2 * dimacsBound) (hbuf_bd : bufLen < 2 * dimacsBound) (_hr_lt : r < dst)
    (_hsz3 : 3 ≤ sz.toNat) (hfit : r + 3 + sz.toNat ≤ dst)
    (hbl_fit : blen + (3 + sz.toNat) ≤ bufLen)
    (hsuf : ∀ i, r ≤ i → i < dst → arCurr[i]? = arPre[i]?)
    (hmL : (Eq (h.At hp) ⋆ array (t := i32) h.arena arCurr ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufCurr ⋆ R) mL)
    (hcont : ∀ mJ bufC,
      bufC.length = bufLen → (∀ k < blen, bufC[k]? = bufCurr[k]?) →
      (∀ k < 3 + sz.toNat, bufC[blen + k]? = arPre[r + k]?) →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena arCurr ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufC ⋆ R) mJ →
      wp Γ Q X cont mJ) :
    wp Γ Q X
      (Expr.group
        (fun (Js : Tup Cont [[i64]]) =>
          Blocks.cons
            (fun (p : Tup Val [i64]) =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                  args := (Arg.var p.fst, Arg.var (3 + BitVec.setWidth 64 sz), ()) }
                fun p_1 =>
                Expr.jnz (Arg.var p_1.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var (BitVec.ofNat 64 blen), Arg.var p.fst, ()) }
                    fun p_2 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_2.fst, Arg.imm 4, ()) }
                      fun p_3 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var bufPtr, Arg.var p_3.fst, ()) }
                        fun p_4 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (BitVec.ofNat 64 r), Arg.var p.fst, ()) }
                          fun p_5 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p_5.fst, Arg.imm 4, ()) }
                            fun p_6 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var h.arena, Arg.var p_6.fst, ()) }
                              fun p_7 =>
                              Expr.load i32 (Arg.var p_7.fst) fun ld =>
                                Expr.store (Arg.var ld) (Arg.var p_4.fst)
                                  (Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var p.fst, Arg.imm 1, ()) }
                                    fun p => Expr.jump Js.fst (Arg.var p.fst, ())))
                  cont)
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ()))
      mL := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hdst29 : dst < 2 ^ 29 := by rw [hdb] at hdst_bd; exact hdst_bd
  have hbuf29 : bufLen < 2 ^ 29 := by rw [hdb] at hbuf_bd; exact hbuf_bd
  have hsz3_64 : (3 + BitVec.setWidth 64 sz).toNat = 3 + sz.toNat := bv64_add3_zext_toNat sz
  let R_rc := MbufHdr h hp ⋆ array (t := i8) h.values vals ⋆
    array (t := i32) h.reason rsnsCurr ⋆ R
  have hmL_rc : (array (t := i32) h.arena arCurr ⋆ array (t := i32) bufPtr bufCurr ⋆ R_rc) mL := by
    rw [← mbufHdr_eq] at hmL; dsimp only [R_rc]; framecalc using hmL
  refine wp_while_state1 (fun k => BitVec.ofNat 64 k) (fun k => (3 + sz.toNat) - k)
    (fun k mJ => k ≤ 3 + sz.toNat ∧ ∃ bufC : List (BitVec 32),
      bufC.length = bufLen ∧ (∀ i < blen, bufC[i]? = bufCurr[i]?) ∧
      (∀ i < k, bufC[blen + i]? = arPre[r + i]?) ∧
      (array (t := i32) h.arena arCurr ⋆ array (t := i32) bufPtr bufC ⋆ R_rc) mJ)
    ?_ ?_
  · intro Jc hJc
    exact hJc 0 mL ⟨Nat.zero_le _, bufCurr, hbuf_len, fun _ _ => rfl,
      fun _ hk => absurd hk (Nat.not_lt_zero _), hmL_rc⟩
  · intro Jc k mJ ⟨hk_le, bufC, hbufC_len, hbufC_pre, hbufC_cp, hmJ⟩ ihC
    dsimp only
    have hk64 : (BitVec.ofNat 64 k).toNat = k := mbuf_ofNat64 (by pruned_omega)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlt : (BitVec.ofNat 64 k).toNat < (3 + BitVec.setWidth 64 sz).toNat := by bv_arith
          rw [hk64, hsz3_64] at hlt
          rw [hk64]; change 3 + sz.toNat - (k + 1) < 3 + sz.toNat - k; omega
      · ftactic =>
          have hk_lt : k < 3 + sz.toNat := by
            have hlt : (BitVec.ofNat 64 k).toNat < (3 + BitVec.setWidth 64 sz).toNat := by
              bv_arith
            rwa [hk64, hsz3_64] at hlt
          have hbj_lt : blen + k < bufC.length := by rw [hbufC_len]; omega
          have hrj_lt : r + k < arCurr.length := by rw [har_len]; omega
          have hv_eq : arPre[r + k]? = some (arCurr[r + k]'hrj_lt) := by
            rw [← hsuf (r + k) (by omega) (by omega)]
            exact List.getElem?_eq_getElem hrj_lt
          obtain ⟨hl1, hp1, hc1⟩ := end_buf_red_copy_step hbufC_len rfl hbj_lt hv_eq hbufC_pre
            hbufC_cp
          have h1 := mbuf_add_m4 (a := blen) (b := k) (by pruned_omega)
          have h2 := mbuf_add_m4 (a := r) (b := k) (by pruned_omega)
          have hset_eq : bufC.set (((BitVec.ofNat 64 blen + BitVec.ofNat 64 k) * 4#64).toNat / 4)
              (arCurr[((BitVec.ofNat 64 r + BitVec.ofNat 64 k) * 4#64).toNat / 4]'(by
                rw [h2]; exact hrj_lt)) =
              bufC.set (blen + k) (arCurr[r + k]'hrj_lt) := by
            congr 1; congr 1
          have hinc : (BitVec.ofNat 64 k).toNat + (1 : BitVec 64).toNat = k + 1 := by
            rw [hk64]; rfl
          rw [hinc]
          refine ⟨by omega, _, hl1, hp1, hc1, ?_⟩
          rw [← hset_eq]; framecalc
      · ftactic =>
          have hk_ge : 3 + sz.toNat ≤ k := by
            have hge : (3 + BitVec.setWidth 64 sz).toNat ≤ (BitVec.ofNat 64 k).toNat := by
              bv_arith
            rwa [hk64, hsz3_64] at hge
          have hk_eq : k = 3 + sz.toNat := by omega
          subst hk_eq
          refine hcont mJ bufC hbufC_len hbufC_pre hbufC_cp ?_
          dsimp only [R_rc] at hmJ; rw [← mbufHdr_eq]; framecalc using hmJ

private theorem end_buf_irred_copy_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (arPre arCurr bufCurr rsnsCurr : List (BitVec 32))
    (vals : List (BitVec 8)) (hp bufPtr : BitVec 64)
    (r mid dst : Nat) (sz : BitVec 32) (R : Mem 64 → Prop) (mL : Mem 64)
    (cont : Expr Val Cont [])
    (har_len : arCurr.length = dst) (hdst_bd : dst < 2 ^ 29)
    (_hr_lt : r < dst) (_hsz3 : 3 ≤ sz.toNat) (hfit : r + 3 + sz.toNat ≤ dst)
    (hmid_lt_r : mid < r)
    (hsuf : ∀ i, r ≤ i → i < dst → arCurr[i]? = arPre[i]?)
    (hmL : (Eq (h.At hp) ⋆ array (t := i32) h.arena arCurr ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufCurr ⋆ R) mL)
    (hcont : ∀ mJ arC,
      arC.length = dst → (∀ i < mid, arC[i]? = arCurr[i]?) →
      (∀ i, r + (3 + sz.toNat) ≤ i → i < dst → arC[i]? = arCurr[i]?) →
      (∀ k < 3 + sz.toNat, arC[mid + k]? = arPre[r + k]?) →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena arC ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufCurr ⋆ R) mJ →
      wp Γ Q X cont mJ) :
    wp Γ Q X
      (Expr.group
        (fun (Js_1 : Tup Cont [[i64]]) =>
          Blocks.cons
            (fun (p : Tup Val [i64]) =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                  args := (Arg.var p.fst, Arg.var (3 + BitVec.setWidth 64 sz), ()) }
                fun p_1 =>
                Expr.jnz (Arg.var p_1.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var (BitVec.ofNat 64 mid), Arg.var p.fst, ()) }
                    fun p_2 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_2.fst, Arg.imm 4, ()) }
                      fun p_3 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var h.arena, Arg.var p_3.fst, ()) }
                        fun p_4 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (BitVec.ofNat 64 r), Arg.var p.fst, ()) }
                          fun p_5 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p_5.fst, Arg.imm 4, ()) }
                            fun p_6 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var h.arena, Arg.var p_6.fst, ()) }
                              fun p_7 =>
                              Expr.load i32 (Arg.var p_7.fst) fun ld =>
                                Expr.store (Arg.var ld) (Arg.var p_4.fst)
                                  (Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var p.fst, Arg.imm 1, ()) }
                                    fun p => Expr.jump Js_1.fst (Arg.var p.fst, ())))
                  cont)
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ()))
      mL := by
  have hsz3_64 : (3 + BitVec.setWidth 64 sz).toNat = 3 + sz.toNat := bv64_add3_zext_toNat sz
  let R_ic := MbufHdr h hp ⋆ array (t := i8) h.values vals ⋆
    array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufCurr ⋆ R
  have hmL_ic : (array (t := i32) h.arena arCurr ⋆ R_ic) mL := by
    rw [← mbufHdr_eq] at hmL; dsimp only [R_ic]; framecalc using hmL
  refine wp_while_state1 (fun k => BitVec.ofNat 64 k) (fun k => (3 + sz.toNat) - k)
    (fun k mJ => k ≤ 3 + sz.toNat ∧ ∃ arC : List (BitVec 32),
      arC.length = dst ∧ (∀ i < mid, arC[i]? = arCurr[i]?) ∧
      (∀ i, r + (3 + sz.toNat) ≤ i → i < dst → arC[i]? = arCurr[i]?) ∧
      (∀ i, r + k ≤ i → i < r + (3 + sz.toNat) → i < dst → arC[i]? = arPre[i]?) ∧
      (∀ j < k, arC[mid + j]? = arPre[r + j]?) ∧
      (array (t := i32) h.arena arC ⋆ R_ic) mJ) ?_ ?_
  · intro Jc hCopy
    exact hCopy 0 mL ⟨Nat.zero_le _, arCurr, har_len, fun _ _ => rfl, fun _ _ _ => rfl,
      fun i hi _ hi3 => hsuf i (by omega) hi3, fun _ hk => absurd hk (Nat.not_lt_zero _), hmL_ic⟩
  · intro Jc k mJ ⟨hk_le, arC, harC_len, harC_pre, harC_suf, harC_rem, harC_cp, hmJ⟩ ihC
    dsimp only
    have hk64 : (BitVec.ofNat 64 k).toNat = k := mbuf_ofNat64 (by pruned_omega)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlt : (BitVec.ofNat 64 k).toNat < (3 + BitVec.setWidth 64 sz).toNat := by bv_arith
          rw [hk64, hsz3_64] at hlt
          rw [hk64]; change 3 + sz.toNat - (k + 1) < 3 + sz.toNat - k; omega
      · ftactic =>
          have hk_lt : k < 3 + sz.toNat := by
            have hlt : (BitVec.ofNat 64 k).toNat < (3 + BitVec.setWidth 64 sz).toNat := by
              bv_arith
            rwa [hk64, hsz3_64] at hlt
          have hmj_lt : mid + k < arC.length := by rw [harC_len]; omega
          have hrj_lt : r + k < arC.length := by rw [harC_len]; omega
          have harj_val : arPre[r + k]? = some (arC[r + k]'hrj_lt) := by
            rw [← harC_rem (r + k) (Nat.le_refl _) (by omega) (by omega)]
            exact List.getElem?_eq_getElem hrj_lt
          obtain ⟨hl1, hp1, hs1, hmr1, hcp1⟩ := end_buf_irred_copy_step_r harC_len hmj_lt
            hmid_lt_r hk_lt harj_val harC_pre harC_suf harC_rem harC_cp
          have h1 := mbuf_add_m4 (a := mid) (b := k) (by pruned_omega)
          have h2 := mbuf_add_m4 (a := r) (b := k) (by pruned_omega)
          have hset_eq : arC.set (((BitVec.ofNat 64 mid + BitVec.ofNat 64 k) * 4#64).toNat / 4)
              (arC[((BitVec.ofNat 64 r + BitVec.ofNat 64 k) * 4#64).toNat / 4]'(by
                rw [h2]; exact hrj_lt)) =
              arC.set (mid + k) (arC[r + k]'hrj_lt) := by
            congr 1; congr 1
          have hinc : (BitVec.ofNat 64 k).toNat + (1 : BitVec 64).toNat = k + 1 := by
            rw [hk64]; rfl
          rw [hinc]
          exact ⟨by omega, _, hl1, hp1, hs1, hmr1, hcp1, by rw [← hset_eq]; framecalc⟩
      · ftactic =>
          have hk_ge : 3 + sz.toNat ≤ k := by
            have hge : (3 + BitVec.setWidth 64 sz).toNat ≤ (BitVec.ofNat 64 k).toNat := by
              bv_arith
            rwa [hk64, hsz3_64] at hge
          have hk_eq : k = 3 + sz.toNat := by omega
          subst hk_eq
          refine hcont mJ arC harC_len harC_pre harC_suf harC_cp ?_
          dsimp only [R_ic] at hmJ; rw [← mbufHdr_eq]; framecalc using hmJ

private noncomputable def irredScanAst (h : FullHdr) (r mid : Nat)
    (sz : BitVec 32)
    (Js_scan : Cont [i32]) : Expr Val Cont [] :=
  scanAstCore h mid r sz Js_scan
    (fun pf p7 =>
      Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p7, ()) }
        fun p_21 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_21.fst, Arg.imm 4, ()) }
          fun p_22 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var h.reason, Arg.var p_22.fst, ()) }
            fun p_23 =>
            Expr.let_
              { sig := [i64], code := OpCode.trunc 64 32,
                args := (Arg.var (BitVec.ofNat 64 mid), ()) }
              fun p_24 =>
              Expr.store (Arg.var p_24.fst) (Arg.var p_23.fst)
                (Expr.jump (Js_scan, ()).fst (Arg.var pf, ())))
    (fun pf => (Arg.var pf, ()))

private theorem end_buf_irred_scan_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (arPre arC bufCurr rsns rsnsCurr : List (BitVec 32))
    {arCurr : List (BitVec 32)} {blen : Nat}
    (vals : List (BitVec 8)) (hp bufPtr : BitVec 64)
    (first_red r mid dst : Nat) (hdr sz : BitVec 32) (R : Mem 64 → Prop)
    (mJ : Mem 64) (Js_scan : Cont [i32])
    (_hcv_bd : h.cur_vars.toNat < 2 * dimacsBound) (hcv_vals : 2 * h.cur_vars.toNat ≤ vals.length)
    (hcv_rsn : h.cur_vars.toNat ≤ rsns.length) (hrsn_len : rsnsCurr.length = rsns.length)
    (hdst_bd : dst < 2 * dimacsBound)
    (harC_len : arC.length = dst) (harC_cp : ∀ k < 3 + sz.toNat, arC[mid + k]? = arPre[r + k]?)
    (hmv_pre : MoveRangeChain arPre first_red r blen)
    (hvals_tri : ∀ l < 2 * h.cur_vars.toNat,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 255#8)
    (hrsn_map : ∀ v < h.cur_vars.toNat,
      let r0 := rsns[v]?.getD 0xFFFFFFFF#32
      if MoveLiveRsn arPre vals rsns first_red dst v ∧
          r0.toNat < r ∧ (arPre[r0.toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32 then
        let r' := (rsnsCurr[v]?.getD 0xFFFFFFFF#32).toNat
        first_red ≤ r' ∧ r' < mid ∧ r' < 0x80000000 ∧
        RefInChain arCurr first_red mid r' ∧
        (arCurr[r' + 2]?.getD 0#32).toNat = (arPre[r0.toNat + 2]?.getD 0#32).toNat ∧
        ∀ j < (arPre[r0.toNat + 2]?.getD 0#32).toNat, arCurr[r' + 3 + j]? = arPre[r0.toNat + 3 + j]?
      else rsnsCurr[v]?.getD 0xFFFFFFFF#32 = r0)
    (hfr_mid : first_red ≤ mid) (hmid_le : mid ≤ r) (hr_lt : r < dst) (hsz3 : 3 ≤ sz.toNat)
    (hfit : r + 3 + sz.toNat ≤ dst) (hr_bd : r < 2 ^ 32) (hmid_bd : mid < 2 ^ 32)
    (hhdr_ar : arPre[r]? = some hdr) (hsz_ar : arPre[r + 2]? = some sz)
    (hclean : (hdr &&& 0x00880000#32) = 0#32) (hfl_ne : (hdr &&& 0x00200000#32) ≠ 0#32)
    (hmJ : (Eq (h.At hp) ⋆ array (t := i32) h.arena arC ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufCurr ⋆ R) mJ)
    (hJs_scan : ∀ xs m,
      IrredRsnPost h arPre arC bufCurr rsns rsnsCurr vals hp bufPtr first_red r mid dst R m →
        Js_scan xs m) :
    wp Γ Q X (irredScanAst h r mid sz Js_scan) mJ := by
  unfold irredScanAst scanAstCore
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hdst29 : dst < 2 ^ 29 := by rw [hdb] at hdst_bd; exact hdst_bd
  have hrsns_eq_r : ∀ v < h.cur_vars.toNat,
      (rsnsCurr[v]?.getD 0xFFFFFFFF#32).toNat = r →
      (rsns[v]?.getD 0xFFFFFFFF#32).toNat = r := by
    intro v hv hcurr
    have hrm := hrsn_map v hv
    dsimp only at hrm
    by_cases hc : MoveLiveRsn arPre vals rsns first_red dst v ∧
        (rsns[v]?.getD 0xFFFFFFFF#32).toNat < r ∧
        (arPre[(rsns[v]?.getD 0xFFFFFFFF#32).toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32
    · rw [ite_eq_left hc] at hrm
      exfalso; omega
    · rw [ite_eq_right hc] at hrm
      rw [← hrm, hcurr]
  have hrsns_ne_r : ∀ v < h.cur_vars.toNat,
      (rsnsCurr[v]?.getD 0xFFFFFFFF#32).toNat ≠ r →
      (rsns[v]?.getD 0xFFFFFFFF#32).toNat ≠ r := by
    intro v hv hne heq
    have hrm := hrsn_map v hv
    dsimp only at hrm
    have hc : ¬ (MoveLiveRsn arPre vals rsns first_red dst v ∧
        (rsns[v]?.getD 0xFFFFFFFF#32).toNat < r ∧
        (arPre[(rsns[v]?.getD 0xFFFFFFFF#32).toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32) := by
      intro h; omega
    rw [ite_eq_right hc] at hrm
    exact hne (by rw [hrm, heq])
  rw [← mbufHdr_eq] at hmJ
  refine wp_while_state1 (fun j2 => BitVec.ofNat 32 j2) (fun j2 => sz.toNat - j2)
    (ScanLoopInv h arPre rsns vals r sz.toNat mJ) ?_ ?_
  · intro Jsc hSc
    exact hSc 0 mJ ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  · intro Jsc j2 mS ⟨hmS, hj_le2, hno_k⟩ hSc
    subst mS
    have hj32 : (BitVec.ofNat 32 j2).toNat = j2 :=
      mbuf_ofNat32 (Nat.lt_of_le_of_lt hj_le2 sz.isLt)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt2 : j2 < sz.toNat := by bv_arith
          have hlt_j : j2 < 2 ^ 32 := Nat.lt_trans hj_lt2 sz.isLt
          have hmj3_lt : mid + 3 + j2 < arC.length := by rw [harC_len]; omega
          have hidx_ar : (mid + 3 + j2 % 2 ^ 32) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
              mid + 3 + j2 := by
            rw [Nat.mod_eq_of_lt hlt_j]; pruned_omega
          let lit := arC[mid + 3 + j2]
          have har_mj2_fn : ∀ (hi : (mid + 3 + j2 % 2 ^ 32) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 <
              arC.length),
              arC[(mid + 3 + j2 % 2 ^ 32) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hi = lit := by
            intro _; dsimp [lit]; congr 1
          have har_mj2 := har_mj2_fn (by rw [hidx_ar]; exact hmj3_lt)
          have hlit_ar : arPre[r + 3 + j2]? = some lit := by
            dsimp [lit]
            rw [Nat.add_assoc r 3 j2, ← harC_cp (3 + j2) (by omega), ← Nat.add_assoc mid 3 j2]
            exact List.getElem?_eq_getElem hmj3_lt
          let v32 := lit >>> 1#32
          have hv_nat : v32.toNat = lit.toNat / 2 := lit_ushiftRight_one lit
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join0
                (fun mNext => mNext = mJ ∧
                  LitNotHitRsn arPre rsns vals h.cur_vars.toNat r (r + 3 + j2)) ?_ ?_
              · intro Js_n mN ⟨hmN, hmiss⟩
                subst mN
                have hj1 : (BitVec.ofNat 32 j2).toNat + (1 : BitVec 32).toNat = j2 + 1 := by
                  rw [hj32]; rfl
                sym =>
                  fsteps_nogrp
                  · ftactic => rw [hj1]; omega
                  · ftactic => rw [hj1]; exact scanLoopInv_succ hj_lt2 hno_k hmiss
              · intro Js_nxt hJs_nxt
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      dsimp only [Val] at *
                      have hv_lt : v32.toNat < h.cur_vars.toNat := by
                        first
                        | exact mbuf_lshr1_mod_lt (by assumption)
                        | exact mbuf_idx_lshr1_mod_lt (har_mj2_fn _) (by assumption)
                      simp only [har_mj2] at *
                      have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := lit_div2_lt hv_lt
                      have hsgt_val : (BitVec.signExtend 32 (BitVec.setWidth 8 0#32)).slt
                          (BitVec.signExtend 32 vals[lit.toNat]) = true :=
                        ‹(0#32 : BitVec 32).slt (BitVec.signExtend 32 vals[lit.toNat]) = true›
                      have hb_1 : vals[lit.toNat]? = some 1#8 :=
                        end_buf_val_eq_one hcv_vals hlit_lt hvals_tri hsgt_val
                      have h_rsn_eq' : (rsnsCurr[lit.toNat / 2]'(by
                          rw [hrsn_len, ← hv_nat]; omega)).setWidth 64 = BitVec.ofNat 64 r := by
                        have h1 := ‹BitVec.setWidth 64 (rsnsCurr[(lit >>> 1).toNat]'(by
                          rw [hrsn_len]; change v32.toNat < rsns.length; omega)) =
                          BitVec.ofNat 64 r›
                        simpa only [show (lit >>> 1).toNat = lit.toNat / 2 from
                          lit_ushiftRight_one lit] using h1
                      obtain ⟨r0s, hr0s_eq, hr0s_n⟩ :=
                        end_buf_rsn_hit_curr_hc hv_lt hcv_rsn hrsn_len hmid_le
                          h_rsn_eq' (by omega) hrsn_map
                      have h_idx_set : ((BitVec.ofNat 64 mid + 3#64 +
                            BitVec.setWidth 64 (BitVec.ofNat 32 j2)) * 4#64).toNat / 4 =
                          mid + 3 + j2 :=
                        mbuf_add3_zext32_m4 (a := mid) hlt_j (by pruned_omega)
                      have h_set_eq : (arC[((BitVec.ofNat 64 mid + 3#64 +
                            BitVec.setWidth 64 (BitVec.ofNat 32 j2)) * 4#64).toNat / 4] >>>
                            1).toNat =
                          v32.toNat := by
                        simp only [h_idx_set]
                        change (arC[mid + 3 + j2] >>> 1#32).toNat = (lit >>> 1#32).toNat
                        rfl
                      have h_val_eq : BitVec.setWidth 32 (BitVec.ofNat 64 mid) =
                          BitVec.ofNat 32 mid := by
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_setWidth, mbuf_ofNat64 (by pruned_omega),
                          BitVec.toNat_ofNat]
                      refine end_buf_irred_hit_rsn hmv_pre hhdr_ar hsz_ar hclean
                        hfl_ne hsz3 hfit (Nat.le_trans hfr_mid hmid_le)
                        hr_lt (by omega) hj_lt2 hlit_ar hv_nat hv_lt hb_1
                        hr0s_eq hr0s_n hrsn_len ?_
                      rw [← h_set_eq, ← h_val_eq, ← mbufHdr_eq]
                      framecalc
                  · ftactic =>
                      dsimp only [Val] at *
                      have hv_lt : v32.toNat < h.cur_vars.toNat := by
                        first
                        | exact mbuf_lshr1_mod_lt (by assumption)
                        | exact mbuf_idx_lshr1_mod_lt (har_mj2_fn _) (by assumption)
                      simp only [har_mj2] at *
                      have h_rsn_ne' : (rsnsCurr[lit.toNat / 2]'(by
                          rw [hrsn_len, ← hv_nat]; omega)).setWidth 64 ≠ BitVec.ofNat 64 r := by
                        have h1 := ‹BitVec.setWidth 64 (rsnsCurr[(lit >>> 1).toNat]'(by
                          rw [hrsn_len]; change v32.toNat < rsns.length; omega)) ≠
                          BitVec.ofNat 64 r›
                        simpa only [show (lit >>> 1).toNat = lit.toNat / 2 from
                          lit_ushiftRight_one lit] using h1
                      exact ⟨by first | rfl | trivial,
                        end_buf_rsn_miss_curr_hc hlit_ar hv_lt hcv_rsn hrsn_len
                          h_rsn_ne' (by omega) hrsn_map⟩
                  · ftactic =>
                      dsimp only [Val] at *
                      have hv_lt : v32.toNat < h.cur_vars.toNat := by
                        first
                        | exact mbuf_lshr1_mod_lt (by assumption)
                        | exact mbuf_idx_lshr1_mod_lt (har_mj2_fn _) (by assumption)
                      simp only [har_mj2] at *
                      have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := lit_div2_lt hv_lt
                      have hnsgt : (BitVec.signExtend 32 (BitVec.setWidth 8 0#32)).slt
                          (BitVec.signExtend 32 vals[lit.toNat]) = false :=
                        ‹(0#32 : BitVec 32).slt (BitVec.signExtend 32 vals[lit.toNat]) = false›
                      exact ⟨by first | rfl | trivial,
                        end_buf_val_litNotHit hlit_ar hcv_vals hlit_lt hvals_tri hnsgt⟩
                  · ftactic =>
                      dsimp only [Val] at *
                      simp only [har_mj2] at *
                      have hv_ge : ¬ v32.toNat < h.cur_vars.toNat :=
                        mbuf_lshr1_mod_ge (by assumption)
                      exact ⟨trivial, litNotHit_of_ge hlit_ar hv_nat hv_ge⟩
      · ftactic =>
          have hj_ge2 : sz.toNat ≤ j2 := by bv_arith
          have hj_eq2 : j2 = sz.toNat := by omega
          exact end_buf_irred_none_scan hj_eq2 hsz_ar hno_k hrsn_len hmJ

private theorem pass2_call_spec (Γ : Env)
    (hPass2 : Γ.Has "kissat_move_redundant_pass2" movePass2Spec)
    (h : FullHdr) (arIn buf rsnsIn : List (BitVec 32)) :
    ∀ xs m' Q' X',
      (fun (hp', mid', rlen', dst', bufPtr', ()) m' Q' _ =>
        ∃ (R' : Mem 64 → Prop),
          MovePass2Pre h arIn buf rsnsIn mid'.toNat rlen'.toNat dst'.toNat ∧
          (Eq (h.At hp') ⋆ array (t := i32) h.arena arIn ⋆
            array (t := i32) h.reason rsnsIn ⋆ array (t := i32) bufPtr' buf ⋆ R') m' ∧
          ∀ (arOut rsnsOut : List (BitVec 32)) m'',
            let fred' := if mid'.toNat < dst'.toNat then mid' else 0xFFFFFFFF#64
            MovePass2Post h arIn buf rsnsIn arOut rsnsOut mid'.toNat rlen'.toNat dst'.toNat →
            (Eq ((h.set_first_reducible fred').At hp') ⋆ array (t := i32) h.arena arOut ⋆
              array (t := i32) h.reason rsnsOut ⋆ array (t := i32) bufPtr' buf ⋆ R') m'' →
            Q' () m'') xs m' Q' X' →
      Γ "kissat_move_redundant_pass2" [i64, i64, i64, i64, i64] [] xs m' Q' X' := by
  rintro ⟨hp', mid', rlen', dst', bufPtr', ⟨⟩⟩ m' Q' X' ⟨R', h1, h2, h3⟩
  exact hPass2 (hp', mid', rlen', dst', bufPtr', ()) m' Q' X' ⟨h, arIn, buf, rsnsIn, R', h1, h2, h3⟩

private c0_subexpr! mbufOuterSub from kissat_move_redundant_buffered_body at [to_group]
private c0_subexpr! mbufRedSub from mbufOuterSub at
  [body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT]
private c0_subexpr! mbufIrredSub from mbufOuterSub at
  [body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzF]

private theorem end_buf_red_clause_wp (Γ : Env) {Q : Post []} {X : XPost}
    {h : FullHdr} {arPre arCurr bufCurr rsns rsnsCurr : List (BitVec 32)}
    {vals : List (BitVec 8)} {hp bufPtr : BitVec 64}
    {first_red dst bufLen redWords r mid blen rwRem : Nat}
    {hdr sz : BitVec 32} {sz3_bv : BitVec 64}
    {R : Mem 64 → Prop} {mL : Mem 64} {Js_next : Cont [i64, i64]}
    (hcv_bd : h.cur_vars.toNat < 2 * dimacsBound)
    (hcv_vals : 2 * h.cur_vars.toNat ≤ vals.length)
    (hcv_rsn : h.cur_vars.toNat ≤ rsns.length)
    (hdst_bd : dst < 2 * dimacsBound) (hbuf_bd : bufLen < 2 * dimacsBound)
    (hbuf_lt29 : bufLen < 2 ^ 29)
    (hvals_tri : ∀ l < 2 * h.cur_vars.toNat,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (huniq : MoveRedRsnUnique arPre vals rsns h.cur_vars.toNat first_red dst)
    (hmid_blen : mid + blen = r) (hfr_mid : first_red ≤ mid)
    (hr_lt : r < dst) (hblen_le : blen ≤ redWords)
    (har_len : arCurr.length = dst) (hbuf_len : bufCurr.length = bufLen)
    (hrsns_len : rsnsCurr.length = rsns.length)
    (hpre : ∀ i < first_red, arCurr[i]? = arPre[i]?)
    (hsuf : ∀ i, r ≤ i → i < dst → arCurr[i]? = arPre[i]?)
    (hmv_pre : MoveRangeChain arPre first_red r blen)
    (hmv_rem' : MoveRangeChain arPre (r + (3 + sz.toNat)) dst rwRem)
    (hmv_irred : MoveRangeChain arCurr first_red mid 0)
    (hmv_buf : MoveRangeChain bufCurr 0 blen blen)
    (hirred_blk : ∀ ir, RefInChain arCurr first_red mid ir →
      (arCurr[ir]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧
      ∃ src, RefInChain arPre first_red r src ∧
        (arPre[src]?.getD 0#32 &&& 0x00400000#32) = 0#32 ∧
        arCurr[ir + 1]? = arPre[src + 1]? ∧
        (arPre[src + 2]?.getD 0#32).toNat = (arCurr[ir + 2]?.getD 0#32).toNat ∧
        ∀ j < (arPre[src + 2]?.getD 0#32).toNat, arCurr[ir + 3 + j]? = arPre[src + 3 + j]?)
    (hbuf_blk : ∀ rp, RefInChain bufCurr 0 blen rp →
      (bufCurr[rp]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 ∧
      ∃ src_c, RefInChain arPre first_red r src_c ∧
        (arPre[src_c]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 ∧
        (arPre[src_c + 2]?.getD 0#32).toNat = (bufCurr[rp + 2]?.getD 0#32).toNat ∧
        (∀ j < (bufCurr[rp + 2]?.getD 0#32).toNat,
          bufCurr[rp + 3 + j]? = arPre[src_c + 3 + j]?) ∧
        ((bufCurr[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          (bufCurr[rp + 1]?.getD 0#32).toNat < h.cur_vars.toNat ∧
          rsns[(bufCurr[rp + 1]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 =
            BitVec.ofNat 32 src_c ∧
          MoveLiveRsn arPre vals rsns first_red dst
            (bufCurr[rp + 1]?.getD 0#32).toNat))
    (hrsn_map : ∀ v < h.cur_vars.toNat,
      let r0 := rsns[v]?.getD 0xFFFFFFFF#32
      if MoveLiveRsn arPre vals rsns first_red dst v ∧
          r0.toNat < r ∧ (arPre[r0.toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32
      then let r' := (rsnsCurr[v]?.getD 0xFFFFFFFF#32).toNat
        first_red ≤ r' ∧ r' < mid ∧ r' < 0x80000000 ∧ RefInChain arCurr first_red mid r' ∧
        (arCurr[r' + 2]?.getD 0#32).toNat = (arPre[r0.toNat + 2]?.getD 0#32).toNat ∧
        ∀ j < (arPre[r0.toNat + 2]?.getD 0#32).toNat,
          arCurr[r' + 3 + j]? = arPre[r0.toNat + 3 + j]?
      else rsnsCurr[v]?.getD 0xFFFFFFFF#32 = r0)
    (hbuf_rsns : ∀ v < h.cur_vars.toNat,
      let r0 := rsns[v]?.getD 0xFFFFFFFF#32
      MoveLiveRsn arPre vals rsns first_red dst v → r0.toNat < r →
      (arPre[r0.toNat]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 →
      ∃ rp, RefInChain bufCurr 0 blen rp ∧
        (bufCurr[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
        bufCurr[rp + 1]?.getD 0#32 = BitVec.ofNat 32 v ∧
        (∀ rp2, RefInChain bufCurr 0 blen rp2 →
          (bufCurr[rp2]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          bufCurr[rp2 + 1]?.getD 0#32 = BitVec.ofNat 32 v → rp2 = rp))
    (hhdr_ar : arPre[r]? = some hdr) (hsz_ar : arPre[r + 2]? = some sz)
    (hclean : (hdr &&& 0x00880000#32) = 0#32)
    (hred : (hdr &&& 0x00400000#32) ≠ 0#32)
    (hsz3 : 3 ≤ sz.toNat) (hfit : r + 3 + sz.toNat ≤ dst)
    (hrw_eq : blen + (3 + sz.toNat) + rwRem = redWords)
    (hrw_buf : redWords ≤ bufLen)
    (hsz3_eq : sz3_bv = 3 + BitVec.setWidth 64 sz)
    (hmL : (MbufHdr h hp ⋆ array (t := i32) h.arena arCurr ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufCurr ⋆ R) mL)
    (hJs_next : ∀ (st : Nat × Nat) mNext,
      EndBufInv h arPre vals rsns hp bufPtr first_red dst bufLen redWords R
        (r + (3 + sz.toNat), st.1, st.2) mNext →
      Js_next (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2, ()) mNext) :
    wp Γ Q X (mbufRedSub bufPtr h.arena h.values h.reason h.cur_vars
      (BitVec.ofNat 64 r) (BitVec.ofNat 64 mid) (BitVec.ofNat 64 blen)
      hdr sz sz3_bv (Js_next, ())) mL := by
  unfold mbufRedSub
  subst hsz3_eq
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hr_lt_ar : r < arCurr.length := by rw [har_len]; omega
  have har_r_hdr : arCurr[r]'hr_lt_ar = hdr := by
    have h1 := hsuf r (Nat.le_refl _) hr_lt
    rw [List.getElem?_eq_getElem hr_lt_ar, hhdr_ar] at h1; exact Option.some.inj h1
  refine end_buf_red_copy_wp Γ Q X h arPre arCurr bufCurr rsnsCurr
    vals hp bufPtr r blen bufLen dst sz R mL _ har_len hbuf_len hdst_bd hbuf_bd hr_lt hsz3 hfit
    (by omega) hsuf (by rwa [mbufHdr_eq] at hmL)
    (fun mJ bufC hbufC_len hbufC_pre hbufC_cp hmJ => ?_)
  rw [← mbufHdr_eq] at hmJ
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0
        (RedHdrPost h arPre arCurr bufCurr rsns rsnsCurr vals
          hp bufPtr first_red r dst blen bufLen (3 + sz.toNat) R) ?_ ?_
      · intro Js_r mNext ⟨buf', hbl, hbpre, hbtail, hbcl, hbred, hblive, hbnone, hmN⟩
        rw [← mbufHdr_eq] at hmN
        sym =>
          fsteps_nogrp
          ftactic =>
            have hstep := end_buf_red_step_inv hcv_bd hbuf_lt29 huniq hdst_bd hmid_blen hfr_mid
              hblen_le har_len hbuf_len hrsns_len hpre hsuf hmv_pre hmv_irred hmv_buf hirred_blk
              hbuf_blk hrsn_map hbuf_rsns hhdr_ar hsz_ar hclean hred hsz3 hfit hmv_rem' hrw_eq
              hbl hbpre hbtail hbcl hbred hblive hbnone (by rwa [mbufHdr_eq] at hmN)
            rw [mbuf_add_sz3_64 sz]
            exact hJs_next (mid, blen + (3 + sz.toNat)) mNext hstep
      · intro Js_r hJs_r
        have hbl_lt : blen < bufC.length := by rw [hbufC_len]; omega
        have hbufC_hdr : bufC[blen]? = some hdr := by
          have h0 := hbufC_cp 0 (by omega); simp only [Nat.add_zero] at h0; rw [h0, hhdr_ar]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hfl_ne : (hdr &&& 0x00200000#32) ≠ 0#32 := by assumption
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group (ts := [i32, Ty.bool])
                    (RedScanPost h arPre arCurr bufCurr rsns rsnsCurr vals hp bufPtr first_red r
                      dst blen bufLen (3 + sz.toNat) hdr R) ?_ ?_
                  · rintro _ ⟨_, found, ⟨⟩⟩ mF
                      ⟨bufF, hbf_len, hbf_pre, hbf_hdr, hbf_tail, hbf_t, hbf_f, hmF⟩
                    rw [← mbufHdr_eq] at hmF
                    cases found
                    · have hbf_lt : blen < bufF.length := by rw [hbf_len]; omega
                      dsimp only [Blocks.get_here, Blocks.get_there]
                      sym =>
                        fsteps
                        ftactic =>
                          have hbl_idx := mbuf_m4 (n := blen) (by pruned_omega)
                          have hset_eq :
                              bufF.set ((BitVec.ofNat 64 blen * 4#64).toNat / 4)
                                (hdr &&& ~~~0x00200000#32) =
                              bufF.set blen (hdr &&& ~~~0x00200000#32) := by
                            rw [hbl_idx]
                          refine (end_buf_red_clr_post hbf_len hbf_lt hclean hred hbf_pre hbf_tail
                            (hbf_f rfl).2 ?_)
                          rw [← hset_eq, ← mbufHdr_eq]; framecalc
                    · dsimp only [Blocks.get_here, Blocks.get_there]
                      sym =>
                        fsteps
                        ftactic =>
                          exact end_buf_red_found_true hclean hred hfl_ne hbf_len hbf_pre hbf_hdr
                            hbf_tail (hbf_t rfl) (by rwa [mbufHdr_eq] at hmF)
                  · intro Js_scan hJs_scan
                    exact end_buf_red_scan_wp Γ Q X h arPre arCurr bufCurr rsns rsnsCurr bufC vals
                      hp bufPtr first_red r mid dst blen bufLen hdr sz R mJ Js_scan hcv_bd
                      hcv_vals hcv_rsn hrsns_len hdst_bd hbuf_bd har_len hsuf hbufC_len hbufC_pre
                      hbufC_hdr hbufC_cp hmv_pre hvals_tri hrsn_map (by omega)
                      (Nat.le_trans hfr_mid (by omega)) hr_lt hsz3 hfit hbl_lt (by omega)
                      (by omega) hhdr_ar hsz_ar hclean hfl_ne (by rwa [mbufHdr_eq] at hmJ)
                      hJs_scan
          · ftactic =>
              have hfl_eq : (hdr &&& 0x00200000#32) = 0#32 := by assumption
              exact end_buf_red_clr_zero hbufC_len hbl_lt hclean hred hfl_eq hhdr_ar hbufC_hdr
                hbufC_pre (fun k _ hk2 => hbufC_cp k hk2) (by rwa [mbufHdr_eq] at hmJ)

private theorem end_buf_irred_clause_wp (Γ : Env) {Q : Post []} {X : XPost}
    {h : FullHdr} {arPre arCurr bufCurr rsns rsnsCurr : List (BitVec 32)}
    {vals : List (BitVec 8)} {hp bufPtr : BitVec 64}
    {first_red dst bufLen redWords r mid blen rwRem : Nat}
    {hdr sz : BitVec 32} {sz3_bv : BitVec 64}
    {R : Mem 64 → Prop} {mL : Mem 64} {Js_next : Cont [i64, i64]}
    (hcv_bd : h.cur_vars.toNat < 2 * dimacsBound)
    (hcv_vals : 2 * h.cur_vars.toNat ≤ vals.length)
    (hcv_rsn : h.cur_vars.toNat ≤ rsns.length)
    (hdst_bd : dst < 2 * dimacsBound) (hdst_lt29 : dst < 2 ^ 29)
    (hvals_tri : ∀ l < 2 * h.cur_vars.toNat,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (huniq : MoveRedRsnUnique arPre vals rsns h.cur_vars.toNat first_red dst)
    (hmid_blen : mid + blen = r) (hfr_mid : first_red ≤ mid)
    (hr_lt : r < dst) (hblen_le : blen ≤ redWords)
    (har_len : arCurr.length = dst) (hbuf_len : bufCurr.length = bufLen)
    (hrsns_len : rsnsCurr.length = rsns.length)
    (hpre : ∀ i < first_red, arCurr[i]? = arPre[i]?)
    (hsuf : ∀ i, r ≤ i → i < dst → arCurr[i]? = arPre[i]?)
    (hmv_pre : MoveRangeChain arPre first_red r blen)
    (hmv_rem' : MoveRangeChain arPre (r + (3 + sz.toNat)) dst rwRem)
    (hmv_irred : MoveRangeChain arCurr first_red mid 0)
    (hmv_buf : MoveRangeChain bufCurr 0 blen blen)
    (hirred_blk : ∀ ir, RefInChain arCurr first_red mid ir →
      (arCurr[ir]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧
      ∃ src, RefInChain arPre first_red r src ∧
        (arPre[src]?.getD 0#32 &&& 0x00400000#32) = 0#32 ∧
        arCurr[ir + 1]? = arPre[src + 1]? ∧
        (arPre[src + 2]?.getD 0#32).toNat = (arCurr[ir + 2]?.getD 0#32).toNat ∧
        ∀ j < (arPre[src + 2]?.getD 0#32).toNat, arCurr[ir + 3 + j]? = arPre[src + 3 + j]?)
    (hbuf_blk : ∀ rp, RefInChain bufCurr 0 blen rp →
      (bufCurr[rp]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 ∧
      ∃ src_c, RefInChain arPre first_red r src_c ∧
        (arPre[src_c]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 ∧
        (arPre[src_c + 2]?.getD 0#32).toNat = (bufCurr[rp + 2]?.getD 0#32).toNat ∧
        (∀ j < (bufCurr[rp + 2]?.getD 0#32).toNat,
          bufCurr[rp + 3 + j]? = arPre[src_c + 3 + j]?) ∧
        ((bufCurr[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          (bufCurr[rp + 1]?.getD 0#32).toNat < h.cur_vars.toNat ∧
          rsns[(bufCurr[rp + 1]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 =
            BitVec.ofNat 32 src_c ∧
          MoveLiveRsn arPre vals rsns first_red dst
            (bufCurr[rp + 1]?.getD 0#32).toNat))
    (hrsn_map : ∀ v < h.cur_vars.toNat,
      let r0 := rsns[v]?.getD 0xFFFFFFFF#32
      if MoveLiveRsn arPre vals rsns first_red dst v ∧
          r0.toNat < r ∧ (arPre[r0.toNat]?.getD 0#32 &&& 0x00400000#32) = 0#32
      then let r' := (rsnsCurr[v]?.getD 0xFFFFFFFF#32).toNat
        first_red ≤ r' ∧ r' < mid ∧ r' < 0x80000000 ∧ RefInChain arCurr first_red mid r' ∧
        (arCurr[r' + 2]?.getD 0#32).toNat = (arPre[r0.toNat + 2]?.getD 0#32).toNat ∧
        ∀ j < (arPre[r0.toNat + 2]?.getD 0#32).toNat,
          arCurr[r' + 3 + j]? = arPre[r0.toNat + 3 + j]?
      else rsnsCurr[v]?.getD 0xFFFFFFFF#32 = r0)
    (hbuf_rsns : ∀ v < h.cur_vars.toNat,
      let r0 := rsns[v]?.getD 0xFFFFFFFF#32
      MoveLiveRsn arPre vals rsns first_red dst v → r0.toNat < r →
      (arPre[r0.toNat]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 →
      ∃ rp, RefInChain bufCurr 0 blen rp ∧
        (bufCurr[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
        bufCurr[rp + 1]?.getD 0#32 = BitVec.ofNat 32 v ∧
        (∀ rp2, RefInChain bufCurr 0 blen rp2 →
          (bufCurr[rp2]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          bufCurr[rp2 + 1]?.getD 0#32 = BitVec.ofNat 32 v → rp2 = rp))
    (hhdr_ar : arPre[r]? = some hdr) (hsz_ar : arPre[r + 2]? = some sz)
    (hclean : (hdr &&& 0x00880000#32) = 0#32)
    (hirred : (hdr &&& 0x00400000#32) = 0#32)
    (hsz3 : 3 ≤ sz.toNat) (hfit : r + 3 + sz.toNat ≤ dst)
    (hrw_eq : blen + rwRem = redWords)
    (hsz3_eq : sz3_bv = 3 + BitVec.setWidth 64 sz)
    (hmL : (MbufHdr h hp ⋆ array (t := i32) h.arena arCurr ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.reason rsnsCurr ⋆ array (t := i32) bufPtr bufCurr ⋆ R) mL)
    (hJs_next : ∀ (st : Nat × Nat) mNext,
      EndBufInv h arPre vals rsns hp bufPtr first_red dst bufLen redWords R
        (r + (3 + sz.toNat), st.1, st.2) mNext →
      Js_next (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2, ()) mNext) :
    wp Γ Q X (mbufIrredSub h.arena h.values h.reason h.cur_vars
      (BitVec.ofNat 64 r) (BitVec.ofNat 64 mid) (BitVec.ofNat 64 blen)
      hdr sz sz3_bv (Js_next, ())) mL := by
  unfold mbufIrredSub
  subst hsz3_eq
  have hdb : dimacsBound = 2 ^ 28 := rfl
  refine wp_join0 (IrredPost h arPre arCurr bufCurr rsns rsnsCurr
    vals hp bufPtr first_red r mid dst (3 + sz.toNat) hdr R) ?_ ?_
  · intro Js_i mI ⟨ar', rsns', har'_len, har'_pre, har'_suf, _,
      har'_tail, hrsns'_len, hrsns'_ok, hmI⟩
    have hmid_lt : mid < ar'.length := by rw [har'_len]; omega
    rw [← mbufHdr_eq] at hmI
    sym =>
      fsteps_nogrp
      ftactic =>
        have hmid_idx := mbuf_m4 (n := mid) (by pruned_omega)
        have hset_eq :
            ar'.set ((BitVec.ofNat 64 mid * 4#64).toNat / 4) (hdr &&& ~~~0x00200000#32) =
            ar'.set mid (hdr &&& ~~~0x00200000#32) := by
          rw [hmid_idx]
        obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := end_buf_irred_ar_set
          (hdr := hdr) har'_len hmid_lt (by omega) har'_pre har'_suf har'_tail
        rw [mbuf_add_sz3_64 sz]
        exact hJs_next (mid + (3 + sz.toNat), blen) _
          (end_buf_irred_step_inv hcv_rsn huniq hdst_bd hmid_blen hfr_mid hblen_le har_len
            hbuf_len hrsns_len hpre hsuf hmv_pre hmv_irred hmv_buf hirred_blk hbuf_blk hrsn_map
            hbuf_rsns hhdr_ar hsz_ar hclean hirred hsz3 hfit hmv_rem' hrw_eq ha1 ha2 ha3 ha4 ha5
            hrsns'_len hrsns'_ok (by rw [← hset_eq, ← mbufHdr_eq]; framecalc))
  · intro Js_i hJs_i
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hmid_ne_bv : BitVec.ofNat 64 mid ≠ BitVec.ofNat 64 r := by assumption
          have hmid_lt_r : mid < r := by
            rcases Nat.lt_or_eq_of_le (by omega : mid ≤ r) with hlt | rfl
            · exact hlt
            · exact absurd rfl hmid_ne_bv
          refine end_buf_irred_copy_wp Γ Q X h arPre arCurr bufCurr rsnsCurr vals hp bufPtr r mid
            dst sz R mL _ har_len hdst_lt29 hr_lt hsz3 hfit hmid_lt_r hsuf
            (by rwa [mbufHdr_eq] at hmL)
            (fun mJ arC harC_len harC_pre harC_suf harC_cp hmJ => ?_)
          rw [← mbufHdr_eq] at hmJ
          have harC_hdr : arC[mid]? = some hdr := by
            have h0 := harC_cp 0 (by omega); simp only [Nat.add_zero] at h0; rw [h0, hhdr_ar]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join0
                (IrredRsnPost h arPre arC bufCurr rsns rsnsCurr vals hp bufPtr first_red r mid
                  dst R) ?_ ?_
              · intro Js_r mNext ⟨rsns', hrsns'_len, hrsns'_ok, hmN⟩
                exact hJs_i mNext ⟨arC, rsns', harC_len, harC_pre, harC_suf, harC_hdr,
                  fun k _ hk2 => harC_cp k hk2, hrsns'_len, hrsns'_ok, hmN⟩
              · intro Js_r hJs_r
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hfl_ne : (hdr &&& 0x00200000#32) ≠ 0#32 := by assumption
                      refine wp_join_group (ts := [i32])
                        (fun _ mR => IrredRsnPost h arPre arC bufCurr rsns rsnsCurr vals hp bufPtr
                          first_red r mid dst R mR) ?_ ?_
                      · rintro _ ⟨_, ⟨⟩⟩ mR ⟨rsns', hrsns'_len, hrsns'_ok, hmR⟩
                        exact hJs_r mR ⟨rsns', hrsns'_len, hrsns'_ok, hmR⟩
                      · intro Js_scan hJs_scan
                        exact end_buf_irred_scan_wp Γ Q X h arPre arC bufCurr rsns rsnsCurr vals
                          hp bufPtr first_red r mid dst hdr sz R mJ Js_scan hcv_bd hcv_vals
                          hcv_rsn hrsns_len hdst_bd harC_len (fun k hk => harC_cp k hk) hmv_pre
                          hvals_tri hrsn_map hfr_mid (Nat.le_of_lt hmid_lt_r) hr_lt hsz3 hfit
                          (by omega) (by omega) hhdr_ar hsz_ar hclean hfl_ne
                          (by rwa [mbufHdr_eq] at hmJ) (fun xs m => hJs_scan xs m)
                  · ftactic =>
                      have hfl_eq : (hdr &&& 0x00200000#32) = 0#32 := by assumption
                      exact ⟨rsnsCurr, hrsns_len,
                        Or.inr ⟨rfl, fun v _ hml hrs_n =>
                          absurd hfl_eq (by
                            have h1 := hml.2.2.2.1
                            rw [hrs_n, hhdr_ar, Option.getD_some] at h1; exact h1)⟩,
                        by rwa [mbufHdr_eq] at hmJ⟩
      · ftactic =>
          have hmid_eq_bv : BitVec.ofNat 64 mid = BitVec.ofNat 64 r := by assumption
          have hmid_n : mid = r := by
            have h1 := congrArg BitVec.toNat hmid_eq_bv
            rwa [mbuf_ofNat64 (by pruned_omega), mbuf_ofNat64 (by pruned_omega)] at h1
          exact end_buf_irred_id_post har_len hrsns_len hr_lt hfit hmid_n hhdr_ar hsuf
            (by rwa [mbufHdr_eq] at hmL)

public theorem kissat_move_redundant_buffered_wp (Γ : Env)
    (hPass2 : Γ.Has "kissat_move_redundant_pass2" movePass2Spec) :
    ∀ xs m Q X, moveBufSpec xs m Q X →
      Func.wp Γ kissat_move_redundant_buffered_body xs m Q X := by
  rintro ⟨hp, first_red, dst, bufPtr, ⟨⟩⟩ m Q X
    ⟨h, arPre, buf, rsns, vals, redWords, R, hpre, hm, hQ⟩
  obtain ⟨hfr_dst, hdst_bd, harPre_len, hrw_buf, hbuf_bd, hcv_bd, hcv_vals, hvals_bd,
    hcv_rsn, hrsn_bd, hmv_arPre, hvals_tri, huniq⟩ := hpre
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hdst_lt29 : dst.toNat < 2 ^ 29 := by omega
  have hbuf_lt29 : buf.length < 2 ^ 29 := by omega
  have hcv_lt29 : h.cur_vars.toNat < 2 ^ 29 := by omega
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state
        (fun (r, mid, blen) =>
          (BitVec.ofNat 64 r, BitVec.ofNat 64 mid, BitVec.ofNat 64 blen, ()))
        (fun (r, _, _) => dst.toNat - r)
        (EndBufInv h arPre vals rsns hp bufPtr first_red.toNat dst.toNat buf.length redWords R)
        ?_ ?_
      · intro J hJ
        have hfr64 : BitVec.ofNat 64 first_red.toNat = first_red := by
          apply BitVec.eq_of_toNat_eq; exact mbuf_ofNat64 first_red.isLt
        rw [← mbufHdr_eq] at hm
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [← hfr64]
            refine hJ (first_red.toNat, first_red.toNat, 0) m ⟨Nat.add_zero _, Nat.le_refl _,
              hfr_dst, Nat.zero_le _, arPre, buf, rsns, harPre_len, rfl, rfl,
              fun _ _ => rfl, fun _ _ _ => rfl, MoveRangeChain.empty,
              by simpa only [Nat.sub_zero] using hmv_arPre, MoveRangeChain.empty,
              MoveRangeChain.empty,
              fun _ h => absurd (refInChain_bounds h).2 (by have := refInChain_bounds h; omega),
              fun _ h => absurd (refInChain_bounds h).2 (by have := refInChain_bounds h; omega),
              fun v _ => ?_, fun _ _ hlive _ _ => absurd hlive.1 (by omega), hm⟩
            dsimp only
            rw [ite_eq_right (fun h1 => by have := h1.1.1; omega)]
      · intro J ⟨r, mid, blen⟩ mL ⟨hmid_blen, hfr_mid, hr_dst, hblen_le,
            arCurr, bufCurr, rsnsCurr, har_len, hbuf_len, hrsns_len, hpre, hsuf,
            hmv_pre, hmv_rem, hmv_irred, hmv_buf, hirred_blk, hbuf_blk, hrsn_map, hbuf_rsns, hmL⟩
            ih
        dsimp only
        rw [← mbufHdr_eq] at hmL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hr_lt : r < dst.toNat := by
                have := mbuf_ofNat64 (n := r) (by pruned_omega)
                first | omega | bv_omega
              obtain ⟨rwRem, hclean_r, hsz3_r, hfit_r, hrw_step, hmv_rem'⟩ :=
                moveRangeChain_uncons hmv_rem hr_lt
              have hr_lt_ar : r < arCurr.length := by rw [har_len]; omega
              have hr2_lt_ar : r + 2 < arCurr.length := by rw [har_len]; omega
              let hdr := arCurr[r]
              let sz := arCurr[r + 2]
              have hhdr_ar : arPre[r]? = some hdr := by
                dsimp [hdr]; rw [← hsuf r (Nat.le_refl _) hr_lt]
                exact List.getElem?_eq_getElem hr_lt_ar
              have hsz_ar : arPre[r + 2]? = some sz := by
                have h1 : arCurr[r + 2]? = some sz := List.getElem?_eq_getElem hr2_lt_ar
                rw [hsuf (r + 2) (by omega) (by omega)] at h1; exact h1
              have hclean : (hdr &&& 0x00880000#32) = 0#32 := by
                rwa [hhdr_ar, Option.getD_some] at hclean_r
              have hsz3 : 3 ≤ sz.toNat := by rwa [hsz_ar, Option.getD_some] at hsz3_r
              have hfit : r + 3 + sz.toNat ≤ dst.toNat := by
                rwa [hsz_ar, Option.getD_some] at hfit_r
              have hsz3_64 : (3#64 + BitVec.setWidth 64 sz).toNat = 3 + sz.toNat :=
                bv64_add3_zext_toNat sz
              have hmod_r : r % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = r := by pruned_omega
              have har_0 : ∀ (hi : r % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 < arCurr.length),
                  arCurr[r % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hi = hdr := by
                intro _; dsimp [hdr]; congr 1
              have har_0' : ∀ (hi : (BitVec.ofNat 64 r * 4#64).toNat / 4 < arCurr.length),
                  arCurr[(BitVec.ofNat 64 r * 4#64).toNat / 4]'hi = hdr := by
                intro _; dsimp [hdr]; congr 1
              have hidx_r2 : ((BitVec.ofNat 64 r + 2#64) * 4#64).toNat / 4 = r + 2 :=
                mbuf_add_m4 (a := r) (b := 2) (by pruned_omega)
              have har_2 : ∀ (hi : ((BitVec.ofNat 64 r + 2#64) * 4#64).toNat / 4 < arCurr.length),
                  arCurr[((BitVec.ofNat 64 r + 2#64) * 4#64).toNat / 4]'hi = sz := by
                intro _; dsimp [sz]; congr 1
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_state
                    (fun (mid', blen') => (BitVec.ofNat 64 mid', BitVec.ofNat 64 blen', ()))
                    (fun (mid', blen') mNext => EndBufInv h arPre vals rsns hp bufPtr
                      first_red.toNat dst.toNat buf.length redWords R
                      (r + (3 + sz.toNat), mid', blen') mNext)
                    ?_ ?_
                  · intro Js_n ⟨mid', blen'⟩ mNext hinv
                    dsimp only
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        simp only [har_2]
                        rw [mbuf_add_sz3_64 sz]
                        exact ih (r + (3 + sz.toNat), mid', blen') mNext (by dsimp only; omega) hinv
                  · intro Js_next hJs_next
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          dsimp only [Val] at *
                          have hred : (hdr &&& 0x00400000#32) ≠ 0#32 := by
                            have hc0 : ¬ arCurr[r % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                rw [hmod_r]; exact hr_lt_ar) &&& 4194304#32 = 0#32 := by assumption
                            rwa [har_0] at hc0
                          have hrw_eq : blen + (3 + sz.toNat) + rwRem = redWords := by
                            rw [hhdr_ar, hsz_ar, Option.getD_some, Option.getD_some,
                              ite_eq_left hred] at hrw_step
                            omega
                          simp only [har_0', har_2]
                          exact end_buf_red_clause_wp Γ hcv_bd hcv_vals hcv_rsn hdst_bd hbuf_bd
                            hbuf_lt29 hvals_tri huniq hmid_blen hfr_mid hr_lt hblen_le har_len
                            hbuf_len hrsns_len hpre hsuf hmv_pre
                            (by rw [hsz_ar, Option.getD_some] at hmv_rem'
                                simpa only [Nat.add_assoc] using hmv_rem')
                            hmv_irred hmv_buf hirred_blk hbuf_blk hrsn_map hbuf_rsns hhdr_ar hsz_ar
                            hclean hred hsz3 hfit hrw_eq hrw_buf rfl hmL hJs_next
                      · ftactic =>
                          dsimp only [Val] at *
                          have hirred : (hdr &&& 0x00400000#32) = 0#32 := by
                            have hc0 : arCurr[r % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                rw [hmod_r]; exact hr_lt_ar) &&& 4194304#32 = 0#32 := by assumption
                            rwa [har_0] at hc0
                          have hrw_eq : blen + rwRem = redWords := by
                            rw [hhdr_ar, Option.getD_some, ite_eq_right (fun h => h hirred),
                              Nat.zero_add] at hrw_step
                            omega
                          simp only [har_0', har_2]
                          exact end_buf_irred_clause_wp Γ hcv_bd hcv_vals hcv_rsn hdst_bd
                            hdst_lt29 hvals_tri huniq hmid_blen hfr_mid hr_lt hblen_le har_len
                            hbuf_len hrsns_len hpre hsuf hmv_pre
                            (by rw [hsz_ar, Option.getD_some] at hmv_rem'
                                simpa only [Nat.add_assoc] using hmv_rem')
                            hmv_irred hmv_buf hirred_blk hbuf_blk hrsn_map hbuf_rsns hhdr_ar hsz_ar
                            hclean hirred hsz3 hfit hrw_eq rfl hmL hJs_next
          · ftactic =>
              have hr_eq : r = dst.toNat := by
                have := mbuf_ofNat64 (n := r) (by pruned_omega)
                first | omega | bv_omega
              subst hr_eq
              have hrw_rem : redWords - blen = 0 := moveRangeChain_empty_rw hmv_rem
              have hmid_64 : (BitVec.ofNat 64 mid).toNat = mid :=
                mbuf_ofNat64 (by pruned_omega)
              have hbl_64 : (BitVec.ofNat 64 blen).toNat = blen :=
                mbuf_ofNat64 (by pruned_omega)
              have hm_p2 : MovePass2Pre h arCurr bufCurr rsnsCurr (BitVec.ofNat 64 mid).toNat
                  (BitVec.ofNat 64 blen).toNat dst.toNat := by
                rw [hmid_64, hbl_64]
                exact end_buf_exit_to_pass2_pre hmid_blen hdst_bd (by rw [hbuf_len]; exact hbuf_bd)
                  har_len (by omega) (by rw [hrsns_len]; exact hcv_rsn)
                  (by rw [hrsns_len]; exact hrsn_bd) hmv_buf
              have hP2c := pass2_call_spec Γ hPass2 h arCurr bufCurr rsnsCurr
              rw [mbufHdr_eq] at hmL
              sym =>
                fsteps_nogrp
                ftactic =>
                  dsimp only
                  sym =>
                    fcall hP2c; fsteps_nogrp
                    ftactic =>
                      rename_i arOut rsnsOut m' hp2_post
                      rw [hmid_64, hbl_64] at hp2_post
                      have hbuf_post := end_buf_exit_to_pass2_post hcv_bd hfr_mid hmid_blen hdst_bd
                        hrsns_len hpre hmv_irred hmv_buf hirred_blk hbuf_blk hrsn_map hbuf_rsns
                        hp2_post
                      refine hQ arOut bufCurr rsnsOut mid m'
                        ⟨hbuf_post.1, hbuf_len, hbuf_post.2.2⟩ ?_
                      have hfred_eq :
                          (if (BitVec.ofNat 64 mid).toNat < dst.toNat then BitVec.ofNat 64 mid
                            else 0xFFFFFFFF#64) =
                          (if mid < dst.toNat then BitVec.ofNat 64 mid else 0xFFFFFFFF#64) := by
                        rw [hmid_64]
                      rw [← hfred_eq]
                      simpa only [sep_assoc] using hm
