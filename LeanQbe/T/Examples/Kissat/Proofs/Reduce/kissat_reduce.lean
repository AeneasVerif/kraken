/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reduce
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_sort_reducibles
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_mark_reason_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compacting
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact
public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_set_watermark
public import LeanQbe.T.Examples.Kissat.Proofs.Reduce.Deps
public import LeanQbe.T.Examples.Kissat.Src.Reduce
import LeanQbe.T.Examples.Kissat.Proofs.Reduce.InvHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Reduce.CallHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Reduce.ReducePhases
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_reduce` (`Proofs.Reduce.kissat_reduce`)

FrameCalc WP soundness proof of `Src.Reduce.kissat_reduce_body` against `Spec.Reduce.reduceSpec`
over the `29`-array footprint `reduceArrays`, composing `Proofs.Reduce.ReducePhases` with local
helpers `red_fast_fwd_hop_wp` and `red_collect_jr_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Reduce

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Src.Reduce

/-! ## Local Loop & Join Invariants -/

private abbrev RedUnfJoinInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) :
    (BitVec 64 × FullHdr × List (BitVec 64) × ArrVals) → Mem 64 → Prop :=
  fun (r, h, ext, vs) m =>
    RedSt F0 F_cur hp h0 vs0 R h ext vs m ∧
    (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat) ∧
    (r = 1#64 → h.unflushed = 0#64) ∧ (r = 1#64 → h0.oom = 0#64 → h.oom = 0#64)

private abbrev RedExitInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (force : Bool) :
    (BitVec 64 × Bool × FullHdr × List (BitVec 64) × ArrVals) → Mem 64 → Prop :=
  fun (r, _, h, ext, vs) m => RedEndSt F0 F_cur hp h0 vs0 R force r h ext vs m

private abbrev RedPosOk (h : FullHdr) (vs : ArrVals) (p : BitVec 64) : Prop :=
  p.toNat ≤ h.arena_len.toNat ∧ (p.toNat = h.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs h vs.arena)

private abbrev RedCollectInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 hF : FullHdr) (ext : List (BitVec 64)) (vs0 vsF : ArrVals) (R : Mem 64 → Prop) :
    (BitVec 64 × BitVec 64 × ArrVals) → Mem 64 → Prop :=
  fun (rc, p, vsL) mL =>
    rc.toNat ≤ hF.red_cap.toNat ∧
    p.toNat ≤ hF.arena_len.toNat ∧
    (p.toNat = hF.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs hF vsF.arena) ∧
    RedSt F0 F_cur hp h0 vs0 R hF ext vsL mL ∧
    ReasonsMarked hF vsL ∧ RedRefsOk hF vsL rc.toNat ∧
    arenaClauseRefs hF vsL.arena = arenaClauseRefs hF vsF.arena

/-! ## Helper 1: Fast-Skip Prefix Loop (`while (q < fp)`) -/

private def redFastFwdHopExpr (hp pArena fp : BitVec 64) (Js_out : Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.group
    (fun Js_2 => Blocks.cons (fun (p : Tup Val [i64]) =>
      Expr.let_ {
          sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64,
          args := (Arg.var p.fst, Arg.var fp, ()) } fun p_20 =>
      Expr.jnz (Arg.var p_20.fst)
        (Expr.let_ {
            sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var p.fst, Arg.imm 3, ()) } fun p_21 =>
          Expr.let_ {
              sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64,
              args := (Arg.var p_21.fst, Arg.var fp, ()) } fun p_22 =>
          Expr.jnz (Arg.var p_22.fst) (Expr.jump Js_out (Arg.var p.fst, ()))
            (Expr.let_ {
                sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p_23 =>
              Expr.let_ {
                  sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var pArena, Arg.var p_23.fst, ()) } fun p_24 =>
              Expr.load i32 (Arg.var p_24.fst) fun ld_7 =>
              Expr.let_ {
                  sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p.fst, Arg.imm 2, ()) } fun p_25 =>
              Expr.let_ {
                  sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_25.fst, Arg.imm 4, ()) } fun p_26 =>
              Expr.let_ {
                  sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var pArena, Arg.var p_26.fst, ()) } fun p_27 =>
              Expr.load i32 (Arg.var p_27.fst) fun ld =>
              Expr.let_ {
                  sig := [i64], code := OpCode.trunc 64 32,
                  args := (Arg.var p.fst, ()) } fun p_33 =>
              Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
                (Arg.var hp, Arg.var p_33.fst, ()) fun nq32 =>
              Expr.let_ {
                  sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var nq32.fst, ()) } fun nq =>
              Expr.let_ {
                  sig := [i32, i32], code := OpCode.and i32,
                  args := (Arg.var ld_7, Arg.imm 4194304, ()) } fun p_28 =>
              Expr.let_ {
                  sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32,
                  args := (Arg.var p_28.fst, Arg.imm 0, ()) } fun p_29 =>
              Expr.jnz (Arg.var p_29.fst) (Expr.jump Js_out (Arg.var p.fst, ()))
                (Expr.let_ {
                    sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32,
                    args := (Arg.var ld, Arg.imm 3, ()) } fun p_31 =>
                  Expr.jnz (Arg.var p_31.fst) (Expr.jump Js_out (Arg.var p.fst, ()))
                    (Expr.let_ {
                        sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64,
                        args := (Arg.var nq.fst, Arg.var p.fst, ()) } fun p_37 =>
                      Expr.jnz (Arg.var p_37.fst) (Expr.jump Js_out (Arg.var p.fst, ()))
                        (Expr.let_ {
                            sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64,
                            args := (Arg.var nq.fst, Arg.var fp, ()) } fun p_38 =>
                          Expr.jnz (Arg.var p_38.fst) (Expr.jump Js_out (Arg.var p.fst, ()))
                            (Expr.jump Js_2.fst (Arg.var nq.fst, ())))))))
        (Expr.jump Js_out (Arg.var p.fst, ()))) Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))

private theorem red_fast_fwd_hop_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp fp : BitVec 64} {h0 h2 : FullHdr} {ext2 : List (BitVec 64)} {vs0 vs3 : ArrVals}
    {R : Mem 64 → Prop} {m3 : Mem 64} {Js_out : Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hst3 : RedSt F0 F_cur hp h0 vs0 R h2 ext2 vs3 m3)
    (hfp_pos : 0 < fp.toNat) (hfp_lt : fp.toNat < h2.arena_len.toNat)
    (hOut : ∀ q, RedPosOk h2 vs3 q → Js_out (q, ()) m3) :
    wp Γ Q X (redFastFwdHopExpr hp h2.arena fp Js_out) m3 := by
  unfold redFastFwdHopExpr
  have hm_ext := reduceMem_extract_arena_red hst3.mem
  have har_cap := hst3.invW.lengths.arena_cap_lt
  unfold dimacsBound at har_cap
  have hal2 := hst3.invW.lengths.arena_len_le
  have haar2 := hst3.invW.lengths.arena_len_arr
  refine wp_while_state_pure (fun q : BitVec 64 => (q, ()))
    (fun q => fp.toNat - q.toNat)
    (fun q => q.toNat ≤ fp.toNat ∧ q.toNat ∈ arenaClauseRefs h2 vs3.arena) ?_ ?_
  · intro _ hLq
    exact hLq 0#64 ⟨Nat.zero_le _, arenaClauseRefs_zero_mem hst3.invW.core.arena (by omega)⟩
  · intro _ q ⟨hq_le, hq_in⟩ hLq
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨by omega, Or.inr hq_in⟩
      · ftactic =>
          have hq_lt : q.toNat < fp.toNat := by bv_omega
          have hq_wf := hst3.invW.core.arena.refs_wf q.toNat hq_in
          have hq_tr : (q.setWidth 32).toNat = q.toNat := by
            rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
          have hnb := arenaNextOff_bounds (ar := vs3.arena) (alen := h2.arena_len.toNat)
            (cref := q.toNat) hq_wf.1
          have hnxt := arenaClauseRefs_next_mem hst3.invW.core.arena hq_in
          let nq32 := BitVec.ofNat 32 (arenaNextOff vs3.arena h2.arena_len.toNat
            (q.setWidth 32).toNat)
          have hnq_eq : (nq32.setWidth 64).toNat =
              arenaNextOff vs3.arena h2.arena_len.toNat q.toNat := by
            dsimp only [nq32]
            rw [hq_tr, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          refine wp_call_of_spec _ _ ?_
          dsimp only [LeanQbe.T.vals, Arg.val]
          apply hNext
          refine ⟨h2, vs3.arena,
            array (t := i32) h2.red_refs vs3.red_refs ⋆
              (array64 (hp - 2304#64) ext2 ⋆
                ArrSet h2 (reduceArrays.filter (· ∉ [.arena, .red_refs])) vs3 ⋆ R),
            arenaOk_of_purge hst3.invW.lengths.toReducePurgeLengthsOk,
            by framecalc, ?_⟩
          dsimp only [Arg.val]
          have hq_mod : q.toNat % 2 ^ 32 = q.toNat := Nat.mod_eq_of_lt (by omega)
          have hnb_mod : arenaNextOff vs3.arena h2.arena_len.toNat (q.toNat % 2 ^ 32) ≤
              h2.arena_len.toNat := by rw [hq_mod]; exact hnb.2
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨by omega, Or.inr hq_in⟩
            · ftactic => exact ⟨by omega, Or.inr hq_in⟩
            · ftactic => exact ⟨by omega, Or.inr hq_in⟩
            · ftactic =>
                rw [hnq_eq]
                have hnq_le :
                    arenaNextOff vs3.arena h2.arena_len.toNat (q.toNat % 2 ^ 32) ≤
                      fp.toNat := by bv_omega
                rw [hq_mod] at hnq_le
                change fp.toNat - arenaNextOff vs3.arena h2.arena_len.toNat q.toNat <
                  fp.toNat - q.toNat
                have := hnb.1; omega
            · ftactic =>
                rw [hnq_eq]
                have hnq_le :
                    arenaNextOff vs3.arena h2.arena_len.toNat (q.toNat % 2 ^ 32) ≤
                      fp.toNat := by bv_omega
                rw [hq_mod] at hnq_le
                exact ⟨hnq_le, hnxt.resolve_left (by omega)⟩
      · ftactic => exact ⟨by omega, Or.inr hq_in⟩

/-! ## Helper 2: Collect-Loop Body (`if (PH_RED && !PH_GARB) ...`) -/

private def redCollectJrExpr (hp pArena pRedRefs rc pos : BitVec 64) (next32 ld_6 : BitVec 32)
    (tier1 tier2 : BitVec 64) (Js_lp : Cont [i64, i64]) : Expr Val Cont [i64] :=
  Expr.group
    (fun _ => Blocks.cons (fun (p : Tup Val [i64]) =>
      Expr.let_ {
          sig := [i32], code := OpCode.zext 32 64,
          args := (Arg.var next32, ()) } fun p_26 =>
      Expr.jump Js_lp (Arg.var p.fst, Arg.var p_26.fst, ())) Blocks.nil)
    fun Js_n =>
  Expr.let_ {
      sig := [i32, i32], code := OpCode.and i32,
      args := (Arg.var ld_6, Arg.imm 4194304, ()) } fun p_26 =>
  Expr.let_ {
      sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32,
      args := (Arg.var p_26.fst, Arg.imm 0, ()) } fun p_27 =>
  Expr.jnz (Arg.var p_27.fst)
    (Expr.let_ {
        sig := [i32, i32], code := OpCode.and i32,
        args := (Arg.var ld_6, Arg.imm 524288, ()) } fun p_28 =>
      Expr.let_ {
          sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32,
          args := (Arg.var p_28.fst, Arg.imm 0, ()) } fun p_29 =>
      Expr.jnz (Arg.var p_29.fst)
        (Expr.let_ {
            sig := [i32, i32], code := OpCode.lshr i32,
            args := (Arg.var ld_6, Arg.imm 27, ()) } fun p_30 =>
          Expr.let_ {
              sig := [i32, i32], code := OpCode.and i32,
              args := (Arg.var p_30.fst, Arg.imm 31, ()) } fun p_31 =>
          Expr.group (fun _Js_3 => Blocks.cons (fun (_ : Tup Val []) =>
              Expr.group (fun _ => Blocks.cons (fun (p : Tup Val [i64]) =>
                  Expr.jump Js_n.fst (Arg.var p.fst, ())) Blocks.nil) fun Js_f =>
              Expr.let_ {
                  sig := [i32, i32], code := OpCode.and i32,
                  args := (Arg.var ld_6, Arg.imm 2097152, ()) } fun p_33 =>
              Expr.let_ {
                  sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32,
                  args := (Arg.var p_33.fst, Arg.imm 0, ()) } fun p_34 =>
              Expr.jnz (Arg.var p_34.fst)
                (Expr.let_ {
                    sig := [i32, i32], code := OpCode.and i32,
                    args := (Arg.var ld_6, Arg.imm 524287, ()) } fun p_35 =>
                  Expr.let_ {
                      sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p_35.fst, ()) } fun p_36 =>
                  Expr.group (fun _ => Blocks.cons (fun (p_37 : Tup Val [.bool]) =>
                      Expr.group (fun _ => Blocks.cons (fun (p : Tup Val [i64]) =>
                          Expr.jump Js_f.fst (Arg.var p.fst, ())) Blocks.nil) fun Js_i =>
                      Expr.jnz (Arg.var p_37.fst) (Expr.jump Js_i.fst (Arg.var rc, ()))
                        (Expr.let_ {
                            sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var hp, Arg.imm 440, ()) } fun p_cap =>
                          Expr.load i64 (Arg.var p_cap.fst) fun ld_cap =>
                          Expr.let_ {
                              sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64,
                              args := (Arg.var rc, Arg.var ld_cap, ()) } fun p_lt =>
                          Expr.jnz (Arg.var p_lt.fst)
                            (Expr.let_ {
                                sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var rc, Arg.imm 4, ()) } fun p_off =>
                              Expr.let_ {
                                  sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var pRedRefs, Arg.var p_off.fst, ()) } fun p_addr =>
                              Expr.let_ {
                                  sig := [i64], code := OpCode.trunc 64 32,
                                  args := (Arg.var pos, ()) } fun p_tr =>
                              Expr.store (Arg.var p_tr.fst) (Arg.var p_addr.fst)
                                (Expr.let_ {
                                    sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var rc, Arg.imm 1, ()) } fun p_rc1 =>
                                  Expr.jump Js_i.fst (Arg.var p_rc1.fst, ())))
                            (Expr.jump Js_i.fst (Arg.var rc, ())))) Blocks.nil)
                    (fun Js_k =>
                      Expr.group (fun _Js_4 => Blocks.cons (fun (_ : Tup Val []) =>
                          Expr.let_ {
                              sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64,
                              args := (Arg.var p_36.fst, Arg.var tier2, ()) } fun p_u1 =>
                          Expr.jnz (Arg.var p_u1.fst)
                            (Expr.let_ {
                                sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32,
                                args := (Arg.var p_31.fst, Arg.imm 30, ()) } fun p_u2 =>
                              Expr.jnz (Arg.var p_u2.fst)
                                (Expr.jump Js_k.fst (Arg.imm true, ()))
                                (Expr.jump Js_k.fst (Arg.imm false, ())))
                            (Expr.jump Js_k.fst (Arg.imm false, ()))) Blocks.nil)
                        (fun Js_4 =>
                          Expr.let_ {
                              sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64,
                              args := (Arg.var p_36.fst, Arg.var tier1, ()) } fun p_u1 =>
                          Expr.jnz (Arg.var p_u1.fst)
                            (Expr.let_ {
                                sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32,
                                args := (Arg.var p_31.fst, Arg.imm 0, ()) } fun p_u2 =>
                              Expr.jnz (Arg.var p_u2.fst)
                                (Expr.jump Js_k.fst (Arg.imm true, ()))
                                (Expr.jump Js_4.fst ()))
                            (Expr.jump Js_4.fst ()))))
                (Expr.jump Js_f.fst (Arg.var rc, ()))) Blocks.nil)
            (fun Js_3 =>
              Expr.let_ {
                  sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32,
                  args := (Arg.var p_31.fst, Arg.imm 0, ()) } fun p_ug =>
              Expr.jnz (Arg.var p_ug.fst)
                (Expr.let_ {
                    sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var pos, Arg.imm 4, ()) } fun p_off =>
                  Expr.let_ {
                      sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var pArena, Arg.var p_off.fst, ()) } fun p_addr =>
                  Expr.let_ {
                      sig := [i32, i32], code := OpCode.and i32,
                      args := (Arg.var ld_6, Arg.imm 134217727, ()) } fun p_lo =>
                  Expr.let_ {
                      sig := [i32, i32], code := OpCode.sub i32,
                      args := (Arg.var p_31.fst, Arg.imm 1, ()) } fun p_dec =>
                  Expr.let_ {
                      sig := [i32, i32], code := OpCode.shl i32,
                      args := (Arg.var p_dec.fst, Arg.imm 27, ()) } fun p_hi =>
                  Expr.let_ {
                      sig := [i32, i32], code := OpCode.or i32,
                      args := (Arg.var p_lo.fst, Arg.var p_hi.fst, ()) } fun p_nv =>
                  Expr.store (Arg.var p_nv.fst) (Arg.var p_addr.fst)
                    (Expr.jump Js_3.fst ()))
                (Expr.jump Js_3.fst ())))
        (Expr.jump Js_n.fst (Arg.var rc, ())))
    (Expr.jump Js_n.fst (Arg.var rc, ()))

private abbrev RedJrInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 hF : FullHdr) (ext2 : List (BitVec 64)) (vs0 vs3 : ArrVals) (R : Mem 64 → Prop) :
    (BitVec 64 × ArrVals) → Mem 64 → Prop :=
  fun (rcN, vsN) mN =>
    rcN.toNat ≤ hF.red_cap.toNat ∧
    RedSt F0 F_cur hp h0 vs0 R hF ext2 vsN mN ∧
    ReasonsMarked hF vsN ∧ RedRefsOk hF vsN rcN.toNat ∧
    arenaClauseRefs hF vsN.arena = arenaClauseRefs hF vs3.arena

private theorem red_collect_jr_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp pArena pRedRefs rc pos tier1 tier2 : BitVec 64} {next32 ld_6 : BitVec 32}
    {h0 hF : FullHdr} {ext2 : List (BitVec 64)} {vs0 vs3 vsC : ArrVals}
    {R : Mem 64 → Prop} {mC : Mem 64} {Js_lp : Cont [i64, i64]} {Q : Post [i64]} {X : XPost}
    (hpAr : hF.arena = pArena) (hpRr : hF.red_refs = pRedRefs)
    (hrc_le : rc.toNat ≤ hF.red_cap.toNat) (hpos_lt32 : pos.toNat < 2 ^ 32)
    (hpos_in : pos.toNat ∈ arenaClauseRefs hF vsC.arena)
    (hld_eq : ld_6 = arenaHdr vsC.arena pos.toNat)
    (hstC : RedSt F0 F_cur hp h0 vs0 R hF ext2 vsC mC)
    (hrmC : ReasonsMarked hF vsC) (hrrC : RedRefsOk hF vsC rc.toNat)
    (hrefsC : arenaClauseRefs hF vsC.arena = arenaClauseRefs hF vs3.arena)
    (hNextJ : ∀ rcN vsN mN,
      RedJrInv F0 F_cur hp h0 hF ext2 vs0 vs3 R (rcN, vsN) mN →
      Js_lp (rcN, next32.setWidth 64, ()) mN) :
    wp Γ Q X (redCollectJrExpr hp pArena pRedRefs rc pos next32 ld_6 tier1 tier2 Js_lp) mC := by
  unfold redCollectJrExpr
  have hpos_arr : pos.toNat < vsC.arena.length := by
    have := (hstC.invW.core.arena.refs_wf pos.toNat hpos_in).1
    have := hstC.invW.lengths.arena_len_le; have := hstC.invW.lengths.arena_len_arr; omega
  have hpos4 : (pos * 4#64).toNat / 4 = pos.toNat := by
    have := hstC.invW.lengths.arena_cap_lt; unfold dimacsBound at this
    have := hstC.invW.lengths.arena_len_arr; bv_omega
  refine wp_join_state1 (fun st => st.1) (RedJrInv F0 F_cur hp h0 hF ext2 vs0 vs3 R) ?_ ?_
  · rintro _ ⟨rcN, vsN⟩ mN hN
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic => exact hNextJ rcN vsN mN hN
  · intro _ hJn
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_join_state0 (fun vsU : ArrVals => fun mU =>
            RedSt F0 F_cur hp h0 vs0 R hF ext2 vsU mU ∧
            ReasonsMarked hF vsU ∧ RedRefsOk hF vsU rc.toNat ∧
            arenaClauseRefs hF vsU.arena = arenaClauseRefs hF vs3.arena ∧
            (arenaHdr vsU.arena pos.toNat &&& 0x00200000#32) = (ld_6 &&& 0x00200000#32)) ?_ ?_
          · intro _ vsU mU ⟨hstU, hrmU, hrrU, hrefsU, hbit21⟩
            rw [Blocks.get_here]
            refine wp_join_state1 (fun st => st.1) (RedJrInv F0 F_cur hp h0 hF ext2 vs0 vs3 R) ?_ ?_
            · rintro _ ⟨rcF, vsF⟩ mF hF'
              rw [Blocks.get_here]; exact hJn ⟨rcF, vsF⟩ mF hF'
            · intro _ hJf
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hnrC : (arenaHdr vsU.arena pos.toNat &&& 0x00200000#32) = 0#32 := by
                      rw [hbit21]; exact ‹_›
                    refine wp_join_state_pure (fun b : Bool => (b, ())) (fun _ => True) ?_ ?_
                    · intro _ kp _
                      rw [Blocks.get_here]
                      refine wp_join_state1 (fun st => st.1)
                        (RedJrInv F0 F_cur hp h0 hF ext2 vs0 vs3 R) ?_ ?_
                      · rintro _ ⟨rcI, vsI⟩ mI hI
                        rw [Blocks.get_here]; exact hJf ⟨rcI, vsI⟩ mI hI
                      · intro _ hJi
                        have hmU_ext := reduceMem_extract_arena_red hstU.mem
                        rw [hpAr, hpRr] at hmU_ext
                        have hrc_cap := hstU.invW.lengths.red_cap_lt
                        unfold dimacsBound at hrc_cap
                        have hrr_len := hstU.invW.lengths.red_refs_len
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact hJi ⟨rc, vsU⟩ mU ⟨hrc_le, hstU, hrmU, hrrU, hrefsU⟩
                          · ftactic =>
                              have hrc_lt : rc.toNat < hF.red_cap.toNat := by bv_omega
                              have hrc4 : (rc * 4#64).toNat / 4 = rc.toNat := by bv_omega
                              rename_i mP' pkP hpkP _ hmP'
                              have hpos_tr : pos.setWidth 32 = BitVec.ofNat 32 pos.toNat := by
                                apply BitVec.eq_of_toNat_eq
                                rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt hpos_lt32]
                              have hpkP' : pkP = vsU.red_refs.set rc.toNat
                                  (BitVec.ofNat 32 pos.toNat) := by
                                simpa only [hrc4, hpos_tr] using hpkP
                              have hmP_ins := reduceMem_insert_arena_red (h' := hF) (m' := mP') rfl
                                (ar' := vsU.arena)
                                (rr' := vsU.red_refs.set rc.toNat (BitVec.ofNat 32 pos.toNat))
                                (by rw [← hpkP', hpAr, hpRr]; framecalc)
                              have hvsP_eq : ((vsU.set .arena vsU.arena).set .red_refs
                                  (vsU.red_refs.set rc.toNat (BitVec.ofNat 32 pos.toNat))) =
                                  vsU.set .red_refs (vsU.red_refs.set rc.toNat
                                    (BitVec.ofNat 32 pos.toNat)) := by
                                ext a; cases a <;> rfl
                              rw [hvsP_eq] at hmP_ins
                              obtain ⟨hstP, hrmP, hrrP⟩ := redSt_push_red_ref hstU hrmU hrrU
                                hrc_lt hpos_lt32 (by rw [hrefsU, ← hrefsC]; exact hpos_in)
                                hnrC hmP_ins
                              have hrc1 : (rc + 1#64).toNat = rc.toNat + 1 := by bv_omega
                              exact hJi ⟨rc + 1#64, _⟩ mP'
                                ⟨by omega, hstP, hrmP, hrc1 ▸ hrrP, hrefsU⟩
                          · ftactic =>
                              exact hJi ⟨rc, vsU⟩ mU ⟨hrc_le, hstU, hrmU, hrrU, hrefsU⟩
                    · intro _ _
                      refine wp_join0 (fun mK => mK = mU) ?_ ?_
                      · intro _ mK hmK; rcases hmK with rfl
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          · ftactic => trivial
                          · ftactic => trivial
                          · ftactic => trivial
                      · intro _ _
                        sym =>
                          fsteps_nogrp
                          · ftactic => trivial
                          · ftactic => rfl
                          · ftactic => rfl
                · ftactic => exact hJf ⟨rc, vsU⟩ mU ⟨hrc_le, hstU, hrmU, hrrU, hrefsU⟩
          · intro _ hJu
            have hmC_ext := reduceMem_extract_arena_red hstC.mem
            rw [hpAr, hpRr] at hmC_ext
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i mU' pkU hpkU _ hmU'
                  let yU := (ld_6 >>> (27 : Nat) &&& 31#32) - 1#32
                  let arU := vsC.arena.set pos.toNat
                    ((arenaHdr vsC.arena pos.toNat &&& 0x07FFFFFF#32) ||| (yU <<< (27 : Nat)))
                  have hpkU' : pkU = arU := by
                    simpa only [hpos4, hld_eq, arU, yU] using hpkU
                  have hmU_ins := reduceMem_insert_arena_red (h' := hF) (m' := mU') rfl
                    (ar' := arU) (rr' := vsC.red_refs)
                    (by rw [← hpkU', hpAr, hpRr]; framecalc)
                  have hvsU_eq : ((vsC.set .arena arU).set .red_refs vsC.red_refs) =
                      vsC.set .arena arU := by ext a; cases a <;> rfl
                  rw [hvsU_eq] at hmU_ins
                  obtain ⟨hstU, hrmU, hrrU, hrefsU⟩ :=
                    redSt_usage_dec hstC hrmC hrrC hpos_in yU hmU_ins
                  have hbit21 : (arenaHdr arU pos.toNat &&& 0x00200000#32) =
                      (ld_6 &&& 0x00200000#32) := by
                    dsimp only [arU]; unfold arenaHdr
                    rw [List.getElem?_set_self hpos_arr, Option.getD_some, hld_eq]
                    exact (bv32_usage_dec_pres _ yU).2.2
                  exact hJu _ mU' ⟨hstU, hrmU, hrrU, hrefsU.trans hrefsC, hbit21⟩
              · ftactic =>
                  exact hJu vsC mC ⟨hstC, hrmC, hrrC, hrefsC, hld_eq ▸ rfl⟩
      · ftactic => exact hJn ⟨rc, vsC⟩ mC ⟨hrc_le, hstC, hrmC, hrrC, hrefsC⟩
      · ftactic => exact hJn ⟨rc, vsC⟩ mC ⟨hrc_le, hstC, hrmC, hrrC, hrefsC⟩

/-! ## Helper 3: `p_init` & `do_compact` Pre-Loop Phase Helpers -/

private def redInitPExpr (hp pArena alen : BitVec 64)
    (do_compact : Bool) (Js : Cont [i64]) : Expr Val Cont [i64] :=
  Expr.jnz (Arg.var do_compact) (Expr.jump Js (Arg.imm 0, ()))
    (Expr.let_ {
        sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var hp, Arg.imm 480, ()) } fun p_20 =>
      Expr.load i64 (Arg.var p_20.fst) fun ld_6 =>
      Expr.group (fun _Js_2 => Blocks.cons (fun (p : Tup Val [i64]) =>
          Expr.jump Js (Arg.var p.fst, ())) Blocks.nil) fun Js1 =>
      Expr.let_ {
          sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64,
          args := (Arg.var ld_6, Arg.imm 4294967295, ()) } fun p_21 =>
      Expr.jnz (Arg.var p_21.fst) (Expr.jump Js1.fst (Arg.var alen, ()))
        (Expr.group (fun _Js_2 => Blocks.cons (fun (p : Tup Val [i64]) =>
            Expr.jump Js1.fst (Arg.var p.fst, ())) Blocks.nil) fun Js2 =>
          Expr.let_ {
              sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64,
              args := (Arg.var ld_6, Arg.imm 0, ()) } fun p_22 =>
          Expr.jnz (Arg.var p_22.fst)
            (Expr.let_ {
                sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64,
                args := (Arg.var ld_6, Arg.var alen, ()) } fun p_23 =>
              Expr.jnz (Arg.var p_23.fst)
                (Expr.group (fun _Js_2 => Blocks.cons (fun (p : Tup Val [i64]) =>
                    Expr.jump Js2.fst (Arg.var p.fst, ())) Blocks.nil) fun Js3 =>
                  redFastFwdHopExpr hp pArena ld_6 Js3.fst)
                (Expr.jump Js2.fst (Arg.imm 0, ())))
            (Expr.jump Js2.fst (Arg.imm 0, ()))))

private theorem red_init_p_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h2 : FullHdr} {ext2 : List (BitVec 64)} {vs0 vs3 : ArrVals}
    {R' : Mem 64 → Prop} {m3 : Mem 64} {do_compact : Bool} {Js : Cont [i64]}
    {Q : Post [i64]} {X : XPost}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hst3 : RedSt F0 F_cur hp h0 vs0 R' h2 ext2 vs3 m3)
    (hzero_ok : RedPosOk h2 vs3 0#64)
    (hJp : ∀ p_init, RedPosOk h2 vs3 p_init → Js (p_init, ()) m3) :
    wp Γ Q X (redInitPExpr hp h2.arena h2.arena_len do_compact Js) m3 := by
  unfold redInitPExpr
  have hm3' := hst3.mem
  sym =>
    fsteps_nogrp
    · ftactic => exact hzero_ok
    · ftactic =>
        refine wp_join_state_pure (fun p : BitVec 64 => (p, ()))
          (RedPosOk h2 vs3) ?_ ?_
        · intro _ p1 hp1
          rw [Blocks.get_here]; exact hJp p1 hp1
        · intro _ hJp1
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨Nat.le_refl _, Or.inl rfl⟩
            · ftactic =>
                refine wp_join_state_pure (fun p : BitVec 64 => (p, ()))
                  (RedPosOk h2 vs3) ?_ ?_
                · intro _ p2 hp2
                  rw [Blocks.get_here]; exact hJp1 p2 hp2
                · intro _ hJp2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hfp_pos : 0 < h2.first_reducible.toNat := by bv_omega
                        have hfp_lt : h2.first_reducible.toNat < h2.arena_len.toNat := by
                          bv_omega
                        refine wp_join_state_pure (fun q : BitVec 64 => (q, ()))
                          (RedPosOk h2 vs3) ?_ ?_
                        · intro _ qE hqE
                          rw [Blocks.get_here]; exact hJp2 qE hqE
                        · intro _ hJq
                          exact red_fast_fwd_hop_wp hNext hst3 hfp_pos hfp_lt hJq
                    · ftactic => exact hzero_ok
                    · ftactic => exact hzero_ok

private def redCheckCompactExpr {rs : List Ty} (hp : BitVec 64) (force : Bool)
    (Js : Cont [.bool]) : Expr Val Cont rs :=
  Expr.jnz (Arg.var force) (Expr.jump Js (Arg.imm false, ()))
    (Expr.call (as := [i64]) (bs := [.bool]) "kissat_compacting" (Arg.var hp, ()) fun p =>
      Expr.jnz (Arg.var p.fst) (Expr.jump Js (Arg.imm true, ()))
        (Expr.jump Js (Arg.imm false, ())))

private theorem red_check_compact_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h1 : FullHdr} {ext1 : List (BitVec 64)} {vs0 vs1 : ArrVals}
    {R' : Mem 64 → Prop} {m1 : Mem 64} {force : Bool} {Js : Cont [.bool]}
    {Q : Post [i64]} {X : XPost}
    (hCmpNeed : Γ.Has "kissat_compacting" compactNeededSpec)
    (hst1 : RedSt F0 F_cur hp h0 vs0 R' h1 ext1 vs1 m1)
    (hJs : ∀ do_compact, (do_compact = true → force = false) → Js (do_compact, ()) m1) :
    wp Γ Q X (redCheckCompactExpr hp force Js) m1 := by
  unfold redCheckCompactExpr
  have hm1 := hst1.mem
  sym =>
    fsteps_nogrp
    · ftactic => intro h; cases h
    · ftactic =>
        have hff : force = false := by assumption
        have hm1_fl := hm1
        unfold RedWorkMem at hm1_fl
        rw [ArrSet.extract (a := .flags) (by decide)] at hm1_fl
        simp only [arrset_simp] at hm1_fl
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_call_of_spec _ _ ?_
            dsimp only [LeanQbe.T.vals, Arg.val]
            apply hCmpNeed
            have hmv_lt : h1.max_vars.toNat < 2 * dimacsBound := by
              have := hst1.invW.lengths.max_vars_lt; omega
            refine ⟨h1, vs1.flags,
              array64 (hp - 2304#64) ext1 ⋆ ArrSet h1 (reduceArrays.erase .flags) vs1 ⋆ R',
              hmv_lt, hst1.invW.lengths.cur_vars_le, hst1.invW.lengths.flags_len,
              by framecalc using hm1_fl, fun res _ => ?_⟩
            sym =>
              fsteps_nogrp
              · ftactic => exact fun _ => hff
              · ftactic => intro h; cases h

/-! ## Main WP Proof (`kissat_reduce_wp`) -/

/-- FrameCalc WP soundness proof for `kissat_reduce` against `reduceSpec`. -/
public theorem kissat_reduce_wp (Γ : Env)
    (hIsqrt : Γ.Has "kissat_isqrt" pure1Spec)
    (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    (hCmpNeed : Γ.Has "kissat_compacting" compactNeededSpec)
    (hTier : Γ.Has "kissat_compute_and_set_tier_limits" tierLimitsSpec)
    (hMark : Γ.Has "kissat_mark_reason_clauses" markReasonsSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hSort : Γ.Has "kissat_sort_reducibles" sortReduciblesSpec)
    (hLog10 : Γ.Has "f64u_log10_u64" pure1Spec)
    (hDiv : Γ.Has "f64u_div" pure2Spec)
    (hSub : Γ.Has "f64u_sub" pure2Spec)
    (hFromU : Γ.Has "f64u_from_u64" pure1Spec)
    (hMul : Γ.Has "f64u_mul" pure2Spec)
    (hToU : Γ.Has "f64u_to_u64" pure1Spec)
    (hSweepReduce : Γ.Has "kissat_sparse_collect_reduce" sparseCollectReduceSpec)
    (hCmp : Γ.Has "kissat_compact" compactSpec)
    (hSetWm : Γ.Has "kissat_set_watermark" wmSetSpec)
    (hCls : Γ.Has "kissat_classify" classifySpec) :
    ∀ xs m Q X, reduceSpec xs m Q X →
      Func.wp Γ kissat_reduce_body xs m Q X := by
  rintro ⟨(hp : BitVec 64), force, ⟨⟩⟩ m Q X ⟨F0, F_cur, h0, ext0, vs0, R, hinv0, hf0, hm0, hQ⟩
  have hbva0 := hinv0.lengths.bva_cap_eq
  obtain ⟨R', hR'_eq, hm0'⟩ :
      ∃ R' : Mem 64 → Prop, (R' = if force then R else swpSchedRegion h0 ⋆ R) ∧
        (RedWorkMem hp h0 ext0 vs0 ⋆ R') m := by
    cases force <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm0
    · refine ⟨swpSchedRegion h0 ⋆ R, rfl, ?_⟩
      rw [reduceMem_eq] at hm0; unfold RedWorkMem; framecalc
    · exact ⟨R, rfl, hm0⟩
  have hst0 := redSt_refl hinv0 hm0'
  unfold Func.wp kissat_reduce_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hIsqrt _ _ _ _ fun r_isq => ?_)
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m_rl hm_rl
          let h_rl := (h0.set_reductions (h0.reductions + 1#64)).set_reduce_limit
            (h0.conflicts + r_isq)
          have hcfg_rl : h0.CfgEq h_rl := by cases h0; rfl
          have hst_rl : RedSt F0 F_cur hp h0 vs0 R' h_rl ext0 vs0 m_rl :=
            redSt_with_hdr hst0 hcfg_rl (by cases h0; rfl) (by cases h0; rfl) (by cases h0; rfl)
              (by cases h0; rfl) (by cases h0; rfl) (by cases h0; rfl) (by cases h0; rfl)
              (by cases h0; rfl) (by cases h0; rfl) (by cases h0; rfl) (by cases h0; rfl)
              (by cases h0; rfl) (by cases h0; rfl) (by cases h0; rfl) (by
                unfold RedWorkMem; rw [← ArrSet.congr_hdr hcfg_rl]; framecalc)
          refine wp_join_state1 (fun st => st.1) (RedUnfJoinInv F0 F_cur hp h0 vs0 R') ?_ ?_
          · rintro _ ⟨r_u, h1, ext1, vs1⟩ m1 ⟨hst1, hr1, huns1, _huf1, hoom1⟩
            rw [Blocks.get_here]
            refine wp_join_state (fun st => (st.1, st.2.1, ()))
              (RedExitInv F0 F_cur hp h0 vs0 R' force) ?_ ?_
            · rintro _ ⟨rE, _, hE, extE, vsE⟩ mE hEnd
              rw [Blocks.get_here]
              exact red_epilogue_wp hSetWm hCls hEnd
                fun r' h' ext' vs' m' hc hi hr hcv hfu htl hmcl h20 hc1 hf hgu hm' =>
                  hQ r' h' ext' vs' m' hc hi hr hcv hfu htl hmcl h20 hc1 hf hgu (by
                    cases force <;> simp only [Bool.false_eq_true, ↓reduceIte] at hR'_eq ⊢
                    · rw [hR'_eq, ← hc.swpSchedRegion_eq] at hm'
                      unfold RedWorkMem at hm'; framecalc
                    · rw [hR'_eq] at hm'; exact hm')
            · intro _ hExit
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hr_u1 : r_u = 1#64 := by assumption
                    have hoom1' : h0.oom = 0#64 → h1.oom = 0#64 := hoom1 hr_u1
                    refine wp_join_state_pure (fun b : Bool => (b, ()))
                      (fun b => b = true → force = false) ?_ ?_
                    · intro _ do_compact h_nf
                      rw [Blocks.get_here]
                      refine red_call_tier_limits hTier hst1
                        fun h2 ext2 m2 hst2 hoom2 _ _ => ?_
                      refine red_call_mark_reasons hMark hst2 fun vs3 m3 hst3 hrm3' => ?_
                      have hrm3 : ReasonsMarked h2 vs3 := hrm3' rfl
                      have hoom3 : h0.oom = 0#64 → h2.oom = 0#64 :=
                        fun ho => hoom2.trans (hoom1' ho)
                      have har_ptr2 : h2.arena = h0.arena := congrArg FullHdrCfg.arena hst3.cfg_eq
                      have hrr_ptr2 : h2.red_refs = h0.red_refs :=
                        congrArg FullHdrCfg.red_refs hst3.cfg_eq
                      have har_cap2 := hst3.invW.lengths.arena_cap_lt
                      unfold dimacsBound at har_cap2
                      have hal2 := hst3.invW.lengths.arena_len_le
                      have haar2 := hst3.invW.lengths.arena_len_arr
                      have hm3 := hst3.mem
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          clear hm3
                          have hzero_ok : RedPosOk h2 vs3 0#64 := by
                            refine ⟨Nat.zero_le _, ?_⟩
                            by_cases hz : h2.arena_len.toNat = 0
                            · exact Or.inl hz.symm
                            · exact Or.inr (arenaClauseRefs_zero_mem hst3.invW.core.arena
                                (Nat.pos_of_ne_zero hz))
                          refine wp_join_state_pure (fun p : BitVec 64 => (p, ()))
                            (RedPosOk h2 vs3) ?_ ?_
                          · intro _ p_init hp_init
                            rw [Blocks.get_here]
                            refine wp_while_state_pure (fun p : BitVec 64 => (p, ()))
                              (fun p => h2.arena_len.toNat - p.toNat) (RedPosOk h2 vs3) ?_ ?_
                            · intro _ hLsk
                              exact hLsk p_init hp_init
                            · intro _ pL ⟨hpL_le, hpL_mem⟩ hLsk
                              rw [Blocks.get_here]
                              refine wp_join0 (fun mF => mF = m3) ?_ ?_
                              · intro _ mF hmF; rcases hmF with rfl
                                rw [Blocks.get_here]
                                refine wp_join_state_pure (fun x : BitVec 64 => (x, ()))
                                  (fun _ => True) ?_ ?_
                                · intro _ fr_v _
                                  rw [Blocks.get_here]
                                  have hm3' := hst3.mem
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      rename_i mF' hmF'
                                      let hF := h2.set_first_reducible fr_v
                                      have hcfgF : h2.CfgEq hF := by cases h2; rfl
                                      have hstF : RedSt F0 F_cur hp h0 vs0 R' hF ext2 vs3 mF' :=
                                        redSt_with_hdr hst3 hcfgF (by cases h2; rfl)
                                          (by cases h2; rfl) (by cases h2; rfl) (by cases h2; rfl)
                                          (by cases h2; rfl) (by cases h2; rfl) (by cases h2; rfl)
                                          (by cases h2; rfl) (by cases h2; rfl) (by cases h2; rfl)
                                          (by cases h2; rfl) (by
                                              cases h2; rfl) (by cases h2; rfl) (by cases h2; rfl)
                                          (by unfold RedWorkMem
                                              rw [← ArrSet.congr_hdr hcfgF]; framecalc)
                                      have hrmF : ReasonsMarked hF vs3 := by
                                        intro idx hidx; exact hrm3 idx (by cases h2; exact hidx)
                                      have hfr_al : hF.arena_len = h2.arena_len := by cases h2; rfl
                                      have hfr_refs :
                                          arenaClauseRefs hF vs3.arena =
                                            arenaClauseRefs h2 vs3.arena := by
                                        unfold arenaClauseRefs; rw [hfr_al]
                                      refine wp_while_state (fun st => (st.1, st.2.1, ()))
                                        (fun st => hF.arena_len.toNat - st.2.1.toNat)
                                        (RedCollectInv F0 F_cur hp h0 hF ext2 vs0 vs3 R') ?_ ?_
                                      · intro _ hLc
                                        exact hLc ⟨0#64, pL, vs3⟩ mF'
                                          ⟨Nat.zero_le _, by rw [hfr_al]; exact hpL_le,
                                           by rw [hfr_al, hfr_refs]; exact hpL_mem,
                                           hstF, hrmF, (fun _ hj => by simp at hj), rfl⟩
                                      · rintro _ ⟨rc, pC, vsC⟩ mC
                                          ⟨hrc_le, hpC_le, hpC_mem, hstC, hrmC, hrrC, hrefsC⟩ hLc
                                        rw [Blocks.get_here]
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hpC_lt : pC.toNat < hF.arena_len.toNat := by
                                                rw [hfr_al]; bv_omega
                                              have hpC_in :
                                                  pC.toNat ∈ arenaClauseRefs hF vsC.arena := by
                                                rw [hrefsC]; exact hpC_mem.resolve_left (by omega)
                                              have hpC_wf :=
                                                hstC.invW.core.arena.refs_wf pC.toNat hpC_in
                                              have hC_al := hstC.invW.lengths.arena_len_le
                                              have hC_ar := hstC.invW.lengths.arena_len_arr
                                              have hC_cap := hstC.invW.lengths.arena_cap_lt
                                              unfold dimacsBound at hC_cap
                                              have hpC_arr : pC.toNat < vsC.arena.length := by omega
                                              have hpC4 : (pC * 4#64).toNat / 4 = pC.toNat := by
                                                bv_omega
                                              have hpC_tr : (pC.setWidth 32).toNat = pC.toNat := by
                                                rw [BitVec.toNat_setWidth]
                                                exact Nat.mod_eq_of_lt (by omega)
                                              have hnbC := arenaNextOff_bounds
                                                (ar := vsC.arena) (alen := hF.arena_len.toNat)
                                                (cref := pC.toNat) hpC_wf.1
                                              have hnxtC := arenaClauseRefs_next_mem
                                                hstC.invW.core.arena hpC_in
                                              let nC32 := BitVec.ofNat 32 (arenaNextOff vsC.arena
                                                hF.arena_len.toNat (pC.setWidth 32).toNat)
                                              have hnC_eq : (nC32.setWidth 64).toNat =
                                                  arenaNextOff vsC.arena hF.arena_len.toNat
                                                    pC.toNat := by
                                                dsimp only [nC32]
                                                rw [hpC_tr, BitVec.toNat_setWidth,
                                                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                                                  Nat.mod_eq_of_lt (by omega)]
                                              have harC_ptr : hF.arena = h2.arena := by
                                                cases h2; rfl
                                              have hrrC_ptr : hF.red_refs = h2.red_refs := by
                                                cases h2; rfl
                                              have hmC_ext := reduceMem_extract_arena_red hstC.mem
                                              rw [harC_ptr, hrrC_ptr] at hmC_ext
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  refine wp_call_of_spec _ _ ?_
                                                  dsimp only [LeanQbe.T.vals, Arg.val]
                                                  apply hNext
                                                  refine ⟨hF, vsC.arena,
                                                    array (t := i32) h2.red_refs vsC.red_refs ⋆
                                                      (array64 (hp - 2304#64) ext2 ⋆
                                                        ArrSet hF (reduceArrays.filter
                                                          (· ∉ [.arena, .red_refs])) vsC ⋆ R'),
                                                    arenaOk_of_purge
                                                      hstC.invW.lengths.toReducePurgeLengthsOk,
                                                    by rw [harC_ptr]; framecalc, ?_⟩
                                                  dsimp only [Arg.val]
                                                  have hld_eq :
                                                      vsC.arena[(pC * 4#64).toNat / 4]'(by
                                                        omega) = arenaHdr vsC.arena pC.toNat := by
                                                    simp only [hpC4]; unfold arenaHdr
                                                    rw [List.getElem?_eq_getElem hpC_arr,
                                                      Option.getD_some]
                                                  refine red_collect_jr_wp harC_ptr hrrC_ptr hrc_le
                                                    (by omega) hpC_in hld_eq hstC hrmC hrrC hrefsC
                                                    fun rcN vsN mN ⟨hrcN, hstN, hrmN, hrrN,
                                                      hrefsN⟩ => ?_
                                                  refine hLc ⟨rcN, nC32.setWidth 64, vsN⟩ mN
                                                    (by change hF.arena_len.toNat -
                                                          (nC32.setWidth 64).toNat <
                                                          hF.arena_len.toNat - pC.toNat
                                                        rw [hnC_eq]; omega)
                                                    ⟨hrcN, by rw [hnC_eq]; exact hnbC.2,
                                                     by rw [hnC_eq, ← hrefsC]; exact hnxtC,
                                                     hstN, hrmN, hrrN, hrefsN⟩
                                          · ftactic =>
                                              refine wp_join_state1 (t := i64)
                                                (fun st : BitVec 64 × FullHdr × ArrVals => st.1)
                                                (fun st m4 =>
                                                  RedSt F0 F_cur hp h0 vs0 R' st.2.1 ext2
                                                    st.2.2 m4 ∧
                                                  ReasonsMarked st.2.1 st.2.2 ∧
                                                  st.2.1.cur_level = hF.cur_level ∧
                                                  st.2.1.oom = hF.oom ∧
                                                  st.2.1.unflushed = hF.unflushed) ?_ ?_
                                              · rintro _ ⟨marked, h4, vs4⟩ m4
                                                    ⟨hst4, hrm4, _, hoom4, _⟩
                                                rw [Blocks.get_here]
                                                refine wp_join_state1 (fun st => st.1)
                                                  (fun st : BitVec 64 × FullHdr ×
                                                      List (BitVec 64) × ArrVals => fun m5 =>
                                                    RedSt F0 F_cur hp h0 vs0 R' st.2.1 st.2.2.1
                                                      st.2.2.2 m5 ∧
                                                    (st.1 = 0#64 ∨ st.1 = 1#64 ∨ st.1 = 20#64) ∧
                                                    (st.1 = 20#64 → F0.Unsat) ∧
                                                    (st.1 = 1#64 → h0.oom = 0#64 →
                                                      st.2.1.oom = 0#64)) ?_ ?_
                                                · rintro _ ⟨r5, h5, ext5, vs5⟩ m5
                                                    ⟨hst5, hr5, huns5, hoom5⟩
                                                  rw [Blocks.get_here]
                                                  exact red_compact_wp hCmp hbva0 h_nf hf0 hR'_eq
                                                    hst5 hr5 huns5 hoom5
                                                    fun rE hE extE vsE mE hEnd =>
                                                      hExit ⟨rE, do_compact, hE, extE, vsE⟩ mE hEnd
                                                · intro _ hJsw
                                                  exact red_sweep_tail_wp hSweepReduce hProp hMark
                                                    hr_u1 hst4 hrm4
                                                    (fun ho => hoom4.trans (by
                                                      change h2.oom = 0#64; exact hoom3 ho))
                                                    fun r5 h5 ext5 vs5 m5 hst5 hr5 huns5 hoom5 =>
                                                      hJsw ⟨r5, h5, ext5, vs5⟩ m5
                                                        ⟨hst5, hr5, huns5, hoom5⟩
                                              · intro _ hJsd
                                                exact red_sort_drop_wp hSort hLog10 hDiv hSub
                                                  hFromU hMul hToU har_ptr2.symm hrr_ptr2.symm
                                                  hrc_le hstC hrmC hrrC
                                                  fun marked h4 vs4 m4 hst4 hrm4 hcl4 hoom4 huf4 =>
                                                    hJsd ⟨marked, h4, vs4⟩ m4
                                                      ⟨hst4, hrm4, hcl4, hoom4, huf4⟩
                                · intro _ _
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => trivial
                                    · ftactic => trivial
                              · intro _ _
                                have hm3_ext := reduceMem_extract_arena_red hst3.mem
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hpL_lt : pL.toNat < h2.arena_len.toNat := by bv_omega
                                      have hpL_in : pL.toNat ∈ arenaClauseRefs h2 vs3.arena :=
                                        hpL_mem.resolve_left (by omega)
                                      have hpL_wf := hst3.invW.core.arena.refs_wf pL.toNat hpL_in
                                      have hpL_arr : pL.toNat < vs3.arena.length := by omega
                                      have hpL_tr : (pL.setWidth 32).toNat = pL.toNat := by
                                        rw [BitVec.toNat_setWidth]
                                        exact Nat.mod_eq_of_lt (by omega)
                                      have hnbL := arenaNextOff_bounds
                                        (ar := vs3.arena) (alen := h2.arena_len.toNat)
                                        (cref := pL.toNat) hpL_wf.1
                                      have hnxtL := arenaClauseRefs_next_mem
                                        hst3.invW.core.arena hpL_in
                                      let nL32 := BitVec.ofNat 32 (arenaNextOff vs3.arena
                                        h2.arena_len.toNat (pL.setWidth 32).toNat)
                                      have hnL_eq : (nL32.setWidth 64).toNat =
                                          arenaNextOff vs3.arena h2.arena_len.toNat pL.toNat := by
                                        dsimp only [nL32]
                                        rw [hpL_tr, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                                          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                                      refine wp_call_of_spec _ _ ?_
                                      dsimp only [LeanQbe.T.vals, Arg.val]
                                      apply hNext
                                      refine ⟨h2, vs3.arena,
                                        array (t := i32) h2.red_refs vs3.red_refs ⋆
                                          (array64 (hp - 2304#64) ext2 ⋆
                                            ArrSet h2 (reduceArrays.filter
                                              (· ∉ [.arena, .red_refs])) vs3 ⋆ R'),
                                        arenaOk_of_purge
                                          hst3.invW.lengths.toReducePurgeLengthsOk,
                                        by framecalc, ?_⟩
                                      dsimp only [Arg.val]
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => rw [hnL_eq]; omega
                                        · ftactic =>
                                            exact ⟨by rw [hnL_eq]; exact hnbL.2,
                                             by rw [hnL_eq]; exact hnxtL⟩
                                  · ftactic => rfl
                                  · ftactic => rfl
                          · intro _ hJp
                            exact red_init_p_wp hNext hst3 hzero_ok hJp
                    · intro _ hJdc
                      exact red_check_compact_wp hCmpNeed hst1 hJdc
                · ftactic =>
                    exact hExit ⟨r_u, false, h1, ext1, vs1⟩ m1
                      (redEndSt_of_redSt hbva0 hst1 hr1 huns1
                        (fun h1e => absurd h1e ‹_›))
          · intro _ hJunf
            exact red_unflushed_wp hBt hProp hst_rl (by dsimp only [h_rl]; cases h0; rfl)
              fun r h1 ext1 vs1 m1 hst1 hr1 huns1 huf1 hoom1 =>
                hJunf ⟨r, h1, ext1, vs1⟩ m1 ⟨hst1, hr1, huns1, huf1, hoom1⟩

end LeanQbe.T.Examples.Kissat.Proofs.Reduce
