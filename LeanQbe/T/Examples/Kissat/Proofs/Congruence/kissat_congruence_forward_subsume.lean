/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumeHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumePhases
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumePhases2
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumePass2
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc V2 Proof for `kissat_congruence_forward_subsume`

Assembles Pass-1 loop body (`fs_pass1_body_wp`) and entry proof
(`kissat_congruence_forward_subsume_wp`) using Pass-2 (`FwdSubsumePass2`) and phase helpers.
Zero `FullMem`, zero `public section`, `<= 450`L/decl.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Watch LeanQbe.T.Examples.Kissat.Proofs.Lib

/-! ## 0. `O(1)` Direct `wp` Combinators -/

private theorem wp_ld_hdr64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat} {val : BitVec 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At p) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.load i64 (.var (p + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hsp := bytes_slice p h.toBytes off 8 (by omega) (by omega); rw [hslice] at hsp
  have hm1 : (bytes p h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_of (loadVal_cell64 hm1) hk

private theorem wp_st_hdr64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h h' : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat} {v : Arg Val i64}
    {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At p) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At p) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) v (.var (p + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h; have hlen : off + 8 ≤ h.toBytes.length := by omega
  have hm1 : (bytes p h.toBytes ⋆ R) m := hm
  rw [bytes_slice p h.toBytes off 8 hlen (by omega), sep_assoc] at hm1
  have hsliceLen : ((h.toBytes.drop off).take 8).length = 8 :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  refine FC.C0Stepper.wp_store_bits_of Γ Q X 64 8 v (.var (p + BitVec.ofNat 64 off)) k m rfl
    (FC.C0Stepper.storeOk_of_sep hm1 hsliceLen (by decide)) (hk _ ?_)
  show (bytes p h'.toBytes ⋆ R) _
  rw [← hupd, bytes_slice_replace p h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) (by omega), sep_assoc]
  exact Mem.storeInt_sep (p + BitVec.ofNat 64 off) 8 ((h.toBytes.drop off).take 8) _ m
    ⟨hm1, hsliceLen⟩ v.val.toInt

private theorem wp_ld8 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {xs : List (BitVec 8)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i8 → Expr Val Cont [i64]}
    (hm : (array (t := i8) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : wp Γ Q X (k (xs[idx]'hi)) m) : wp Γ Q X (.load i8 (.var (a + i)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi; have hld := c0_load_array8 hm hi'
  rw [show xs[i.toNat]'hi' = xs[idx]'hi by congr 1] at hld; exact wp_load_of hld hk

private theorem wp_ld32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i32 → Expr Val Cont [i64]}
    (hm : (array (t := i32) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : wp Γ Q X (k (xs[idx]'hi)) m) : wp Γ Q X (.load i32 (.var (a + i * 4#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have hld := c0_load_array (t := i32) hm hi' rfl (by decide)
  rw [show xs[i.toNat]'hi' = xs[idx]'hi by congr 1] at hld; exact wp_load_of hld hk

private theorem wp_st32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {v : Arg Val i32} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Expr Val Cont [i64]}
    (hm : (array (t := i32) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : ∀ m', (array (t := i32) a (xs.set idx v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var (a + i * 4#64)) k) m := by
  have ⟨hok, hm'⟩ := c0_store_array (t := i32) v.val hm (hidx ▸ hi) rfl (by decide)
  rw [hidx] at hm'; exact ⟨hok, hk _ hm'⟩

private theorem fs_markGarb_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vsc : ArrVals}
    {R : Mem 64 → Prop} {hp p : Val i64} {hdr sz : Val i32} {k : Expr Val Cont [i64]}
    (hstc : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vsc)
    (hp_ref : p.toNat ∈ arenaClauseRefs vsc.arena h.arena_len.toNat)
    (hp_arr : p.toNat < vsc.arena.length) (hhdr : vsc.arena[p.toNat]'hp_arr = hdr)
    (hmc : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsc ⋆ R) m)
    (hk : ∀ (h_d : FullHdr) (m_d : Mem 64), h_d.CfgEq h → h_d.arena_len = h.arena_len →
      let vsm := vsc.set .arena
        (vsc.arena.set p.toNat ((vsc.arena[p.toNat]'hp_arr) ||| 0x00080000#32))
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h_d vs0 vsm →
      (Eq (h_d.At hp) ⋆ ArrSet h_d congFwdSubsumeArrs vsm ⋆ R) m_d → wp Γ Q X k m_d) :
    wp Γ Q X
      (.let_ ⟨.mul i64, (.var p, (.imm 4, ()))⟩ fun pm1 =>
       .let_ ⟨.add i64, (.var h.arena, (.var pm1.1, ()))⟩ fun pm2 =>
       .let_ ⟨.or i32, (.var hdr, (.imm 524288, ()))⟩ fun pm3 =>
       .store (t := i32) (.var pm3.1) (.var pm2.1)
         (.let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun pg1 => .load i64 (.var pg1.1) fun ldg =>
          .let_ ⟨.add i64, (.var ldg, (.imm 3, ()))⟩ fun pg2 =>
          .let_ ⟨.zext 32 64, (.var sz, ())⟩ fun pg3 =>
          .let_ ⟨.add i64, (.var pg2.1, (.var pg3.1, ()))⟩ fun pg4 =>
          .let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun pg5 =>
          .store (t := i64) (.var pg4.1) (.var pg5.1) (fs_dec_hdr_red_expr hp hdr k))) m := by
  have hm_ar : (array (t := i32) h.arena vsc.arena ⋆
      (Eq (h.At hp) ⋆ ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena])) vsc ⋆ R)) m := by
    rw [fs_carve_arena] at hmc; fperm hmc
  c0_hfast_nogrp_nobound
  refine wp_st32 hm_ar rfl hp_arr fun m1 hm1 => ?_; c0_hfast_nogrp_nobound
  refine wp_ld_hdr64 (off := 472) (by decide) (FullHdr.slice_arena_garbage h) (by fperm hm1) ?_
  c0_hfast_nogrp_nobound
  refine wp_st_hdr64 (off := 472) (by decide) (FullHdr.set_arena_garbage_toBytes h _)
    (by fperm hm1) fun m2 hm2 => ?_; c0_hfast_nogrp_nobound
  let ag' := h.arena_garbage + 3#64 + sz.setWidth 64
  let hm := h.set_arena_garbage ag'
  let vsm := vsc.set .arena (vsc.arena.set p.toNat ((vsc.arena[p.toNat]'hp_arr) ||| 0x00080000#32))
  have hstm := fs_coreState_markGarb hstc hp_ref hp_arr ag'
  have hrestm : ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena])) vsc =
      ArrSet hm (congFwdSubsumeArrs.filter (· ∉ [.arena])) vsm := by
    have hc1 : ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena])) vsc =
        ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena])) vsm := by arr_congr
    exact hc1.trans (ArrSet.congr_hdr rfl)
  refine fs_dec_hdr_red_wp Γ hstm (by
      rw [fs_carve_arena, ← hrestm]
      have har_e : vsm.arena = vsc.arena.set p.toNat (hdr ||| 524288#32) := by
        dsimp only [vsm]; rw [hhdr]; rfl
      have har_p : hm.arena = h.arena := rfl
      rw [har_e, har_p]; dsimp only [ag', hm, Arg.val] at hm2 ⊢; fperm hm2)
    fun h_d m_d hcfg_d hal_d _ hst_d hm_d => hk h_d m_d hcfg_d hal_d hst_d hm_d

/-! ## 1. Pass-1 Loop Body (`fs_pass1_body_expr`, `fs_pass1_body_wp`) -/

private noncomputable def fs_pass1_post_expr {V : Ty → Type} {L : List Ty → Type}
    (hp pArena pLitMark pTmp pScr maxCand np ncand tk1 p : V i64) (hdr sz : V i32)
    (sat taut cMch ovf : V .bool) (msz : V i32)
    (Jp : L [i64, i64, i64]) : Expr V L [i64] :=
  let markGarb (p64 : V i64) (sz0 : V i32) (k : Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var p64, (.imm 4, ()))⟩ fun pm1 =>
    .let_ ⟨.add i64, (.var pArena, (.var pm1.1, ()))⟩ fun pm2 =>
    .let_ ⟨.or i32, (.var hdr, (.imm 524288, ()))⟩ fun pm3 =>
    .store (t := i32) (.var pm3.1) (.var pm2.1)
      (.let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun pg1 => .load i64 (.var pg1.1) fun ldg =>
       .let_ ⟨.add i64, (.var ldg, (.imm 3, ()))⟩ fun pg2 =>
       .let_ ⟨.zext 32 64, (.var sz0, ())⟩ fun pg3 =>
       .let_ ⟨.add i64, (.var pg2.1, (.var pg3.1, ()))⟩ fun pg4 =>
       .let_ ⟨.add i64, (.var hp, (.imm 472, ()))⟩ fun pg5 =>
       .store (t := i64) (.var pg4.1) (.var pg5.1) (fs_dec_hdr_red_expr hp hdr k))
  let jNext : Expr V L [i64] := .jump Jp (.var np, (.var ncand, (.var tk1, ())))
  fs_clear_lm_expr pLitMark pTmp msz
    (.group (sig := [[]]) (fun _Jst => .cons (fun _ => markGarb p sz jNext) .nil) fun Jst =>
     .jnz (.var sat) (.jump Jst.1 ()) (.jnz (.var taut) (.jump Jst.1 ())
       (.jnz (.var ovf) jNext
         (.let_ ⟨.cmp .eq i32 .bool rfl, (.var msz, (.imm 0, ()))⟩ fun p0 =>
          .jnz (.var p0.1)
            (.let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun pi2 =>
             .store (t := i64) (.imm 1) (.var pi2.1) (.ret (.imm 20, ())))
            (.let_ ⟨.cmp .eq i32 .bool rfl, (.var msz, (.imm 1, ()))⟩ fun p1b =>
             .jnz (.var p1b.1)
               (markGarb p sz
                  (.let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun pu1 =>
                   .let_ ⟨.mul i64, (.var pu1.1, (.imm 4, ()))⟩ fun pu2 =>
                   .let_ ⟨.add i64, (.var pTmp, (.var pu2.1, ()))⟩ fun pu3 =>
                   .load i32 (.var pu3.1) fun u0 =>
                   .call "kissat_assign_unit" (as := [i64, i32])
                     (bs := [.bool]) (Arg.var hp, (Arg.var u0, ())) fun pok =>
                   .jnz (.var pok.1) jNext (.ret (.imm 20, ()))))
               (.jnz (.var cMch)
                  (.group (sig := [[i64]]) (fun _Jnc => .cons (fun pnc_out =>
                     .jump Jp (.var np, (.var pnc_out.1, (.var tk1, ())))) .nil) fun Jnc =>
                   .let_ ⟨.cmp .ult i64 .bool rfl, (.var ncand, (.var maxCand, ()))⟩ fun pnc =>
                   .jnz (.var pnc.1)
                     (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps2b =>
                      .let_ ⟨.shl i64, (.var ncand, (.var ps2b.1, ()))⟩ fun pa1 =>
                      .let_ ⟨.mul i64, (.var pa1.1, (.imm 4, ()))⟩ fun pa2 =>
                      .let_ ⟨.add i64, (.var pScr, (.var pa2.1, ()))⟩ fun pa3 =>
                      .store (t := i32) (.var msz) (.var pa3.1)
                        (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps3b =>
                         .let_ ⟨.shl i64, (.var ncand, (.var ps3b.1, ()))⟩ fun pb1 =>
                         .let_ ⟨.add i64, (.var pb1.1, (.imm 1, ()))⟩ fun pb2 =>
                         .let_ ⟨.mul i64, (.var pb2.1, (.imm 4, ()))⟩ fun pb3 =>
                         .let_ ⟨.add i64, (.var pScr, (.var pb3.1, ()))⟩ fun pb4 =>
                         .let_ ⟨.trunc 64 32, (.var p, ())⟩ fun p32b =>
                         .store (t := i32) (.var p32b.1) (.var pb4.1)
                           (.let_ ⟨.add i64, (.var ncand, (.imm 1, ()))⟩ fun nc1 =>
                            .jump Jnc.1 (.var nc1.1, ()))))
                     (.jump Jnc.1 (.var ncand, ())))
                  jNext))))))

private noncomputable def fs_pass1_step_expr {V : Ty → Type} {L : List Ty → Type}
    (hp cv64 pRepr pMinClr pArena pVals pLitMark pTmp pScr maxCand p np ncand tk1 : V i64)
    (hdr sz : V i32) (Jp : L [i64, i64, i64]) : Expr V L [i64] :=
  let jNext : Expr V L [i64] := .jump Jp (.var np, (.var ncand, (.var tk1, ())))
  .let_ ⟨.and i32, (.var hdr, (.imm 524288, ()))⟩ fun p6 =>
  .let_ ⟨.cmp .ne i32 .bool rfl, (.var p6.1, (.imm 0, ()))⟩ fun p7 =>
  .jnz (.var p7.1) jNext
    (.let_ ⟨.cmp .ult i32 .bool rfl, (.var sz, (.imm 3, ()))⟩ fun p8 =>
     .jnz (.var p8.1) jNext
       (.group (sig := [[.bool, .bool, .bool, .bool, i32, i32]]) (fun _Jk1 =>
           .cons (fun pk =>
             fs_pass1_post_expr hp pArena pLitMark pTmp pScr maxCand np ncand
               tk1 p hdr sz pk.1 pk.2.1 pk.2.2.1 pk.2.2.2.1 pk.2.2.2.2.1 Jp) .nil) fun Jk1 =>
        fs_pass1_k_expr pRepr pMinClr pArena pVals pLitMark pTmp p cv64 sz Jk1.1))

private noncomputable def fs_pass1_body_expr {V : Ty → Type} {L : List Ty → Type}
    (hp cv64 tl pRepr pMinClr pArena pVals pLitMark pTmp pScr maxCand lastIrred
      p ncand ticks : V i64) (Jp : L [i64, i64, i64]) (JpEx : L []) :
    Expr V L [i64] :=
  .let_ ⟨.cmp .ule i64 .bool rfl, (.var p, (.var lastIrred, ()))⟩ fun pc1 => .jnz (.var pc1.1)
    (.let_ ⟨.add i64, (.var hp, (.imm 48, ()))⟩ fun pa => .load i64 (.var pa.1) fun alen =>
     .let_ ⟨.cmp .ult i64 .bool rfl, (.var p, (.var alen, ()))⟩ fun pc2 => .jnz (.var pc2.1)
       (.let_ ⟨.cmp .ult i64 .bool rfl, (.var ticks, (.var tl, ()))⟩ fun pc3 => .jnz (.var pc3.1)
          (.let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun pi1 => .load i64 (.var pi1.1) fun inc =>
           .let_ ⟨.cmp .eq i64 .bool rfl, (.var inc, (.imm 0, ()))⟩ fun pc4 => .jnz (.var pc4.1)
             (.let_ ⟨.mul i64, (.var p, (.imm 4, ()))⟩ fun p1 =>
              .let_ ⟨.add i64, (.var pArena, (.var p1.1, ()))⟩ fun p2 =>
              .load i32 (.var p2.1) fun hdr =>
              .let_ ⟨.add i64, (.var p, (.imm 2, ()))⟩ fun p3 =>
              .let_ ⟨.mul i64, (.var p3.1, (.imm 4, ()))⟩ fun p4 =>
              .let_ ⟨.add i64, (.var pArena, (.var p4.1, ()))⟩ fun p5 =>
              .load i32 (.var p5.1) fun sz =>
              .let_ ⟨.trunc 64 32, (.var p, ())⟩ fun p32 =>
              .call "kissat_arena_next" (as := [i64, i32]) (bs := [i32])
                (Arg.var hp, (Arg.var p32.1, ())) fun pnp32 =>
              .let_ ⟨.zext 32 64, (.var pnp32.1, ())⟩ fun np =>
              .let_ ⟨.add i64, (.var ticks, (.imm 1, ()))⟩ fun tk1 =>
              fs_pass1_step_expr hp cv64 pRepr pMinClr pArena pVals pLitMark pTmp pScr maxCand
                p np.1 ncand tk1.1 hdr sz Jp)
             (.jump JpEx ()))
          (.jump JpEx ()))
       (.jump JpEx ()))
    (.jump JpEx ())

private theorem fs_pass1_post_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mk : Mem 64} {hp : BitVec 64}
    {tl maxCand np p ncand ticks : Val i64} {hdr sz msz : Val i32}
    {sat taut c_mch ovf : Bool} {Jp : Cont [i64, i64, i64]}
    {repr_k tmp_k : List (BitVec 32)} {lm_k : List (BitVec 8)}
    (hmaxc_eq : maxCand.toNat = h.scratch_cap.toNat / 2)
    (hnc_le : ncand.toNat ≤ maxCand.toNat)
    (htk1 : (ticks + 1).toNat = ticks.toNat + 1)
    (htk_lt : ticks.toNat < tl.toNat)
    (hp_32n : (p.setWidth 32).toNat = p.toNat)
    (hp_ref0 : p.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng_p : arenaClauseGarb vs.arena p.toNat = false)
    (hsz_eq : arenaClauseSize vs.arena p.toNat = sz.toNat)
    (hhdr_eq : ∀ hp_arr : p.toNat < vs.arena.length, vs.arena[p.toNat]'hp_arr = hdr)
    (hnp_n : np.toNat = arenaNextOff vs.arena h.arena_len.toNat p.toNat)
    (hnp_bds : p.toNat < arenaNextOff vs.arena h.arena_len.toNat p.toNat ∧
      arenaNextOff vs.arena h.arena_len.toNat p.toNat ≤ h.arena_len.toNat)
    (hnp_mem : arenaNextOff vs.arena h.arena_len.toNat p.toNat = h.arena_len.toNat ∨
      arenaNextOff vs.arena h.arena_len.toNat p.toNat ∈
        arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (htail : FwdArenaTail h0 vs0 vs)
    (hpairs : CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
      vs.scratch_buf ncand.toNat)
    (hstk : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0
      (((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k))
    (hmsz_cv : msz.toNat ≤ h.cur_vars.toNat)
    (hmk_ok : FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k lm_k)
    (hsem_ok : sat = false → taut = false → ovf = false →
      FsRedSem F_cur vs.arena tmp_k p.toNat sz.toNat msz.toNat)
    (hmk : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs
      (((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k) ⋆ R) mk)
    (hJp : ∀ (h' : FullHdr) (vs' : ArrVals) (np' ncand' ticks' : Val i64) (m' : Mem 64),
      h'.CfgEq h → h'.arena_len = h.arena_len → p.toNat < np'.toNat →
      np'.toNat ≤ h'.arena_len.toNat →
      (np'.toNat = h'.arena_len.toNat ∨
        np'.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) →
      ncand'.toNat ≤ maxCand.toNat → ticks'.toNat ≤ tl.toNat →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
        vs'.scratch_buf ncand'.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' →
      Jp (np', ncand', ticks', ()) m')
    (hQ : ∀ r h' vs' m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fs_pass1_post_expr hp h.arena h.lit_mark h.tmp_lits h.scratch_buf maxCand np ncand
      (ticks + 1) p hdr sz sat taut c_mch ovf msz Jp) mk := by
  have hJc1 : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h'.CfgEq h → h'.arena_len = h.arena_len →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
        vs'.scratch_buf ncand.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' →
      Jp (np, ncand, ticks + 1, ()) m' := fun h' vs' m' hcfg' hal' hst' htail' hlm' hpairs' hm' =>
    hJp h' vs' np ncand (ticks + 1) m' hcfg' hal'
      (by rw [hnp_n]; exact hnp_bds.1) (by rw [hal', hnp_n]; exact hnp_bds.2)
      (by rw [hal', hnp_n]; exact hnp_mem) hnc_le (by rw [htk1]; omega) hst' htail' hlm'
      hpairs' hm'
  have hmx := hst.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hac := hst.core.bounds.arena_cap_lt; unfold dimacsBound at hac
  have hsc := hst.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
    hst.arr_lens .scratch_buf (by decide)
  have hwf := hst.core.witness.arena.refs_wf p.toNat hp_ref
  have har_le := hst.core.bounds.arena_len_le
  have hcv_le := hst.core.bounds.cur_vars_le
  let vsk := ((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k
  have har_k : vsk.arena = vs.arena := rfl
  have hsc_k : vsk.scratch_buf = vs.scratch_buf := rfl
  have hp_ref_k : p.toNat ∈ arenaClauseRefs vsk.arena h.arena_len.toNat := hp_ref
  have hp_arr_k : p.toNat < vsk.arena.length := by rw [har_k]; omega
  unfold fs_pass1_post_expr
  refine fs_clear_lm_wp Γ hstk hmk hmsz_cv hmk_ok fun lm' mc hstc hclrc hmc => by
    let vsc := vsk.set .lit_mark lm'
    have hp_ref_c : p.toNat ∈ arenaClauseRefs vsc.arena h.arena_len.toNat := hp_ref
    have hp_arr_c : p.toNat < vsc.arena.length := hp_arr_k
    have hsc_c : vsc.scratch_buf = vs.scratch_buf := rfl
    have har_c : vsc.arena = vs.arena := rfl
    have hhdr_c : vsc.arena[p.toNat]'hp_arr_c = hdr := hhdr_eq (by rw [← har_c]; exact hp_arr_c)
    refine wp_join0 (fun m' => m' = mc ∧ (sat = true ∨ taut = true)) ?_ ?_
    · rintro _ m' ⟨hm', _⟩
      subst m'; rw [Blocks.get_here]; dsimp only
      refine fs_markGarb_wp hstc hp_ref_c hp_arr_c hhdr_c hmc
        fun h_d m_d hcfg_d hal_d hst_d hm_d => ?_
      have hmv_d : h_d.max_vars = h.max_vars := (congrArg FullHdrCfg.max_vars hcfg_d).symm
      have htailm := fs_arenaTail_markGarb htail hst.hdr.arena_len hstc.core.witness.arena
        hp_ref_c hp_arr_c
      exact hJc1 h_d _ m_d hcfg_d hal_d hst_d htailm (hmv_d ▸ hclrc) hpairs hm_d
    · intro Jst hJst
      c0_hfast_nogrp_nobound
      · exact hJst mc ⟨rfl, Or.inl (by assumption)⟩
      · exact hJst mc ⟨rfl, Or.inr (by assumption)⟩
      · exact hJc1 h vsc mc rfl rfl hstc htail hclrc hpairs hmc
      · have hsat_f : sat = false := by assumption
        have htaut_f : taut = false := by assumption
        have hovf_f : ovf = false := by assumption
        have hmsz0 : msz.toNat = 0 := by have h0b : msz = 0 := (by assumption); rw [h0b]; rfl
        have hsem0 : FsRedSem F_cur vs.arena tmp_k p.toNat sz.toNat 0 := by
          rw [← hmsz0]; exact hsem_ok hsat_f htaut_f hovf_f
        have hu_cur : (cnfOfClauses F_cur).Unsat :=
          fs_msz0_unsat (har_c ▸ har_len) hstc.core hp_ref_c hng_p hsz_eq hsem0
        refine wp_st_hdr64 (off := 1024) (by decide) (FullHdr.set_inconsistent_toBytes h _)
          (by fperm hmc) fun m1 hm1 => ?_; c0_hfast_nogrp_nobound
        let hinc := h.set_inconsistent 1#64
        have hsti := fs_coreState_set_inc hstc hu_cur 1#64
        refine hQ 20#64 hinc vsc m1 hsti htail hclrc (Or.inr rfl)
          (fun _ => hstc.core.witness.ext_sound.2 hu_cur) ?_
        rw [← ArrSet.congr_hdr (show h.CfgEq hinc from rfl)]
        dsimp only [hinc, Arg.val] at hm1 ⊢; fperm hm1
      · have hsat_f : sat = false := by assumption
        have htaut_f : taut = false := by assumption
        have hovf_f : ovf = false := by assumption
        have hmsz1 : msz.toNat = 1 := by have h1b : msz = 1 := (by assumption); rw [h1b]; rfl
        have h0_tmp : 0 < vsc.tmp_lits.length := by
          have : 0 < msz.toNat := by rw [hmsz1]; decide
          change 0 < tmp_k.length
          rw [show tmp_k.length = h.max_vars.toNat from hstc.arr_lens .tmp_lits (by decide)]
          omega
        have h0_k : 0 < tmp_k.length := h0_tmp
        let u0 := vsc.tmp_lits[0]'h0_tmp
        have hu0_def : u0 = tmp_k[0]'h0_k := rfl
        have hu0_lt : u0.toNat < 2 * h.cur_vars.toNat := by
          have h_lt := hmk_ok.1 0 (by omega)
          rw [List.getElem?_eq_getElem h0_k, Option.getD_some] at h_lt; rwa [hu0_def]
        have hsem1 : FsRedSem F_cur vs.arena tmp_k p.toNat sz.toNat 1 := by
          rw [← hmsz1]; exact hsem_ok hsat_f htaut_f hovf_f
        have hent_u : (cnfOfClauses F_cur).EntailsClause (cnfClause [u0.toNat]) := by
          have h1 := fs_msz1_entails (har_c ▸ har_len) hstc.core hp_ref_c hng_p hsz_eq hsem1
          rw [List.getElem?_eq_getElem h0_k, Option.getD_some] at h1; rwa [hu0_def]
        refine fs_markGarb_wp hstc hp_ref_c hp_arr_c hhdr_c hmc
          fun h_d m_d hcfg_d hal_d hst_d hm_d => ?_
        let vsm := vsc.set .arena
          (vsc.arena.set p.toNat ((vsc.arena[p.toNat]'hp_arr_c) ||| 0x00080000#32))
        have htmp_d_ptr : h.tmp_lits = h_d.tmp_lits := congrArg FullHdrCfg.tmp_lits hcfg_d
        have hm_d_tmp : (array (t := i32) h_d.tmp_lits vsc.tmp_lits ⋆
            (Eq (h_d.At hp) ⋆ ArrSet h_d (congFwdSubsumeArrs.filter (· ∉ [.tmp_lits])) vsm ⋆
              R)) m_d := by
          have hc := ArrSet.carve (h := h_d) (as := congFwdSubsumeArrs) (vs := vsm)
            [.tmp_lits] (by decide) congFwdSubsumeArrs_nodup (by decide)
          have h1 := hm_d; rw [hc] at h1
          have ht : vsm.tmp_lits = vsc.tmp_lits := rfl
          simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, ht] at h1; fperm h1
        rw [htmp_d_ptr]
        c0_hfast_nogrp_nobound
        refine wp_ld32 hm_d_tmp (by decide) h0_tmp ?_
        clear hm_d_tmp
        refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hAddUnit
        refine ⟨F0, F_cur, h_d, vsm,
          ArrSet h_d (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vsm ⋆ R,
          cg_assignUnitOk_of_core hst_d.core.bounds
            (fun a ha => hst_d.arr_lens a (assignUnitArrs_sub_fwdSubsume ha))
            hst_d.core.witness,
          fun _ => hent_u, ?_, ?_⟩
        · rw [show (Eq (h_d.At hp) ⋆ ArrSet h_d assignUnitArrs vsm ⋆
              (ArrSet h_d (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vsm ⋆ R)) =
              (Eq (h_d.At hp) ⋆ ArrSet h_d congFwdSubsumeArrs vsm ⋆ R) by
            rw [fs_carve_assignUnit]; fperm]
          exact hm_d
        intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs1 m1 _h1
          hpost1 hm1
        let h1 := assignUnitHdr h_d te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
        have hst1 := cg_coreState_of_assignUnit hst_d hpost1
        have htail1 : FwdArenaTail h0 vs0 vs1 := fun idx hidx => by
          have har1 : vs1.arena = vsm.arena := hpost1.unowned_eq .arena (by decide)
          rw [har1]
          exact fs_arenaTail_markGarb htail hst.hdr.arena_len hstc.core.witness.arena
            hp_ref_c hp_arr_c idx hidx
        have hlm1' : CongLitMarksClear h1.max_vars.toNat vs1.lit_mark := by
          have hne_lm : vs1.lit_mark = vsm.lit_mark := hpost1.unowned_eq .lit_mark (by decide)
          have hmv_d : h_d.max_vars = h.max_vars := (congrArg FullHdrCfg.max_vars hcfg_d).symm
          change CongLitMarksClear h_d.max_vars.toNat vs1.lit_mark
          rw [hne_lm, hmv_d]; exact hclrc
        have hm1_pack : (Eq (h1.At hp) ⋆ ArrSet h1 congFwdSubsumeArrs vs1 ⋆ R) m1 := by
          have hrest : ArrSet h_d (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vsm =
              ArrSet h1 (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vs1 := by
            have hc1 : ArrSet h_d (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vsm =
                ArrSet h_d (congFwdSubsumeArrs.filter (· ∉ assignUnitArrs)) vs1 :=
              ArrSet.congr_vals fun a ha => by
                have hf := (List.mem_filter.mp ha).2
                simp only [decide_eq_true_eq] at hf
                exact (hpost1.unowned_eq a hf).symm
            exact hc1.trans (ArrSet.congr_hdr rfl)
          rw [fs_carve_assignUnit, ← hrest]; fperm hm1
        c0_hfast_nogrp_nobound
        · have hsc_u1 : vs1.scratch_buf = vsm.scratch_buf :=
            hpost1.unowned_eq .scratch_buf (by decide)
          have hsc_m : vsm.scratch_buf = vs.scratch_buf := rfl
          exact hJc1 h1 vs1 m1 hcfg_d hal_d hst1 htail1 hlm1'
            (by rw [hsc_u1, hsc_m]; exact hpairs) hm1_pack
        · have hu0 := (hpost1.on_false_lt (by
            change u0.toNat < 2 * h_d.cur_vars.toNat
            rw [hst_d.hdr.cur_vars, hst.hdr.cur_vars.symm]; exact hu0_lt) (by assumption)).1
          exact hQ 20#64 h1 vs1 m1 hst1 htail1 hlm1' (Or.inr rfl) (fun _ => hu0) hm1_pack
      · refine wp_join_group (ts := [i64])
          (fun (nc', ()) mj => ∃ vsj, nc'.toNat ≤ maxCand.toNat ∧
            CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vsj ∧
            FwdArenaTail h0 vs0 vsj ∧
            CongLitMarksClear h.max_vars.toNat vsj.lit_mark ∧
            CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
              vsj.scratch_buf nc'.toNat ∧
            (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsj ⋆ R) mj) ?_ ?_
        · rintro _ ⟨nc', ⟨⟩⟩ mj ⟨vsj, hncj, hstj, htailj, hlmj, hpairsj, hmj⟩
          rw [Blocks.get_here]; c0_hfast_nogrp_nobound
          exact hJp h vsj np nc' (ticks + 1) mj rfl rfl
            (by rw [hnp_n]; exact hnp_bds.1) (by rw [hnp_n]; exact hnp_bds.2)
            (by rw [hnp_n]; exact hnp_mem) hncj (by rw [htk1]; omega)
            hstj htailj hlmj hpairsj hmj
        · intro Jnc hJnc
          c0_hfast_nogrp_nobound
          · have hnc_lt : ncand.toNat < maxCand.toNat := by assumption
            have hnc1 : (ncand + 1).toNat = ncand.toNat + 1 := by
              rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hnc2_s : (ncand <<< BitVec.signExtend 64 1#32).toNat = 2 * ncand.toNat := by
              rw [show (ncand <<< BitVec.signExtend 64 1#32) = ncand <<< (1 : Nat) from rfl,
                BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
                Nat.mod_eq_of_lt (by omega)]
            have hnc21_s : (ncand <<< BitVec.signExtend 64 1#32 + 1#64).toNat =
                2 * ncand.toNat + 1 := by
              rw [BitVec.toNat_add, hnc2_s, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hm_sc_c : (array (t := i32) h.scratch_buf vsc.scratch_buf ⋆
                (Eq (h.At hp) ⋆ ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf])) vsc ⋆
                  R)) mc := by rw [fs_carve_scr] at hmc; fperm hmc
            clear hmc
            refine wp_st32 hm_sc_c hnc2_s (by rw [hsc_c, hscr_len]; omega) fun m1 hm1 => ?_
            c0_hfast_nogrp_nobound
            refine wp_st32 hm1 hnc21_s (by rw [List.length_set, hsc_c, hscr_len]; omega)
              fun m2 hm2 => ?_; c0_hfast_nogrp_nobound
            let scr_n := (vsc.scratch_buf.set (2 * ncand.toNat) msz).set
              (2 * ncand.toNat + 1) (p.setWidth 32)
            let vsn := vsc.set .scratch_buf scr_n
            have hstn := fs_coreState_set_arr hstc (a := .scratch_buf) (xs := scr_n) (by decide)
              (by unfold expectedArrLen; dsimp only [scr_n]
                  exact List.length_set.trans (List.length_set.trans (hsc_c ▸ hscr_len)))
            have hpairs' := fs_congPairsOk_push hpairs (key := msz) (cr := p.setWidth 32)
              (by omega) (by rw [hp_32n]; exact hp_ref0)
            refine hJnc (ncand + 1, ()) m2 ⟨vsn, by rw [hnc1]; omega, hstn, htail, hclrc,
              by rw [hnc1]; exact hpairs', ?_⟩
            rw [fs_carve_scr h vsn]
            have hrest : ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf])) vsn =
                ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf])) vsc := by arr_congr
            rw [hrest]; dsimp only [vsn, scr_n, Arg.val] at hm2 ⊢; fperm hm2
          · exact hJnc (ncand, ()) mc ⟨vsc, hnc_le, hstc, htail, hclrc, hpairs, hmc⟩
      · exact hJc1 h vsc mc rfl rfl hstc htail hclrc hpairs hmc

private theorem fs_pass1_step_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mp : Mem 64} {hp : BitVec 64}
    {tl maxCand p np ncand ticks : Val i64} {hdr sz : Val i32}
    {Jp : Cont [i64, i64, i64]}
    (hmaxc_eq : maxCand.toNat = h.scratch_cap.toNat / 2)
    (hnc_le : ncand.toNat ≤ maxCand.toNat)
    (htk1 : (ticks + 1).toNat = ticks.toNat + 1) (htk_lt : ticks.toNat < tl.toNat)
    (hp_32n : (p.setWidth 32).toNat = p.toNat)
    (hp_ref0 : p.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hp_ref : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hsz_eq : arenaClauseSize vs.arena p.toNat = sz.toNat)
    (hnp_n : np.toNat = arenaNextOff vs.arena h.arena_len.toNat p.toNat)
    (hnp_bds : p.toNat < arenaNextOff vs.arena h.arena_len.toNat p.toNat ∧
      arenaNextOff vs.arena h.arena_len.toNat p.toNat ≤ h.arena_len.toNat)
    (hnp_mem : arenaNextOff vs.arena h.arena_len.toNat p.toNat = h.arena_len.toNat ∨
      arenaNextOff vs.arena h.arena_len.toNat p.toNat ∈
        arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (htail : FwdArenaTail h0 vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hpairs : CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
      vs.scratch_buf ncand.toNat)
    (hhdr_eq : ∀ hp_arr : p.toNat < vs.arena.length, vs.arena[p.toNat]'hp_arr = hdr)
    (hmp : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) mp)
    (hJp : ∀ (h' : FullHdr) (vs' : ArrVals) (np' ncand' ticks' : Val i64) (m' : Mem 64),
      h'.CfgEq h → h'.arena_len = h.arena_len → p.toNat < np'.toNat →
      np'.toNat ≤ h'.arena_len.toNat →
      (np'.toNat = h'.arena_len.toNat ∨
        np'.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) →
      ncand'.toNat ≤ maxCand.toNat → ticks'.toNat ≤ tl.toNat →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
        vs'.scratch_buf ncand'.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' →
      Jp (np', ncand', ticks', ()) m')
    (hQ : ∀ r h' vs' m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fs_pass1_step_expr hp h.cur_vars h.repr h.min_clr h.arena h.values h.lit_mark
      h.tmp_lits h.scratch_buf maxCand p np ncand (ticks + 1#64) hdr sz Jp) mp := by
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have hwf := hst.core.witness.arena.refs_wf p.toNat hp_ref
  have har_le := hst.core.bounds.arena_len_le
  unfold fs_pass1_step_expr
  c0_hfast_nogrp_nobound
  · exact hJp h vs np ncand (ticks + 1) mp rfl rfl (by rw [hnp_n]; exact hnp_bds.1)
      (by rw [hnp_n]; exact hnp_bds.2) (by rw [hnp_n]; exact hnp_mem) hnc_le
      (by rw [htk1]; omega) hst htail hlm hpairs hmp
  · exact hJp h vs np ncand (ticks + 1) mp rfl rfl (by rw [hnp_n]; exact hnp_bds.1)
      (by rw [hnp_n]; exact hnp_bds.2) (by rw [hnp_n]; exact hnp_mem) hnc_le
      (by rw [htk1]; omega) hst htail hlm hpairs hmp
  · have hgarb0 : (hdr &&& 524288#32) = 0#32 := by assumption
    have hng_p : arenaClauseGarb vs.arena p.toNat = false := by
      unfold arenaClauseGarb arenaHdr
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hhdr_eq (by omega)]
      exact fs_garb_false_of_and hgarb0
    refine wp_join_group (ts := [.bool, .bool, .bool, .bool, i32, i32])
      (fun (sat, taut, _c_mch, ovf, msz, _k, ()) mk => ∃ repr_k tmp_k lm_k,
        let vsk := ((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k
        CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vsk ∧
        msz.toNat ≤ h.cur_vars.toNat ∧
        FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k lm_k ∧
        (sat = false → taut = false → ovf = false →
          FsRedSem F_cur vs.arena tmp_k p.toNat sz.toNat msz.toNat) ∧
        (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsk ⋆ R) mk) ?_ ?_
    · rintro _ ⟨sat, taut, c_mch, ovf, msz, _k, ⟨⟩⟩ mk
        ⟨repr_k, tmp_k, lm_k, hstk, hmsz_cv, hmk_ok, hsem_ok, hmk⟩
      rw [Blocks.get_here]; dsimp only
      exact fs_pass1_post_wp Γ hAddUnit hmaxc_eq hnc_le htk1 htk_lt hp_32n
        hp_ref0 hp_ref hng_p hsz_eq (fun _ => hhdr_eq _) hnp_n hnp_bds hnp_mem hst htail
        hpairs hstk hmsz_cv hmk_ok hsem_ok hmk hJp hQ
    · intro Jk1 hJk1
      exact fs_pass1_k_wp Γ hFind hst hlm hp_ref hng_p hsz_eq hmp
        fun sat taut c_mch ovf msz k_r mk h => hJk1 (sat, taut, c_mch, ovf, msz, k_r, ()) mk h

private theorem fs_pass1_body_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mp : Mem 64} {hp : BitVec 64}
    {tl maxCand lastIrred p ncand ticks : Val i64}
    {Jp : Cont [i64, i64, i64]} {JpEx : Cont []}
    (hmaxc_eq : maxCand.toNat = h.scratch_cap.toNat / 2)
    (hnc_le : ncand.toNat ≤ maxCand.toNat)
    (_hp_le : p.toNat ≤ h.arena_len.toNat)
    (hp_mem : p.toNat = h.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (_htk_le : ticks.toNat ≤ tl.toNat) (htl_le : tl.toNat ≤ 0x7FFFFFFFFFFFFFFF)
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (htail : FwdArenaTail h0 vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hpairs : CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
      vs.scratch_buf ncand.toNat)
    (hmp : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) mp)
    (hJp : ∀ (h' : FullHdr) (vs' : ArrVals) (np' ncand' ticks' : Val i64) (m' : Mem 64),
      h'.CfgEq h → h'.arena_len = h.arena_len → p.toNat < np'.toNat →
      np'.toNat ≤ h'.arena_len.toNat →
      (np'.toNat = h'.arena_len.toNat ∨
        np'.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) →
      ncand'.toNat ≤ maxCand.toNat → ticks'.toNat ≤ tl.toNat →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
        vs'.scratch_buf ncand'.toNat →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' →
      Jp (np', ncand', ticks', ()) m')
    (hJpEx : JpEx () mp)
    (hQ : ∀ r h' vs' m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fs_pass1_body_expr hp h.cur_vars tl h.repr h.min_clr h.arena h.values h.lit_mark
      h.tmp_lits h.scratch_buf maxCand lastIrred p ncand ticks Jp JpEx) mp := by
  have hmx := hst.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hhm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) mp := hmp
  have hac := hst.core.bounds.arena_cap_lt; have hsc := hst.core.caps.scratch_cap_lt
  unfold dimacsBound at hac hsc
  have hcv_le := hst.core.bounds.cur_vars_le; have har_le := hst.core.bounds.arena_len_le
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
    hst.arr_lens .scratch_buf (by decide)
  have htmp_len : vs.tmp_lits.length = h.max_vars.toNat := hst.arr_lens .tmp_lits (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hst.arr_lens .lit_mark (by decide)
  clear hhm; unfold fs_pass1_body_expr; c0_hfast_nogrp_nobound
  · refine wp_ld_hdr64 (off := 48) (by decide) (FullHdr.slice_arena_len h) (by fperm hmp) ?_
    c0_hfast_nogrp_nobound
    · refine wp_ld_hdr64 (off := 1024) (by decide) (FullHdr.slice_inconsistent h) (by fperm hmp) ?_
      c0_hfast_nogrp_nobound
      · have hp_lt : p.toNat < h.arena_len.toNat := by assumption
        have htk_lt : ticks.toNat < tl.toNat := by assumption
        have htk1 : (ticks + 1).toNat = ticks.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hp_ref0 : p.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat :=
          hp_mem.resolve_left (by omega)
        have hp_ref : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
          hst.arena_refs.symm ▸ hp_ref0
        have hwf := hst.core.witness.arena.refs_wf p.toNat hp_ref
        have hp_32n : (p.setWidth 32).toNat = p.toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        have hp2_eq : (p + 2#64).toNat = p.toNat + 2 := by
          rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hm_ar : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
            (ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena])) vs ⋆ R)) mp := by
          rw [fs_carve_arena] at hmp; fperm hmp
        refine wp_ld32 (by fperm hm_ar) rfl (by have := hwf.1; omega) ?_; c0_hfast_nogrp_nobound
        refine wp_ld32 (by fperm hm_ar) hp2_eq (by have := hwf.1; omega) ?_; c0_hfast_nogrp_nobound
        refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hNext
        refine ⟨h, vs.arena, _, ⟨har_le, har_len, by omega⟩, hm_ar, ?_⟩; c0_hfast_nogrp_nobound
        let np_nat := arenaNextOff vs.arena h.arena_len.toNat p.toNat
        have hnp_bds : p.toNat < np_nat ∧ np_nat ≤ h.arena_len.toNat :=
          ⟨by have := hwf.2.1; have := hwf.2.2.1; omega, hwf.2.2.2.1⟩
        let np32 := BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat (p.setWidth 32).toNat)
        let np := np32.setWidth 64
        have hnp_n : np.toNat = np_nat := by
          dsimp only [np, np32, np_nat]
          rw [hp_32n, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hnp_mem : np_nat = h.arena_len.toNat ∨
            np_nat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat :=
          (cg_arenaClauseRefs_next_or_end hst.core.witness.arena hp_ref).elim
            Or.inl fun h2 => Or.inr (hst.arena_refs ▸ h2)
        let sz := vs.arena[p.toNat + 2]'(by have := hwf.1; omega)
        have hsz_eq : arenaClauseSize vs.arena p.toNat = sz.toNat := by
          unfold arenaClauseSize
          rw [List.getElem?_eq_getElem (by have := hwf.1; omega), Option.getD_some]
        exact fs_pass1_step_wp Γ hAddUnit hFind hmaxc_eq hnc_le htk1 htk_lt hp_32n
          hp_ref0 hp_ref hsz_eq hnp_n hnp_bds hnp_mem hst htail hlm hpairs
          (fun _ => rfl) hmp hJp hQ
      · exact hJpEx
    · exact hJpEx
    · exact hJpEx
  · exact hJpEx

/-! ## 1b. Pre-pass Watch-Slot Fixup (`fs_swap_slot_wp`, `fs_prepass_wp`) -/

private theorem fs_carve_ar_vals (h : FullHdr) (vs : ArrVals) :
    ArrSet h congFwdSubsumeArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆
        ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.arena, .values])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congFwdSubsumeArrs) (vs := vs)
    [.arena, .values] (by decide) congFwdSubsumeArrs_nodup (by decide)
  rw [h1]; simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]

private noncomputable def fs_swap_slot_expr {V : Ty → Type} {L : List Ty → Type}
    (pArena pVals sp nlits : V i64) (ssz : V i32) (slot : Nat)
    (k : Expr V L [i64]) : Expr V L [i64] :=
  let sgn0 (op : CmpOp) (v : V i8) (kf : V .bool → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z8 =>
    .let_ ⟨.sext 8 32, (.var v, ())⟩ fun v32 =>
    .let_ ⟨.sext 8 32, (.var z8.1, ())⟩ fun z32 =>
    .let_ ⟨.cmp op i32 .bool rfl, (.var v32.1, (.var z32.1, ()))⟩ fun c => kf c.1
  .let_ ⟨.add i64, (.var sp, (.imm (BitVec.ofNat 64 (3 + slot)), ()))⟩ fun p1 =>
  .let_ ⟨.mul i64, (.var p1.1, (.imm 4, ()))⟩ fun p2 =>
  .let_ ⟨.add i64, (.var pArena, (.var p2.1, ()))⟩ fun p3 =>
  .load i32 (.var p3.1) fun a =>
  .group (sig := [[]]) (fun _Jd => .cons (fun _ => k) .nil) fun Jd =>
  .let_ ⟨.zext 32 64, (.var a, ())⟩ fun az =>
  .let_ ⟨.cmp .ult i64 .bool rfl, (.var az.1, (.var nlits, ()))⟩ fun c1 =>
  .jnz (.var c1.1)
    (.let_ ⟨.zext 32 64, (.var a, ())⟩ fun az2 =>
     .let_ ⟨.add i64, (.var pVals, (.var az2.1, ()))⟩ fun pv =>
     .load i8 (.var pv.1) fun va =>
     sgn0 .slt va fun c2 =>
     .jnz (.var c2)
       (.group (sig := [[i32]]) (fun _Jb => .cons (fun _ => .jump Jd.1 ()) .nil) fun Jb =>
        .group (sig := [[i32]]) (fun Jsk => .cons (fun sk =>
          .let_ ⟨.cmp .ult i32 .bool rfl, (.var sk.1, (.var ssz, ()))⟩ fun c3 =>
          .jnz (.var c3.1)
            (.let_ ⟨.add i64, (.var sp, (.imm 3, ()))⟩ fun q1 =>
             .let_ ⟨.zext 32 64, (.var sk.1, ())⟩ fun q2 =>
             .let_ ⟨.add i64, (.var q1.1, (.var q2.1, ()))⟩ fun q3 =>
             .let_ ⟨.mul i64, (.var q3.1, (.imm 4, ()))⟩ fun q4 =>
             .let_ ⟨.add i64, (.var pArena, (.var q4.1, ()))⟩ fun q5 =>
             .load i32 (.var q5.1) fun sl =>
             .group (sig := [[]]) (fun _Jc => .cons (fun _ =>
               .let_ ⟨.add i32, (.var sk.1, (.imm 1, ()))⟩ fun sk1 =>
               .jump Jsk.1 (.var sk1.1, ())) .nil) fun Jc =>
             .let_ ⟨.zext 32 64, (.var sl, ())⟩ fun slz =>
             .let_ ⟨.cmp .ult i64 .bool rfl, (.var slz.1, (.var nlits, ()))⟩ fun c4 =>
             .jnz (.var c4.1)
               (.let_ ⟨.zext 32 64, (.var sl, ())⟩ fun slz2 =>
                .let_ ⟨.add i64, (.var pVals, (.var slz2.1, ()))⟩ fun pv2 =>
                .load i8 (.var pv2.1) fun vsl =>
                sgn0 .sge vsl fun c5 =>
                .jnz (.var c5)
                  (.let_ ⟨.add i64, (.var sp, (.imm (BitVec.ofNat 64 (3 + slot)), ()))⟩ fun s1 =>
                   .let_ ⟨.mul i64, (.var s1.1, (.imm 4, ()))⟩ fun s2 =>
                   .let_ ⟨.add i64, (.var pArena, (.var s2.1, ()))⟩ fun s3 =>
                   .store (t := i32) (.var sl) (.var s3.1)
                     (.let_ ⟨.add i64, (.var sp, (.imm 3, ()))⟩ fun t1 =>
                      .let_ ⟨.zext 32 64, (.var sk.1, ())⟩ fun t2 =>
                      .let_ ⟨.add i64, (.var t1.1, (.var t2.1, ()))⟩ fun t3 =>
                      .let_ ⟨.mul i64, (.var t3.1, (.imm 4, ()))⟩ fun t4 =>
                      .let_ ⟨.add i64, (.var pArena, (.var t4.1, ()))⟩ fun t5 =>
                      .store (t := i32) (.var a) (.var t5.1) (.jump Jb.1 (.var sk.1, ()))))
                  (.jump Jc.1 ()))
               (.jump Jc.1 ()))
            (.jump Jb.1 (.var sk.1, ()))) .nil)
          fun Jsk => .jump Jsk.1 (.imm (BitVec.ofNat 32 (1 + slot)), ()))
       (.jump Jd.1 ()))
    (.jump Jd.1 ())

private theorem fs_swap_slot_wp (Γ : Env) {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {hp sp nlits : Val i64} {ssz : Val i32} {slot : Nat}
    {k : Expr Val Cont [i64]}
    (hslot : slot < 2)
    (hnlits : nlits.toNat = 2 * h0.cur_vars.toNat)
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h0 vs0 vs)
    (htail : FwdArenaTail h0 vs0 vs)
    (hsp_ref : sp.toNat ∈ arenaClauseRefs vs.arena h0.arena_len.toNat)
    (hsz_eq : arenaClauseSize vs.arena sp.toNat = ssz.toNat)
    (hsz_ge : 3 ≤ ssz.toNat)
    (hm : (Eq (h0.At hp) ⋆ ArrSet h0 congFwdSubsumeArrs vs ⋆ R) m)
    (hk : ∀ vs' m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h0 vs0 vs' →
      FwdArenaTail h0 vs0 vs' → (∀ b, b ≠ .arena → vs' b = vs b) →
      arenaClauseSize vs'.arena sp.toNat = ssz.toNat →
      (Eq (h0.At hp) ⋆ ArrSet h0 congFwdSubsumeArrs vs' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (fs_swap_slot_expr h0.arena h0.values sp nlits ssz slot k) m := by
  have hwf := hst.core.witness.arena.refs_wf sp.toNat hsp_ref
  have hmx := hst.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hac := hst.core.bounds.arena_cap_lt; unfold dimacsBound at hac
  have hcv_le := hst.core.bounds.cur_vars_le
  have har_le := hst.core.bounds.arena_len_le
  have har_len : vs.arena.length = h0.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have hvl_len : vs.values.length = 2 * h0.max_vars.toNat := hst.arr_lens .values (by decide)
  have hpa : sp.toNat + 3 + slot < vs.arena.length := by omega
  have hslot_off : (sp + BitVec.ofNat 64 (3 + slot)).toNat = sp.toNat + 3 + slot := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hnoop_mem := hm
  rw [fs_carve_ar_vals] at hm
  let R' := ArrSet h0 (congFwdSubsumeArrs.filter (· ∉ [.arena, .values])) vs ⋆ R
  have hm' : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs.arena ⋆
      array (t := i8) h0.values vs.values ⋆ R') m := by dsimp only [R']; fperm hm
  have packMem : ∀ (ar' : List (BitVec 32)) (m' : Mem 64),
      (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar' ⋆
        array (t := i8) h0.values vs.values ⋆ R') m' →
      (Eq (h0.At hp) ⋆ ArrSet h0 congFwdSubsumeArrs (vs.set .arena ar') ⋆ R) m' := by
    intro ar' m' hm1
    have hrest : ArrSet h0 (congFwdSubsumeArrs.filter (· ∉ [.arena, .values]))
        (vs.set .arena ar') =
        ArrSet h0 (congFwdSubsumeArrs.filter (· ∉ [.arena, .values])) vs := by arr_congr
    rw [fs_carve_ar_vals, hrest]
    have h1 : (vs.set .arena ar').arena = ar' := rfl
    have h2 : (vs.set .arena ar').values = vs.values := rfl
    rw [h1, h2]; dsimp only [R'] at hm1; fperm hm1
  clear hm; clear_value R'
  unfold fs_swap_slot_expr
  c0_hfast_nogrp_nobound
  refine wp_ld32 (by fperm hm') hslot_off hpa ?_
  let a := vs.arena[sp.toNat + 3 + slot]'hpa
  refine wp_join0
    (fun md => ∃ vs', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h0 vs0 vs' ∧
      FwdArenaTail h0 vs0 vs' ∧ (∀ b, b ≠ .arena → vs' b = vs b) ∧
      arenaClauseSize vs'.arena sp.toNat = ssz.toNat ∧
      (Eq (h0.At hp) ⋆ ArrSet h0 congFwdSubsumeArrs vs' ⋆ R) md) ?_ ?_
  · rintro _ md ⟨vs', hst', htail', hne', hsz', hmd⟩
    rw [Blocks.get_here]; exact hk vs' md hst' htail' hne' hsz' hmd
  · intro Jd hJd
    have hnoop : Jd () m := hJd m ⟨vs, hst, htail, fun _ _ => rfl, hsz_eq, hnoop_mem⟩
    clear hnoop_mem
    c0_hfast_nogrp_nobound
    · have ha_lt : a.toNat < vs.values.length := by
        have hc : a.toNat % 2 ^ 64 < nlits.toNat := by assumption
        rw [Nat.mod_eq_of_lt (by have := a.isLt; omega), hnlits] at hc; omega
      refine wp_ld8 (by fperm hm') (BitVec.toNat_setWidth_of_le (by omega)) ha_lt ?_
      c0_hfast_nogrp_nobound
      · refine wp_join_group (ts := [i32]) (fun _ mb => Jd () mb) ?_ ?_
        · rintro _ _ mb hmb; rw [Blocks.get_here]; exact hmb
        · intro Jb hJb
          refine wp_loop_inv (ts := [i32])
            (fun (sk, ()) m' => m' = m ∧ sk.toNat ≤ ssz.toNat)
            (fun (sk, ()) _ => ssz.toNat - sk.toNat) ?_ ?_
          · intro _ hJsk
            c0_hfast_nogrp_nobound
            exact hJsk (BitVec.ofNat 32 (1 + slot), ()) m
              ⟨rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩
          · rintro _ ⟨sk, ⟨⟩⟩ m' ⟨hm'_eq, hsk_le⟩ hJsk
            subst m'; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
            · have hsk_lt : sk.toNat < ssz.toNat := by assumption
              have hpb : sp.toNat + 3 + sk.toNat < vs.arena.length := by omega
              have hsk_z : (sk.setWidth 64).toNat = sk.toNat :=
                BitVec.toNat_setWidth_of_le (by omega)
              have hpb_off : (sp + 3#64 + sk.setWidth 64).toNat = sp.toNat + 3 + sk.toNat := by
                rw [BitVec.toNat_add, BitVec.toNat_add, hsk_z,
                  show (3#64 : BitVec 64).toNat = 3 from rfl,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              have hsk1 : (sk + 1).toNat = sk.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              refine wp_ld32 (by fperm hm') hpb_off hpb ?_
              let sl := vs.arena[sp.toNat + 3 + sk.toNat]'hpb
              refine wp_join0 (fun m'' => m'' = m) ?_ ?_
              · rintro _ m'' hm''; subst m''; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
                exact hJsk (sk + 1, ()) m (by dsimp only; rw [hsk1]; omega)
                  ⟨rfl, by rw [hsk1]; omega⟩
              · intro Jc hJc
                c0_hfast_nogrp_nobound
                · have hsl_lt : sl.toNat < vs.values.length := by
                    have hc : sl.toNat % 2 ^ 64 < nlits.toNat := by assumption
                    rw [Nat.mod_eq_of_lt (by have := sl.isLt; omega), hnlits] at hc; omega
                  refine wp_ld8 (by fperm hm') (BitVec.toNat_setWidth_of_le (by omega)) hsl_lt ?_
                  c0_hfast_nogrp_nobound
                  · refine wp_st32 (by fperm hm') hslot_off hpa fun m1 hm1 => ?_
                    c0_hfast_nogrp_nobound
                    refine wp_st32 hm1 hpb_off (by rw [List.length_set]; exact hpb)
                      fun m_sw hm_sw => ?_; c0_hfast_nogrp_nobound
                    obtain ⟨hst', htail'⟩ := fs_coreState_swapLits hst htail hsp_ref hsz_eq
                      (a := slot) (b := sk.toNat) (by omega) hsk_lt hpa hpb
                    let ar' := (vs.arena.set (sp.toNat + 3 + slot) sl).set
                      (sp.toNat + 3 + sk.toNat) a
                    have hsz' : arenaClauseSize ar' sp.toNat = ssz.toNat := by
                      unfold arenaClauseSize; dsimp only [ar']
                      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                      exact hsz_eq
                    have hmar' : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena ar' ⋆
                        array (t := i8) h0.values vs.values ⋆ R') m_sw := by
                      dsimp only [ar', sl, a, Arg.val] at hm_sw ⊢; fperm hm_sw
                    exact hJb (sk, ()) m_sw (hJd m_sw ⟨vs.set .arena ar', hst', htail',
                      fun b hb => ArrVals.get_set_ne vs hb ar', hsz', packMem ar' m_sw hmar'⟩)
                  · exact hJc m rfl
                · exact hJc m rfl
            · exact hJb (sk, ()) m hnoop
      · exact hnoop
    · exact hnoop

private noncomputable def fs_prepass_expr {V : Ty → Type} {L : List Ty → Type}
    (hp pArena pVals nlits : V i64) (k : Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun Jsp => .cons (fun sp =>
    .let_ ⟨.add i64, (.var hp, (.imm 48, ()))⟩ fun p1 =>
    .load i64 (.var p1.1) fun alen =>
    .let_ ⟨.cmp .ult i64, (.var sp.1, (.var alen, ()))⟩ fun c0 =>
    .jnz (.var c0.1)
      (.let_ ⟨.mul i64, (.var sp.1, (.imm 4, ()))⟩ fun p3 =>
       .let_ ⟨.add i64, (.var pArena, (.var p3.1, ()))⟩ fun p4 =>
       .load i32 (.var p4.1) fun shdr =>
       .let_ ⟨.add i64, (.var sp.1, (.imm 2, ()))⟩ fun p5 =>
       .let_ ⟨.mul i64, (.var p5.1, (.imm 4, ()))⟩ fun p6 =>
       .let_ ⟨.add i64, (.var pArena, (.var p6.1, ()))⟩ fun p7 =>
       .load i32 (.var p7.1) fun ssz =>
       .let_ ⟨.trunc 64 32, (.var sp.1, ())⟩ fun p8 =>
       .call "kissat_arena_next" (as := [i64, i32]) (bs := [i32])
         (Arg.var hp, (Arg.var p8.1, ())) fun p9 =>
       .let_ ⟨.zext 32 64, (.var p9.1, ())⟩ fun snp =>
       .group (sig := [[]]) (fun Jn => .cons (fun _ => .jump Jsp.1 (.var snp.1, ())) .nil) fun Jn =>
       .let_ ⟨.and i32, (.var shdr, (.imm 524288, ()))⟩ fun p11 =>
       .let_ ⟨.cmp .eq i32, (.var p11.1, (.imm 0, ()))⟩ fun p12 =>
       .jnz (.var p12.1)
         (.let_ ⟨.cmp .uge i32, (.var ssz, (.imm 3, ()))⟩ fun p13 =>
          .jnz (.var p13.1)
            (fs_swap_slot_expr pArena pVals sp.1 nlits ssz 0
              (fs_swap_slot_expr pArena pVals sp.1 nlits ssz 1 (.jump Jn.1 ())))
            (.jump Jn.1 ()))
         (.jump Jn.1 ()))
      k) .nil) (fun Jsp => .jump Jsp.1 (.imm 0, ()))

private theorem fs_prepass_wp (Γ : Env) (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m2 : Mem 64} {hp nlits : Val i64}
    {k : Expr Val Cont [i64]}
    (hnlits : nlits.toNat = 2 * h0.cur_vars.toNat)
    (hst2 : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h0 vs0 vs2)
    (htail2 : FwdArenaTail h0 vs0 vs2)
    (hlm2 : CongLitMarksClear h0.max_vars.toNat vs2.lit_mark)
    (hm2 : (Eq (h0.At hp) ⋆ ArrSet h0 congFwdSubsumeArrs vs2 ⋆ R) m2)
    (hk : ∀ vs' m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h0 vs0 vs' →
      FwdArenaTail h0 vs0 vs' → CongLitMarksClear h0.max_vars.toNat vs'.lit_mark →
      (Eq (h0.At hp) ⋆ ArrSet h0 congFwdSubsumeArrs vs' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (fs_prepass_expr hp h0.arena h0.values nlits k) m2 := by
  have hac := hst2.core.bounds.arena_cap_lt; unfold dimacsBound at hac
  have har_le := hst2.core.bounds.arena_len_le
  unfold fs_prepass_expr
  have h0_mem : 0 = h0.arena_len.toNat ∨
      0 ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat :=
    (Nat.eq_zero_or_pos h0.arena_len.toNat).elim (fun hz => Or.inl hz.symm) fun hpos =>
      Or.inr (hst2.arena_refs ▸ cg_arenaClauseRefs_zero_mem hst2.core.witness.arena hpos)
  refine wp_loop_inv (ts := [i64])
    (fun (sp, ()) msp => ∃ vs_s,
      sp.toNat ≤ h0.arena_len.toNat ∧
      (sp.toNat = h0.arena_len.toNat ∨
        sp.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) ∧
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h0 vs0 vs_s ∧
      FwdArenaTail h0 vs0 vs_s ∧
      CongLitMarksClear h0.max_vars.toNat vs_s.lit_mark ∧
      (Eq (h0.At hp) ⋆ ArrSet h0 congFwdSubsumeArrs vs_s ⋆ R) msp)
    (fun (sp, ()) _ => h0.arena_len.toNat - sp.toNat) ?_ ?_
  · intro _ hJsp
    c0_hfast_nogrp_nobound
    exact hJsp (0#64, ()) m2 ⟨vs2, Nat.zero_le _, h0_mem, hst2, htail2, hlm2, hm2⟩
  · rintro _ ⟨sp, ⟨⟩⟩ msp ⟨vs_s, hsp_le, hsp_mem, hst_s, htail_s, hlm_s, hm_s⟩ ihsp
    rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_ld_hdr64 (off := 48) (by decide) (FullHdr.slice_arena_len h0) (by fperm hm_s) ?_
    c0_hfast_nogrp_nobound
    · have hsp_lt : sp.toNat < h0.arena_len.toNat := by assumption
      have hsp_ref0 : sp.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat :=
        hsp_mem.elim (fun h => by omega) id
      have hsp_ref : sp.toNat ∈ arenaClauseRefs vs_s.arena h0.arena_len.toNat :=
        hst_s.arena_refs.symm ▸ hsp_ref0
      have hwf := hst_s.core.witness.arena.refs_wf sp.toNat hsp_ref
      have har_len : vs_s.arena.length = h0.arena_cap.toNat := hst_s.arr_lens .arena (by decide)
      have hsp_32n : (sp.setWidth 32).toNat = sp.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      have hsp2_eq : (sp + 2#64).toNat = sp.toNat + 2 := by
        rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hhm : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs_s.arena ⋆
          (ArrSet h0 (congFwdSubsumeArrs.filter (· ∉ [.arena])) vs_s ⋆ R)) msp := by
        rw [fs_carve_arena] at hm_s; fperm hm_s
      refine wp_ld32 (by fperm hhm) rfl (by have := hwf.1; omega) ?_; c0_hfast_nogrp_nobound
      refine wp_ld32 (by fperm hhm) hsp2_eq (by have := hwf.1; omega) ?_; c0_hfast_nogrp_nobound
      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hNext
      refine ⟨h0, vs_s.arena, _, ⟨har_le, har_len, by omega⟩, hhm, ?_⟩
      c0_hfast_nogrp_nobound
      let snp_nat := arenaNextOff vs_s.arena h0.arena_len.toNat sp.toNat
      have hsnp_bds1 : sp.toNat < snp_nat := by have := hwf.2.1; have := hwf.2.2.1; omega
      have hsnp_bds2 : snp_nat ≤ h0.arena_len.toNat := hwf.2.2.2.1
      let snp32 :=
        BitVec.ofNat 32 (arenaNextOff vs_s.arena h0.arena_len.toNat (sp.setWidth 32).toNat)
      let snp := snp32.setWidth 64
      have hsnp_n : snp.toNat = snp_nat := by
        dsimp only [snp, snp32, snp_nat]
        rw [hsp_32n, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hsnp_mem : snp_nat = h0.arena_len.toNat ∨
          snp_nat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat :=
        (cg_arenaClauseRefs_next_or_end hst_s.core.witness.arena hsp_ref).elim
          Or.inl fun h2 => Or.inr (hst_s.arena_refs ▸ h2)
      let ssz := vs_s.arena[sp.toNat + 2]'(by have := hwf.1; omega)
      have hsz_eq : arenaClauseSize vs_s.arena sp.toNat = ssz.toNat := by
        unfold arenaClauseSize
        rw [List.getElem?_eq_getElem (by have := hwf.1; omega), Option.getD_some]
      refine wp_join0
        (fun mn => ∃ vs_n, CongCoreState F0 F_cur congFwdSubsumeArrs h0 h0 vs0 vs_n ∧
          FwdArenaTail h0 vs0 vs_n ∧ CongLitMarksClear h0.max_vars.toNat vs_n.lit_mark ∧
          (Eq (h0.At hp) ⋆ ArrSet h0 congFwdSubsumeArrs vs_n ⋆ R) mn) ?_ ?_
      · rintro _ mn ⟨vs_n, hst_n, htail_n, hlm_n, hmn⟩
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound
        exact ihsp (snp, ()) mn (by dsimp only; rw [hsnp_n]; omega)
          ⟨vs_n, by rw [hsnp_n]; exact hsnp_bds2, by rw [hsnp_n]; exact hsnp_mem,
            hst_n, htail_n, hlm_n, hmn⟩
      · intro Jn hJn
        c0_hfast_nogrp_nobound
        · have hsz_ge : 3 ≤ ssz.toNat := by assumption
          refine fs_swap_slot_wp Γ (slot := 0) (by omega) hnlits hst_s htail_s
            hsp_ref hsz_eq hsz_ge hm_s fun vs_a ma hst_a htail_a hne_a hsz_a hma => ?_
          have hsp_ref_a : sp.toNat ∈ arenaClauseRefs vs_a.arena h0.arena_len.toNat :=
            hst_a.arena_refs.symm ▸ hsp_ref0
          refine fs_swap_slot_wp Γ (slot := 1) (by omega) hnlits hst_a htail_a
            hsp_ref_a hsz_a hsz_ge hma fun vs_b mb hst_b htail_b hne_b _hsz_b hmb => ?_
          have hlm_b : CongLitMarksClear h0.max_vars.toNat vs_b.lit_mark := by
            have hlm_eq : vs_b.lit_mark = vs_s.lit_mark :=
              (hne_b .lit_mark (by decide)).trans (hne_a .lit_mark (by decide))
            rw [hlm_eq]; exact hlm_s
          simpa only [LeanQbe.T.wp_jump] using hJn mb ⟨vs_b, hst_b, htail_b, hlm_b, hmb⟩
        · exact hJn msp ⟨vs_s, hst_s, htail_s, hlm_s, hm_s⟩
        · exact hJn msp ⟨vs_s, hst_s, htail_s, hlm_s, hm_s⟩
    · exact hk vs_s msp hst_s htail_s hlm_s hm_s

/-! ## 1c. Candidate Mergesort Fast-Path (`fs_mergesort_wp`) -/

private abbrev FsTmpPairsOk (P : BitVec 32 → BitVec 32 → Prop) (scr : List (BitVec 32))
    (n st en : Nat) : Prop :=
  ∀ i, st ≤ i → i < en → P (scr[2 * n + 2 * i]?.getD 0#32) (scr[2 * n + 2 * i + 1]?.getD 0#32)

private theorem fs_pairs_cpToTmp {P : BitVec 32 → BitVec 32 → Prop} {scr : List (BitVec 32)}
    {n st o : Nat} (src : Nat) (hcap : 4 * n ≤ scr.length) (hsrc : src < n) (ho : o < n)
    (hp : CongPairsOk P scr n) (ht : FsTmpPairsOk P scr n st o)
    (hs0 : 2 * src < scr.length) (hs1 : 2 * src + 1 < scr.length) :
    let scr' := (scr.set (2 * n + 2 * o) (scr[2 * src]'hs0)).set (2 * n + 2 * o + 1)
      (scr[2 * src + 1]'hs1)
    scr'.length = scr.length ∧ CongPairsOk P scr' n ∧ FsTmpPairsOk P scr' n st (o + 1) := by
  intro scr'
  have hd0 : 2 * n + 2 * o < scr.length := by omega
  have hd1 : 2 * n + 2 * o + 1 < scr.length := by omega
  refine ⟨by simp [scr'], ?_, ?_⟩
  · intro i hi
    dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hp i hi
  · intro i hsi hi
    dsimp only [scr']
    by_cases hio : i = o
    · subst i
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hd0,
        List.getElem?_set_self (by simp; omega)]
      have hsrc_ok := hp src hsrc
      simp only [List.getElem?_eq_getElem hs0, List.getElem?_eq_getElem hs1,
        Option.getD_some] at hsrc_ok ⊢
      exact hsrc_ok
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact ht i hsi (by omega)

private theorem fs_pairs_cpFromTmp {P : BitVec 32 → BitVec 32 → Prop} {scr : List (BitVec 32)}
    {n st en : Nat} (cp : Nat) (_hcap : 4 * n ≤ scr.length) (hen : en ≤ n) (hcp1 : st ≤ cp)
    (hcp2 : cp < en) (hp : CongPairsOk P scr n) (ht : FsTmpPairsOk P scr n st en)
    (hs0 : 2 * n + 2 * cp < scr.length) (hs1 : 2 * n + 2 * cp + 1 < scr.length) :
    let scr' := (scr.set (2 * cp) (scr[2 * n + 2 * cp]'hs0)).set (2 * cp + 1)
      (scr[2 * n + 2 * cp + 1]'hs1)
    scr'.length = scr.length ∧ CongPairsOk P scr' n ∧ FsTmpPairsOk P scr' n st en := by
  intro scr'
  have hd0 : 2 * cp < scr.length := by omega
  have hd1 : 2 * cp + 1 < scr.length := by omega
  refine ⟨by simp [scr'], ?_, ?_⟩
  · intro i hi
    dsimp only [scr']
    by_cases hic : i = cp
    · subst i
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hd0,
        List.getElem?_set_self (by simp; omega)]
      have htok := ht cp hcp1 hcp2
      simp only [List.getElem?_eq_getElem hs0, List.getElem?_eq_getElem hs1,
        Option.getD_some] at htok ⊢
      exact htok
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hp i hi
  · intro i hsi hi
    dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact ht i hsi hi

private noncomputable def fs_shl1_expr {V : Ty → Type} {L : List Ty → Type}
    (x : V i64) (kf : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun s =>
  .let_ ⟨.shl i64, (.var x, (.var s.1, ()))⟩ fun y => kf y.1

private noncomputable def fs_addr0_expr {V : Ty → Type} {L : List Ty → Type}
    (pScr idx : V i64) (kf : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  fs_shl1_expr idx fun a =>
  .let_ ⟨.mul i64, (.var a, (.imm 4, ()))⟩ fun b =>
  .let_ ⟨.add i64, (.var pScr, (.var b.1, ()))⟩ fun c => kf c.1

private noncomputable def fs_addr1_expr {V : Ty → Type} {L : List Ty → Type}
    (pScr idx : V i64) (kf : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  fs_shl1_expr idx fun a =>
  .let_ ⟨.add i64, (.var a, (.imm 1, ()))⟩ fun a1 =>
  .let_ ⟨.mul i64, (.var a1.1, (.imm 4, ()))⟩ fun b =>
  .let_ ⟨.add i64, (.var pScr, (.var b.1, ()))⟩ fun c => kf c.1

private noncomputable def fs_cpToTmp_expr {V : Ty → Type} {L : List Ty → Type}
    (pScr ncand o src : V i64) (kf : Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.add i64, (.var ncand, (.var o, ()))⟩ fun d0 =>
  fs_addr0_expr pScr d0.1 fun da0 => fs_addr0_expr pScr src fun sa0 =>
  .load i32 (.var sa0) fun v0 =>
  .store (t := i32) (.var v0) (.var da0)
    (.let_ ⟨.add i64, (.var ncand, (.var o, ()))⟩ fun d1 =>
     fs_addr1_expr pScr d1.1 fun da1 => fs_addr1_expr pScr src fun sa1 =>
     .load i32 (.var sa1) fun v1 =>
     .store (t := i32) (.var v1) (.var da1) kf)

private noncomputable def fs_cpFromTmp_expr {V : Ty → Type} {L : List Ty → Type}
    (pScr ncand cp : V i64) (kf : Expr V L [i64]) : Expr V L [i64] :=
  fs_addr0_expr pScr cp fun da0 =>
  .let_ ⟨.add i64, (.var ncand, (.var cp, ()))⟩ fun s0 =>
  fs_addr0_expr pScr s0.1 fun sa0 => .load i32 (.var sa0) fun v0 =>
  .store (t := i32) (.var v0) (.var da0)
    (fs_addr1_expr pScr cp fun da1 =>
     .let_ ⟨.add i64, (.var ncand, (.var cp, ()))⟩ fun s1 =>
     fs_addr1_expr pScr s1.1 fun sa1 => .load i32 (.var sa1) fun v1 =>
     .store (t := i32) (.var v1) (.var da1) kf)

private theorem fs_shl1_toNat (x : BitVec 64) (hx : x.toNat < 2 ^ 30) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt (by omega)]

private theorem fs_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem fs_shl1_sext_toNat (x : BitVec 64) (hx : x.toNat < 2 ^ 30) :
    (x <<< BitVec.signExtend 64 1#32).toNat = 2 * x.toNat :=
  fs_shl1_toNat x hx

private theorem fs_cpToTmp_wp (Γ : Env) {P : BitVec 32 → BitVec 32 → Prop}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {pScr ncand o src : Val i64} {st scrLen : Nat} {scr : List (BitVec 32)}
    {kf : Expr Val Cont [i64]}
    (_hscr_lt : scrLen < 2 ^ 28) (hlen : scr.length = scrLen) (hcap : 4 * ncand.toNat ≤ scrLen)
    (hsrc : src.toNat < ncand.toNat) (ho : o.toNat < ncand.toNat)
    (hp : CongPairsOk P scr ncand.toNat) (ht : FsTmpPairsOk P scr ncand.toNat st o.toNat)
    (hm : (array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ scr' m', scr'.length = scrLen → CongPairsOk P scr' ncand.toNat →
      FsTmpPairsOk P scr' ncand.toNat st (o.toNat + 1) →
      (array (t := i32) pScr scr' ⋆ R) m' → wp Γ Q X kf m') :
    wp Γ Q X (fs_cpToTmp_expr pScr ncand o src kf) m := by
  have hno : (ncand + o).toNat = ncand.toNat + o.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hd0 : ((ncand + o) <<< BitVec.signExtend 64 1#32).toNat = 2 * ncand.toNat + 2 * o.toNat := by
    rw [fs_shl1_sext_toNat _ (by omega), hno]; omega
  have hd1 : ((ncand + o) <<< BitVec.signExtend 64 1#32 + 1#64).toNat =
      2 * ncand.toNat + 2 * o.toNat + 1 := by
    rw [BitVec.toNat_add, hd0, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hs0 : (src <<< BitVec.signExtend 64 1#32).toNat = 2 * src.toNat :=
    fs_shl1_sext_toNat _ (by omega)
  have hs1 : (src <<< BitVec.signExtend 64 1#32 + 1#64).toNat = 2 * src.toNat + 1 := by
    rw [BitVec.toNat_add, hs0, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  unfold fs_cpToTmp_expr fs_addr0_expr fs_addr1_expr fs_shl1_expr
  c0_hfast_nogrp_nobound
  refine wp_ld32 hm hs0 (by omega) ?_
  refine wp_st32 hm hd0 (by omega) fun m1 hm1 => ?_; dsimp only [Arg.val] at hm1
  c0_hfast_nogrp_nobound
  refine wp_ld32 hm1 hs1 (by rw [List.length_set]; omega) ?_
  refine wp_st32 hm1 hd1 (by rw [List.length_set]; omega) fun m2 hm2 => ?_
  obtain ⟨hl', hp', ht'⟩ := fs_pairs_cpToTmp src.toNat
    (hlen ▸ hcap) hsrc ho hp ht (by omega) (by omega)
  dsimp only [Arg.val] at hm2
  rw [List.getElem_set_ne (by omega : 2 * ncand.toNat + 2 * o.toNat ≠ 2 * src.toNat + 1)] at hm2
  exact hk _ m2 (hl'.trans hlen) hp' ht' hm2

private theorem fs_cpFromTmp_wp (Γ : Env) {P : BitVec 32 → BitVec 32 → Prop}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {pScr ncand cp : Val i64} {st en scrLen : Nat} {scr : List (BitVec 32)}
    {kf : Expr Val Cont [i64]}
    (_hscr_lt : scrLen < 2 ^ 28) (hlen : scr.length = scrLen) (hcap : 4 * ncand.toNat ≤ scrLen)
    (hen : en ≤ ncand.toNat) (hcp1 : st ≤ cp.toNat) (hcp2 : cp.toNat < en)
    (hp : CongPairsOk P scr ncand.toNat) (ht : FsTmpPairsOk P scr ncand.toNat st en)
    (hm : (array (t := i32) pScr scr ⋆ R) m)
    (hk : ∀ scr' m', scr'.length = scrLen → CongPairsOk P scr' ncand.toNat →
      FsTmpPairsOk P scr' ncand.toNat st en →
      (array (t := i32) pScr scr' ⋆ R) m' → wp Γ Q X kf m') :
    wp Γ Q X (fs_cpFromTmp_expr pScr ncand cp kf) m := by
  have hncp : (ncand + cp).toNat = ncand.toNat + cp.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hs0 : ((ncand + cp) <<< BitVec.signExtend 64 1#32).toNat =
      2 * ncand.toNat + 2 * cp.toNat := by rw [fs_shl1_sext_toNat _ (by omega), hncp]; omega
  have hs1 : ((ncand + cp) <<< BitVec.signExtend 64 1#32 + 1#64).toNat =
      2 * ncand.toNat + 2 * cp.toNat + 1 := by
    rw [BitVec.toNat_add, hs0, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hd0 : (cp <<< BitVec.signExtend 64 1#32).toNat = 2 * cp.toNat :=
    fs_shl1_sext_toNat _ (by omega)
  have hd1 : (cp <<< BitVec.signExtend 64 1#32 + 1#64).toNat = 2 * cp.toNat + 1 := by
    rw [BitVec.toNat_add, hd0, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  unfold fs_cpFromTmp_expr fs_addr0_expr fs_addr1_expr fs_shl1_expr
  c0_hfast_nogrp_nobound
  refine wp_ld32 hm hs0 (by omega) ?_
  refine wp_st32 hm hd0 (by omega) fun m1 hm1 => ?_; dsimp only [Arg.val] at hm1
  c0_hfast_nogrp_nobound
  refine wp_ld32 hm1 hs1 (by rw [List.length_set]; omega) ?_
  refine wp_st32 hm1 hd1 (by rw [List.length_set]; omega) fun m2 hm2 => ?_
  obtain ⟨hl', hp', ht'⟩ := fs_pairs_cpFromTmp cp.toNat
    (hlen ▸ hcap) hen hcp1 hcp2 hp ht (by omega) (by omega)
  dsimp only [Arg.val] at hm2
  rw [List.getElem_set_ne (by omega : 2 * cp.toNat ≠ 2 * ncand.toNat + 2 * cp.toNat + 1)] at hm2
  exact hk _ m2 (hl'.trans hlen) hp' ht' hm2

private noncomputable def fs_merge_run_expr {V : Ty → Type} {L : List Ty → Type}
    (pScr ncand st md en : V i64) (Jst : L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i64, i64]]) (fun Jlro => .cons (fun lro =>
    .group (sig := [[]]) (fun _Jex1 => .cons (fun _ =>
      .group (sig := [[i64, i64]]) (fun Jl => .cons (fun lo =>
        .let_ ⟨.cmp .ult i64 .bool rfl, (.var lo.1, (.var md, ()))⟩ fun cl2 =>
        .jnz (.var cl2.1)
          (fs_cpToTmp_expr pScr ncand lo.2.1 lo.1
            (.let_ ⟨.add i64, (.var lo.1, (.imm 1, ()))⟩ fun l1 =>
             .let_ ⟨.add i64, (.var lo.2.1, (.imm 1, ()))⟩ fun o1 =>
             .jump Jl.1 (.var l1.1, (.var o1.1, ()))))
          (.group (sig := [[i64, i64]]) (fun Jr => .cons (fun ro =>
            .let_ ⟨.cmp .ult i64 .bool rfl, (.var ro.1, (.var en, ()))⟩ fun cr2 =>
            .jnz (.var cr2.1)
              (fs_cpToTmp_expr pScr ncand ro.2.1 ro.1
                (.let_ ⟨.add i64, (.var ro.1, (.imm 1, ()))⟩ fun r1 =>
                 .let_ ⟨.add i64, (.var ro.2.1, (.imm 1, ()))⟩ fun o1 =>
                 .jump Jr.1 (.var r1.1, (.var o1.1, ()))))
              (.group (sig := [[i64]]) (fun Jcp => .cons (fun cp =>
                .let_ ⟨.cmp .ult i64 .bool rfl, (.var cp.1, (.var en, ()))⟩ fun ccp =>
                .jnz (.var ccp.1)
                  (fs_cpFromTmp_expr pScr ncand cp.1
                    (.let_ ⟨.add i64, (.var cp.1, (.imm 1, ()))⟩ fun cp1 =>
                     .jump Jcp.1 (.var cp1.1, ())))
                  (.jump Jst (.var en, ()))) .nil)
                fun Jcp => .jump Jcp.1 (.var st, ()))) .nil)
            fun Jr => .jump Jr.1 (.var lro.2.1, (.var lo.2.1, ())))) .nil)
        fun Jl => .jump Jl.1 (.var lro.1, (.var lro.2.2.1, ()))) .nil) fun Jex1 =>
    .let_ ⟨.cmp .ult i64 .bool rfl, (.var lro.1, (.var md, ()))⟩ fun cl1 =>
    .jnz (.var cl1.1)
      (.let_ ⟨.cmp .ult i64 .bool rfl, (.var lro.2.1, (.var en, ()))⟩ fun cr1 =>
       .jnz (.var cr1.1)
         (.group (sig := [[i64, i64]]) (fun _Jif => .cons (fun lr =>
           .let_ ⟨.add i64, (.var lro.2.2.1, (.imm 1, ()))⟩ fun o1 =>
           .jump Jlro.1 (.var lr.1, (.var lr.2.1, (.var o1.1, ())))) .nil) fun Jif =>
          fs_addr0_expr pScr lro.1 fun al => .load i32 (.var al) fun kl =>
          fs_addr0_expr pScr lro.2.1 fun ar => .load i32 (.var ar) fun kr =>
          .let_ ⟨.cmp .ule i32 .bool rfl, (.var kl, (.var kr, ()))⟩ fun cle =>
          .jnz (.var cle.1)
            (fs_cpToTmp_expr pScr ncand lro.2.2.1 lro.1
              (.let_ ⟨.add i64, (.var lro.1, (.imm 1, ()))⟩ fun l1 =>
               .jump Jif.1 (.var l1.1, (.var lro.2.1, ()))))
            (fs_cpToTmp_expr pScr ncand lro.2.2.1 lro.2.1
              (.let_ ⟨.add i64, (.var lro.2.1, (.imm 1, ()))⟩ fun r1 =>
               .jump Jif.1 (.var lro.1, (.var r1.1, ())))))
         (.jump Jex1.1 ()))
      (.jump Jex1.1 ())) .nil)
    fun Jlro => .jump Jlro.1 (.var st, (.var md, (.var st, ())))

private theorem fs_merge_run_wp (Γ : Env) {P : BitVec 32 → BitVec 32 → Prop}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mst : Mem 64}
    {pScr ncand st md en : Val i64} {scrLen : Nat} {scr_s : List (BitVec 32)}
    {Jst : Cont [i64]}
    (hscr_lt : scrLen < 2 ^ 28) (hlen_s : scr_s.length = scrLen) (hcap : 4 * ncand.toNat ≤ scrLen)
    (hst_md : st.toNat < md.toNat) (hmd_en : md.toNat ≤ en.toNat) (hen_le : en.toNat ≤ ncand.toNat)
    (hp_s : CongPairsOk P scr_s ncand.toNat)
    (hm_s : (array (t := i32) pScr scr_s ⋆ R) mst)
    (hJst : ∀ scr' m', scr'.length = scrLen → CongPairsOk P scr' ncand.toNat →
      (array (t := i32) pScr scr' ⋆ R) m' → Jst (en, ()) m') :
    wp Γ Q X (fs_merge_run_expr pScr ncand st md en Jst) mst := by
  unfold fs_merge_run_expr
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (l, r, o, ()) mlro => ∃ scr, st.toNat ≤ l.toNat ∧
      l.toNat ≤ md.toNat ∧ md.toNat ≤ r.toNat ∧ r.toNat ≤ en.toNat ∧
      o.toNat = l.toNat + r.toNat - md.toNat ∧
      scr.length = scrLen ∧ CongPairsOk P scr ncand.toNat ∧
      FsTmpPairsOk P scr ncand.toNat st.toNat o.toNat ∧
      (array (t := i32) pScr scr ⋆ R) mlro)
    (fun (l, r, _, ()) _ => (md.toNat - l.toNat) + (en.toNat - r.toNat)) ?_ ?_
  · intro _ hJlro; c0_hfast_nogrp_nobound
    exact hJlro (st, md, st, ()) mst ⟨scr_s, Nat.le_refl _, Nat.le_of_lt hst_md, Nat.le_refl _,
      hmd_en, by omega, hlen_s, hp_s, fun _ h1 h2 => by omega, hm_s⟩
  · rintro _ ⟨l, r, o, ⟨⟩⟩ mlro ⟨scr1, hsl, hlm, hmr, hre, ho_eq, hlen1, hp1, ht1, hm1⟩ ihlro
    rw [Blocks.get_here]
    refine wp_join0 (fun m' => m' = mlro) ?_ ?_
    · rintro _ m' hm'; subst m'; rw [Blocks.get_here]
      refine wp_loop_inv (ts := [i64, i64])
        (fun (l2, o2, ()) mlo => ∃ scr, st.toNat ≤ l2.toNat ∧ l2.toNat ≤ md.toNat ∧
          o2.toNat = l2.toNat + r.toNat - md.toNat ∧
          scr.length = scrLen ∧ CongPairsOk P scr ncand.toNat ∧
          FsTmpPairsOk P scr ncand.toNat st.toNat o2.toNat ∧
          (array (t := i32) pScr scr ⋆ R) mlo)
        (fun (l2, _, ()) _ => md.toNat - l2.toNat) ?_ ?_
      · intro _ hJl; c0_hfast_nogrp_nobound
        exact hJl (l, o, ()) mlro ⟨scr1, hsl, hlm, ho_eq, hlen1, hp1, ht1, hm1⟩
      · rintro _ ⟨l2, o2, ⟨⟩⟩ mlo ⟨scr2, hsl2, hlm2, ho2, hlen2, hp2, ht2, hm2⟩ ihl2
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound
        · have hl2_lt : l2.toNat < md.toNat := by assumption
          have hl21 : (l2 + 1).toNat = l2.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have ho21 : (o2 + 1).toNat = o2.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          refine fs_cpToTmp_wp Γ hscr_lt hlen2 hcap (by dsimp only; omega) (by dsimp only; omega)
            hp2 ht2 hm2 fun scr' m_sw hl' hp' ht' hm_sw => ?_; c0_hfast_nogrp_nobound
          exact ihl2 (l2 + 1, o2 + 1, ()) m_sw (by dsimp only; rw [hl21]; omega)
            ⟨scr', by rw [hl21]; omega, by rw [hl21]; omega,
              by rw [hl21, ho21]; omega, hl', hp', by rw [ho21]; exact ht', hm_sw⟩
        · have hlm2_eq : l2.toNat = md.toNat := by omega
          refine wp_loop_inv (ts := [i64, i64])
            (fun (r2, o3, ()) mro => ∃ scr, md.toNat ≤ r2.toNat ∧ r2.toNat ≤ en.toNat ∧
              o3.toNat = r2.toNat ∧ scr.length = scrLen ∧ CongPairsOk P scr ncand.toNat ∧
              FsTmpPairsOk P scr ncand.toNat st.toNat o3.toNat ∧
              (array (t := i32) pScr scr ⋆ R) mro)
            (fun (r2, _, ()) _ => en.toNat - r2.toNat) ?_ ?_
          · intro _ hJr; c0_hfast_nogrp_nobound
            exact hJr (r, o2, ()) mlo ⟨scr2, hmr, hre, by omega, hlen2, hp2, ht2, hm2⟩
          · rintro _ ⟨r2, o3, ⟨⟩⟩ mro ⟨scr3, hmr3, hre3, ho3, hlen3, hp3, ht3, hm3⟩ ihr2
            rw [Blocks.get_here]; c0_hfast_nogrp_nobound
            · have hr2_lt : r2.toNat < en.toNat := by assumption
              have hr21 : (r2 + 1).toNat = r2.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have ho31 : (o3 + 1).toNat = o3.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              refine fs_cpToTmp_wp Γ hscr_lt hlen3 hcap (by dsimp only; omega)
                (by dsimp only; omega) hp3 ht3 hm3 fun scr' m_sw hl' hp' ht' hm_sw => ?_
              c0_hfast_nogrp_nobound
              exact ihr2 (r2 + 1, o3 + 1, ()) m_sw (by dsimp only; rw [hr21]; omega)
                ⟨scr', by rw [hr21]; omega, by rw [hr21]; omega,
                  by rw [hr21, ho31]; omega, hl', hp', by rw [ho31]; exact ht', hm_sw⟩
            · have hre3_eq : r2.toNat = en.toNat := by omega
              have ht_en : FsTmpPairsOk P scr3 ncand.toNat st.toNat en.toNat := by
                rwa [← hre3_eq, ← ho3]
              refine wp_loop_inv (ts := [i64])
                (fun (cp, ()) mcp => ∃ scr, st.toNat ≤ cp.toNat ∧ cp.toNat ≤ en.toNat ∧
                  scr.length = scrLen ∧ CongPairsOk P scr ncand.toNat ∧
                  FsTmpPairsOk P scr ncand.toNat st.toNat en.toNat ∧
                  (array (t := i32) pScr scr ⋆ R) mcp)
                (fun (cp, ()) _ => en.toNat - cp.toNat) ?_ ?_
              · intro _ hJcp; c0_hfast_nogrp_nobound
                exact hJcp (st, ()) mro ⟨scr3, Nat.le_refl _, by omega, hlen3, hp3, ht_en, hm3⟩
              · rintro _ ⟨cp, ⟨⟩⟩ mcp ⟨scr4, hsc4, hce4, hlen4, hp4, ht4, hm4⟩ ihcp
                rw [Blocks.get_here]; c0_hfast_nogrp_nobound
                · have hcp_lt : cp.toNat < en.toNat := by assumption
                  have hcp1 : (cp + 1).toNat = cp.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  refine fs_cpFromTmp_wp Γ hscr_lt hlen4 hcap hen_le hsc4 hcp_lt hp4 ht4 hm4
                    fun scr' m_sw hl' hp' ht' hm_sw => ?_; c0_hfast_nogrp_nobound
                  exact ihcp (cp + 1, ()) m_sw (by dsimp only; rw [hcp1]; omega)
                    ⟨scr', by rw [hcp1]; omega, by rw [hcp1]; omega, hl', hp', ht', hm_sw⟩
                · exact hJst scr4 mcp hlen4 hp4 hm4
    · intro Jex1 hJex1
      c0_hfast_nogrp_nobound
      · have hl_lt : l.toNat < md.toNat := by assumption
        have hr_lt : r.toNat < en.toNat := by assumption
        have hl1 : (l + 1).toNat = l.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hr1 : (r + 1).toNat = r.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have ho1 : (o + 1).toNat = o.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        refine wp_join_group (ts := [i64, i64])
          (fun (l', r', ()) mif => ∃ scr, st.toNat ≤ l'.toNat ∧
            l'.toNat ≤ md.toNat ∧ md.toNat ≤ r'.toNat ∧ r'.toNat ≤ en.toNat ∧
            l'.toNat + r'.toNat = l.toNat + r.toNat + 1 ∧
            scr.length = scrLen ∧ CongPairsOk P scr ncand.toNat ∧
            FsTmpPairsOk P scr ncand.toNat st.toNat (o.toNat + 1) ∧
            (array (t := i32) pScr scr ⋆ R) mif) ?_ ?_
        · rintro _ ⟨l', r', ⟨⟩⟩ mif
            ⟨scr', hsl', hlm', hmr', hre', hsum', hlen', hp', ht', hm'⟩
          rw [Blocks.get_here]; c0_hfast_nogrp_nobound
          exact ihlro (l', r', o + 1, ()) mif (by dsimp only; omega)
            ⟨scr', hsl', hlm', hmr', hre', by rw [ho1]; omega, hlen', hp',
              by rw [ho1]; exact ht', hm'⟩
        · intro Jif hJif
          unfold fs_addr0_expr fs_shl1_expr; c0_hfast_nogrp_nobound
          refine wp_ld32 hm1 (fs_shl1_sext_toNat l (by omega)) (by omega) ?_
          c0_hfast_nogrp_nobound
          refine wp_ld32 hm1 (fs_shl1_sext_toNat r (by omega)) (by omega) ?_
          c0_hfast_nogrp_nobound
          · refine fs_cpToTmp_wp Γ hscr_lt hlen1 hcap (by dsimp only; omega)
              (by dsimp only; omega) hp1 ht1 hm1 fun scr' m_sw hl' hp' ht' hm_sw => ?_
            c0_hfast_nogrp_nobound
            exact hJif (l + 1, r, ()) m_sw ⟨scr', by rw [hl1]; omega, by rw [hl1]; omega,
              hmr, hre, by rw [hl1]; omega, hl', hp', ht', hm_sw⟩
          · refine fs_cpToTmp_wp Γ hscr_lt hlen1 hcap (by dsimp only; omega)
              (by dsimp only; omega) hp1 ht1 hm1 fun scr' m_sw hl' hp' ht' hm_sw => ?_
            c0_hfast_nogrp_nobound
            exact hJif (l, r + 1, ()) m_sw ⟨scr', hsl, hlm, by rw [hr1]; omega,
              by rw [hr1]; omega, by rw [hr1]; omega, hl', hp', ht', hm_sw⟩
      · exact hJex1 mlro rfl
      · exact hJex1 mlro rfl

private noncomputable def fs_mergesort_expr {V : Ty → Type} {L : List Ty → Type}
    (pScr ncand : V i64) (k : Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun Jw => .cons (fun w =>
    .let_ ⟨.cmp .ult i64 .bool rfl, (.var w.1, (.var ncand, ()))⟩ fun cw =>
    .jnz (.var cw.1)
      (.group (sig := [[i64]]) (fun Jst => .cons (fun st =>
        .let_ ⟨.cmp .ult i64 .bool rfl, (.var st.1, (.var ncand, ()))⟩ fun cst =>
        .jnz (.var cst.1)
          (.let_ ⟨.add i64, (.var st.1, (.var w.1, ()))⟩ fun md0 =>
           .group (sig := [[i64]]) (fun _Jmd => .cons (fun md =>
             .let_ ⟨.add i64, (.var md.1, (.var w.1, ()))⟩ fun en0 =>
             .group (sig := [[i64]]) (fun _Jen => .cons (fun en =>
               fs_merge_run_expr pScr ncand st.1 md.1 en.1 Jst.1) .nil)
               fun Jen =>
               .let_ ⟨.cmp .ugt i64 .bool rfl, (.var en0.1, (.var ncand, ()))⟩ fun cen =>
               .jnz (.var cen.1) (.jump Jen.1 (.var ncand, ()))
                 (.jump Jen.1 (.var en0.1, ()))) .nil)
             fun Jmd =>
             .let_ ⟨.cmp .ugt i64 .bool rfl, (.var md0.1, (.var ncand, ()))⟩ fun cmd =>
             .jnz (.var cmd.1) (.jump Jmd.1 (.var ncand, ())) (.jump Jmd.1 (.var md0.1, ())))
          (fs_shl1_expr w.1 fun w2 => .jump Jw.1 (.var w2, ()))) .nil)
        fun Jst => .jump Jst.1 (.imm 0, ()))
      k) .nil) (fun Jw => .jump Jw.1 (.imm 1, ()))

private theorem fs_mergesort_wp (Γ : Env) {P : BitVec 32 → BitVec 32 → Prop}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {pScr ncand : Val i64} {scr0 : List (BitVec 32)} {k : Expr Val Cont [i64]}
    (hscr_lt : scr0.length < 2 ^ 28) (hcap : 4 * ncand.toNat ≤ scr0.length)
    (hp0 : CongPairsOk P scr0 ncand.toNat)
    (hm0 : (array (t := i32) pScr scr0 ⋆ R) m0)
    (hk : ∀ scr' m', scr'.length = scr0.length → CongPairsOk P scr' ncand.toNat →
      (array (t := i32) pScr scr' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (fs_mergesort_expr pScr ncand k) m0 := by
  unfold fs_mergesort_expr fs_shl1_expr
  refine wp_loop_inv (ts := [i64])
    (fun (w, ()) mw => ∃ scr, 1 ≤ w.toNat ∧ w.toNat < 2 ^ 28 ∧
      scr.length = scr0.length ∧ CongPairsOk P scr ncand.toNat ∧
      (array (t := i32) pScr scr ⋆ R) mw)
    (fun (w, ()) _ => ncand.toNat - w.toNat) ?_ ?_
  · intro _ hJw; c0_hfast_nogrp_nobound
    exact hJw (1#64, ()) m0 ⟨scr0, by decide, by decide, rfl, hp0, hm0⟩
  · rintro _ ⟨w, ⟨⟩⟩ mw ⟨scr_w, hw1, hw_bd, hlen_w, hp_w, hm_w⟩ ihw
    rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    · have hw_lt : w.toNat < ncand.toNat := by assumption
      have hw2 : (w <<< BitVec.signExtend 64 1#32).toNat = 2 * w.toNat :=
        fs_shl1_sext_toNat w (by omega)
      refine wp_loop_inv (ts := [i64])
        (fun (st, ()) mst => ∃ scr, st.toNat ≤ ncand.toNat ∧
          scr.length = scr0.length ∧ CongPairsOk P scr ncand.toNat ∧
          (array (t := i32) pScr scr ⋆ R) mst)
        (fun (st, ()) _ => ncand.toNat - st.toNat) ?_ ?_
      · intro _ hJst; c0_hfast_nogrp_nobound
        exact hJst (0#64, ()) mw ⟨scr_w, Nat.zero_le _, hlen_w, hp_w, hm_w⟩
      · rintro _ ⟨st, ⟨⟩⟩ mst ⟨scr_s, hst_le, hlen_s, hp_s, hm_s⟩ ihst
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound
        · have hst_lt : st.toNat < ncand.toNat := by assumption
          have hmd0 : (st + w).toNat = st.toNat + w.toNat := by
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
          refine wp_join_group (ts := [i64])
            (fun (md, ()) m' => m' = mst ∧ st.toNat < md.toNat ∧ md.toNat ≤ ncand.toNat) ?_ ?_
          · rintro _ ⟨md, ⟨⟩⟩ m' ⟨hm', hst_md, hmd_le⟩
            subst m'; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
            have hen0 : (md + w).toNat = md.toNat + w.toNat := by
              rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
            refine wp_join_group (ts := [i64])
              (fun (en, ()) m'' => m'' = mst ∧ md.toNat ≤ en.toNat ∧ en.toNat ≤ ncand.toNat) ?_ ?_
            · rintro _ ⟨en, ⟨⟩⟩ m'' ⟨hm'', hmd_en, hen_le⟩
              subst m''; rw [Blocks.get_here]
              exact fs_merge_run_wp Γ hscr_lt hlen_s hcap hst_md hmd_en hen_le hp_s hm_s
                fun scr' m' hl' hp' hm' =>
                  ihst (en, ()) m' (by dsimp only; omega) ⟨scr', hen_le, hl', hp', hm'⟩
            · intro _ hJen; c0_hfast_nogrp_nobound
              · exact hJen (ncand, ()) mst ⟨rfl, hmd_le, Nat.le_refl _⟩
              · exact hJen (md + w, ()) mst ⟨rfl, by omega, by omega⟩
          · intro _ hJmd; c0_hfast_nogrp_nobound
            · exact hJmd (ncand, ()) mst ⟨rfl, hst_lt, Nat.le_refl _⟩
            · exact hJmd (st + w, ()) mst ⟨rfl, by omega, by omega⟩
        · exact ihw (w <<< BitVec.signExtend 64 1#32, ()) mst (by dsimp only; rw [hw2]; omega)
            ⟨scr_s, by rw [hw2]; omega, by rw [hw2]; omega, hlen_s, hp_s, hm_s⟩
    · exact hk scr_w mw hlen_w hp_w hm_w

/-! ## 2. Entry Theorem (`kissat_congruence_forward_subsume_wp`) -/

private theorem fs_cfg_fields {h0 h1 : FullHdr} (h : h1.CfgEq h0) :
    h0.repr = h1.repr ∧ h0.min_clr = h1.min_clr ∧ h0.arena = h1.arena ∧ h0.values = h1.values ∧
    h0.lit_mark = h1.lit_mark ∧ h0.tmp_lits = h1.tmp_lits ∧ h0.scratch_buf = h1.scratch_buf ∧
    h0.work_stk2 = h1.work_stk2 ∧ h0.watch_vec = h1.watch_vec ∧ h0.watch_stk = h1.watch_stk :=
  ⟨congrArg FullHdrCfg.repr h, congrArg FullHdrCfg.min_clr h, congrArg FullHdrCfg.arena h,
   congrArg FullHdrCfg.values h, congrArg FullHdrCfg.lit_mark h, congrArg FullHdrCfg.tmp_lits h,
   congrArg FullHdrCfg.scratch_buf h, congrArg FullHdrCfg.work_stk2 h,
   congrArg FullHdrCfg.watch_vec h, congrArg FullHdrCfg.watch_stk h⟩

private c0_subexpr_slice! fsEntrySlice from kissat_congruence_forward_subsume_body at []
  cut [k_mch at [to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF,
    to_jnz, jnzF, to_group]]

private c0_subexpr! fsAfterEntrySub from kissat_congruence_forward_subsume_body at
  [to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_jnz, jnzF,
    to_group]

private theorem fs_body_decomp (hp tick_lim : Val i64) :
    kissat_congruence_forward_subsume_body Val Cont (hp, tick_lim, ()) =
    fsEntrySlice hp tick_lim (fun a b c d e f g h i j k l m n =>
      fsAfterEntrySub hp a b c d e f g h i j k l m n) := rfl

private theorem fs_entry_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr}
    {vs0 : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {hp tick_lim : Val i64}
    {K : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hst0 : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h0 vs0 vs0)
    (hlm0 : CongLitMarksClear h0.max_vars.toNat vs0.lit_mark)
    (hm0 : (Eq (h0.At hp) ⋆ ArrSet h0 congFwdSubsumeArrs vs0 ⋆ R) m0)
    (hQ : ∀ r h' vs' m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' → CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (r, ()) m')
    (hK : ∀ tl : Val i64, tl.toNat ≤ 0x7FFFFFFFFFFFFFFF →
      wp Γ Q X (K tl h0.cur_vars (h0.cur_vars <<< BitVec.signExtend 64 1#32) h0.repr h0.flags
        h0.min_clr h0.arena h0.values h0.lit_mark h0.tmp_lits h0.scratch_buf h0.work_stk2
        h0.watch_vec h0.watch_stk) m0) :
    wp Γ Q X (fsEntrySlice hp tick_lim K) m0 := by
  unfold fsEntrySlice; c0_hfast_nogrp_nobound
  refine wp_join0 (fun m' => m' = m0 ∧ (h0.inconsistent ≠ 0#64 ∨ h0.ant_sz ≠ 0#64)) ?_ ?_
  · rintro _ m' ⟨hm', _⟩; subst m'; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_join_group (ts := [i64])
      (fun (r, ()) m'' => m'' = m0 ∧ (r = 1#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat)) ?_ ?_
    · rintro _ ⟨r, ⟨⟩⟩ m'' ⟨hm'', hr_dom, huns⟩; subst m''; rw [Blocks.get_here]
      c0_hfast_nogrp_nobound
      exact hQ r h0 vs0 m0 hst0 (fun _ _ => rfl) hlm0 hr_dom huns hm0
    · intro _ hJr; c0_hfast_nogrp_nobound
      refine wp_ld_hdr64 (off := 1024) (by decide) (FullHdr.slice_inconsistent h0) (by fperm hm0) ?_
      c0_hfast_nogrp_nobound
      · exact hJr (20#64, ()) m0
          ⟨rfl, Or.inr rfl, fun _ => cg_unsat_of_inconsistent hst0.core.witness (by assumption)⟩
      · exact hJr (1#64, ()) m0 ⟨rfl, Or.inl rfl, fun h => by cases h⟩
  · intro _ hJearly; c0_hfast_nogrp_nobound
    refine wp_ld_hdr64 (off := 1024) (by decide) (FullHdr.slice_inconsistent h0) (by fperm hm0) ?_
    c0_hfast_nogrp_nobound
    · exact hJearly m0 ⟨rfl, Or.inl (by assumption)⟩
    · refine wp_ld_hdr64 (off := 1136) (by decide) (FullHdr.slice_ant_sz h0) (by fperm hm0) ?_
      c0_hfast_nogrp_nobound
      · exact hJearly m0 ⟨rfl, Or.inr (by assumption)⟩
      · refine wp_join_group (ts := [i64])
          (fun (tl, ()) m' => m' = m0 ∧ tl.toNat ≤ 0x7FFFFFFFFFFFFFFF) ?_ ?_
        · rintro _ ⟨tl, ⟨⟩⟩ m' ⟨hm', htl_le⟩; subst m'; rw [Blocks.get_here]
          c0_hfast_nogrp_nobound
          · exact hQ 1#64 h0 vs0 m0 hst0 (fun _ _ => rfl) hlm0 (Or.inl rfl)
              (fun h => by cases h) hm0
          · let hld := fun {off val k} h1 h2 hk =>
              wp_ld_hdr64 (Γ := Γ) (Q := Q) (X := X) (m := m0) (h := h0) (p := hp)
                (R := ArrSet h0 congFwdSubsumeArrs vs0 ⋆ R) (off := off) (val := val) (k := k)
                h1 h2 (by fperm hm0) hk
            refine hld (off := 928) (by decide) (FullHdr.slice_scratch_cap h0) ?_
            c0_hfast_nogrp_nobound
            · exact hQ 1#64 h0 vs0 m0 hst0 (fun _ _ => rfl) hlm0 (Or.inl rfl)
                (fun h => by cases h) hm0
            · refine hld (by decide) (FullHdr.slice_cur_vars h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_repr h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_flags h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_min_clr h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_arena h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_values h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_lit_mark h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_tmp_lits h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_scratch_buf h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_work_stk2 h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_watch_vec h0) ?_; c0_hfast_nogrp_nobound
              refine hld (by decide) (FullHdr.slice_watch_stk h0) ?_; c0_hfast_nogrp_nobound
              exact hK tl htl_le
        · intro _ hJtl; c0_hfast_nogrp_nobound
          · exact hJtl (0x7FFFFFFFFFFFFFFF#64, ()) m0 ⟨rfl, by decide⟩
          · have hc : ¬ 0x7FFFFFFFFFFFFFFF < tick_lim.toNat := by assumption
            exact hJtl (tick_lim, ()) m0 ⟨rfl, by omega⟩

public theorem kissat_congruence_forward_subsume_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hSortPairs : Γ.Has "kissat_congruence_sort_pairs" congSortPairsSpec)
    (hWatchPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec) :
    ∀ args m Q X, congFwdSubsumeSpec args m Q X →
      Func.wp Γ kissat_congruence_forward_subsume_body args m Q X := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m0 Q X ⟨F0, F_cur, h0, vs0, R, hlen0, hcore0, hlm0, hrepr0, hm0, hQ⟩
  have hst0 := cg_coreState_init hlen0 hcore0 hrepr0
  have hmx := hcore0.bounds.max_vars_lt; have hac := hcore0.bounds.arena_cap_lt
  have hwc := hcore0.bounds.wcap_lt; have hsc := hcore0.caps.scratch_cap_lt
  unfold dimacsBound at hmx hac hwc hsc
  have hcv_le := hcore0.bounds.cur_vars_le; have har_le := hcore0.bounds.arena_len_le
  have hwl_le := hcore0.bounds.wlen_le; unfold Func.wp; rw [fs_body_decomp]
  refine fs_entry_wp hst0 hlm0 hm0
    (fun r h' vs' m' hst' htail' hlm' hr huns hm' => fs_exit_eq hQ hst' htail' hlm' hr huns hm')
    fun tl htl_le => ?_
  unfold fsAfterEntrySub
  refine fs_mch_init_wp Γ hFind hst0 hm0
    fun _i2 hmch vs2 m2 hst2 ha2 hv2 ht2 hl2 hs2 hwv2 hws2 hw22 hm2 => ?_
  have htail2 : FwdArenaTail h0 vs0 vs2 := fun idx _ => by rw [ha2]
  have hlm2 : CongLitMarksClear h0.max_vars.toNat vs2.lit_mark := by rw [hl2]; exact hlm0
  dsimp only; c0_hfast_nogrp_nobound
  · refine fs_last_irred_wp Γ hNext hst2 hm2 fun last_irred _p_f => ?_
    c0_hfast_nogrp_nobound
    · exact fs_exit_eq hQ hst2 htail2 hlm2 (Or.inl rfl) (fun h => by cases h) hm2
    · refine wp_ld_hdr64 (off := 928) (by decide) (FullHdr.slice_scratch_cap h0)
        (by fperm hm2) ?_; c0_hfast_nogrp_nobound
      have hmaxc_n : (h0.scratch_cap >>> BitVec.signExtend 64 1#32).toNat =
          h0.scratch_cap.toNat / 2 := by
        rw [show (h0.scratch_cap >>> BitVec.signExtend 64 1#32) =
            h0.scratch_cap >>> (1 : Nat) from rfl,
          BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have hnlits_n : (h0.cur_vars <<< (1 : BitVec 64)).toNat = 2 * h0.cur_vars.toNat := by
        rw [show (h0.cur_vars <<< (1 : BitVec 64)) = h0.cur_vars <<< (1 : Nat) from rfl,
          BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one,
          Nat.mod_eq_of_lt (by omega)]; omega
      have h0_mem : 0 = h0.arena_len.toNat ∨ 0 ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat :=
        (Nat.eq_zero_or_pos h0.arena_len.toNat).elim (fun hz => Or.inl hz.symm) fun hpos =>
          Or.inr (cg_arenaClauseRefs_zero_mem hcore0.witness.arena hpos)
      refine fs_prepass_wp Γ hNext hnlits_n hst2 htail2 hlm2 hm2
        fun vs2p m2p hst2p htail2p hlm2p hm2p => ?_
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (p, ncand, ticks, ()) mp => ∃ hp_s vsp,
          hp_s.CfgEq h0 ∧ hp_s.arena_len = h0.arena_len ∧ p.toNat ≤ hp_s.arena_len.toNat ∧
          (p.toNat = hp_s.arena_len.toNat ∨
            p.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) ∧
          ncand.toNat ≤ h0.scratch_cap.toNat / 2 ∧ ticks.toNat ≤ tl.toNat ∧
          CongCoreState F0 F_cur congFwdSubsumeArrs h0 hp_s vs0 vsp ∧ FwdArenaTail h0 vs0 vsp ∧
          CongLitMarksClear hp_s.max_vars.toNat vsp.lit_mark ∧
          CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
            vsp.scratch_buf ncand.toNat ∧
          (Eq (hp_s.At hp) ⋆ ArrSet hp_s congFwdSubsumeArrs vsp ⋆ R) mp)
        (fun (p, _, _, ()) _ => h0.arena_len.toNat - p.toNat) ?_ ?_
      · intro _ hJp; c0_hfast_nogrp_nobound
        exact hJp (0#64, 0#64, 0#64, ()) m2p
          ⟨h0, vs2p, rfl, rfl, Nat.zero_le _, h0_mem, Nat.zero_le _, Nat.zero_le _,
            hst2p, htail2p, hlm2p, fun _ h => absurd h (Nat.not_lt_zero _), hm2p⟩
      · rintro _ ⟨p, ncand, ticks, ⟨⟩⟩ mp
          ⟨hp_s, vsp, hcfg_p, hal_p, hp_le, hp_mem, hnc_le, htk_le, hst_p, htail_p,
            hlm_p, hpairs_p, hm_p⟩ ihp
        have hsc_p : hp_s.scratch_cap = h0.scratch_cap :=
          (congrArg FullHdrCfg.scratch_cap hcfg_p).symm
        rw [Blocks.get_here]
        refine wp_join0 (fun m' => m' = mp) ?_ ?_
        · rintro _ m' hm'; subst m'; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
          refine wp_ld_hdr64 (off := 1024) (by decide)
            (FullHdr.slice_inconsistent hp_s) (by fperm hm_p) ?_; c0_hfast_nogrp_nobound
          · have hu := cg_unsat_of_inconsistent hst_p.core.witness (by assumption)
            exact fs_exit_eq hQ hst_p htail_p hlm_p (Or.inr rfl) (fun _ => hu) hm_p
          · refine wp_join0 (fun m'' => m'' = mp) (fun _ m'' hm'' => by
              subst m''; rw [Blocks.get_here]
              exact fs_finish_dense_prop_wp Γ hDenseProp hst_p htail_p hlm_p hm_p
                fun r hf vsf mf hstf htailf hlmf hr huns hmf =>
                  fs_exit_eq hQ hstf htailf hlmf hr huns hmf) ?_
            intro _ hJfin; c0_hfast_nogrp_nobound
            · exact hJfin mp rfl
            · exact hJfin mp rfl
            · have hnc_gt1 : 1 < ncand.toNat := by
                have hc : ¬ ncand.toNat ≤ (1 : BitVec 64).toNat := by assumption
                rw [show (1 : BitVec 64).toNat = 1 from rfl] at hc; omega
              have hsc_e_len : vsp.scratch_buf.length = hp_s.scratch_cap.toNat :=
                hst_p.arr_lens .scratch_buf (by decide)
              have hmv_e : hp_s.max_vars = h0.max_vars :=
                (congrArg FullHdrCfg.max_vars hcfg_p).symm
              have hm_sc_e : (Eq (hp_s.At hp) ⋆ array (t := i32) hp_s.scratch_buf vsp.scratch_buf ⋆
                  ArrSet hp_s (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf]))
                    vsp ⋆ R) mp := by rw [fs_carve_scr] at hm_p; fperm hm_p
              refine wp_join0 (fun m_s => ∃ scr_s, scr_s.length = vsp.scratch_buf.length ∧
                  CongPairsOk (fun _ cr =>
                    cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) scr_s ncand.toNat ∧
                  (Eq (hp_s.At hp) ⋆ array (t := i32) h0.scratch_buf scr_s ⋆
                    ArrSet hp_s (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf])) vsp ⋆ R) m_s)
                ?_ ?_
              · rintro _ m_s ⟨scr_s, hscrl_s, hpairs_s, hm_s⟩
                let vss := vsp.set .scratch_buf scr_s
                have hsts := fs_coreState_set_arr hst_p (a := .scratch_buf) (by decide)
                  (by dsimp only [expectedArrLen]; exact hscrl_s.trans hsc_e_len)
                have hlms : CongLitMarksClear hp_s.max_vars.toNat vss.lit_mark := hlm_p
                have hm_s' : (Eq (hp_s.At hp) ⋆ ArrSet hp_s congFwdSubsumeArrs vss ⋆ R) m_s := by
                  rw [fs_carve_scr hp_s vss]
                  have hrest : ArrSet hp_s (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf])) vss =
                      ArrSet hp_s (congFwdSubsumeArrs.filter (· ∉ [.scratch_buf])) vsp := by
                    arr_congr
                  rw [hrest, show hp_s.scratch_buf = h0.scratch_buf
                    from (congrArg FullHdrCfg.scratch_buf hcfg_p).symm]
                  have hvss_scr : vss.scratch_buf = scr_s := rfl; rw [hvss_scr]; fperm hm_s
                have hw2_s : vss.work_stk2.length = 2 * hp_s.max_vars.toNat :=
                  hsts.arr_lens .work_stk2 (by decide)
                have hcv_e : hp_s.cur_vars = h0.cur_vars := hst_p.hdr.cur_vars
                have hm_w2 : (Eq (hp_s.At hp) ⋆ array (t := i32) hp_s.work_stk2 vss.work_stk2 ⋆
                    ArrSet hp_s (congFwdSubsumeArrs.filter (· ∉ [.work_stk2])) vss ⋆ R) m_s := by
                  rw [fs_carve_w2] at hm_s'; fperm hm_s'
                rw [Blocks.get_here]
                refine wp_loop_inv (ts := [i64]) (fun (io, ()) mio => ∃ vsio,
                    io.toNat ≤ 2 * h0.cur_vars.toNat ∧
                    CongCoreState F0 F_cur congFwdSubsumeArrs h0 hp_s vs0 vsio ∧
                    FwdArenaTail h0 vs0 vsio ∧ CongLitMarksClear hp_s.max_vars.toNat vsio.lit_mark ∧
                    CongPairsOk (fun _ cr => cr.toNat ∈ arenaClauseRefs vs0.arena
                      h0.arena_len.toNat) vsio.scratch_buf ncand.toNat ∧
                    (Eq (hp_s.At hp) ⋆ array (t := i32) hp_s.work_stk2 vsio.work_stk2 ⋆
                      ArrSet hp_s (congFwdSubsumeArrs.filter (· ∉ [.work_stk2])) vsio ⋆ R) mio)
                  (fun (io, ()) _ => 2 * h0.cur_vars.toNat - io.toNat)
                  (fun _ hJio => by
                    c0_hfast_nogrp_nobound
                    exact hJio (0#64, ()) m_s
                      ⟨vss, Nat.zero_le _, hsts, htail_p, hlms, hpairs_s, hm_w2⟩) ?_
                rintro _ ⟨io, ⟨⟩⟩ mio
                  ⟨vsio, hio_le, hstio, htailio, hlmio, hpairsio, hmio⟩ ihio
                rw [Blocks.get_here]; c0_hfast_nogrp_nobound
                · have hio_lt : io.toNat < 2 * h0.cur_vars.toNat := by
                    have hc : io.toNat < (h0.cur_vars <<< (1 : BitVec 64)).toNat := by assumption
                    rwa [hnlits_n] at hc
                  have hio1 : (io + 1).toNat = io.toNat + 1 := fs_add1_toNat (by omega)
                  have hw2_io : vsio.work_stk2.length = 2 * hp_s.max_vars.toNat :=
                    hstio.arr_lens .work_stk2 (by decide)
                  have hw2_ptr : h0.work_stk2 = hp_s.work_stk2 :=
                    congrArg FullHdrCfg.work_stk2 hcfg_p
                  rw [hw2_ptr]
                  refine wp_st32 (by fperm hmio) rfl (by rw [hw2_io, hmv_e]; omega)
                    fun m1 hm1 => ?_; c0_hfast_nogrp_nobound
                  let vsio' := vsio.set .work_stk2 (vsio.work_stk2.set io.toNat 0#32)
                  have hstio' := fs_coreState_set_arr hstio (a := .work_stk2)
                    (xs := vsio.work_stk2.set io.toNat 0#32) (by decide)
                    (by unfold expectedArrLen; exact List.length_set.trans hw2_io)
                  have hrest : ArrSet hp_s (congFwdSubsumeArrs.filter (· ∉ [.work_stk2])) vsio' =
                      ArrSet hp_s (congFwdSubsumeArrs.filter (· ∉ [.work_stk2])) vsio := by
                    arr_congr
                  refine ihio (io + 1, ()) m1 (by dsimp only; rw [hio1]; omega)
                    ⟨vsio', by rw [hio1]; omega, hstio', htailio, hlmio, hpairsio, ?_⟩
                  rw [hrest]; dsimp only [vsio', Arg.val] at hm1 ⊢; fperm hm1
                · have hm_p2 : (Eq (hp_s.At hp) ⋆ ArrSet hp_s congFwdSubsumeArrs vsio ⋆ R) mio := by
                    rw [fs_carve_w2]; fperm hmio
                  have hbody2 := fs_pass2_wp Γ hAddUnit hFind hWatchPush hDenseProp
                    (Q := Q) (X := X) (iInit := io) hnc_gt1 (hsc_p ▸ hnc_le) htk_le htl_le
                    hstio htailio hlmio hpairsio hm_p2
                    fun r h' vs' m' hst' htail' hlm' hr huns hm' =>
                      fs_exit_eq hQ hst' htail' hlm' hr huns hm'
                  rcases fs_cfg_fields hcfg_p with ⟨h1, _, h3, h4, h5, h6, h7, h8, h9, h10⟩
                  rw [← h1, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9, ← h10, hcv_e] at hbody2
                  exact hbody2
              · intro _ hJsort; clear hm_p; c0_hfast_nogrp_nobound
                have hm_ms : (array (t := i32) h0.scratch_buf vsp.scratch_buf ⋆
                    (Eq (hp_s.At hp) ⋆ ArrSet hp_s (congFwdSubsumeArrs.filter
                      (· ∉ [.scratch_buf])) vsp ⋆ R)) mp := by
                  rw [show h0.scratch_buf = hp_s.scratch_buf from
                    congrArg FullHdrCfg.scratch_buf hcfg_p]; fperm hm_sc_e
                refine wp_ld_hdr64 (off := 928) (by decide) (FullHdr.slice_scratch_cap hp_s)
                  (by fperm hm_sc_e) ?_; c0_hfast_nogrp_nobound
                · have h4n : 4 * ncand.toNat ≤ vsp.scratch_buf.length := by
                    have hc4 : (ncand <<< BitVec.signExtend 64 2#32).toNat ≤
                        hp_s.scratch_cap.toNat := by assumption
                    have hsh2 : (ncand <<< BitVec.signExtend 64 2#32).toNat =
                        4 * ncand.toNat := by
                      rw [show ncand <<< BitVec.signExtend 64 2#32 = ncand <<< (2 : Nat) from rfl,
                        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 2 = 4 from rfl,
                        Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
                    rw [hsc_e_len, ← hsh2]; exact hc4
                  refine fs_mergesort_wp Γ (by have := hsc_p ▸ hsc; omega) h4n hpairs_p hm_ms
                    fun scr_s m_s hscrl_s hpairs_s hm_s => ?_; c0_hfast_nogrp_nobound
                  exact hJsort m_s ⟨scr_s, hscrl_s, hpairs_s, by fperm hm_s⟩
                · clear hm_sc_e
                  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hSortPairs
                  refine ⟨_, vsp.scratch_buf, _, by rw [hsc_e_len, hsc_p]; omega,
                    by rw [hsc_e_len, hsc_p]; omega, hpairs_p, hm_ms,
                    fun scr_s m_s hscrl_s hpairs_s _ hm_s => ?_⟩
                  c0_hfast_nogrp_nobound
                  exact hJsort m_s ⟨scr_s, hscrl_s, hpairs_s, by fperm hm_s⟩
        · intro _ hJpEx
          have hbody1 := fs_pass1_body_wp Γ hNext hAddUnit hFind (h := hp_s) (Q := Q) (X := X)
            (maxCand := h0.scratch_cap >>> BitVec.signExtend 64 1#32) (lastIrred := last_irred)
            (hsc_p ▸ hmaxc_n) (hsc_p ▸ hnc_le) hp_le (hal_p ▸ hp_mem) htk_le htl_le hst_p htail_p
            hlm_p hpairs_p hm_p
            (fun h' vs' np' nc' tk' m' hcfg' hal' _ hnp_le hnp_mem hnc' htk' hst' htail' hlm'
              hpairs' hm' =>
              ihp (np', nc', tk', ()) m'
                (by dsimp only at *; rw [hal'] at hnp_le; rw [← hal_p]; omega)
                ⟨h', vs', hcfg'.trans hcfg_p, hal'.trans hal_p, hnp_le, hal_p ▸ hnp_mem,
                  hsc_p ▸ hnc', htk', hst', htail', hlm', hpairs', hm'⟩)
            (hJpEx mp rfl)
            (fun r h' vs' m' hst' htail' hlm' hr huns hm' =>
              fs_exit_eq hQ hst' htail' hlm' hr huns hm')
          rcases fs_cfg_fields hcfg_p with ⟨h1, h2, h3, h4, h5, h6, h7, _, _, _⟩
          rw [hst_p.hdr.cur_vars, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7] at hbody1
          exact hbody1
  · exact fs_exit_eq hQ hst2 htail2 hlm2 (Or.inl rfl) (fun h => by cases h) hm2

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
