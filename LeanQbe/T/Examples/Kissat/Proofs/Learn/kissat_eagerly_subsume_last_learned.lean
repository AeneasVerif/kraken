/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_eagerly_subsume_last_learned
public import LeanQbe.T.Examples.Kissat.Src.Learn
import LeanQbe.T.Examples.Kissat.Proofs.Learn.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_eagerly_subsume_last_learned`
(`Proofs.Learn.kissat_eagerly_subsume_last_learned`)

FrameCalc WP soundness proof of `Src.Learn.kissat_eagerly_subsume_last_learned_body` against
`Spec.Learn.eagerSubsumeSpec` over its exact `7`-array footprint (`EagerSubsumeMem`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Src.Learn
open LeanQbe.T.Examples.Kissat.Proofs.Common

private structure EsubSt where
  ag : BitVec 64
  nr : BitVec 64
  es : BitVec 64
  ar : List (BitVec 32)
  ll : List (BitVec 32)

private abbrev EsubMem (hp : BitVec 64) (h : FullHdr) (ag nr es : BitVec 64)
    (lm vals : List (BitVec 8)) (tmp ar ll lvl rsns : List (BitVec 32)) : Mem 64 → Prop :=
  Eq ((eagerSubsumeHdr h ag nr es).toBytes.At hp) ⋆
  array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.tmp_lits tmp ⋆
  array (t := i32) h.arena ar ⋆ array (t := i32) h.last_learned ll ⋆
  array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
  array (t := i32) h.reason rsns

private abbrev EsubInv (hp : BitVec 64) (h : FullHdr) (lm vals : List (BitVec 8))
    (tmp ar0 lvl rsns : List (BitVec 32)) (R : Mem 64 → Prop)
    (st : EsubSt) (m : Mem 64) : Prop :=
  let h' := eagerSubsumeHdr h st.ag st.nr st.es
  EagerSubsumeArenaRel h vals lvl rsns ar0 st.ar ∧
  st.ll.length = 16 ∧
  LastLearnedWf h' st.ar st.ll ∧
  (EsubMem hp h st.ag st.nr st.es lm vals tmp st.ar st.ll lvl rsns ⋆ R) m

private abbrev EsubActLit (h : FullHdr) (vals : List (BitVec 8))
    (lvl rsns : List (BitVec 32)) (cr rl : BitVec 32) : Prop :=
  rl.toNat < 2 * h.cur_vars.toNat ∧
  BitVec.slt 0#32 (BitVec.signExtend 32 (vals[rl.toNat]?.getD 0#8)) = true ∧
  0 < (lvl[rl.toNat / 2]?.getD 0#32).toNat ∧
  rsns[rl.toNat / 2]?.getD 0xFFFFFFFF#32 = cr

private theorem esub_not_act_rsn {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns : List (BitVec 32)} {cr rl : BitVec 32} {hr : rl.toNat / 2 < rsns.length}
    (hne : rsns[rl.toNat / 2]'hr ≠ cr) : ¬ EsubActLit h vals lvl rsns cr rl := by
  intro hbad; dsimp only [EsubActLit] at hbad
  rw [List.getElem?_eq_getElem hr, Option.getD_some] at hbad; exact hne hbad.2.2.2

private theorem esub_not_act_lvl {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns : List (BitVec 32)} {cr rl : BitVec 32} {hv : rl.toNat / 2 < lvl.length}
    (hle : ¬ 0 < (lvl[rl.toNat / 2]'hv).toNat) : ¬ EsubActLit h vals lvl rsns cr rl := by
  intro hbad; dsimp only [EsubActLit] at hbad
  rw [List.getElem?_eq_getElem hv, Option.getD_some] at hbad; exact hle hbad.2.2.1

private theorem esub_not_act_val {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns : List (BitVec 32)} {cr rl : BitVec 32} {hv : rl.toNat < vals.length}
    (hn : ¬ BitVec.slt 0#32 (BitVec.signExtend 32 (vals[rl.toNat]'hv)) = true) :
    ¬ EsubActLit h vals lvl rsns cr rl := by
  intro hbad; dsimp only [EsubActLit] at hbad
  rw [List.getElem?_eq_getElem hv, Option.getD_some] at hbad; exact hn hbad.2.1

private theorem esub_nonact_of_scan {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns ar : List (BitVec 32)} {cr csz : BitVec 32}
    (hcsz : csz.toNat = arenaClauseSize ar cr.toNat)
    (hscan : ∀ k < csz.toNat,
      ¬ EsubActLit h vals lvl rsns cr (ar[cr.toNat + 3 + k]?.getD 0#32)) :
    ¬ ∃ l ∈ arenaClauseLits ar cr.toNat,
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 1#8 ∧
      0 < (lvl[l / 2]?.getD 0#32).toNat ∧
      (rsns[l / 2]?.getD 0xFFFFFFFF#32).toNat = cr.toNat := by
  rintro ⟨l, hl_mem, hl_lt, hv1, hlv, hrsn⟩
  obtain ⟨k, hk, _, hkeq⟩ := arenaClauseLits_mem_iff hl_mem
  have hlt_k : k < csz.toNat := hcsz.symm ▸ hk
  refine hscan k hlt_k ⟨hkeq.symm ▸ hl_lt, ?_, hkeq.symm ▸ hlv, ?_⟩
  · rw [hkeq, hv1]; exact i8_eq1_slt0_sext32
  · apply BitVec.eq_of_toNat_eq; rw [hkeq]; exact hrsn

private theorem esub_shl1_toNat {cv : BitVec 64} (hcv : cv.toNat < 2 * 2 ^ 28) :
    (cv <<< 1#64).toNat = 2 * cv.toNat := by
  have h1 : (cv <<< 1#64) = cv <<< (1 : Nat) := rfl
  rw [h1, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

private theorem esub_rl_lt_of_zext {cv : BitVec 64} {rl : BitVec 32}
    (hcv : cv.toNat < 2 * 2 ^ 28) (h : (rl.setWidth 64).toNat < (cv <<< 1#64).toNat) :
    rl.toNat < 2 * cv.toNat := by
  have hsh := esub_shl1_toNat hcv
  have hzw : (rl.setWidth 64).toNat = rl.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans rl.isLt (by decide))]
  omega

private theorem esub_rl_ge_of_zext {cv : BitVec 64} {rl : BitVec 32}
    (hcv : cv.toNat < 2 * 2 ^ 28) (h : ¬ (rl.setWidth 64).toNat < (cv <<< 1#64).toNat) :
    ¬ rl.toNat < 2 * cv.toNat := by
  have hsh := esub_shl1_toNat hcv
  have hzw : (rl.setWidth 64).toNat = rl.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans rl.isLt (by decide))]
  omega

private theorem esub_off2_idx {x : Nat} (hx : x < 2 ^ 32) :
    (x + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = x + 2 := by omega

private theorem esub_group_fwd {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {J : Cont [.bool]} {entry : Tup Cont [[.bool]] → Expr Val Cont []}
    (h : ∀ J' : Cont [.bool], (∀ b m', J (b, ()) m' → J' (b, ()) m') →
      wp Γ Q X (entry (J', ())) m) :
    wp Γ Q X (Expr.group (sig := [[.bool]])
      (fun _ => Blocks.cons (fun p => Expr.jump J (Arg.var p.fst, ())) Blocks.nil) entry) m :=
  wp_join_state1 (t := .bool) (fun b : Bool => b) (fun b m' => J (b, ()) m')
    (fun _ _ _ hb => by rw [Blocks.get_here]; exact hb) h

private abbrev esubMarkFinishAst (hp ll_ptr i2 : BitVec 64) (J : Cont [.bool]) :
    Expr Val Cont [] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var i2, Arg.imm 4, ()) }
        fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ll_ptr, Arg.var p.fst, ()) } fun p =>
      Expr.store (Arg.imm (t := i32) 4294967295) (Arg.var p.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var hp, Arg.imm 968, ()) } fun p =>
         Expr.load i64 (Arg.var p.fst) fun ld =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var ld, Arg.imm 1, ()) } fun p =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var hp, Arg.imm 968, ()) } fun p_1 =>
         Expr.store (Arg.var p.fst) (Arg.var p_1.fst)
           (Expr.jump J (Arg.imm (t := .bool) true, ())))) Blocks.nil)
    fun Js =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 496, ()) } fun p =>
    Expr.load i64 (Arg.var p.fst) fun ld =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
                args := (Arg.var ld, Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var hp, Arg.imm 496, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                   args := (Arg.var ld, Arg.imm 1, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var hp, Arg.imm 496, ()) } fun p_1 =>
       Expr.store (Arg.var p.fst) (Arg.var p_1.fst) (Expr.jump Js.fst ()))
      (Expr.jump Js.fst ())

private theorem esubHdr_set_nr (h : FullHdr) (ag nr0 nr1 es0 : BitVec 64) :
    (eagerSubsumeHdr h ag nr0 es0).set_num_redundant nr1 = eagerSubsumeHdr h ag nr1 es0 := by
  cases h; rfl

private theorem esubHdr_set_ag (h : FullHdr) (ag0 ag1 nr0 es0 : BitVec 64) :
    (eagerSubsumeHdr h ag0 nr0 es0).set_arena_garbage ag1 = eagerSubsumeHdr h ag1 nr0 es0 := by
  cases h; rfl

private theorem esub_mark_finish_wp {Γ : Env} {Q : Post []} {X : XPost} {J : Cont [.bool]}
    {hp i2 ag' nr0 es0 : BitVec 64} {h : FullHdr} {ll : List (BitVec 32)}
    {R_f : Mem 64 → Prop} {m0 : Mem 64}
    (hi2_16 : i2.toNat < 16) (hll_len : ll.length = 16)
    (hm0 : (Eq ((eagerSubsumeHdr h ag' nr0 es0).toBytes.At hp) ⋆
      array (t := i32) h.last_learned ll ⋆ R_f) m0)
    (hJ : ∀ (nr' : BitVec 64) (m' : Mem 64),
      (Eq ((eagerSubsumeHdr h ag' nr' (es0 + 1#64)).toBytes.At hp) ⋆
        array (t := i32) h.last_learned (ll.set i2.toNat 0xFFFFFFFF#32) ⋆ R_f) m' →
      J (true, ()) m') :
    wp Γ Q X (esubMarkFinishAst hp h.last_learned i2 J) m0 := by
  have hi2_lt : i2.toNat < ll.length := by omega
  have hi2_idx : (i2 * 4#64).toNat / 4 = i2.toNat := by bv_omega
  dsimp only [esubMarkFinishAst]
  refine wp_join_state0 (fun (nr' : BitVec 64) m1 =>
    (Eq ((eagerSubsumeHdr h ag' nr' es0).toBytes.At hp) ⋆
      array (t := i32) h.last_learned ll ⋆ R_f) m1) ?_ ?_
  · intro _ nr' m1 hm1
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJ nr' _ (by dsimp only [eagerSubsumeHdr]; rw [← hi2_idx]; framecalc)
  · intro Jnr hJnr
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hJnr (nr0 - 1#64) _ (by rw [← esubHdr_set_nr h ag' nr0 (nr0 - 1#64) es0]; framecalc)
      · ftactic => exact hJnr nr0 m0 hm0

private abbrev esubPhase34Ast (ll_ptr new_ref : BitVec 64) (sub : Bool) : Expr Val Cont [] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.ret ()) Blocks.nil) fun Js =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                    args := (Arg.var new_ref, Arg.imm 2147483648, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.group (sig := [[i64]])
            (fun Js_1 => Blocks.cons (fun p =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
                          args := (Arg.var p.fst, Arg.imm 0, ()) } fun p_1 =>
              Expr.jnz (Arg.var p_1.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var p.fst, Arg.imm 4, ()) } fun p_2 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var ll_ptr, Arg.var p_2.fst, ()) } fun p_3 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                             args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_4 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var p_4.fst, Arg.imm 4, ()) } fun p_5 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var ll_ptr, Arg.var p_5.fst, ()) } fun p_6 =>
                 Expr.load i32 (Arg.var p_6.fst) fun ld =>
                 Expr.store (Arg.var ld) (Arg.var p_3.fst)
                   (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                    Expr.jump Js_1.fst (Arg.var p.fst, ())))
                (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                             args := (Arg.imm 0, ()) } fun p =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var ll_ptr, Arg.var p.fst, ()) } fun p =>
                 Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                             args := (Arg.var new_ref, ()) } fun p_2 =>
                 Expr.store (Arg.var p_2.fst) (Arg.var p.fst) (Expr.jump Js.fst ())))
              Blocks.nil)
            fun Js => Expr.jump Js.fst (Arg.imm 3, ()))
          (Expr.jump Js.fst ()))
      Blocks.nil)
    fun Js =>
    Expr.jnz (Arg.var sub)
      (Expr.group (sig := [[i64, i64]])
        (fun Js_1 => Blocks.cons (fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                      args := (Arg.var p.snd.fst, Arg.imm 4, ()) } fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var p.snd.fst, Arg.imm 4, ()) } fun p_2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var ll_ptr, Arg.var p_2.fst, ()) } fun p_3 =>
             Expr.load i32 (Arg.var p_3.fst) fun ld =>
             Expr.group (sig := [[i64]])
               (fun _ => Blocks.cons (fun p_4 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var p.snd.fst, Arg.imm 1, ()) } fun p =>
                 Expr.jump Js_1.fst (Arg.var p_4.fst, Arg.var p.fst, ())) Blocks.nil)
               fun Js =>
               Expr.let_ { sig := [i32, i32], code := OpCode.cmp .ne i32 .bool rfl,
                           args := (Arg.var ld, Arg.imm 4294967295, ()) } fun p_4 =>
               Expr.jnz (Arg.var p_4.fst)
                 (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p.fst, Arg.imm 4, ()) } fun p_5 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var ll_ptr, Arg.var p_5.fst, ()) } fun p_6 =>
                  Expr.store (Arg.var ld) (Arg.var p_6.fst)
                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                     Expr.jump Js.fst (Arg.var p.fst, ())))
                 (Expr.jump Js.fst (Arg.var p.fst, ())))
            (Expr.group (sig := [[i64]])
              (fun Js_2 => Blocks.cons (fun p =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p_2 =>
                Expr.jnz (Arg.var p_2.fst)
                  (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                               args := (Arg.var p.fst, Arg.imm 4, ()) } fun p_3 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var ll_ptr, Arg.var p_3.fst, ()) } fun p_4 =>
                   Expr.store (Arg.imm (t := i32) 4294967295) (Arg.var p_4.fst)
                     (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                      Expr.jump Js_2.fst (Arg.var p.fst, ())))
                  (Expr.jump Js.fst ())) Blocks.nil)
              fun Js => Expr.jump Js.fst (Arg.var p.fst, ()))) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ()))
      (Expr.jump Js.fst ())

private theorem esub_phase34_wp {Γ : Env} {Q : Post []} {X : XPost}
    {h2 : FullHdr} {ar ll0 : List (BitVec 32)} {ll_ptr new_ref : BitVec 64} {sub : Bool}
    {R_ll : Mem 64 → Prop} {m3 : Mem 64}
    (hll0_len : ll0.length = 16) (hll0_wf : LastLearnedWf h2 ar ll0)
    (hnr_ok : new_ref.toNat < 0x80000000 → new_ref.toNat ∈ arenaClauseRefs h2 ar)
    (hm3 : (array (t := i32) ll_ptr ll0 ⋆ R_ll) m3)
    (hQ : ∀ ll5 m5, ll5.length = 16 → LastLearnedWf h2 ar ll5 →
      (array (t := i32) ll_ptr ll5 ⋆ R_ll) m5 → Q () m5) :
    wp Γ Q X (esubPhase34Ast ll_ptr new_ref sub) m3 := by
  dsimp only [esubPhase34Ast]
  refine wp_join_state0 (fun (ll4 : List (BitVec 32)) m4 =>
    ll4.length = 16 ∧ LastLearnedWf h2 ar ll4 ∧ (array (t := i32) ll_ptr ll4 ⋆ R_ll) m4) ?_ ?_
  · intro _ ll4 m4 ⟨hll4_len, hll4_wf, hm4⟩
    rw [Blocks.get_here]
    refine wp_join_state0 (fun (ll5 : List (BitVec 32)) m5 =>
      ll5.length = 16 ∧ LastLearnedWf h2 ar ll5 ∧ (array (t := i32) ll_ptr ll5 ⋆ R_ll) m5) ?_ ?_
    · intro _ ll5 m5 ⟨hll5_len, hll5_wf, hm5⟩
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        ftactic => exact hQ ll5 m5 hll5_len hll5_wf hm5
    · intro J5 hJ5
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hnr_lt : new_ref.toNat < 0x80000000 := by assumption
            have hnr_ref : new_ref.toNat ∈ arenaClauseRefs h2 ar := hnr_ok hnr_lt
            refine wp_while_state1 (fun st : BitVec 64 × List (BitVec 32) => st.1)
              (fun st => st.1.toNat)
              (fun (kv, llk) mk => kv.toNat ≤ 3 ∧ llk.length = 16 ∧
                LastLearnedWf h2 ar llk ∧ (array (t := i32) ll_ptr llk ⋆ R_ll) mk) ?_ ?_
            · intro Jk hJk
              exact hJk (3#64, ll4) m4 ⟨Nat.le_refl _, hll4_len, hll4_wf, hm4⟩
            · intro Jk ⟨kv, llk⟩ mk ⟨hk_le, hllk_len, hllk_wf, hmk⟩ ihk
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hk_pos : 0 < kv.toNat := by assumption
                    have hk1_lt : kv.toNat - 1 < llk.length := by omega
                    have hk_lt : kv.toNat < llk.length := by omega
                    have hk_sub : (kv - 1#64).toNat = kv.toNat - 1 := bv64_sub1_toNat_of_pos hk_pos
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        let llk' := llk.set kv.toNat (llk[kv.toNat - 1]'hk1_lt)
                        have hwf' := lastLearnedWf_shift_step hllk_wf hk_pos (by omega) (by omega)
                        exact ihk (kv - 1#64, llk') _ (by dsimp only; rw [hk_sub]; omega)
                          ⟨by rw [hk_sub]; omega, by simp [llk', hllk_len], hwf', by framecalc⟩
                · ftactic =>
                    have h0_lt : 0 < llk.length := by omega
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        let ll5 := llk.set 0 (new_ref.setWidth 32)
                        have hnr_tr : (new_ref.setWidth 32).toNat = new_ref.toNat := by bv_omega
                        have hwf5 : LastLearnedWf h2 ar ll5 :=
                          lastLearnedWf_set_mem hllk_wf (Or.inr (hnr_tr.symm ▸ hnr_ref))
                        exact hJ5 ll5 _ ⟨by simp [ll5, hllk_len], hwf5, by framecalc⟩
        · ftactic => exact hJ5 ll4 m4 ⟨hll4_len, hll4_wf, hm4⟩
  · intro J4 hJ4
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_while_state
            (fun st : BitVec 64 × BitVec 64 × List (BitVec 32) => (st.1, st.2.1, ()))
            (fun st => 4 - st.2.1.toNat)
            (fun (qv, pv, llp) mp => qv.toNat ≤ pv.toNat ∧ pv.toNat ≤ 4 ∧ llp.length = 16 ∧
              LastLearnedWf h2 ar llp ∧ (array (t := i32) ll_ptr llp ⋆ R_ll) mp) ?_ ?_
          · intro Jp hJp
            exact hJp (0#64, 0#64, ll0) m3 ⟨Nat.le_refl _, Nat.zero_le _, hll0_len, hll0_wf, hm3⟩
          · intro Jp ⟨qv, pv, llp⟩ mp ⟨hq_le, hp_le, hllp_len, hllp_wf, hmp⟩ ihp
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hp_lt : pv.toNat < 4 := by assumption
                  have hp_16 : pv.toNat < llp.length := by omega
                  have hq_16 : qv.toNat < llp.length := by omega
                  have hp1 : (pv + 1#64).toNat = pv.toNat + 1 := bv64_add1_toNat (by omega)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_state1 (t := i64)
                        (fun st : BitVec 64 × List (BitVec 32) => st.1)
                        (fun (qv', llp') mp' => qv'.toNat ≤ pv.toNat + 1 ∧ llp'.length = 16 ∧
                          LastLearnedWf h2 ar llp' ∧ (array (t := i32) ll_ptr llp' ⋆ R_ll) mp')
                        ?_ ?_
                      · intro _ ⟨qv', llp'⟩ mp' ⟨hq'_le, hllp'_len, hllp'_wf, hmp'⟩
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact ihp (qv', pv + 1#64, llp') mp' (by dsimp only; rw [hp1]; omega)
                              ⟨by rw [hp1]; omega, by rw [hp1]; omega, hllp'_len, hllp'_wf, hmp'⟩
                      · intro Jpc hJpc
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              let crp := llp[pv.toNat]'hp_16
                              have hcrp_mem : crp = 0xFFFFFFFF#32 ∨
                                  crp.toNat ∈ arenaClauseRefs h2 ar := by
                                have := hllp_wf pv.toNat (by omega)
                                rwa [List.getElem?_eq_getElem hp_16, Option.getD_some] at this
                              have hq1 : (qv + 1#64).toNat = qv.toNat + 1 :=
                                bv64_add1_toNat (by omega)
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact hJpc (qv + 1#64, llp.set qv.toNat crp) _
                                    ⟨by rw [hq1]; omega, by simp [hllp_len],
                                     lastLearnedWf_set_mem hllp_wf hcrp_mem, by framecalc⟩
                          · ftactic => exact hJpc (qv, llp) mp ⟨by omega, hllp_len, hllp_wf, hmp⟩
              · ftactic =>
                  refine wp_while_state1 (fun st : BitVec 64 × List (BitVec 32) => st.1)
                    (fun st => 4 - st.1.toNat)
                    (fun (qq, llq) mq => qq.toNat ≤ 4 ∧ llq.length = 16 ∧
                      LastLearnedWf h2 ar llq ∧ (array (t := i32) ll_ptr llq ⋆ R_ll) mq) ?_ ?_
                  · intro Jq hJq
                    exact hJq (qv, llp) mp ⟨by omega, hllp_len, hllp_wf, hmp⟩
                  · intro Jq ⟨qq, llq⟩ mq ⟨hqq_le, hllq_len, hllq_wf, hmq⟩ ihq
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hqq_lt : qq.toNat < 4 := by assumption
                          have hqq_16 : qq.toNat < llq.length := by omega
                          have hqq1 : (qq + 1#64).toNat = qq.toNat + 1 :=
                            bv64_add1_toNat (by omega)
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact ihq (qq + 1#64, llq.set qq.toNat 0xFFFFFFFF#32) _
                                (by dsimp only; rw [hqq1]; omega)
                                ⟨by rw [hqq1]; omega, by simp [hllq_len],
                                 lastLearnedWf_set_sentinel hllq_wf qq.toNat, by framecalc⟩
                      · ftactic => exact hJ4 llq mq ⟨hllq_len, hllq_wf, hmq⟩
      · ftactic => exact hJ4 ll0 m3 ⟨hll0_len, hll0_wf, hm3⟩

private abbrev esubTailAst (h : FullHdr) (new_ref : BitVec 64) (sub : Bool) : Expr Val Cont [] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons (fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                  args := (Arg.var p.fst, Arg.var h.tmp_len, ()) } fun p_1 =>
      Expr.jnz (Arg.var p_1.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p.fst, Arg.imm 4, ()) } fun p_2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var h.tmp_lits, Arg.var p_2.fst, ()) } fun p_3 =>
         Expr.load i32 (Arg.var p_3.fst) fun ld =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p_4 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var h.lit_mark, Arg.var p_4.fst, ()) } fun p_5 =>
         Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_6 =>
         Expr.store (Arg.var p_6.fst) (Arg.var p_5.fst)
           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
            Expr.jump Js.fst (Arg.var p.fst, ())))
        (esubPhase34Ast h.last_learned new_ref sub)) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem esub_tail_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp new_ref : BitVec 64} {h : FullHdr} {lm0 lm1 vals : List (BitVec 8)}
    {tmp ar0 lvl rsns : List (BitVec 32)} {st2 : EsubSt} {sub2 : Bool}
    {R : Mem 64 → Prop} {m2 : Mem 64}
    (hpre : EagerSubsumePre h new_ref lm0 vals tmp ar0 st2.ll lvl rsns → False → False)
    (hmv : h.max_vars.toNat < 2 * 2 ^ 28) (htl_le : h.tmp_len.toNat ≤ h.max_vars.toNat)
    (htmp_len : tmp.length = h.max_vars.toNat)
    (htmp_lt : ∀ k < h.tmp_len.toNat, (tmp[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat)
    (hlm0_len : lm0.length = 2 * h.max_vars.toNat)
    (hlm0_zero : ∀ l < 2 * h.max_vars.toNat, lm0[l]?.getD 0#8 = 0#8)
    (hlm1_len : lm1.length = 2 * h.max_vars.toNat)
    (hlm1_sub : ∀ l < 2 * h.max_vars.toNat, lm1[l]?.getD 0#8 ≠ 0#8 →
      ∃ j < h.tmp_len.toNat, (tmp[j]?.getD 0#32).toNat = l)
    (hrel2 : EagerSubsumeArenaRel h vals lvl rsns ar0 st2.ar)
    (hll2_len : st2.ll.length = 16)
    (hll2_wf : LastLearnedWf (eagerSubsumeHdr h st2.ag st2.nr st2.es) st2.ar st2.ll)
    (hnr_ok : new_ref.toNat < 0x80000000 → new_ref.toNat ∈ arenaClauseRefs h ar0)
    (hm2 : (EsubMem hp h st2.ag st2.nr st2.es lm1 vals tmp st2.ar st2.ll lvl rsns ⋆ R) m2)
    (hQ : ∀ (ag' nr' es' : BitVec 64) (ar' ll' : List (BitVec 32)) (m' : Mem 64),
      let h' := eagerSubsumeHdr h ag' nr' es'
      EagerSubsumeArenaRel h vals lvl rsns ar0 ar' → ll'.length = 16 →
      LastLearnedWf h' ar' ll' →
      (EagerSubsumeMem hp h' lm0 vals tmp ar' ll' lvl rsns ⋆ R) m' → Q () m') :
    wp Γ Q X (esubTailAst h new_ref sub2) m2 := by
  let _ := hpre
  let h2 := eagerSubsumeHdr h st2.ag st2.nr st2.es
  dsimp only [esubTailAst]
  refine wp_while_state1 (fun st : BitVec 64 × List (BitVec 8) => st.1)
    (fun st => h.tmp_len.toNat - st.1.toNat)
    (fun (i3, lm3) m3 =>
      i3.toNat ≤ h.tmp_len.toNat ∧ lm3.length = 2 * h.max_vars.toNat ∧
      (∀ l < 2 * h.max_vars.toNat, lm3[l]?.getD 0#8 ≠ 0#8 →
        (∃ j < h.tmp_len.toNat, (tmp[j]?.getD 0#32).toNat = l) ∧
        (∀ j < i3.toNat, (tmp[j]?.getD 0#32).toNat ≠ l)) ∧
      (EsubMem hp h st2.ag st2.nr st2.es lm3 vals tmp st2.ar st2.ll lvl rsns ⋆ R) m3) ?_ ?_
  · intro J3 hJ3
    exact hJ3 (0#64, lm1) m2 ⟨Nat.zero_le _, hlm1_len,
      fun l hl hnz => ⟨hlm1_sub l hl hnz, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, hm2⟩
  · intro J3 ⟨i3, lm3⟩ m3 ⟨hi3_le, hlm3_len, hlm3_inv, hm3⟩ ih3
    rw [Blocks.get_here]; dsimp only [EsubMem] at hm3
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi3_lt : i3.toNat < h.tmp_len.toNat := by assumption
          have hi3_tmp : i3.toNat < tmp.length := by rw [htmp_len]; omega
          have hlit_lt : (tmp[i3.toNat]'hi3_tmp).toNat < 2 * h.max_vars.toNat := by
            have := htmp_lt i3.toNat hi3_lt
            rwa [List.getElem?_eq_getElem hi3_tmp, Option.getD_some] at this
          sym =>
            fsteps_nogrp
            ftactic =>
              have hi3_1 : (i3 + 1#64).toNat = i3.toNat + 1 := bv64_add1_toNat (by omega)
              refine ih3 (i3 + 1#64, lm3.set (tmp[i3.toNat]'hi3_tmp).toNat 0#8) _
                (by dsimp only; rw [hi3_1]; omega)
                ⟨by rw [hi3_1]; omega, by simp [hlm3_len], ?_, by framecalc⟩
              rw [hi3_1]
              have hget : (tmp[i3.toNat]?.getD 0#32).toNat = (tmp[i3.toNat]'hi3_tmp).toNat := by
                rw [List.getElem?_eq_getElem hi3_tmp, Option.getD_some]
              rw [← hget]; exact eagerSub_lm_clear_step hlm3_len (hget ▸ hlit_lt) hlm3_inv
      · ftactic =>
          have hi3_eq : i3.toNat = h.tmp_len.toNat := by
            have hge : ¬ (i3.toNat < h.tmp_len.toNat) := by assumption
            omega
          have hlm3_eq : lm3 = lm0 := by
            refine list_bv8_eq_of_zero hlm3_len hlm0_len (fun l hl => ?_) hlm0_zero
            exact Classical.byContradiction fun hnz => by
              obtain ⟨⟨j, hj, hje⟩, hnone⟩ := hlm3_inv l hl hnz
              exact hnone j (hi3_eq ▸ hj) hje
          rw [hlm3_eq] at hm3
          let R_ll := Eq (h2.toBytes.At hp) ⋆ array (t := i8) h.lit_mark lm0 ⋆
            array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena st2.ar ⋆
            array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
            array (t := i32) h.reason rsns ⋆ R
          refine esub_phase34_wp (R_ll := R_ll) hll2_len hll2_wf
            (fun hlt => hrel2.refs_eq.symm ▸ hnr_ok hlt)
            (by dsimp only [R_ll, h2]; framecalc)
            fun ll5 m5 hll5_len hll5_wf hm5 =>
              hQ st2.ag st2.nr st2.es st2.ar ll5 m5 hrel2 hll5_len hll5_wf
                (by
                  change (EsubMem hp h st2.ag st2.nr st2.es lm0 vals tmp st2.ar ll5 lvl rsns ⋆ R) m5
                  dsimp only [EsubMem]
                  dsimp only [R_ll, h2] at hm5
                  framecalc)

/-- FrameCalc WP soundness proof for `kissat_eagerly_subsume_last_learned` against
`eagerSubsumeSpec`. -/
private theorem esub_mark_step_inv {hp i2 : BitVec 64} {h : FullHdr}
    {lm1 vals : List (BitVec 8)} {tmp ar0 lvl rsns : List (BitVec 32)}
    {R : Mem 64 → Prop} {st2 : EsubSt} {cr csz : BitVec 32} {nr' : BitVec 64} {m' : Mem 64}
    (hrel2 : EagerSubsumeArenaRel h vals lvl rsns ar0 st2.ar)
    (hstep_rel : EagerSubsumeArenaRel h vals lvl rsns st2.ar
      (st2.ar.set cr.toNat (arenaHdr st2.ar cr.toNat ||| 0x00080000#32)))
    (hll2_len : st2.ll.length = 16)
    (hll2_wf : LastLearnedWf (eagerSubsumeHdr h st2.ag st2.nr st2.es) st2.ar st2.ll)
    (hm' : (Eq ((eagerSubsumeHdr h (st2.ag + 3#64 + csz.setWidth 64) nr'
        (st2.es + 1#64)).toBytes.At hp) ⋆
      array (t := i32) h.last_learned (st2.ll.set i2.toNat 0xFFFFFFFF#32) ⋆
      (array (t := i8) h.lit_mark lm1 ⋆ array (t := i32) h.tmp_lits tmp ⋆
        array (t := i32) h.arena
          (st2.ar.set cr.toNat (arenaHdr st2.ar cr.toNat ||| 0x00080000#32)) ⋆
        array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.reason rsns ⋆ R)) m') :
    EsubInv hp h lm1 vals tmp ar0 lvl rsns R
      ⟨st2.ag + 3#64 + csz.setWidth 64, nr', st2.es + 1#64,
        st2.ar.set cr.toNat (arenaHdr st2.ar cr.toNat ||| 0x00080000#32),
        st2.ll.set i2.toNat 0xFFFFFFFF#32⟩ m' :=
  ⟨hrel2.trans hstep_rel, by simp [hll2_len],
   lastLearnedWf_set_sentinel
     (lastLearnedWf_of_refs_subset hll2_wf fun r hr => hstep_rel.refs_eq.symm ▸ hr) i2.toNat,
   by dsimp only [EsubMem]; framecalc⟩

private theorem esub_mark_mem_idx {i2 : BitVec 64} {ll ar : List (BitVec 32)}
    (hi2_16 : i2.toNat < 16) (hll_len : ll.length = 16)
    (hcr_lt : (ll[i2.toNat]'(by omega)).toNat < ar.length)
    (hcr2_lt : (ll[i2.toNat]'(by omega)).toNat + 2 < ar.length) :
    let cr := ll[i2.toNat]'(by omega)
    let cr_r := ll[(i2 * 4#64).toNat / 4]'(by
      have : (i2 * 4#64).toNat / 4 = i2.toNat := by bv_omega
      omega)
    cr_r = cr ∧
    ar[((cr_r.setWidth 64 + 2#64) * 4#64).toNat / 4]'(by
      have hi : (i2 * 4#64).toNat / 4 = i2.toNat := by bv_omega
      have hc : cr_r = cr := getElem_congr_idx hi
      rw [hc]
      have := cr.isLt
      have : ((cr.setWidth 64 + 2#64) * 4#64).toNat / 4 = cr.toNat + 2 := by bv_omega
      rw [this]; exact hcr2_lt) = ar[cr.toNat + 2]'hcr2_lt ∧
    ar[cr_r.toNat]'(by
      have hi : (i2 * 4#64).toNat / 4 = i2.toNat := by bv_omega
      have hc : cr_r = cr := getElem_congr_idx hi
      rwa [hc]) = ar[cr.toNat]'hcr_lt := by
  have hi : (i2 * 4#64).toNat / 4 = i2.toNat := by bv_omega
  have hc : ll[(i2 * 4#64).toNat / 4]'(by omega) = ll[i2.toNat]'(by omega) :=
    getElem_congr_idx hi
  refine ⟨hc, ?_, getElem_congr_idx (congrArg BitVec.toNat hc)⟩
  simp only [hc]
  exact getElem_congr_idx (by have := (ll[i2.toNat]'(by omega)).isLt; bv_omega)

private abbrev esubLoop2bAst (hp : BitVec 64) (h : FullHdr) (i2 : BitVec 64) (sub2 : Bool)
    (cr hdr csz : BitVec 32) (J : Cont [.bool]) : Expr Val Cont [] :=
  Expr.group (sig := [[.bool, i32]])
    (fun _ => Blocks.cons (fun p =>
      Expr.group (sig := [[.bool]])
        (fun _ => Blocks.cons (fun p => Expr.jump J (Arg.var p.fst, ())) Blocks.nil) fun Js =>
        Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.var sub2, ()))
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cr, ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var h.arena, Arg.var p.fst, ()) } fun p =>
           Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                       args := (Arg.var hdr, Arg.imm 524288, ()) } fun p_1 =>
           Expr.store (Arg.var p_1.fst) (Arg.var p.fst)
             (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var hp, Arg.imm 472, ()) } fun p =>
              Expr.load i64 (Arg.var p.fst) fun ld =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var ld, Arg.imm 3, ()) } fun p =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                          args := (Arg.var csz, ()) } fun p_2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p.fst, Arg.var p_2.fst, ()) } fun p =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var hp, Arg.imm 472, ()) } fun p_3 =>
              Expr.store (Arg.var p.fst) (Arg.var p_3.fst)
                (esubMarkFinishAst hp h.last_learned i2 Js.fst))))
      Blocks.nil)
    fun Js =>
      Expr.group (sig := [[i32]])
        (fun Js_1 => Blocks.cons (fun p =>
          Expr.let_ { sig := [i32, i32], code := OpCode.cmp .ult i32 .bool rfl,
                      args := (Arg.var p.fst, Arg.var csz, ()) } fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                         args := (Arg.var cr, ()) } fun p_2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p_2.fst, Arg.imm 3, ()) } fun p_3 =>
             Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                         args := (Arg.var p.fst, ()) } fun p_4 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p_3.fst, Arg.var p_4.fst, ()) } fun p_5 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var p_5.fst, Arg.imm 4, ()) } fun p_6 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var h.arena, Arg.var p_6.fst, ()) } fun p_7 =>
             Expr.load i32 (Arg.var p_7.fst) fun ld =>
             Expr.group (sig := [[]])
               (fun _ => Blocks.cons (fun _ =>
                 Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                             args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                 Expr.jump Js_1.fst (Arg.var p.fst, ())) Blocks.nil) fun Js_2 =>
               Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                           args := (Arg.var ld, ()) } fun p_8 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var hp, Arg.imm 776, ()) } fun p_9 =>
               Expr.load i64 (Arg.var p_9.fst) fun ld_1 =>
               Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                           args := (Arg.imm 1, ()) } fun p_10 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                           args := (Arg.var ld_1, Arg.var p_10.fst, ()) } fun p_11 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                           args := (Arg.var p_8.fst, Arg.var p_11.fst, ()) } fun p_12 =>
               Expr.jnz (Arg.var p_12.fst)
                 (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                              args := (Arg.var ld, ()) } fun p_13 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var h.values, Arg.var p_13.fst, ()) } fun p_14 =>
                  Expr.load i8 (Arg.var p_14.fst) fun ld_2 =>
                  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8,
                              args := (Arg.imm 0, ()) } fun p_15 =>
                  Expr.let_ { sig := [i8], code := OpCode.sext 8 32,
                              args := (Arg.var ld_2, ()) } fun p_16 =>
                  Expr.let_ { sig := [i8], code := OpCode.sext 8 32,
                              args := (Arg.var p_15.fst, ()) } fun p_17 =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.cmp .sgt i32 .bool rfl,
                              args := (Arg.var p_16.fst, Arg.var p_17.fst, ()) } fun p_18 =>
                  Expr.jnz (Arg.var p_18.fst)
                    (Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                                 args := (Arg.var ld, Arg.imm 1, ()) } fun p_19 =>
                     Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                 args := (Arg.var p_19.fst, ()) } fun p_20 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                 args := (Arg.var p_20.fst, Arg.imm 4, ()) } fun p_21 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var h.level, Arg.var p_21.fst, ()) } fun p_22 =>
                     Expr.load i32 (Arg.var p_22.fst) fun ld_3 =>
                     Expr.let_ { sig := [i32, i32], code := OpCode.cmp .ugt i32 .bool rfl,
                                 args := (Arg.var ld_3, Arg.imm 0, ()) } fun p_23 =>
                     Expr.jnz (Arg.var p_23.fst)
                       (Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                                    args := (Arg.var ld, Arg.imm 1, ()) } fun p_24 =>
                        Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                    args := (Arg.var p_24.fst, ()) } fun p_25 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p_25.fst, Arg.imm 4, ()) } fun p_26 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var h.reason, Arg.var p_26.fst, ()) } fun p_27 =>
                        Expr.load i32 (Arg.var p_27.fst) fun ld_4 =>
                        Expr.let_ { sig := [i32, i32], code := OpCode.cmp .eq i32 .bool rfl,
                                    args := (Arg.var ld_4, Arg.var cr, ()) } fun p_28 =>
                        Expr.jnz (Arg.var p_28.fst)
                          (Expr.jump Js.fst (Arg.imm true, Arg.var p.fst, ()))
                          (Expr.jump Js_2.fst ()))
                       (Expr.jump Js_2.fst ()))
                    (Expr.jump Js_2.fst ()))
                 (Expr.jump Js_2.fst ()))
            (Expr.jump Js.fst (Arg.imm false, Arg.var p.fst, ()))) Blocks.nil)
        fun Js_1 => Expr.jump Js_1.fst (Arg.imm 0, ())

private theorem esub_loop2b_wp {Γ : Env} {Q : Post []} {X : XPost} {J : Cont [.bool]}
    {hp i2 : BitVec 64} {sub2 : Bool} {h : FullHdr}
    {lm1 vals : List (BitVec 8)} {tmp ar0 lvl rsns : List (BitVec 32)}
    {R : Mem 64 → Prop} {st2 : EsubSt} {cr hdr csz : BitVec 32} {m2 : Mem 64}
    (hmv : h.max_vars.toNat < 2 * 2 ^ 28) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat) (hlvl_len : lvl.length = h.max_vars.toNat)
    (hrs_len : rsns.length = h.max_vars.toNat)
    (hi2_lt : i2.toNat < 16) (hll2_len : st2.ll.length = 16)
    (har2_len : st2.ar.length = h.arena_cap.toNat)
    (hrel2 : EagerSubsumeArenaRel h vals lvl rsns ar0 st2.ar)
    (hast2 : ArenaStructInv h st2.ar)
    (hll2_wf : LastLearnedWf (eagerSubsumeHdr h st2.ag st2.nr st2.es) st2.ar st2.ll)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs h st2.ar)
    (hcr_lt_ar : cr.toNat < st2.ar.length)
    (hcr_end : cr.toNat + 3 + csz.toNat ≤ st2.ar.length)
    (hng : arenaClauseGarb st2.ar cr.toNat = false)
    (hhdr_eq : arenaHdr st2.ar cr.toNat = hdr)
    (hcsz_eq : csz.toNat = arenaClauseSize st2.ar cr.toNat)
    (hm2 : (EsubMem hp h st2.ag st2.nr st2.es lm1 vals tmp st2.ar st2.ll lvl rsns ⋆ R) m2)
    (hdone : ∀ (sb : Bool) (st' : EsubSt) (m' : Mem 64),
      EsubInv hp h lm1 vals tmp ar0 lvl rsns R st' m' → J (sb, ()) m')
    (hskip : J (sub2, ()) m2) :
    wp Γ Q X (esubLoop2bAst hp h i2 sub2 cr hdr csz J) m2 := by
  dsimp only [esubLoop2bAst]
  refine wp_while_break_state (brkTs := [.bool, i32]) (lpTs := [i32])
    (fun st : Bool × BitVec 32 => (st.1, st.2, ()))
    (fun (act, _) ma => ma = m2 ∧ (act = false → ∀ k < csz.toNat,
      ¬ EsubActLit h vals lvl rsns cr (st2.ar[cr.toNat + 3 + k]?.getD 0#32)))
    (fun rj : BitVec 32 => (rj, ()))
    (fun rj => csz.toNat - rj.toNat)
    (fun rj ma => rj.toNat ≤ csz.toNat ∧ ma = m2 ∧ ∀ k < rj.toNat,
      ¬ EsubActLit h vals lvl rsns cr (st2.ar[cr.toNat + 3 + k]?.getD 0#32)) ?_ ?_ ?_
  · intro _ ⟨act, _⟩ ma ⟨hma, hact⟩
    rcases hma.symm with rfl; rw [Blocks.get_here]
    refine esub_group_fwd fun J2m hfwd_m => ?_
    have hdone_m : ∀ (sb : Bool) (st' : EsubSt) (m' : Mem 64),
        EsubInv hp h lm1 vals tmp ar0 lvl rsns R st' m' → J2m (sb, ()) m' :=
      fun sb st' m' hinv' => hfwd_m sb m' (hdone sb st' m' hinv')
    have hskip_m : J2m (sub2, ()) m2 := hfwd_m sub2 m2 hskip
    clear hfwd_m
    sym =>
      fsteps_nogrp
      · ftactic => exact hskip_m
      · ftactic =>
          have hactf : act = false := by cases act <;> simp_all
          have hnonact := esub_nonact_of_scan hcsz_eq (hact hactf)
          have hstep_rel := markGarb_eagerSubsumeArenaRel
            (by omega : h.arena_len.toNat ≤ st2.ar.length) hast2 hcr_ref hng hnonact
          let ar' := st2.ar.set cr.toNat (arenaHdr st2.ar cr.toNat ||| 0x00080000#32)
          let ag' := st2.ag + 3#64 + csz.setWidth 64
          let R_f := array (t := i8) h.lit_mark lm1 ⋆ array (t := i32) h.tmp_lits tmp ⋆
            array (t := i32) h.arena ar' ⋆ array (t := i8) h.values vals ⋆
            array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆ R
          refine esub_mark_finish_wp (R_f := R_f) hi2_lt hll2_len (by
            dsimp only [R_f, ar', ag']
            rw [hhdr_eq, ← esubHdr_set_ag h st2.ag]
            framecalc)
            fun nr' m' hm' =>
              hdone_m true _ m' (esub_mark_step_inv hrel2 hstep_rel hll2_len hll2_wf hm')
  · intro B2b L2b rj ma hB2b hL2b ⟨hrj_le, hma, hscan⟩
    rcases hma.symm with rfl; rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hrj_lt : rj.toNat < csz.toNat := by assumption
          have hrj_ar : cr.toNat + 3 + rj.toNat < st2.ar.length := by omega
          have hrj1 : (rj + 1).toNat = rj.toNat + 1 :=
            bv32_add1_bv_toNat (by have := csz.isLt; omega)
          have hrj_idx : ((cr.setWidth 64 + 3#64 + rj.setWidth 64) * 4#64).toNat / 4 =
              cr.toNat + 3 + rj.toNat := by
            have := cr.isLt; have := rj.isLt; bv_omega
          let rl := st2.ar[cr.toNat + 3 + rj.toNat]'hrj_ar
          have hrl_raw : st2.ar[((cr.setWidth 64 + 3#64 + rj.setWidth 64) * 4#64).toNat / 4]'(by
              rw [hrj_idx]; exact hrj_ar) = rl := getElem_congr_idx hrj_idx
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state0 (fun (_ : Unit) mb =>
                mb = m2 ∧ ¬ EsubActLit h vals lvl rsns cr rl) ?_ ?_
              · intro _ _ mb ⟨hmb, hnot⟩
                rcases hmb.symm with rfl; rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic => rw [hrj1]; omega
                  · ftactic =>
                      refine ⟨by rw [hrj1]; omega, rfl, fun k hk => ?_⟩
                      rw [hrj1] at hk
                      by_cases hkr : k = rj.toNat
                      · subst hkr
                        rw [List.getElem?_eq_getElem hrj_ar, Option.getD_some]; exact hnot
                      · exact hscan k (by omega)
              · intro J2b hJ2b
                rw [hrl_raw]
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hB2b (true, rj) m2 ⟨rfl, fun h => by cases h⟩
                  · ftactic =>
                      have hsh := esub_shl1_toNat (cv := h.cur_vars) (by omega)
                      have hlt1 : rl.toNat % 2 ^ 64 < (h.cur_vars <<< 1#64).toNat := by assumption
                      have hrl_lt : rl.toNat < 2 * h.cur_vars.toNat := by
                        have := rl.isLt; omega
                      have hrl_r : rl.toNat / 2 < rsns.length := by rw [hrs_len]; omega
                      have hne : rsns[(rl >>> (1 : Nat)).toNat]'(by
                          change (rl >>> 1#32).toNat < rsns.length
                          rw [bv32_lshr_1]; exact hrl_r) ≠ cr := by assumption
                      exact hJ2b () m2 ⟨rfl, esub_not_act_rsn (hr := hrl_r) (by
                        rw [← getElem_congr_idx (bv32_lshr_1 rl)]; exact hne)⟩
                  · ftactic =>
                      have hsh := esub_shl1_toNat (cv := h.cur_vars) (by omega)
                      have hlt1 : rl.toNat % 2 ^ 64 < (h.cur_vars <<< 1#64).toNat := by assumption
                      have hrl_lt : rl.toNat < 2 * h.cur_vars.toNat := by
                        have := rl.isLt; omega
                      have hrl_v : rl.toNat / 2 < lvl.length := by rw [hlvl_len]; omega
                      have hle : ¬ (0#32).toNat < (lvl[(rl >>> (1 : Nat)).toNat]'(by
                          change (rl >>> 1#32).toNat < lvl.length
                          rw [bv32_lshr_1]; exact hrl_v)).toNat := by assumption
                      exact hJ2b () m2 ⟨rfl, esub_not_act_lvl (hv := hrl_v) (by
                        rw [← getElem_congr_idx (bv32_lshr_1 rl)]; exact hle)⟩
                  · ftactic =>
                      have hsh := esub_shl1_toNat (cv := h.cur_vars) (by omega)
                      have hlt1 : rl.toNat % 2 ^ 64 < (h.cur_vars <<< 1#64).toNat := by assumption
                      have hrl_lt : rl.toNat < 2 * h.cur_vars.toNat := by
                        have := rl.isLt; omega
                      have hrl_vals : rl.toNat < vals.length := by rw [hvals_len]; omega
                      have hvf : (0#32).slt (BitVec.signExtend 32 (vals[rl.toNat]'hrl_vals)) =
                          false := by assumption
                      exact hJ2b () m2 ⟨rfl, esub_not_act_val (hv := hrl_vals) (by
                        rw [hvf]; decide)⟩
                  · ftactic =>
                      have hsh := esub_shl1_toNat (cv := h.cur_vars) (by omega)
                      have hge1 : ¬ rl.toNat % 2 ^ 64 < (h.cur_vars <<< 1#64).toNat := by assumption
                      exact hJ2b () m2 ⟨rfl, fun hbad => by
                        have := rl.isLt; have := hbad.1; omega⟩
      · ftactic =>
          have hrj_eq : rj.toNat = csz.toNat := by
            have hge : ¬ rj.toNat < csz.toNat := by assumption
            omega
          exact hB2b (false, rj) m2 ⟨rfl, fun _ => hrj_eq ▸ hscan⟩
  · intro _ L2b _ hL2b
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨Nat.zero_le _, rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩

public theorem kissat_eagerly_subsume_last_learned_wp (Γ : Env) :
    ∀ xs m Q X, eagerSubsumeSpec xs m Q X →
      Func.wp Γ kissat_eagerly_subsume_last_learned_body xs m Q X := by
  rintro ⟨hp, new_ref, ⟨⟩⟩ m Q X ⟨h, lm0, vals, tmp, ar0, ll0, lvl, rsns, R, hpre, hm, hQ⟩
  have hmv := hpre.max_vars_lt; have hac := hpre.arena_cap_lt
  unfold dimacsBound at hmv hac
  have hcv_le := hpre.cur_vars_le; have hal_le := hpre.arena_len_le
  have htl_le := hpre.tmp_len_le
  unfold Func.wp kissat_eagerly_subsume_last_learned_body
  dsimp only [EagerSubsumeMem] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (fun st : BitVec 64 × List (BitVec 8) => st.1)
        (fun st => h.tmp_len.toNat - st.1.toNat)
        (fun (i, lm) mL =>
          i.toNat ≤ h.tmp_len.toNat ∧ lm.length = 2 * h.max_vars.toNat ∧
          (∀ l < 2 * h.max_vars.toNat, lm[l]?.getD 0#8 ≠ 0#8 →
            ∃ j < i.toNat, (tmp[j]?.getD 0#32).toNat = l) ∧
          (EagerSubsumeMem hp h lm vals tmp ar0 ll0 lvl rsns ⋆ R) mL) ?_ ?_
      · intro J hJ
        exact hJ (0#64, lm0) m ⟨Nat.zero_le _, hpre.lm_len,
          fun l hl hnz => absurd (hpre.lm_zero l hl) hnz, hm⟩
      · intro J ⟨i, lm1⟩ m1 ⟨hi_le, hlm1_len, hlm1_inv, hm1⟩ ih1
        rw [Blocks.get_here]; dsimp only [EagerSubsumeMem] at hm1 ⊢
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_lt : i.toNat < h.tmp_len.toNat := by assumption
              have hi_tmp : i.toNat < tmp.length := by rw [hpre.tmp_len_arr]; omega
              have hlit_lt : (tmp[i.toNat]'hi_tmp).toNat < 2 * h.max_vars.toNat := by
                have := hpre.tmp_lits_lt i.toNat hi_lt
                rwa [List.getElem?_eq_getElem hi_tmp, Option.getD_some] at this
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat (by omega)
                  refine ih1 (i + 1#64, lm1.set (tmp[i.toNat]'hi_tmp).toNat 1#8) _
                    (by dsimp only; rw [hi1]; omega)
                    ⟨by rw [hi1]; omega, by simp [hlm1_len], ?_, by framecalc⟩
                  rw [hi1]
                  have hget : (tmp[i.toNat]?.getD 0#32).toNat = (tmp[i.toNat]'hi_tmp).toNat := by
                    rw [List.getElem?_eq_getElem hi_tmp, Option.getD_some]
                  rw [← hget]; exact eagerSub_lm_step hlm1_inv
          · ftactic =>
              have hi_eq : i.toNat = h.tmp_len.toNat := by
                have hge : ¬ (i.toNat < h.tmp_len.toNat) := by assumption
                omega
              have hlm1_sub : ∀ l < 2 * h.max_vars.toNat, lm1[l]?.getD 0#8 ≠ 0#8 →
                  ∃ j < h.tmp_len.toNat, (tmp[j]?.getD 0#32).toNat = l :=
                hi_eq ▸ hlm1_inv
              clear ih1 hi_le hlm1_inv hi_eq
              refine wp_while_state (fun st : BitVec 64 × Bool × EsubSt => (st.1, st.2.1, ()))
                (fun st => 4 - st.1.toNat)
                (fun (i2, _, st2) m2 =>
                  i2.toNat ≤ 4 ∧ EsubInv hp h lm1 vals tmp ar0 lvl rsns R st2 m2) ?_ ?_
              · intro J2 hJ2
                exact hJ2 (0#64, false, ⟨h.arena_garbage, h.num_redundant, h.eager_sub_cnt,
                  ar0, ll0⟩) m1 ⟨Nat.zero_le _, EagerSubsumeArenaRel.refl h vals lvl rsns ar0,
                    hpre.ll_len, hpre.last_learned_wf,
                    by dsimp only [EsubMem, eagerSubsumeHdr]; framecalc⟩
              · intro J2 ⟨i2, sub2, st2⟩ m2 ⟨hi2_le, hrel2, hll2_len, hll2_wf, hm2⟩ ih2
                rw [Blocks.get_here]
                have har2_len : st2.ar.length = h.arena_cap.toNat :=
                  hrel2.ar_len.trans hpre.ar_len
                have hast2 : ArenaStructInv h st2.ar :=
                  arenaStruct_of_eagerRel hpre.arena_struct hrel2
                dsimp only [EsubMem] at hm2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hi2_lt : i2.toNat < 4 := by assumption
                      have hi2_16 : i2.toNat < st2.ll.length := by omega
                      have hi2_add : (i2 + 1#64).toNat = i2.toNat + 1 := bv64_add1_toNat (by omega)
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_state1 (t := .bool) (fun st : Bool × EsubSt => st.1)
                            (fun (_, st') m' => EsubInv hp h lm1 vals tmp ar0 lvl rsns R st' m')
                            ?_ ?_
                          · intro _ ⟨sub', st'⟩ m' hinv'
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact ih2 (i2 + 1#64, sub', st') m'
                                  (by dsimp only; rw [hi2_add]; omega)
                                  ⟨by rw [hi2_add]; omega, hinv'⟩
                          · intro J2s hJ2s
                            have hdone : ∀ (sb : Bool) (st' : EsubSt) (m' : Mem 64),
                                EsubInv hp h lm1 vals tmp ar0 lvl rsns R st' m' →
                                J2s (sb, ()) m' :=
                              fun sb st' m' hinv' => hJ2s (sb, st') m' hinv'
                            have hskip : J2s (sub2, ()) m2 :=
                              hdone sub2 st2 m2 ⟨hrel2, hll2_len, hll2_wf, hm2⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hi2_idx : i2.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                      i2.toNat := by omega
                                  have hcr_ne : st2.ll[i2.toNat]'hi2_16 ≠ 0xFFFFFFFF#32 := by
                                    have h1 : ¬ st2.ll[i2.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                        omega) = 4294967295#32 := by assumption
                                    rwa [getElem_congr_idx hi2_idx] at h1
                                  have hcr_ref : (st2.ll[i2.toNat]'hi2_16).toNat ∈
                                      arenaClauseRefs h st2.ar := by
                                    have hwf_i := hll2_wf i2.toNat (by omega)
                                    dsimp only at hwf_i
                                    rw [List.getElem?_eq_getElem hi2_16, Option.getD_some] at hwf_i
                                    exact hwf_i.resolve_left hcr_ne
                                  have hcr_wf := hast2.refs_wf _ hcr_ref
                                  have hcr_lt_ar : (st2.ll[i2.toNat]'hi2_16).toNat <
                                      st2.ar.length := by omega
                                  have hcr2_lt_ar : (st2.ll[i2.toNat]'hi2_16).toNat + 2 <
                                      st2.ar.length := by omega
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine esub_group_fwd fun J2i hfwd_i => ?_
                                      have hdone_i : ∀ (sb : Bool) (st' : EsubSt) (m' : Mem 64),
                                          EsubInv hp h lm1 vals tmp ar0 lvl rsns R st' m' →
                                          J2i (sb, ()) m' :=
                                        fun sb st' m' hinv' => hfwd_i sb m' (hdone sb st' m' hinv')
                                      have hskip_i : J2i (sub2, ()) m2 := hfwd_i sub2 m2 hskip
                                      clear hfwd_i
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            let cr := st2.ll[i2.toNat]'hi2_16
                                            let hdr := st2.ar[cr.toNat]'hcr_lt_ar
                                            let csz := st2.ar[cr.toNat + 2]'hcr2_lt_ar
                                            let cr_raw := st2.ll[i2.toNat * (4 % 2 ^ 64) %
                                              2 ^ 64 / 4]'(by omega)
                                            have hcr_raw : cr_raw.toNat = cr.toNat :=
                                              congrArg BitVec.toNat (getElem_congr_idx hi2_idx)
                                            let csz_raw := st2.ar[(cr_raw.toNat + 2) % 2 ^ 64 *
                                              (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                                rw [esub_off2_idx cr_raw.isLt, hcr_raw]
                                                exact hcr2_lt_ar)
                                            have hcsz_raw : csz_raw = csz :=
                                              getElem_congr_idx
                                                ((esub_off2_idx cr_raw.isLt).trans
                                                  (congrArg (· + 2) hcr_raw))
                                            have hng : arenaClauseGarb st2.ar cr.toNat =
                                                false := by
                                              have h0 : (st2.ar[cr_raw.toNat]'(by
                                                  rw [hcr_raw]; exact hcr_lt_ar) &&&
                                                  0x00080000#32) = 0#32 := by assumption
                                              rw [getElem_congr_idx (hj := hcr_lt_ar) hcr_raw] at h0
                                              unfold arenaClauseGarb arenaHdr
                                              rw [List.getElem?_eq_getElem hcr_lt_ar,
                                                Option.getD_some, h0]
                                              rfl
                                            have hcsz_eq : csz.toNat =
                                                arenaClauseSize st2.ar cr.toNat := by
                                              unfold arenaClauseSize
                                              rw [List.getElem?_eq_getElem hcr2_lt_ar,
                                                Option.getD_some]
                                            have hcsz_bd : cr.toNat + 3 + csz.toNat ≤
                                                st2.ar.length := by
                                              have := hcr_wf.2.2.1; have := hcr_wf.2.2.2.1
                                              change cr.toNat + 3 +
                                                arenaClauseSize st2.ar cr.toNat ≤ _ at *
                                              omega
                                            refine wp_while_break_state
                                              (brkTs := [i64, i64, i32]) (lpTs := [i64, i64, i32])
                                              (fun st : BitVec 64 × BitVec 64 × BitVec 32 =>
                                                (st.1, st.2.1, st.2.2, ()))
                                              (fun _ ma => ma = m2)
                                              (fun st : BitVec 64 × BitVec 64 × BitVec 32 =>
                                                (st.1, st.2.1, st.2.2, ()))
                                              (fun st => csz.toNat - st.2.2.toNat)
                                              (fun (_, _, jv) ma =>
                                                jv.toNat ≤ csz.toNat ∧ ma = m2) ?_ ?_ ?_
                                            · intro _ ⟨nv, _, _⟩ ma hma
                                              rcases hma.symm with rfl; rw [Blocks.get_here]
                                              refine esub_group_fwd fun J2n hfwd_n => ?_
                                              have hdone_n : ∀ (sb : Bool) (st' : EsubSt)
                                                  (m' : Mem 64),
                                                  EsubInv hp h lm1 vals tmp ar0 lvl rsns R st' m' →
                                                  J2n (sb, ()) m' :=
                                                fun sb st' m' hinv' =>
                                                  hfwd_n sb m' (hdone_i sb st' m' hinv')
                                              have hskip_n : J2n (sub2, ()) m2 :=
                                                hfwd_n sub2 m2 hskip_i
                                              clear hfwd_n
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hhdr_eq :
                                                        arenaHdr st2.ar cr.toNat = hdr := by
                                                      unfold arenaHdr
                                                      rw [List.getElem?_eq_getElem hcr_lt_ar,
                                                        Option.getD_some]
                                                    obtain ⟨hcr_e, hcsz_e, hhdr_e⟩ :=
                                                      esub_mark_mem_idx (by omega : i2.toNat < 16)
                                                        hll2_len hcr_lt_ar hcr2_lt_ar
                                                    rw [hcsz_e, hhdr_e, hcr_e]
                                                    exact esub_loop2b_wp hmv hcv_le hal_le
                                                      hpre.vals_len hpre.lvl_len hpre.rsns_len
                                                      (by omega : i2.toNat < 16) hll2_len har2_len
                                                      hrel2 hast2 hll2_wf hcr_ref hcr_lt_ar
                                                      (by omega) hng hhdr_eq hcsz_eq
                                                      hm2 hdone_n hskip_n
                                                · ftactic => exact hskip_n
                                            · intro B2a L2a ⟨nv, rv, jv⟩ ma hB2a hL2a ⟨hj_le, hma⟩
                                              rcases hma.symm with rfl; rw [Blocks.get_here]
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hj_lt : jv.toNat < csz.toNat := by
                                                      have h1 : jv.toNat < csz_raw.toNat := by
                                                        assumption
                                                      rwa [hcsz_raw] at h1
                                                    have hj_ar : cr.toNat + 3 + jv.toNat <
                                                        st2.ar.length := by omega
                                                    have hlit_mem :
                                                        (st2.ar[cr.toNat + 3 +
                                                          jv.toNat]'hj_ar).toNat ∈
                                                        arenaClauseLits st2.ar cr.toNat := by
                                                      have h1 := mem_arenaClauseLits (ar := st2.ar)
                                                        (r := cr.toNat) (j := jv.toNat)
                                                        (hcsz_eq ▸ hj_lt) hj_ar
                                                      rwa [List.getElem?_eq_getElem hj_ar,
                                                        Option.getD_some] at h1
                                                    have hlit_lm :
                                                        (st2.ar[cr.toNat + 3 +
                                                          jv.toNat]'hj_ar).toNat <
                                                        lm1.length := by
                                                      have h1 := hast2.lits_lt cr.toNat hcr_ref
                                                        hng _ hlit_mem
                                                      omega
                                                    have hj1 : (jv + 1#32).toNat = jv.toNat + 1 :=
                                                      bv32_add1_bv_toNat
                                                        (by have := csz.isLt; omega)
                                                    refine wp_join_state (ts := [i64, i64])
                                                      (fun st : BitVec 64 × BitVec 64 =>
                                                        (st.1, st.2, ()))
                                                      (fun _ mb => mb = m2) ?_ ?_
                                                    · intro _ ⟨nv', rv'⟩ mb hmb
                                                      rcases hmb.symm with rfl; rw [Blocks.get_here]
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          exact hL2a (nv', rv', jv + 1#32) m2
                                                            (by dsimp only; rw [hj1]; omega)
                                                            ⟨by rw [hj1]; omega, rfl⟩
                                                    · intro J2a_c hJ2a_c
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            exact hB2a (nv - 1#64, rv, jv) m2 rfl
                                                        · ftactic =>
                                                            exact hJ2a_c (nv - 1#64, rv) m2 rfl
                                                        · ftactic =>
                                                            exact hB2a (nv, rv - 1#64, jv) m2 rfl
                                                        · ftactic =>
                                                            exact hJ2a_c (nv, rv - 1#64) m2 rfl
                                                · ftactic => exact hB2a (nv, rv, jv) m2 rfl
                                            · intro _ L2a _ hL2a
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  exact hL2a (h.tmp_len, csz_raw.setWidth 64, 0#32)
                                                    m2 ⟨Nat.zero_le _, rfl⟩
                                        · ftactic => exact hskip_i
                                        · ftactic => exact hskip_i
                                        · ftactic => exact hskip_i
                                        · ftactic => exact hskip_i
                              · ftactic => exact hskip
                              · ftactic => exact hskip
                  · ftactic =>
                      clear ih2 hi2_le
                      exact esub_tail_wp (fun _ h => h) hmv htl_le hpre.tmp_len_arr hpre.tmp_lits_lt
                        hpre.lm_len hpre.lm_zero hlm1_len hlm1_sub hrel2 hll2_len hll2_wf
                        hpre.new_ref_ok hm2 hQ

end LeanQbe.T.Examples.Kissat.Proofs.Learn
