/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Examples.Kissat.Proof.Forward.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Forward.Lemmas
import LeanQbe.T.Examples.Kissat.Proof.Forward.Wp1c
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import Kraken.Mem
import Kraken.Separation
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics

/-!
# Forward WP Proofs Part 4 (`Proof.Forward.Wp4`)

`kissat_forward_subsume_during_elimination_wp` (`fullForwardSubM7Spec`).

Zero legacy imports (`Full*`, `PatchModule`, `Solver`), `0` `@[expose]` on theorems/lemmas,
every file `<= 1,500`L, every decl `<= 450`L, every line `<= 100` cols.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Forward

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Dense.Spec
open LeanQbe.T.Examples.Kissat.Proof.Forward.Spec
open Kraken.Bedrock2.Test

open scoped FullArenaTactics

local macro "fwd_call" h:term : tactic =>
  `(tactic| refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_))

/-! ## 1. Helpers -/

private theorem fwd_sub_lit_var_lt {p : BitVec 64} {hdr' : BitVec 32}
    {ar fl : List (BitVec 32)} {acap mv cv d : Nat}
    (hlen : ar.length = acap) (hflen : fl.length = mv) (hp_lt : p.toNat < acap)
    (_hd3 : 3 ≤ d) (hpd : p.toNat + d < acap) (hcv_le : cv ≤ mv)
    (hcv_lt : mv < 2 * 2 ^ 28) (hcap_lt : acap < 2 * 2 ^ 28)
    (hpd_ar : (p + BitVec.ofNat 64 d).toNat < (ar.set p.toNat hdr').length)
    (hc : ((ar.set p.toNat hdr')[(p.toNat + d) % 2 ^ 64]'(by
      rw [List.length_set, hlen, Nat.mod_eq_of_lt (by omega)]; omega)).toNat / 2 < cv % 2 ^ 64) :
    (((ar.set p.toNat hdr')[(p + BitVec.ofNat 64 d).toNat]'hpd_ar >>> (1 : Nat)).setWidth 64).toNat
      < fl.length := by
  have hpd_mod : (p + BitVec.ofNat 64 d).toNat = (p.toNat + d) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
  have har_eq := fwd_getElem_congr hpd_mod.symm
    (by rw [List.length_set, hlen, Nat.mod_eq_of_lt (by omega)]; omega) hpd_ar
  have hsh : (((ar.set p.toNat hdr')[(p + BitVec.ofNat 64 d).toNat]'hpd_ar >>> (1 : Nat)) :
      BitVec 32).toNat =
      ((ar.set p.toNat hdr')[(p + BitVec.ofNat 64 d).toNat]'hpd_ar).toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [har_eq, Nat.mod_eq_of_lt (by omega : cv < 2 ^ 64)] at hc
  rw [fwd_zext32_toNat, hflen, hsh]; omega

private theorem fwd_sub_lit_var_lt' {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {sp : FullState} {fl : List (BitVec 32)} {p : BitVec 64} {cv_b d : Nat}
    (hdw : FullDenseInvW c F0 F_cur sp) (hp_ar : p.toNat < sp.core.arena.length)
    (hflen : fl.length = c.max_vars) (hcv_eq : cv_b = sp.core.cur_vars)
    (_hp_lt : p.toNat < sp.core.arena_len) (hd3 : 3 ≤ d)
    (hpd : p.toNat + d < sp.core.arena_len)
    (hpd_ar : (p + BitVec.ofNat 64 d).toNat <
      (sp.core.arena.set p.toNat ((sp.core.arena[p.toNat]'hp_ar) &&& ~~~0x01000000#32)).length)
    (hc : ((sp.core.arena.set p.toNat ((sp.core.arena[p.toNat]'hp_ar) &&& ~~~0x01000000#32))[
      (p.toNat + d) % 2 ^ 64]'(by
        have := hdw.1.core_ok.arena_len_le
        rw [List.length_set, hdw.1.core_ok.arena_len_arr,
          Nat.mod_eq_of_lt (by have := c.harena; unfold dimacsBound at this; omega)]
        omega)).toNat / 2 < cv_b % 2 ^ 64) :
    (((sp.core.arena.set p.toNat ((sp.core.arena[p.toNat]'hp_ar) &&& ~~~0x01000000#32))[
      (p + BitVec.ofNat 64 d).toNat]'hpd_ar >>> (1 : Nat)).setWidth 64).toNat < fl.length := by
  have harc := c.harena; have hmx := c.hmaxv; unfold dimacsBound at harc hmx
  have hal := hdw.1.core_ok.arena_len_le; subst hcv_eq
  exact fwd_sub_lit_var_lt hdw.1.core_ok.arena_len_arr hflen (by omega) hd3 (by omega)
    hdw.1.core_ok.cur_vars_le (by omega) (by omega) hpd_ar hc

private theorem fwd_sub_denseInvW_of_flushLarge {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s3 s4 : FullState} (hdw3 : FullDenseInvW c F0 F_cur s3)
    (hlen4 : s4.LengthsOk c) (hw4 : FullWitnessInv c F0 F_cur s4.core)
    (hlm4 : FullLitMarksClear c s4) (hnd4 : FullArenaVarsNodup s4)
    (hext4 : FullExtScratchOk c s4) (hcl4 : s4.core.cur_level = s3.core.cur_level)
    (hdm4 : s4.core.dense_mode = s3.core.dense_mode) : FullDenseInvW c F0 F_cur s4 :=
  ⟨hlen4, hw4, hlm4, hnd4, hext4, hcl4.trans hdw3.2.2.2.2.2.1, hdm4 ▸ hdw3.2.2.2.2.2.2⟩

private def FwdClearInv (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s0 sl sp : FullState) (R : Mem 64 → Prop) (mj : Mem 64) : Prop :=
  ∃ sj : FullState,
    FullDenseInvW c F0 F_cur sj ∧ sj.core.cur_vars = s0.core.cur_vars ∧
    sj.core.arena_len = sl.core.arena_len ∧ sj.core.fuel = s0.core.fuel ∧
    sj.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
    fullArenaClauseRefs sj = fullArenaClauseRefs sp ∧ (FullMem c sj ⋆ R) mj

private def FwdSubLoopInv (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s0 s4 : FullState) (R : Mem 64 → Prop) (sj : FullState) (mj : Mem 64) : Prop :=
  FullDenseInvW c F0 F_cur sj ∧ sj.core.cur_vars = s0.core.cur_vars ∧
  sj.core.fuel = s0.core.fuel ∧ sj.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
  fullArenaClauseRefs sj = fullArenaClauseRefs s4 ∧
  sj.scratch.red_refs = s4.scratch.red_refs ∧ (FullMem c sj ⋆ R) mj

private def FwdClearPInv (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s0 sl0 : FullState) (R : Mem 64 → Prop) (rem_p : Nat) (p : BitVec 64) (mp : Mem 64) : Prop :=
  ∃ sp : FullState,
    p.toNat ≤ sp.core.arena_len ∧ rem_p = sp.core.arena_len - p.toNat ∧
    (p.toNat = sp.core.arena_len ∨ p.toNat ∈ fullArenaClauseRefs sp) ∧
    FullDenseInvW c F0 F_cur sp ∧ sp.core.cur_vars = s0.core.cur_vars ∧
    sp.core.arena_len = sl0.core.arena_len ∧ sp.core.fuel = s0.core.fuel ∧
    sp.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧ (FullMem c sp ⋆ R) mp

private abbrev fwdClearFlSubsumeExpr (fl cv : Val i64) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.group
    (fun (Js : Tup Cont [[i64]]) =>
      Blocks.cons
        (fun (p : Tup Val [i64]) =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool,
                      args := (Arg.var p.fst, Arg.var cv, ()) } fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var p.fst, Arg.imm 4, ()) } fun p_2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var fl, Arg.var p_2.fst, ()) } fun p_3 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var p.fst, Arg.imm 4, ()) } fun p_4 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var fl, Arg.var p_4.fst, ()) } fun p_5 =>
             Expr.load i32 (Arg.var p_5.fst) fun ld =>
             Expr.let_ { sig := [i32], code := OpCode.not i32,
                         args := (Arg.imm 8, ()) } fun p_6 =>
             Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                         args := (Arg.var ld, Arg.var p_6.fst, ()) } fun p_7 =>
             Expr.store (Arg.var p_7.fst) (Arg.var p_3.fst)
               (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_8 =>
                Expr.jump Js.fst (Arg.var p_8.fst, ())))
            k)
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem fwd_clear_fl_subsume_wp (Γ : Env) {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} {R : Mem 64 → Prop} {fl cv : Val i64}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} {k : Expr Val Cont [i64]}
    (hdw : FullDenseInvW c F0 F_cur s) (hfl_eq : fl = c.pFlags)
    (hcv_eq : cv = BitVec.ofNat 64 s.core.cur_vars)
    (hm : (FullMem c s ⋆ R) m)
    (hk : ∀ fl_v : List (BitVec 32), fl_v.length = c.max_vars → ∀ mv,
      (FullMem c { s with core := { s.core with flags := fl_v } } ⋆ R) mv →
      wp Γ Q X k mv) :
    wp Γ Q X (fwdClearFlSubsumeExpr fl cv k) m := by
  subst hfl_eq hcv_eq
  dsimp only [fwdClearFlSubsumeExpr]
  have hcv_le := hdw.1.core_ok.cur_vars_le
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  refine wp_loop_group (ts := [i64])
    (fun rem_v (v, ()) mv => ∃ fl_v : List (BitVec 32),
      fl_v.length = c.max_vars ∧ v.toNat ≤ s.core.cur_vars ∧ rem_v = s.core.cur_vars - v.toNat ∧
      (FullMem c { s with core := { s.core with flags := fl_v } } ⋆ R) mv)
    ?_ ?_
  · rintro Lv rem_v ⟨v, ⟨⟩⟩ mv hLv ⟨fl_v, hflv, hv_le, rfl, hmv⟩
    c0_hsplit
    · have hcv_lt : s.core.cur_vars < 2 ^ 64 := by omega
      have hv_lt : v.toNat < s.core.cur_vars := by
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcv_lt] using hc
      have hv1 : (v + 1#64).toNat = v.toNat + 1 := by c0_bound
      c0_hsteps!
      exact hLv (s.core.cur_vars - (v + 1#64).toNat) (v + 1#64, ()) _ (by rw [hv1]; omega)
        ⟨_, by simp [hflv], by omega, rfl, hm⟩
    · exact hk fl_v hflv mv hmv
  · intro Lv hLv; c0_hsteps!
    exact hLv s.core.cur_vars (0#64, ()) _ ⟨s.core.flags, hdw.1.core_ok.flags_len,
      Nat.zero_le _, by simp, hm⟩

private abbrev fwdSubFinishExpr (h saved_prop : Val i64) (reactivated : Val Ty.bool) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var h, Arg.imm 1024, ()) } fun p_1 =>
  Expr.load i64 (Arg.var p_1.fst) fun ld =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool,
              args := (Arg.var ld, Arg.imm 0, ()) } fun p_2 =>
  Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 20, ()))
    (Expr.call (as := [i64]) (bs := []) "kissat_forward_reconnect_irredundant"
      (Arg.var h, ()) fun _p3 =>
      Expr.group
        (fun (Js : Tup Cont [[]]) =>
          Blocks.cons
            (fun (_p4 : Tup Val []) =>
              Expr.call (as := [i64]) (bs := [Ty.bool]) "kissat_dense_flush_units"
                (Arg.var h, ()) fun p_5 =>
              Expr.jnz (Arg.var p_5.fst)
                (Expr.group (fun (Js1 : Tup Cont [[i64]]) =>
                    Blocks.cons (fun p => Expr.ret (Arg.var p.fst, ())) Blocks.nil)
                  fun Js1 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var h, Arg.imm 1024, ()) } fun p_6 =>
                  Expr.load i64 (Arg.var p_6.fst) fun ld =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool,
                              args := (Arg.var ld, Arg.imm 0, ()) } fun p_7 =>
                  Expr.jnz (Arg.var p_7.fst) (Expr.jump Js1.fst (Arg.imm 20, ()))
                    (Expr.group (fun (Js2 : Tup Cont [[i64]]) =>
                        Blocks.cons (fun p => Expr.jump Js1.fst (Arg.var p.fst, ())) Blocks.nil)
                      fun Js2 =>
                      Expr.jnz (Arg.var reactivated) (Expr.jump Js2.fst (Arg.imm 1, ()))
                        (Expr.jump Js2.fst (Arg.imm 2, ()))))
                (Expr.ret (Arg.imm 20, ())))
            Blocks.nil)
        fun Js =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var h, Arg.imm 152, ()) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool,
                    args := (Arg.var saved_prop, Arg.var ld, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var h, Arg.imm 144, ()) } fun p =>
           Expr.load i64 (Arg.var p.fst) fun ld =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool,
                       args := (Arg.var saved_prop, Arg.var ld, ()) } fun p =>
           Expr.jnz (Arg.var p.fst)
             (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var h, Arg.imm 152, ()) } fun p =>
              Expr.store (Arg.var saved_prop) (Arg.var p.fst) (Expr.jump Js.fst ()))
             (Expr.jump Js.fst ()))
          (Expr.jump Js.fst ()))

private theorem fwd_sub_finish_wp (Γ : Env)
    (hReconnect : Γ.Has "kissat_forward_reconnect_irredundant" fullFwdReconnectIrredM7Spec)
    (hFlushUnits : Γ.Has "kissat_dense_flush_units" fullDenseFlushUnitsSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {s0 s2 sf : FullState}
    {R : Mem 64 → Prop} {hv spv : Val i64} {r_act : Bool} {mf : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hh : hv = c.hdr) (hspv : spv = BitVec.ofNat 64 s2.core.propagated)
    (hsp_lt : s2.core.propagated < 2 ^ 64)
    (hdwf : FullDenseInvW c F0 F_cur sf) (hcvf : sf.core.cur_vars = s0.core.cur_vars)
    (hflf : sf.core.fuel = s0.core.fuel) (htmkf : sf.scratch.tarjan_mark = s0.scratch.tarjan_mark)
    (hmf : (FullMem c sf ⋆ R) mf)
    (hQ : ∀ r s' m', FullDenseInv c F0 s' → s'.core.cur_vars = s0.core.cur_vars →
      s'.core.fuel = s0.core.fuel → s'.scratch.tarjan_mark = s0.scratch.tarjan_mark →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (FullMem c s' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fwdSubFinishExpr hv spv r_act) mf := by
  subst hh hspv
  dsimp only [fwdSubFinishExpr]
  c0_hsteps_nogrp; c0_hsplit
  · c0_hsteps!; exact hQ 20#64 sf mf hdwf.toDense hcvf hflf htmkf (Or.inr (Or.inr rfl))
      (fun _ => hdwf.2.1.ext_sound.2 (hdwf.2.1.inconsistent_sound hc)) hmf
  · c0_hsteps_nogrp; fwd_call hReconnect
    refine fullFwdReconnectIrredM7Spec_intro rfl hdwf hmf ?_
    intro s5 m5 hdw5 hcv5 _ hfl5 _ htmk5 hm5
    refine wp_join_state (ts := []) (α := FullState) (fun _ => ())
      (fun s5p m5p => FullDenseInvW c F0 F_cur s5p ∧
        s5p.core.cur_vars = s0.core.cur_vars ∧ s5p.core.fuel = s0.core.fuel ∧
        s5p.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧ (FullMem c s5p ⋆ R) m5p)
      (fun _ s5p m5p ⟨hdw5p, hcv5p, hfl5p, htmk5p, hm5p⟩ => by
        c0_hsteps_nogrp; fwd_call hFlushUnits
        refine ⟨c, F0, F_cur, s5p, R, rfl, hdw5p, hm5p, ?_⟩
        intro ok6 s6 m6 hdw6 hcv6 _ hfl6 _ htmk6 _ _ _ _ _ hf6 hm6
        c0_hsplit
        · c0_hsteps_nogrp
          refine wp_join_state_pure (ts := [i64]) (α := BitVec 64) (fun r => (r, ()))
            (fun r => (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat))
            (fun _ r ⟨hr_disj, hr20⟩ => by
              c0_hsteps!; exact hQ r s6 m6 hdw6.toDense (hcv6.trans hcv5p)
                (hfl6.trans hfl5p) (htmk6.trans htmk5p) hr_disj hr20 hm6)
            (fun J20 hJ20 => by
              c0_hsplit
              · c0_hsteps!; exact hJ20 20#64 ⟨Or.inr (Or.inr rfl), fun _ =>
                  hdw6.2.1.ext_sound.2 (hdw6.2.1.inconsistent_sound hc)⟩
              · c0_hsteps_nogrp
                refine wp_join_state_pure (ts := [i64]) (α := BitVec 64) (fun r => (r, ()))
                  (fun r => (r = 1#64 ∨ r = 2#64) ∧ (r = 20#64 → F0.Unsat))
                  (fun _ r ⟨hr12, hr20⟩ => by
                    c0_hsteps!
                    exact hJ20 r ⟨hr12.elim Or.inl (Or.inr ∘ Or.inl), hr20⟩)
                  (fun Js2 hJs2 => by
                    c0_hsplit
                    · c0_hsteps!; exact hJs2 1#64 ⟨Or.inl rfl, by simp⟩
                    · c0_hsteps!; exact hJs2 2#64 ⟨Or.inr rfl, by simp⟩))
        · c0_hsteps!; exact hQ 20#64 s6 m6 hdw6.toDense (hcv6.trans hcv5p)
            (hfl6.trans hfl5p) (htmk6.trans htmk5p) (Or.inr (Or.inr rfl))
            (fun _ => hf6 (by simpa using hc)) hm6)
      (fun Jrw hJrw => by
        c0_hsplit
        · c0_hsplit
          · have hte5_lt : s5.core.trail_end < 2 ^ 64 := by
              have := hdw5.1.core_ok.trail_end_le; have := hdw5.1.core_ok.cur_vars_le
              have := c.hmaxv; unfold dimacsBound at this; omega
            have hle_te : s2.core.propagated ≤ s5.core.trail_end := by
              simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsp_lt,
                Nat.mod_eq_of_lt hte5_lt] using hc
            c0_hsteps!
            exact hJrw { s5 with core := { s5.core with propagated := s2.core.propagated } } _
              ⟨fwd_denseInvW_with_prop hdw5 hle_te, hcv5.trans hcvf,
               hfl5.trans hflf, htmk5.trans htmkf, hm⟩
          · c0_hsteps!; exact hJrw s5 m5 ⟨hdw5, hcv5.trans hcvf, hfl5.trans hflf,
              htmk5.trans htmkf, hm5⟩
        · c0_hsteps!; exact hJrw s5 m5 ⟨hdw5, hcv5.trans hcvf, hfl5.trans hflf,
            htmk5.trans htmkf, hm5⟩)

private abbrev fwdSubSetFlagExpr {rs : List Ty} (c : FullCfg) (cv_v : Val i64)
    (lk lv : Val i32) (rk : Val Ty.bool) (Jk : Cont [Ty.bool]) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lv, ()) } fun p_4 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool,
              args := (Arg.var p_4.fst, Arg.var cv_v, ()) } fun p_5 =>
  Expr.jnz (Arg.var p_5.fst)
    (Expr.group
      (fun (_Js1 : Tup Cont [[Ty.bool]]) =>
        Blocks.cons
          (fun (p_6 : Tup Val [Ty.bool]) =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var lv, ()) } fun p_7 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_7.fst, Arg.imm 4, ()) } fun p_8 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var c.pFlags, Arg.var p_8.fst, ()) } fun p_9 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var lv, ()) } fun p =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var c.pFlags, Arg.var p.fst, ()) } fun p =>
            Expr.load i32 (Arg.var p.fst) fun ld_1 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                        args := (Arg.var ld_1, Arg.imm 8, ()) } fun p =>
            Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                        args := (Arg.var p.fst, Arg.imm 16, ()) } fun p =>
            Expr.group
              (fun (Js_2 : Tup Cont [[i32]]) =>
                Blocks.cons
                  (fun (p_10 : Tup Val [i32]) =>
                    Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                                args := (Arg.var p.fst, Arg.var p_10.fst, ()) } fun p_11 =>
                    Expr.store (Arg.var p_11.fst) (Arg.var p_9.fst)
                      (Expr.jump (Jk, ()).fst (Arg.var p_6.fst, ())))
                  Blocks.nil)
              fun Js_2 =>
              Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                          args := (Arg.var lk, Arg.imm 1, ()) } fun p_10 =>
              Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool,
                          args := (Arg.var p_10.fst, Arg.imm 0, ()) } fun p_11 =>
              Expr.jnz (Arg.var p_11.fst) (Expr.jump Js_2.fst (Arg.imm 64, ()))
                (Expr.jump Js_2.fst (Arg.imm 32, ())))
          Blocks.nil)
      fun Js =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lv, ()) } fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var c.pFlags, Arg.var p.fst, ()) } fun p =>
      Expr.load i32 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                  args := (Arg.var ld, Arg.imm 8, ()) } fun p =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool,
                  args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
      Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm true, ()))
        (Expr.jump Js.fst (Arg.var rk, ())))
    (Expr.jump (Jk, ()).fst (Arg.var rk, ()))

private theorem fwd_sub_set_flag_wp (Γ : Env) {rs : List Ty} {c : FullCfg}
    {sc : FullState} {fl_k : List (BitVec 32)} {R : Mem 64 → Prop}
    {cv_v : Val i64} {lk lv : BitVec 32} {rk : Bool} {mk : Mem 64}
    {Q : Post rs} {X : XPost} {Jk : Cont [Ty.bool]}
    (hcv_eq : cv_v = BitVec.ofNat 64 sc.core.cur_vars)
    (_hsc_ok : sc.LengthsOk c) (hcv_eq0 : sc.core.cur_vars ≤ c.max_vars)
    (hflk : fl_k.length = c.max_vars)
    (hlv_eq : lv = lk >>> (1 : Nat))
    (hm : (FullMem c { sc with core := { sc.core with flags := fl_k } } ⋆ R) mk)
    (hJk : ∀ (r' : Bool) (fl' : List (BitVec 32)) (mj : Mem 64),
      fl'.length = c.max_vars →
      (FullMem c { sc with core := { sc.core with flags := fl' } } ⋆ R) mj →
      Jk (r', ()) mj) :
    wp Γ Q X (fwdSubSetFlagExpr c cv_v lk lv rk Jk) mk := by
  subst hcv_eq hlv_eq
  dsimp only [fwdSubSetFlagExpr]
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcv_lt : sc.core.cur_vars < 2 ^ 64 := by omega
  c0_hsteps_nogrp; c0_hsplit
  · have hlv_lt : ((lk >>> (1 : Nat)).setWidth 64).toNat < fl_k.length := by
      have hc' := hc
      rw [Nat.mod_eq_of_lt hcv_lt] at hc'
      rw [fwd_zext32_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hflk]; omega
    c0_hsteps_nogrp
    refine wp_join_state_pure (ts := [.bool]) (α := Bool) (fun r => (r, ()))
      (fun _ => True)
      (fun _ rk' _ => by
        c0_hsteps_nogrp
        refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun m => (m, ()))
          (fun _ => True)
          (fun _ _mask _ => by
            c0_hsteps!; exact hJk rk' _ _ (by simp [hflk]) hm)
          (fun Jm hJm => by c0_hsplit <;> (c0_hsteps!; exact hJm _ trivial)))
      (fun Jb hJb => by c0_hsplit <;> (c0_hsteps!; exact hJb _ trivial))
  · c0_hsteps!; exact hJk rk fl_k mk hflk hm

private abbrev fwdSubPClearExpr (c : FullCfg) (h cv_v : Val i64) (rq_init : Val Ty.bool)
    (Jc : Cont [Ty.bool]) : Expr Val Cont [i64] :=
  Expr.group
    (fun (Lp : Tup Cont [[Ty.bool, i64]]) =>
      Blocks.cons
        (fun (p : Tup Val [Ty.bool, i64]) =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var h, Arg.imm 48, ()) } fun p_1 =>
          Expr.load i64 (Arg.var p_1.fst) fun ld =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool,
                      args := (Arg.var p.snd.fst, Arg.var ld, ()) } fun p_2 =>
          Expr.jnz (Arg.var p_2.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var p.snd.fst, Arg.imm 4, ()) } fun p_3 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var c.pArena, Arg.var p_3.fst, ()) } fun p_4 =>
             Expr.load i32 (Arg.var p_4.fst) fun ld =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p.snd.fst, Arg.imm 2, ()) } fun p_5 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var p_5.fst, Arg.imm 4, ()) } fun p_6 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var c.pArena, Arg.var p_6.fst, ()) } fun p_7 =>
             Expr.load i32 (Arg.var p_7.fst) fun ld_1 =>
             Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                         args := (Arg.var p.snd.fst, ()) } fun p_8 =>
             Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
               (Arg.var h, Arg.var p_8.fst, ()) fun p_9 =>
             Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                         args := (Arg.var p_9.fst, ()) } fun p_10 =>
             Expr.group
               (fun (_Js1 : Tup Cont [[Ty.bool]]) =>
                 Blocks.cons
                   (fun (p_11 : Tup Val [Ty.bool]) =>
                     Expr.jump Lp.fst (Arg.var p_11.fst, Arg.var p_10.fst, ()))
                   Blocks.nil)
               fun Jp =>
               Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                           args := (Arg.var ld, Arg.imm 16777216, ()) } fun p_11 =>
               Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool,
                           args := (Arg.var p_11.fst, Arg.imm 0, ()) } fun p_12 =>
               Expr.jnz (Arg.var p_12.fst)
                 (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p.snd.fst, Arg.imm 4, ()) } fun p_13 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var c.pArena, Arg.var p_13.fst, ()) } fun p_14 =>
                  Expr.let_ { sig := [i32], code := OpCode.not i32,
                              args := (Arg.imm 16777216, ()) } fun p_15 =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                              args := (Arg.var ld, Arg.var p_15.fst, ()) } fun p_16 =>
                  Expr.store (Arg.var p_16.fst) (Arg.var p_14.fst)
                    (Expr.group
                      (fun (_Js1 : Tup Cont [[Ty.bool]]) =>
                        Blocks.cons
                          (fun (p_17 : Tup Val [Ty.bool]) =>
                            Expr.jump Jp.fst (Arg.var p_17.fst, ()))
                          Blocks.nil)
                      fun J52 =>
                      Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                                  args := (Arg.var ld, Arg.imm 524288, ()) } fun p_17 =>
                      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool,
                                  args := (Arg.var p_17.fst, Arg.imm 0, ()) } fun p_18 =>
                      Expr.jnz (Arg.var p_18.fst)
                        (Expr.group
                          (fun (Lk : Tup Cont [[Ty.bool, i32]]) =>
                            Blocks.cons
                              (fun (pk : Tup Val [Ty.bool, i32]) =>
                                Expr.let_ { sig := [i32, i32],
                                            code := OpCode.cmp CmpOp.ult i32 Ty.bool,
                                            args := (Arg.var pk.snd.fst,
                                              Arg.var ld_1, ()) } fun p_19 =>
                                Expr.jnz (Arg.var p_19.fst)
                                  (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                               args := (Arg.var p.snd.fst,
                                                 Arg.imm 3, ()) } fun p_20 =>
                                   Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                               args := (Arg.var pk.snd.fst, ()) } fun p_21 =>
                                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                               args := (Arg.var p_20.fst,
                                                 Arg.var p_21.fst, ()) } fun p_22 =>
                                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                               args := (Arg.var p_22.fst,
                                                 Arg.imm 4, ()) } fun p_23 =>
                                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                               args := (Arg.var c.pArena,
                                                 Arg.var p_23.fst, ()) } fun p_24 =>
                                   Expr.load i32 (Arg.var p_24.fst) fun ld_k =>
                                   Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                                               args := (Arg.var ld_k, Arg.imm 1, ()) } fun lv_k =>
                                   Expr.group
                                     (fun (_Js1 : Tup Cont [[Ty.bool]]) =>
                                       Blocks.cons
                                         (fun (rk' : Tup Val [Ty.bool]) =>
                                           Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                                       args := (Arg.var pk.snd.fst,
                                                         Arg.imm 1, ()) } fun pk1 =>
                                           Expr.jump Lk.fst
                                             (Arg.var rk'.fst, Arg.var pk1.fst, ()))
                                         Blocks.nil)
                                     fun J65 =>
                                       fwdSubSetFlagExpr c cv_v ld_k lv_k.fst pk.fst J65.fst)
                                  (Expr.jump (J52.fst, ()).fst (Arg.var pk.fst, ())))
                              Blocks.nil)
                          fun Lk => Expr.jump Lk.fst (Arg.var p.fst, Arg.imm 0, ()))
                        (Expr.group
                          (fun (_Js1 : Tup Cont [[Ty.bool]]) =>
                            Blocks.cons
                              (fun (p_19 : Tup Val [Ty.bool]) =>
                                Expr.jump (J52.fst, ()).fst (Arg.var p_19.fst, ()))
                              Blocks.nil)
                          fun J55p =>
                          Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool,
                                      args := (Arg.var ld_1, Arg.imm 2, ()) } fun p_19 =>
                          Expr.jnz (Arg.var p_19.fst)
                            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var p.snd.fst, Arg.imm 3, ()) } fun p_20 =>
                             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                         args := (Arg.var p_20.fst, Arg.imm 4, ()) } fun p_21 =>
                             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var c.pArena,
                                           Arg.var p_21.fst, ()) } fun p_22 =>
                             Expr.load i32 (Arg.var p_22.fst) fun ld0 =>
                             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var p.snd.fst, Arg.imm 4, ()) } fun p_23 =>
                             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                         args := (Arg.var p_23.fst, Arg.imm 4, ()) } fun p_24 =>
                             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var c.pArena,
                                           Arg.var p_24.fst, ()) } fun p_25 =>
                             Expr.load i32 (Arg.var p_25.fst) fun ld1 =>
                             Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                                         args := (Arg.var ld0, Arg.imm 1, ()) } fun v0 =>
                             Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                                         args := (Arg.var ld1, Arg.imm 1, ()) } fun v1 =>
                             Expr.group
                               (fun (_Js1 : Tup Cont [[Ty.bool]]) =>
                                 Blocks.cons
                                   (fun (r1 : Tup Val [Ty.bool]) =>
                                     Expr.group
                                       (fun (_Js2 : Tup Cont [[Ty.bool]]) =>
                                         Blocks.cons
                                           (fun (r2 : Tup Val [Ty.bool]) =>
                                             Expr.jump (J55p.fst, ()).fst (Arg.var r2.fst, ()))
                                           Blocks.nil)
                                       fun J68 =>
                                         fwdSubSetFlagExpr c cv_v ld1 v1.fst r1.fst J68.fst)
                                   Blocks.nil)
                               fun J67 => fwdSubSetFlagExpr c cv_v ld0 v0.fst p.fst J67.fst)
                            (Expr.jump (J55p.fst, ()).fst (Arg.var p.fst, ())))))
                 (Expr.jump Jp.fst (Arg.var p.fst, ())))
            (Expr.jump (Jc, ()).fst (Arg.var p.fst, ())))
        Blocks.nil)
    fun Lp => Expr.jump Lp.fst (Arg.var rq_init, Arg.imm 0, ())

private theorem fwd_sub_p_clear_wp (Γ : Env)
    (hArenaNext : Γ.Has "kissat_arena_next" fullArenaNextSpec)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {s0 sl0 sq : FullState}
    {R : Mem 64 → Prop} {hv cv_v : Val i64} {rq_init : Bool} {mq : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jc : Cont [Ty.bool]}
    (hh : hv = c.hdr) (hcv_eq : cv_v = BitVec.ofNat 64 sq.core.cur_vars)
    (hdwq : FullDenseInvW c F0 F_cur sq) (hcvq : sq.core.cur_vars = s0.core.cur_vars)
    (halq : sq.core.arena_len = sl0.core.arena_len) (hflq : sq.core.fuel = s0.core.fuel)
    (htmkq : sq.scratch.tarjan_mark = s0.scratch.tarjan_mark)
    (hmq : (FullMem c sq ⋆ R) mq)
    (hJc : ∀ (rp : Bool) (sp : FullState) (mp : Mem 64),
      FullDenseInvW c F0 F_cur sp ∧ sp.core.cur_vars = s0.core.cur_vars ∧
      sp.core.fuel = s0.core.fuel ∧ sp.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
      (FullMem c sp ⋆ R) mp → Jc (rp, ()) mp) :
    wp Γ Q X (fwdSubPClearExpr c hv cv_v rq_init Jc) mq := by
  subst hh hcv_eq
  dsimp only [fwdSubPClearExpr]
  have harc := c.harena; have hmx := c.hmaxv; unfold dimacsBound at harc hmx
  refine wp_loop_group (ts := [.bool, i64])
    (fun rem_p (rp, p, ()) mp => FwdClearPInv c F0 F_cur s0 sl0 R rem_p p mp) ?_ ?_
  · rintro Lp rem_p ⟨rp, p, ⟨⟩⟩ mp hLp
      ⟨sp, hp_le, rfl, hp_mem, hdwp, hcvp, halp, hflp, htmkp, hmp⟩
    have hal_p := hdwp.1.core_ok.arena_len_le
    c0_hsplit
    · have hp_lt : p.toNat < sp.core.arena_len := by
        rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc
      have hp_ref := hp_mem.resolve_left (by omega)
      have hwf_p := hdwp.2.1.arena.refs_wf p.toNat hp_ref
      have hp_ar : p.toNat < sp.core.arena.length := by
        rw [hdwp.1.core_ok.arena_len_arr]; omega
      have hp2_ar : (p + 2#64).toNat < sp.core.arena.length := by
        rw [hdwp.1.core_ok.arena_len_arr]; c0_bound
      have hp32 : (p.setWidth 32).toNat = p.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      let hdr_p := sp.core.arena[p.toNat]'hp_ar
      let sz_p := sp.core.arena[(p + 2#64).toNat]'hp2_ar
      have hsz_p : sz_p.toNat = fullArenaClauseSizeCore sp.core p.toNat := by
        unfold sz_p fullArenaClauseSizeCore
        rw [List.getElem?_eq_getElem (by rw [hdwp.1.core_ok.arena_len_arr]; omega),
          Option.getD_some]
        exact congrArg BitVec.toNat (fwd_getElem_congr (by c0_bound) _ _)
      c0_hsteps_nogrp; fwd_call hArenaNext; dsimp only [vals, Arg.val]
      refine ⟨c, sp, R, rfl, hdwp.1, hmp, ?_⟩
      have hnb := fullArenaNextOff_bounds (ar := sp.core.arena) (alen := sp.core.arena_len)
        (cref := p.toNat) hwf_p.1
      have hnp_mem := fwd_arenaClauseRefs_next_mem hdwp.2.1.arena hp_ref
      let np := (BitVec.ofNat 32 (fullArenaNextOff sp.core.arena sp.core.arena_len
        (p.setWidth 32).toNat)).setWidth 64
      have hnp_toNat : np.toNat = fullArenaNextOff sp.core.arena sp.core.arena_len p.toNat := by
        dsimp only [np]; rw [hp32, fwd_zext32_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
      c0_hsteps_nogrp
      refine wp_join_state (ts := [.bool]) (α := Bool × FullState) (fun x => (x.1, ()))
        (fun x mj => FullDenseInvW c F0 F_cur x.2 ∧ x.2.core.cur_vars = s0.core.cur_vars ∧
          x.2.core.arena_len = sl0.core.arena_len ∧ x.2.core.fuel = s0.core.fuel ∧
          x.2.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
          fullArenaClauseRefs x.2 = fullArenaClauseRefs sp ∧ (FullMem c x.2 ⋆ R) mj)
        (fun _ ⟨rp', sj⟩ mj ⟨hdwj, hcvj, halj, hflj, htmkj, hrefsj, hmj⟩ => by
          dsimp only at hdwj hcvj halj hflj htmkj hrefsj hmj
          c0_hsteps!; exact hLp (sj.core.arena_len - np.toNat) (rp', np, ()) mj (by omega)
            ⟨sj, by omega, rfl, by rw [hnp_toNat, halj, ← halp, hrefsj]; exact hnp_mem,
             hdwj, hcvj, halj, hflj, htmkj, hmj⟩)
        (fun Jp hJp => by
          c0_hsplit
          · c0_hsteps_nogrp
            let v' := hdr_p &&& ~~~0x01000000#32
            let sc : FullState :=
              { sp with core := { sp.core with arena := sp.core.arena.set p.toNat v' } }
            have hhdr_eq : hdr_p = fullArenaHdr sp p.toNat := by
              unfold hdr_p fullArenaHdr fullArenaHdrCore
              rw [List.getElem?_eq_getElem hp_ar, Option.getD_some]
            have hcb := fwd_bit24_clear_pres hdr_p
            have hset := fwd_denseInvW_set_hdr_bit24 hdwp hp_ref (v' := v')
              (by rw [← hhdr_eq]; exact hcb.1) (by rw [← hhdr_eq]; exact hcb.2)
            refine wp_join_state (ts := [.bool]) (α := Bool × FullState) (fun x => (x.1, ()))
              (fun x mj => FullDenseInvW c F0 F_cur x.2 ∧ x.2.core.cur_vars = s0.core.cur_vars ∧
                x.2.core.arena_len = sl0.core.arena_len ∧ x.2.core.fuel = s0.core.fuel ∧
                x.2.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
                fullArenaClauseRefs x.2 = fullArenaClauseRefs sp ∧ (FullMem c x.2 ⋆ R) mj)
              (fun _ x mj hx => hJp x mj hx)
              (fun J52 hJ52 => by
                c0_hsplit
                · c0_hsteps_nogrp
                  refine wp_loop_group (ts := [.bool, i32])
                    (fun rem_k (rk, k, ()) mk => ∃ fl_k : List (BitVec 32),
                      fl_k.length = c.max_vars ∧ k.toNat ≤ sz_p.toNat ∧
                      rem_k = sz_p.toNat - k.toNat ∧
                      (FullMem c { sc with core := { sc.core with flags := fl_k } } ⋆ R) mk)
                    ?_ ?_
                  · rintro Lk rem_k ⟨rk, k, ⟨⟩⟩ mk hLk ⟨fl_k, hflk, hk_le, rfl, hmk⟩
                    c0_hsplit
                    · have hk_lt : k.toNat < sz_p.toNat := hc
                      have hpi_ar : (p + 3#64 + k.setWidth 64).toNat < sc.core.arena.length := by
                        rw [hset.1.1.core_ok.arena_len_arr]; c0_bound
                      have hk1 : (k + 1#32).toNat = k.toNat + 1 := by c0_bound
                      c0_hsteps_nogrp
                      refine wp_join_state (ts := [.bool]) (α := Bool × List (BitVec 32))
                        (fun x => (x.1, ()))
                        (fun x mj => x.2.length = c.max_vars ∧
                          (FullMem c { sc with core := { sc.core with flags := x.2 } } ⋆ R) mj)
                        (fun _ ⟨rk', fl'⟩ mj ⟨hfl', hmj⟩ => by
                          c0_hsteps!; exact hLk (sz_p.toNat - (k + 1#32).toNat)
                            (rk', k + 1#32, ()) mj (by omega) ⟨fl', hfl', by omega, rfl, hmj⟩)
                        (fun J65 hJ65 => by
                          refine fwd_sub_set_flag_wp Γ (sc := sc)
                            (cv_v := BitVec.ofNat 64 sq.core.cur_vars)
                            (congrArg (BitVec.ofNat 64) (hcvq.trans hcvp.symm))
                            hset.1.1 hset.1.1.core_ok.cur_vars_le hflk rfl hmk
                            fun r' fl' mj hfl' hmj => hJ65 (r', fl') mj ⟨hfl', hmj⟩)
                    · c0_hsteps!; exact hJ52 (rk, { sc with core :=
                        { sc.core with flags := fl_k } }) mk
                        ⟨fwd_denseInvW_with_flags hset.1 hflk, hcvp, halp, hflp, htmkp,
                         hset.2.1, hmk⟩
                  · intro Lk hLk; c0_hsteps!; exact hLk sz_p.toNat (rp, 0#32, ()) m
                      ⟨sc.core.flags, hset.1.1.core_ok.flags_len, Nat.zero_le _, by simp, hm⟩
                · refine wp_join_state (ts := [.bool]) (α := Bool × FullState)
                    (fun x => (x.1, ()))
                    (fun x mj => FullDenseInvW c F0 F_cur x.2 ∧
                      x.2.core.cur_vars = s0.core.cur_vars ∧
                      x.2.core.arena_len = sl0.core.arena_len ∧ x.2.core.fuel = s0.core.fuel ∧
                      x.2.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
                      fullArenaClauseRefs x.2 = fullArenaClauseRefs sp ∧ (FullMem c x.2 ⋆ R) mj)
                    (fun _ x mj hx => hJ52 x mj hx)
                    (fun J55p hJ55p => by
                      c0_hsplit
                      · have hsz2 : 2 ≤ sz_p.toNat := hc
                        have hp3_ar : (p + 3#64).toNat < sc.core.arena.length := by
                          rw [hset.1.1.core_ok.arena_len_arr]; c0_bound
                        have hp4_ar : (p + 4#64).toNat < sc.core.arena.length := by
                          rw [hset.1.1.core_ok.arena_len_arr]; c0_bound
                        c0_hsteps_nogrp
                        refine wp_join_state (ts := [.bool]) (α := Bool × List (BitVec 32))
                          (fun x => (x.1, ()))
                          (fun x m1 => x.2.length = c.max_vars ∧
                            (FullMem c { sc with core := { sc.core with flags := x.2 } } ⋆ R) m1)
                          (fun _ ⟨r1, fl1⟩ m1 ⟨hfl1, hm1⟩ => by
                            dsimp only [Blocks.get, Member.here]
                            refine wp_join_state (ts := [.bool]) (α := Bool × List (BitVec 32))
                              (fun x => (x.1, ()))
                              (fun x m2 => x.2.length = c.max_vars ∧
                                (FullMem c { sc with core :=
                                  { sc.core with flags := x.2 } } ⋆ R) m2)
                              (fun _ ⟨r2, fl2⟩ m2 ⟨hfl2, hm2⟩ => by
                                c0_hsteps!; exact hJ55p (r2, { sc with core :=
                                  { sc.core with flags := fl2 } }) m2
                                  ⟨fwd_denseInvW_with_flags hset.1 hfl2, hcvp, halp, hflp, htmkp,
                                   hset.2.1, hm2⟩)
                              (fun J68 hJ68 => by
                                refine fwd_sub_set_flag_wp Γ (sc := sc)
                                  (cv_v := BitVec.ofNat 64 sq.core.cur_vars)
                                  (congrArg (BitVec.ofNat 64) (hcvq.trans hcvp.symm))
                                  hset.1.1 hset.1.1.core_ok.cur_vars_le hfl1 rfl hm1
                                  fun r2 fl2 m2 hfl2 hm2 => hJ68 (r2, fl2) m2 ⟨hfl2, hm2⟩))
                          (fun J67 hJ67 => by
                            refine fwd_sub_set_flag_wp Γ (sc := sc)
                              (cv_v := BitVec.ofNat 64 sq.core.cur_vars)
                              (congrArg (BitVec.ofNat 64) (hcvq.trans hcvp.symm))
                              hset.1.1 hset.1.1.core_ok.cur_vars_le
                              hset.1.1.core_ok.flags_len rfl hm
                              fun r1 fl1 m1 hfl1 hm1 => hJ67 (r1, fl1) m1 ⟨hfl1, hm1⟩)
                      · c0_hsteps!; exact hJ55p (rp, sc) m ⟨hset.1, hcvp, halp, hflp, htmkp,
                          hset.2.1, hm⟩))
          · c0_hsteps!; exact hJp (rp, sp) mp ⟨hdwp, hcvp, halp, hflp, htmkp, rfl, hmp⟩)
    · c0_hsteps!; exact hJc rp sp mp ⟨hdwp, hcvp, hflp, htmkp, hmp⟩
  · intro Lp hLp; c0_hsteps!; exact hLp sq.core.arena_len (rq_init, 0#64, ()) mq
      ⟨sq, Nat.zero_le _, by simp, by
        by_cases hz : sq.core.arena_len = 0
        · exact Or.inl hz.symm
        · exact Or.inr (fwd_zero_mem_arenaRefs hdwq.2.1.arena (Nat.pos_of_ne_zero hz)),
       hdwq, hcvq, halq, hflq, htmkq, hmq⟩

/-! ## 2. `kissat_forward_subsume_during_elimination_wp` -/

/-- Parametric `Func.wp` proof for `kissat_forward_subsume_during_elimination`. -/
theorem kissat_forward_subsume_during_elimination_wp (Γ : Env)
    (hDedup : Γ.Has "kissat_remove_duplicated_binaries" Proof.Forward.Spec.fullFwdDedupBinsSpec)
    (hFlushUnits : Γ.Has "kissat_dense_flush_units" fullDenseFlushUnitsSpec)
    (hCollectSort : Γ.Has "kissat_forward_collect_and_sort" fullFwdCollectSortM7Spec)
    (hFlushLarge : Γ.Has "kissat_forward_flush_large" fullFwdFlushLargeM7Spec)
    (hCheckCl : Γ.Has "kissat_forward_check_clause" fullFwdCheckClM7Spec)
    (hConnectSub : Γ.Has "kissat_forward_connect_subsumer" fullFwdConnectSubsumerM7Spec)
    (hArenaNext : Γ.Has "kissat_arena_next" fullArenaNextSpec)
    (hReconnect : Γ.Has "kissat_forward_reconnect_irredundant" fullFwdReconnectIrredM7Spec) :
    ∀ a m Q X, fullForwardSubM7Spec a m Q X →
      Func.wp Γ kissat_forward_subsume_during_elimination_body a m Q X := by
  rintro ⟨h, budget, ⟨⟩⟩ m0 Q X hspec
  obtain ⟨c, F0, s0, R, rfl, hd0, hm0, hQ⟩ := fullForwardSubM7Spec_elim hspec
  have hmx := c.hmaxv; have harc := c.harena; have hrc := c.hred; unfold dimacsBound at hmx harc hrc
  obtain ⟨F_cur, hdw0⟩ := hd0.exists_witness
  let hw0 := hdw0.2.1
  unfold Func.wp kissat_forward_subsume_during_elimination_body
  c0_hsplit
  · c0_hsteps_nogrp; fwd_call hReconnect
    refine fullFwdReconnectIrredM7Spec_intro rfl hdw0 hm0 ?_
    intro s1 m1 hdw1 hcv1 _ hfl1 _ htmk1 hm1
    c0_hsteps!; exact hQ 1#64 s1 m1 hdw1.toDense hcv1 hfl1 htmk1 (Or.inl rfl) (by simp) hm1
  · c0_hsteps_nogrp; fwd_call hDedup; refine ⟨c, F0, F_cur, s0, R, rfl, hdw0, hm0, ?_⟩
    intro ok1 s1 m1 hdw1 hcv1 hfl1 htmk1 hf1 hm1
    c0_hsplit
    · c0_hsteps_nogrp; fwd_call hFlushUnits
      refine ⟨c, F0, F_cur, s1, R, rfl, hdw1, hm1, ?_⟩
      intro ok2 s2 m2 hdw2 hcv2 _ hfl2 _ htmk2 _ _ _ _ _ hf2 hm2
      have hsp_lt : s2.core.propagated < 2 ^ 64 := by
        have := hdw2.1.core_ok.propagated_le; have := hdw2.1.core_ok.trail_end_le
        have := hdw2.1.core_ok.cur_vars_le; omega
      c0_hsplit
      · c0_hsteps_nogrp; fwd_call hCollectSort
        refine fullFwdCollectSortM7Spec_intro rfl hdw2 hm2 ?_
        intro ncand s3 m3 hdw3 hcv3 hal3 hfl3 _ _ htmk3 hnc_le hrr3 hm3
        c0_hsplit
        · c0_hsteps_nogrp
          refine fwd_clear_fl_subsume_wp Γ hdw3 rfl rfl hm3 fun fl_v hflv mv hmv => ?_
          let s3v : FullState := { s3 with core := { s3.core with flags := fl_v } }
          have hdw3v := fwd_denseInvW_with_flags hdw3 hflv
          c0_hsteps_nogrp; fwd_call hReconnect
          refine fullFwdReconnectIrredM7Spec_intro rfl hdw3v hmv ?_
          intro s3r m3r hdw3r hcv3r _ hfl3r _ htmk3r hm3r
          c0_hsteps_nogrp
          refine wp_join_state_pure (ts := [i64]) (α := BitVec 64) (fun r => (r, ()))
            (fun r => (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat))
            (fun _ r ⟨hr_disj, hr20⟩ => by
              c0_hsteps!
              exact hQ r s3r m3r hdw3r.toDense (hcv3r.trans (hcv3.trans (hcv2.trans hcv1)))
                (hfl3r.trans (hfl3.trans (hfl2.trans hfl1)))
                (htmk3r.trans (htmk3.trans (htmk2.trans htmk1))) hr_disj hr20 hm3r)
            (fun J7 hJ7 => by
              c0_hsplit
              · c0_hsteps!; exact hJ7 20#64 ⟨Or.inr (Or.inr rfl), fun _ =>
                  hdw3r.2.1.ext_sound.2 (hdw3r.2.1.inconsistent_sound hc)⟩
              · c0_hsteps!; exact hJ7 2#64 ⟨Or.inr (Or.inl rfl), by simp⟩)
        · c0_hsteps_nogrp; fwd_call hFlushLarge
          refine fullFwdFlushLargeM7Spec_intro rfl hdw3.1 hdw3.2.1 hdw3.2.2.1 hdw3.2.2.2.1
            hdw3.2.2.2.2.1 hm3 ?_
          intro s4 m4 hlen4 hw4 hlm4 hnd4 hext4 _ hcv4 hcl4 hdm4 har4 hal4
            _ _ _ hfl4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrr4 htmk4 _ _ _ _ _ hm4
          have htmk_s4 := htmk4.trans (htmk3.trans (htmk2.trans htmk1))
          have hdw4 := fwd_sub_denseInvW_of_flushLarge hdw3 hlen4 hw4 hlm4 hnd4 hext4 hcl4 hdm4
          have hrr4_ok : ∀ k < ncand.toNat,
              (s4.scratch.red_refs[k]?.getD 0#32).toNat ∈ fullArenaClauseRefs s4 := fun k hk => by
            rw [show s4.scratch.red_refs = s3.scratch.red_refs from hrr4,
              show fullArenaClauseRefs s4 = fullArenaClauseRefs s3 from by
                unfold fullArenaClauseRefs fullArenaClauseRefsCore; rw [har4, hal4]]
            exact hrr3 k hk
          c0_hsteps_nogrp
          refine wp_loop_group (ts := [i64, i64])
            (fun r_lp (i, rem, ()) ml => ∃ sl : FullState,
              i.toNat ≤ ncand.toNat ∧ r_lp = ncand.toNat - i.toNat ∧
              FwdSubLoopInv c F0 F_cur s0 s4 R sl ml) ?_ ?_
          · rintro L r_lp ⟨i, rem, ⟨⟩⟩ ml hL ⟨sl, hi_le, rfl, hdwl, hcvl, hfll, htmkl, hrefsl,
              hrrl, hml⟩
            refine wp_join0 (P := fun mb => mb = ml)
              (fun _ mb hmb => by
                rcases hmb.symm with rfl
                c0_hsteps_nogrp
                refine wp_join_state (ts := [.bool]) (α := Bool × FullState) (fun x => (x.1, ()))
                  (fun x mf => FullDenseInvW c F0 F_cur x.2 ∧ x.2.core.cur_vars = s0.core.cur_vars ∧
                    x.2.core.fuel = s0.core.fuel ∧
                    x.2.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
                    (FullMem c x.2 ⋆ R) mf)
                  (fun _ ⟨r_act, sf⟩ mf ⟨hdwf, hcvf, hflf, htmkf, hmf⟩ => by
                    dsimp only [Blocks.get, Member.here]
                    exact fwd_sub_finish_wp Γ hReconnect hFlushUnits rfl rfl hsp_lt hdwf hcvf hflf
                      htmkf hmf hQ)
                  (fun Jc hJc => by
                    let sl0 : FullState :=
                      { sl with scratch := { sl.scratch with ant_sz := 0#64 } }
                    have hdwl0 : FullDenseInvW c F0 F_cur sl0 :=
                      fwd_denseInvW_with_scratch hdwl (sc' := sl0.scratch)
                        { hdwl.1.scratch_ok with } rfl rfl
                    c0_hsplit
                    · c0_hsplit
                      · have hcvl_le := hdwl0.1.core_ok.cur_vars_le
                        c0_hsteps_nogrp
                        refine fwd_clear_fl_subsume_wp Γ hdwl0 rfl rfl hm fun fl_v hflv mv hmv => ?_
                        let sv0 : FullState :=
                          { sl0 with core := { sl0.core with flags := fl_v } }
                        have hdw_v0 := fwd_denseInvW_with_flags hdwl0 hflv
                        c0_hsteps_nogrp
                        refine wp_join_state_pure (ts := [.bool]) (α := Bool) (fun r => (r, ()))
                          (fun _ => True)
                          (fun _ r_init _ => by
                            c0_hsteps_nogrp
                            refine wp_loop_group (ts := [.bool, i64])
                              (fun rem_q (rq, q, ()) mq => ∃ sq : FullState,
                                q.toNat ≤ ncand.toNat ∧ rem_q = ncand.toNat - q.toNat ∧
                                FullDenseInvW c F0 F_cur sq ∧
                                sq.core.cur_vars = s0.core.cur_vars ∧
                                sq.core.arena_len = sl0.core.arena_len ∧
                                sq.core.fuel = s0.core.fuel ∧
                                sq.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
                                fullArenaClauseRefs sq = fullArenaClauseRefs s4 ∧
                                sq.scratch.red_refs = s4.scratch.red_refs ∧
                                (FullMem c sq ⋆ R) mq)
                              ?_ ?_
                            · rintro Lq rem_q ⟨rq, q, ⟨⟩⟩ mq hLq
                                ⟨sq, hq_le, rfl, hdwq, hcvq, halq, hflq, htmkq, hrefsq, hrrq, hmq⟩
                              c0_hsplit
                              · have hq_lt : q.toNat < ncand.toNat := hc
                                have hq_rr : q.toNat < sq.scratch.red_refs.length := by
                                  rw [hdwq.1.scratch_ok.red_refs_len]; omega
                                let qcr := sq.scratch.red_refs[q.toNat]'hq_rr
                                have hqcr_ref : qcr.toNat ∈ fullArenaClauseRefs sq := by
                                  rw [hrefsq]; simpa [qcr, ← hrrq,
                                    List.getElem?_eq_getElem hq_rr] using hrr4_ok q.toNat hq_lt
                                have hwf_q := hdwq.2.1.arena.refs_wf qcr.toNat hqcr_ref
                                have hqcr_ar : (qcr.setWidth 64).toNat < sq.core.arena.length := by
                                  have := hdwq.1.core_ok.arena_len_le
                                  rw [hdwq.1.core_ok.arena_len_arr, fwd_zext32_toNat]; omega
                                have hq1 : (q + 1#64).toNat = q.toNat + 1 := by c0_bound
                                c0_hsteps_nogrp
                                refine wp_join_state (ts := [.bool]) (α := Bool × FullState)
                                  (fun x => (x.1, ()))
                                  (fun x mj => FullDenseInvW c F0 F_cur x.2 ∧
                                    x.2.core.cur_vars = s0.core.cur_vars ∧
                                    x.2.core.arena_len = sl0.core.arena_len ∧
                                    x.2.core.fuel = s0.core.fuel ∧
                                    x.2.scratch.tarjan_mark = s0.scratch.tarjan_mark ∧
                                    fullArenaClauseRefs x.2 = fullArenaClauseRefs s4 ∧
                                    x.2.scratch.red_refs = s4.scratch.red_refs ∧
                                    (FullMem c x.2 ⋆ R) mj)
                                  (fun _ ⟨rq', sj⟩ mj
                                      ⟨hdwj, hcvj, halj, hflj, htmkj, hrefsj, hrrj, hmj⟩ => by
                                    c0_hsteps!; exact hLq (ncand.toNat - (q + 1#64).toNat)
                                      (rq', q + 1#64, ()) mj (by omega)
                                      ⟨sj, by omega, rfl, hdwj, hcvj, halj, hflj, htmkj, hrefsj,
                                       hrrj, hmj⟩)
                                  (fun Jq hJq => by
                                    c0_hsplit
                                    · have hqcr2_ar : (qcr.setWidth 64 + 2#64).toNat <
                                          sq.core.arena.length := by
                                        have := hdwq.1.core_ok.arena_len_le
                                        rw [hdwq.1.core_ok.arena_len_arr]; c0_bound
                                      let qsz := sq.core.arena[(qcr.setWidth 64 + 2#64).toNat]'
                                        hqcr2_ar
                                      have hqsz_eq : qsz.toNat =
                                          fullArenaClauseSizeCore sq.core qcr.toNat := by
                                        unfold qsz fullArenaClauseSizeCore
                                        have := hdwq.1.core_ok.arena_len_le
                                        rw [List.getElem?_eq_getElem (by
                                          rw [hdwq.1.core_ok.arena_len_arr]; omega),
                                          Option.getD_some]
                                        exact congrArg BitVec.toNat
                                          (fwd_getElem_congr (by c0_bound) _ _)
                                      c0_hsteps_nogrp
                                      refine wp_loop_group (ts := [.bool, i32])
                                        (fun rem_k (rk, qk, ()) mk => ∃ fl_k : List (BitVec 32),
                                          fl_k.length = c.max_vars ∧ qk.toNat ≤ qsz.toNat ∧
                                          rem_k = qsz.toNat - qk.toNat ∧
                                          (FullMem c { sq with core :=
                                            { sq.core with flags := fl_k } } ⋆ R) mk) ?_ ?_
                                      · rintro Lk rem_k ⟨rk, qk, ⟨⟩⟩ mk hLk
                                          ⟨fl_k, hflk, hqk_le, rfl, hmk⟩
                                        c0_hsplit
                                        · have hqk_lt : qk.toNat < qsz.toNat := hc
                                          have hqk_ar : (qcr.setWidth 64 + 3#64 +
                                              qk.setWidth 64).toNat < sq.core.arena.length := by
                                            have := hdwq.1.core_ok.arena_len_le
                                            rw [hdwq.1.core_ok.arena_len_arr]; c0_bound
                                          have hqk1 : (qk + 1#32).toNat = qk.toNat + 1 := by
                                            c0_bound
                                          c0_hsteps_nogrp
                                          refine wp_join_state (ts := [.bool])
                                            (α := Bool × List (BitVec 32)) (fun x => (x.1, ()))
                                            (fun x mj => x.2.length = c.max_vars ∧
                                              (FullMem c { sq with core :=
                                                { sq.core with flags := x.2 } } ⋆ R) mj)
                                            (fun _ ⟨rk', fl'⟩ mj ⟨hfl', hmj⟩ => by
                                              c0_hsteps!
                                              exact hLk (qsz.toNat - (qk + 1#32).toNat)
                                                (rk', qk + 1#32, ()) mj (by omega)
                                                ⟨fl', hfl', by omega, rfl, hmj⟩)
                                            (fun Jqk hJqk => by
                                              c0_hsplit
                                              · have hcv0_lt : s0.core.cur_vars < 2 ^ 64 := by
                                                  rw [← hcvq]; have := hdwq.1.core_ok.cur_vars_le
                                                  omega
                                                have hidx_eq : (sq.scratch.red_refs[q.toNat].toNat +
                                                    (3 : BitVec 64).toNat + qk.toNat) % 2 ^ 64 =
                                                    (qcr.setWidth 64 + 3#64 +
                                                      qk.setWidth 64).toNat := by
                                                  dsimp only [qcr]
                                                  have := hwf_q.2.2.1
                                                  have := hdwq.1.core_ok.arena_len_le
                                                  c0_bound
                                                have hlv_lt : ((sq.core.arena[(qcr.setWidth 64 +
                                                    3#64 + qk.setWidth 64).toNat]'hqk_ar >>>
                                                    (1 : Nat)).setWidth 64).toNat <
                                                    fl_k.length := by
                                                  have hc' := hc
                                                  rw [fwd_getElem_congr hidx_eq _ hqk_ar,
                                                    Nat.mod_eq_of_lt (by rw [hcvl]; exact hcv0_lt)]
                                                    at hc'
                                                  rw [fwd_zext32_toNat, BitVec.toNat_ushiftRight,
                                                    Nat.shiftRight_eq_div_pow, hflk]
                                                  have := hdwl.1.core_ok.cur_vars_le; omega
                                                c0_hsplit
                                                · c0_hsteps!; exact hJqk (true, _) _
                                                    ⟨by simp [hflk], hm⟩
                                                · c0_hsteps!; exact hJqk (rk, fl_k) mk
                                                    ⟨hflk, hmk⟩
                                              · c0_hsteps!; exact hJqk (rk, fl_k) mk
                                                  ⟨hflk, hmk⟩)
                                        · c0_hsteps!; exact hJq (rk, { sq with core :=
                                            { sq.core with flags := fl_k } }) mk
                                            ⟨fwd_denseInvW_with_flags hdwq hflk, hcvq, halq, hflq,
                                             htmkq, hrefsq, hrrq, hmk⟩
                                      · intro Lk hLk; c0_hsteps!
                                        exact hLk qsz.toNat (rq, 0#32, ()) mq
                                          ⟨sq.core.flags, hdwq.1.core_ok.flags_len, Nat.zero_le _,
                                           by simp, hmq⟩
                                    · c0_hsteps!; exact hJq (rq, sq) mq
                                        ⟨hdwq, hcvq, halq, hflq, htmkq, hrefsq, hrrq, hmq⟩)
                              · c0_hsteps_nogrp
                                refine fwd_sub_p_clear_wp Γ hArenaNext rfl
                                  (congrArg (BitVec.ofNat 64) (hcvl.trans hcvq.symm))
                                  hdwq hcvq halq hflq htmkq hmq
                                  fun rp sp mp hsp => hJc (rp, sp) mp hsp
                            · intro Lq hLq; c0_hsteps!
                              exact hLq (ncand.toNat - i.toNat) (r_init, i, ()) _
                                ⟨sv0, hi_le, rfl, hdw_v0, hcvl, rfl, hfll, htmkl, hrefsl,
                                  hrrl, hmv⟩)
                          (fun Jr hJr => by c0_hsplit <;> (c0_hsteps!; exact hJr _ trivial))
                      · c0_hsteps!; exact hJc (true, sl0) m ⟨hdwl0, hcvl, hfll, htmkl, hm⟩
                    · c0_hsteps!; exact hJc (true, sl0) m ⟨hdwl0, hcvl, hfll, htmkl, hm⟩))
              (fun B hB => by
                c0_hsplit
                · have hi_lt : i.toNat < ncand.toNat := hc
                  c0_hsplit
                  · c0_hsplit
                    · c0_hsplit
                      · have hi_rr : i.toNat < sl.scratch.red_refs.length := by
                          rw [hdwl.1.scratch_ok.red_refs_len]; omega
                        have hcr_ref : (sl.scratch.red_refs[i.toNat]'hi_rr).toNat ∈
                            fullArenaClauseRefs sl := by
                          rw [hrefsl]; have h0 := hrr4_ok i.toNat hi_lt
                          rwa [← hrrl, List.getElem?_eq_getElem hi_rr, Option.getD_some] at h0
                        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by c0_bound
                        let sl_a : FullState :=
                          { sl with scratch := { sl.scratch with ant_sz := 0#64 } }
                        c0_hsteps_nogrp; fwd_call hCheckCl
                        refine fullFwdCheckClM7Spec_intro rfl
                          (fwd_denseInvW_with_scratch hdwl (sc' := sl_a.scratch)
                            { hdwl.1.scratch_ok with } rfl rfl) hcr_ref hm ?_
                        intro ok_c sc mc hdwc hcvc _ hflc hrefsc htmkc hrrc hfc hmc
                        c0_hsplit
                        · have hcr_ref_c : (sl.scratch.red_refs[i.toNat]'hi_rr).toNat ∈
                              fullArenaClauseRefs sc := hrefsc.symm ▸ hcr_ref
                          c0_hsteps_nogrp
                          refine wp_join_state_pure (ts := [i64]) (α := BitVec 64)
                            (fun u => (u, ())) (fun _ => True) (fun _ used _ => by
                              c0_hsteps_nogrp
                              refine wp_join_state_pure (ts := [i64]) (α := BitVec 64)
                                (fun r => (r, ())) (fun _ => True) (fun _ rem' _ => by
                                  refine wp_join0 (P := fun mj => ∃ sj,
                                      FwdSubLoopInv c F0 F_cur s0 s4 R sj mj)
                                    (fun _ mj ⟨sj, hdwj, hcvj, hflj, htmkj, hrefsj, hrrj, hmj⟩ =>
                                      by c0_hsteps!; exact hL (ncand.toNat - (i + 1#64).toNat)
                                          (i + 1#64, rem', ()) mj (by omega)
                                          ⟨sj, by omega, rfl, hdwj, hcvj, hflj, htmkj,
                                           hrefsj, hrrj, hmj⟩)
                                    (fun Jcon hJcon => by
                                      have hkeep : FwdSubLoopInv c F0 F_cur s0 s4 R sc mc :=
                                        ⟨hdwc, hcvc.trans hcvl, hflc.trans hfll,
                                         htmkc.trans htmkl, hrefsc.trans hrefsl,
                                         hrrc.trans hrrl, hmc⟩
                                      c0_hsplit
                                      · c0_hsplit
                                        · have hcr_ar :
                                              ((sl.scratch.red_refs[i.toNat]'hi_rr).setWidth
                                                64).toNat < sc.core.arena.length := by
                                            have hwf_c := hdwc.2.1.arena.refs_wf _ hcr_ref_c
                                            have := hdwc.1.core_ok.arena_len_le
                                            rw [hdwc.1.core_ok.arena_len_arr, fwd_zext32_toNat]
                                            omega
                                          c0_hsplit
                                          · c0_hsteps_nogrp; fwd_call hConnectSub
                                            refine fullFwdConnectSubsumerM7Spec_intro rfl hdwc
                                              hcr_ref_c hmc ?_
                                            intro s_con m_con hdw_con hcv_con har_con hal_con
                                              hfl_con _ htmk_con hrr_con hm_con
                                            have hrefs_con : fullArenaClauseRefs s_con =
                                                fullArenaClauseRefs sc := by
                                              unfold fullArenaClauseRefs fullArenaClauseRefsCore
                                              rw [har_con, hal_con]
                                            c0_hsteps!; exact hJcon m_con ⟨s_con, hdw_con,
                                              hcv_con.trans (hcvc.trans hcvl),
                                              hfl_con.trans (hflc.trans hfll),
                                              htmk_con.trans (htmkc.trans htmkl),
                                              hrefs_con.trans (hrefsc.trans hrefsl),
                                              hrr_con.trans (hrrc.trans hrrl), hm_con⟩
                                          · c0_hsteps!; exact hJcon mc ⟨sc, hkeep⟩
                                        · c0_hsteps!; exact hJcon mc ⟨sc, hkeep⟩
                                      · c0_hsteps!; exact hJcon mc ⟨sc, hkeep⟩))
                                (fun Jr hJr => by c0_hsplit <;> (c0_hsteps!; exact hJr _ trivial)))
                            (fun Ju hJu => by c0_hsplit <;> (c0_hsteps!; exact hJu _ trivial))
                        · let sc_a := { sc with scratch := { sc.scratch with ant_sz := 0#64 } }
                          c0_hsteps!; exact hQ 20#64 _ _
                            (fwd_denseInvW_with_scratch hdwc (sc' := sc_a.scratch)
                              { hdwc.1.scratch_ok with } rfl rfl).toDense (hcvc.trans hcvl)
                            (hflc.trans hfll) (htmkc.trans htmkl) (Or.inr (Or.inr rfl))
                            (fun _ => hfc (by simpa using hc)) hm
                      · c0_hsteps! <;> exact hB ml rfl
                    · c0_hsteps!; exact hB ml rfl
                  · c0_hsteps!; exact hB ml rfl
                · c0_hsteps!; exact hB ml rfl)
          · intro L hL
            let s4a := { s4 with scratch := { s4.scratch with ant_sz := 0#64 } }
            c0_hsteps!; exact hL ncand.toNat (0#64, budget, ()) m
              ⟨s4a, Nat.zero_le _, by simp, fwd_denseInvW_with_scratch hdw4 (sc' := s4a.scratch)
                { hdw4.1.scratch_ok with } rfl rfl, hcv4.trans (hcv3.trans (hcv2.trans hcv1)),
               hfl4.trans (hfl3.trans (hfl2.trans hfl1)), htmk_s4, rfl, rfl, hm⟩
      · c0_hsteps!; exact hQ 20#64 s2 m2 hdw2.toDense (hcv2.trans hcv1) (hfl2.trans hfl1)
          (htmk2.trans htmk1) (Or.inr (Or.inr rfl)) (fun _ => hf2 (by simpa using hc)) hm2
    · c0_hsteps!; exact hQ 20#64 s1 m1 hdw1.toDense hcv1 hfl1 htmk1 (Or.inr (Or.inr rfl))
        (fun _ => hf1 (by simpa using hc)) hm1

end LeanQbe.T.Examples.Kissat.Proof.Forward
