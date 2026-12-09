/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1PropHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# Watch-List Loop for `kissat_def_kitten_propagate` (`Proofs.Definition.Fa1PropLoop`)

Provides `fidPropWatchLoopExpr` and `fidProp_watch_loop_wp` (`D7d`) over
`(Eq (h.At hp) ⋆ array scr ⋆ R)` using `KittenScrOff` direct scratch-step combinators
(`framecalc.check`, `framecalc.canonAddr`, `framecalc.foldPk`; `0` legacy `Full*` imports).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-- Compiled C0 expression for the inner watch-list loop of
`kissat_def_kitten_propagate` (`D7d`). -/
@[expose] public noncomputable def fidPropWatchLoopExpr (pScr hp : BitVec 64)
    (mv mv4 nv nc acap flit whead_flit : BitVec 32) (ticks0 : BitVec 64)
    (J_out : Cont [i64]) : Expr Val Cont [i32] :=
  let o_vals : BitVec 32 := 4224 + 9 * mv
  let o_wnext : BitVec 32 := 4224 + 13 * mv
  let o_wblk : BitVec 32 := 4224 + 21 * mv
  let o_cl_off : BitVec 32 := 4224 + 29 * mv
  let o_cl_meta : BitVec 32 := 4224 + 33 * mv
  let o_arena : BitVec 32 := 4224 + 47 * mv
  Expr.group (sig := [[i64, i64, i32, i32, i32]]) (fun Js_2 =>
    Blocks.cons (fun p_69 =>
      Expr.group (sig := [[]]) (fun _ =>
        Blocks.cons (fun _ =>
          Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                      args := (Arg.imm 4, ()) } fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                      args := (Arg.var p_69.snd.fst, Arg.var p.fst, ()) } fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p_69.fst, Arg.var p.fst, ()) } fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
          Expr.jump J_out (Arg.var p.fst, ())) Blocks.nil) fun Js_exit =>
      Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                  args := (Arg.var nc, Arg.imm 1, ()) } fun p_70 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                  args := (Arg.var p_69.snd.snd.snd.fst, Arg.var p_70.fst, ()) } fun p_71 =>
      Expr.jnz (Arg.var p_71.fst)
        (Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                     args := (Arg.var mv4, Arg.imm 1, ()) } fun p_72 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                     args := (Arg.var p_69.snd.snd.snd.snd.fst, Arg.var p_72.fst, ()) }
           fun p_73 =>
         Expr.jnz (Arg.var p_73.fst)
           (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var p_69.snd.snd.snd.snd.fst, Arg.imm 1, ()) } fun p_74 =>
            scrOffPtr pScr (Arg.var o_wnext) (Arg.var p_69.snd.snd.snd.fst) fun p_78 =>
            Expr.load i32 (Arg.var p_78.fst) fun ld_12 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p_69.snd.fst, Arg.imm 1, ()) } fun p_79 =>
            scrOffPtr pScr (Arg.var o_wblk) (Arg.var p_69.snd.snd.snd.fst) fun p_83 =>
            Expr.load i32 (Arg.var p_83.fst) fun ld_13 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                        args := (Arg.var ld_13, Arg.imm 2147483647, ()) } fun p_84 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                        args := (Arg.var nv, Arg.imm 1, ()) } fun p_85 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool (by decide),
                        args := (Arg.var p_84.fst, Arg.var p_85.fst, ()) } fun p_86 =>
            Expr.jnz (Arg.var p_86.fst)
              (Expr.jump Js_2.fst (Arg.var p_69.fst, Arg.var p_79.fst,
                Arg.var p_69.snd.snd.snd.fst, Arg.var ld_12, Arg.var p_74.fst, ()))
              (scrOffPtr pScr (Arg.var o_vals) (Arg.var p_84.fst) fun p_90 =>
               Expr.load i32 (Arg.var p_90.fst) fun ld_14 =>
               Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool
                             (by decide),
                           args := (Arg.var ld_14, Arg.imm 1, ()) } fun p_91 =>
               Expr.jnz (Arg.var p_91.fst)
                 (Expr.jump Js_2.fst (Arg.var p_69.fst, Arg.var p_79.fst,
                    Arg.var p_69.snd.snd.snd.fst, Arg.var ld_12, Arg.var p_74.fst, ()))
                 (Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                              args := (Arg.var p_69.snd.snd.snd.fst, Arg.imm 1, ()) } fun p_92 =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                              args := (Arg.var ld_13, Arg.imm 2147483648, ()) } fun p_93 =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool
                                (by decide),
                              args := (Arg.var p_93.fst, Arg.imm 0, ()) } fun p_94 =>
                  Expr.jnz (Arg.var p_94.fst)
                    (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool
                                   (by decide),
                                 args := (Arg.var ld_14, Arg.imm 2, ()) } fun p_95 =>
                     Expr.jnz (Arg.var p_95.fst)
                       (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                                    args := (Arg.imm 4, ()) } fun p_96 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                                    args := (Arg.var p_79.fst, Arg.var p_96.fst, ()) } fun p_97 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var p_69.fst, Arg.var p_97.fst, ()) } fun p_98 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var p_98.fst, Arg.imm 1, ()) } fun p_99 =>
                        Expr.call (as := [i64, i64]) (bs := []) "kissat_def_kitten_add_ticks"
                          (Arg.var hp, Arg.var p_99.fst, PUnit.unit) fun _ =>
                          Expr.ret (Arg.var p_92.fst, ()))
                       (Expr.group (sig := [[]]) (fun _ =>
                          Blocks.cons (fun _ =>
                            Expr.jump Js_2.fst (Arg.var p_69.fst, Arg.var p_79.fst,
                              Arg.var p_69.snd.snd.snd.fst, Arg.var ld_12, Arg.var p_74.fst, ()))
                            Blocks.nil) fun Js =>
                        Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool
                                      (by decide),
                                    args := (Arg.var ld_14, Arg.imm 0, ()) } fun p_96 =>
                        Expr.jnz (Arg.var p_96.fst)
                          (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
                             (Arg.var hp, Arg.var p_84.fst, Arg.var p_92.fst, PUnit.unit) fun _ =>
                             Expr.jump Js.fst ())
                          (Expr.jump Js.fst ())))
                    (scrOffPtr pScr (Arg.var o_cl_off) (Arg.var p_92.fst) fun p_99 =>
                     Expr.load i32 (Arg.var p_99.fst) fun ld_15 =>
                     scrOffPtr pScr (Arg.var o_cl_meta) (Arg.var p_92.fst) fun p_103 =>
                     Expr.load i32 (Arg.var p_103.fst) fun ld_16 =>
                     Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                                 args := (Arg.var ld_16, Arg.imm 65535, ()) } fun p_104 =>
                     Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool
                                   (by decide),
                                 args := (Arg.var p_104.fst, Arg.imm 2, ()) } fun p_105 =>
                     Expr.jnz (Arg.var p_105.fst)
                       (Expr.jump Js_2.fst (Arg.var p_69.fst, Arg.var p_79.fst,
                          Arg.var p_69.snd.snd.snd.fst, Arg.var ld_12, Arg.var p_74.fst, ()))
                       (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                    args := (Arg.var ld_15, Arg.var p_104.fst, ()) } fun p_106 =>
                        Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool
                                      (by decide),
                                    args := (Arg.var p_106.fst, Arg.var acap, ()) } fun p_107 =>
                        Expr.jnz (Arg.var p_107.fst)
                          (Expr.jump Js_2.fst (Arg.var p_69.fst, Arg.var p_79.fst,
                             Arg.var p_69.snd.snd.snd.fst, Arg.var ld_12, Arg.var p_74.fst, ()))
                          (scrOffPtr pScr (Arg.var o_arena) (Arg.var ld_15) fun p_108 =>
                           Expr.load i32 (Arg.var p_108.fst) fun ld_a0 =>
                           Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                       args := (Arg.var o_arena, Arg.var ld_15, ()) } fun p_109 =>
                           scrOffPtr pScr (Arg.var p_109.fst) (Arg.imm 1) fun p_110 =>
                           Expr.load i32 (Arg.var p_110.fst) fun ld_a1 =>
                           Expr.let_ { sig := [i32, i32], code := OpCode.xor i32,
                                       args := (Arg.var ld_a0, Arg.var ld_a1, ()) } fun p_111 =>
                           Expr.let_ { sig := [i32, i32], code := OpCode.xor i32,
                                       args := (Arg.var p_111.fst, Arg.var flit, ()) } fun p_112 =>
                           Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                                       args := (Arg.var nv, Arg.imm 1, ()) } fun p_114 =>
                           Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool
                                         (by decide),
                                       args := (Arg.var p_112.fst, Arg.var p_114.fst, ()) }
                             fun p_115 =>
                           Expr.jnz (Arg.var p_115.fst)
                             (Expr.jump Js_2.fst (Arg.var p_69.fst, Arg.var p_79.fst,
                                Arg.var p_69.snd.snd.snd.fst, Arg.var ld_12, Arg.var p_74.fst, ()))
                             (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var p_69.fst, Arg.imm 1, ()) } fun p_116 =>
                              scrOffPtr pScr (Arg.var o_vals) (Arg.var p_112.fst) fun p_120 =>
                              Expr.load i32 (Arg.var p_120.fst) fun ld_18 =>
                              Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32
                                            Ty.bool (by decide),
                                          args := (Arg.var ld_18, Arg.imm 1, ()) } fun p_121 =>
                              Expr.jnz (Arg.var p_121.fst)
                                (scrOffPtr pScr (Arg.var o_wblk) (Arg.var p_69.snd.snd.snd.fst)
                                   fun p =>
                                 Expr.store (Arg.var p_112.fst) (Arg.var p.fst)
                                   (Expr.jump Js_2.fst (Arg.var p_116.fst, Arg.var p_79.fst,
                                      Arg.var p_69.snd.snd.snd.fst, Arg.var ld_12,
                                      Arg.var p_74.fst, ())))
                                (fidPropReplExpr pScr hp mv mv4 nv nc flit
                                   p_69.snd.snd.snd.fst p_69.snd.snd.fst ld_12 p_74.fst p_112.fst
                                   ld_15 p_104.fst p_92.fst p_116.fst p_79.fst Js_2.fst))))))))
           (Expr.jump Js_exit.fst ()))
        (Expr.jump Js_exit.fst ())) Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.var ticks0, Arg.imm 0, Arg.imm 4294967295, Arg.var whead_flit,
    Arg.imm 0, ())

public theorem fidProp_watch_loop_wp (Γ : Env) (Fr : Fa1Frame) (h : FullHdr) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [i32]) (X : XPost) (scr0 scr_in : List (BitVec 32))
    (mv4 flit whead_flit : BitVec 32) (ticks0 : BitVec 64)
    (J_out : Cont [i64]) (m_in : Mem 64)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith Fr))
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0) (h4214 : 4214 < scr0.length) :
    let mv := scr0[4214]'h4214
    let nv := scr0[4192]'(by have := fidK6BufOk_fit hok; omega)
    let nc := scr0[4193]'(by have := fidK6BufOk_fit hok; omega)
    let acap := scr0[4207]'(by have := fidK6BufOk_fit hok; omega)
    256 ≤ mv.toNat → mv.toNat ≤ 8192 → nv.toNat ≤ mv.toNat → nc.toNat ≤ 4 * mv.toNat →
    4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length →
    4224 + 47 * mv.toNat ≤ scr0.length → scr0.length < 2 ^ 30 →
    mv4.toNat = 4 * mv.toNat → flit.toNat < 2 * nv.toNat →
    FidPropKeep scr0 mv.toNat scr_in →
    (DefK6Inv scr0 → PropWatchSem scr0 scr_in mv nc flit 0xFFFFFFFF#32 whead_flit) →
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in →
    (∀ (scrb : List (BitVec 32)) (ticks' : BitVec 64) (mb : Mem 64),
      FidPropKeep scr0 mv.toNat scrb →
      (DefK6Inv scr0 → DefK6Inv scrb ∧ DefK6OrigPres scr0 scrb) →
      scrb[4196]? = scr_in[4196]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb →
      wp Γ Q X (Expr.jump J_out (Arg.var ticks', ())) mb) →
    (∀ (r : BitVec 32) (scrb : List (BitVec 32)) (mb : Mem 64),
      FidPropKeep scr0 mv.toNat scrb →
      DefK6PropPost scr0 r scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb →
      Q (r, ()) mb) →
    wp Γ Q X (fidPropWatchLoopExpr h.scratch_buf hp mv mv4 nv nc acap flit whead_flit
      ticks0 J_out) m_in := by
  intro mv nv nc acap hmv_lo hmv_hi hnv_le hnc_le hlen_scr hbge hcap_lt
    hmv4 hflit hkin hsemin hm_in hJout hQret
  have h4192 : 4192 < scr0.length := by omega
  have h4193 : 4193 < scr0.length := by omega
  have h4207 : 4207 < scr0.length := by omega
  have hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv := scr_getElem_getD h4214 |>.symm
  have hnv_eq : scr0[fkhNv]?.getD 0#32 = nv := scr_getElem_getD h4192 |>.symm
  have hnc_eq : scr0[fkhNc]?.getD 0#32 = nc := scr_getElem_getD h4193 |>.symm
  have hac_eq : scr0[fkhAcap]?.getD 0#32 = acap := scr_getElem_getD h4207 |>.symm
  have hmin : fidK6MinLen ≤ scr0.length := fidK6BufOk_min_len hok
  dsimp only [fidPropWatchLoopExpr]
  refine wp_loop_group (ts := [i64, i64, i32, i32, i32])
    (fun rem (ticks, props, prev, cid, wsteps, ()) m =>
      ∃ scra : List (BitVec 32), FidPropKeep scr0 mv.toNat scra ∧
        (DefK6Inv scr0 → PropWatchSem scr0 scra mv nc flit prev cid) ∧
        scra[4196]? = scr_in[4196]? ∧ wsteps.toNat ≤ 8 * mv.toNat ∧
        rem = 8 * mv.toNat - wsteps.toNat ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m) ?_
    (fun L2 hL2 => head_wp_jump rfl rfl (hL2 (8 * mv.toNat)
      (ticks0, 0#64, 4294967295#32, whead_flit, 0#32, ()) m_in
      ⟨scr_in, hkin, hsemin, rfl, by simp, rfl, hm_in⟩))
  rintro L2 rem ⟨ticks, props, prev, cid, wsteps, ⟨⟩⟩ m hL2
    ⟨scra, hka, hsema, h4196a, hw_le, hrem, hma⟩
  subst hrem
  rw [Blocks.get_here]; dsimp only
  have hla : scra.length = scr0.length := hka.len
  have hmva : scra[fkhMaxV]?.getD 0#32 = mv := fidPropKeep_mv hmv_eq hka
  have hnva : scra[fkhNv]?.getD 0#32 = nv := by rw [hka.lo fkhNv (by decide), hnv_eq]
  let invExit : Mem 64 → Prop := fun m' => ∃ scrb : List (BitVec 32),
    FidPropKeep scr0 mv.toNat scrb ∧
    (DefK6Inv scr0 → DefK6Inv scrb ∧ DefK6OrigPres scr0 scrb) ∧
    scrb[4196]? = scr_in[4196]? ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) m'
  refine wp_join0 invExit
    (fun _ mb ⟨scrb, hkb, hsemb, h4196b, hmb⟩ => by
      rw [Blocks.get_here]
      refine head_wp_sext rfl (by decide) <| head_wp_lshr rfl rfl <|
        head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
      exact hJout scrb _ mb hkb hsemb h4196b hmb)
    (fun Jexit hJexit => ?_)
  refine head_wp_shl_imm (va := nc) (c := 1) rfl rfl ?_; dsimp only
  refine scr_jnz_ult (fun hcid_sh => ?_)
    (fun _ => head_wp_jump rfl rfl
      (hJexit m ⟨scra, hka, fun h0 => propWatchSem_inv (hsema h0), h4196a, hma⟩))
  have hcid : cid.toNat < 2 * nc.toNat := by
    rw [scr_bv32_shl1_nat (by omega)] at hcid_sh; exact hcid_sh
  refine head_wp_shl_imm (va := mv4) (c := 1) rfl rfl ?_; dsimp only
  refine scr_jnz_ult (fun hw_sh => ?_)
    (fun _ => head_wp_jump rfl rfl
      (hJexit m ⟨scra, hka, fun h0 => propWatchSem_inv (hsema h0), h4196a, hma⟩))
  have hw_lt : wsteps.toNat < 8 * mv.toNat := by
    rw [scr_bv32_shl1_nat (by omega), hmv4] at hw_sh; omega
  have hw1 : (wsteps + 1#32).toNat = wsteps.toNat + 1 := scr_bv32_add1 (by omega)
  refine head_wp_add (va := wsteps) (vb := 1#32) rfl rfl ?_; dsimp only
  have hcid8 : cid.toNat < 8 * mv.toNat := by omega
  have hbgea : 4224 + 47 * mv.toNat ≤ scra.length := hla ▸ hbge
  have hcapa : scra.length < 2 ^ 30 := hla ▸ hcap_lt
  have hi13 := scr_reg_lt 13 8 hcid8 hbgea
  have hi21 := scr_reg_lt 21 8 hcid8 hbgea
  refine scr_off_load_wp (scr_off_k_add_lt 13 hi13 hcapa) hi13 hma ?_
  let next := scra[4224 + 13 * mv.toNat + cid.toNat]'hi13
  have hnext_gd : next = scra[4224 + 13 * mv.toNat + cid.toNat]?.getD 0#32 := scr_getElem_getD hi13
  refine head_wp_add (va := props) (vb := 1#64) rfl rfl ?_; dsimp only
  refine scr_off_load_wp (scr_off_k_add_lt 21 hi21 hcapa) hi21 hma ?_
  let wblk := scra[4224 + 21 * mv.toNat + cid.toNat]'hi21
  have hstep : ∀ (t' : BitVec 64) scrb mb, FidPropKeep scr0 mv.toNat scrb →
      (DefK6Inv scr0 → PropWatchSem scr0 scrb mv nc flit cid next) →
      scrb[4196]? = scr_in[4196]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb →
      wp Γ Q X (.jump L2 (Arg.var t', Arg.var (props + 1#64), Arg.var cid, Arg.var next,
        Arg.var (wsteps + 1#32), ())) mb := fun t' scrb mb hkb hsemb h4196b hmb =>
    head_wp_jump rfl rfl (hL2 (8 * mv.toNat - (wsteps + 1#32).toNat)
      (t', props + 1#64, cid, next, wsteps + 1#32, ()) mb (by omega)
      ⟨scrb, hkb, hsemb, h4196b, by omega, rfl, hmb⟩)
  have hsem_keep : DefK6Inv scr0 → PropWatchSem scr0 scra mv nc flit cid next := fun h0 =>
    propWatchSem_step_keep hmva hmv_hi hnc_le hcid hnext_gd (hsema h0)
  refine head_wp_and (va := wblk) (vb := 2147483647#32) rfl rfl ?_; dsimp only
  let blit := wblk &&& 2147483647#32
  refine head_wp_shl_imm (va := nv) (c := 1) rfl rfl ?_; dsimp only
  refine scr_jnz_uge (fun _ => hstep ticks scra m hka hsem_keep h4196a hma) (fun hblit_sh => ?_)
  have hblit : blit.toNat < 2 * nv.toNat := by
    rw [scr_bv32_shl1_nat (by omega)] at hblit_sh; exact hblit_sh
  have hi9 := scr_reg_lt 9 2 (Nat.lt_of_lt_of_le hblit (Nat.mul_le_mul_left 2 hnv_le)) hbgea
  refine scr_off_load_wp (scr_off_k_add_lt 9 hi9 hcapa) hi9 hma ?_
  let bval := scra[4224 + 9 * mv.toNat + blit.toNat]'hi9
  refine scr_jnz_eq_imm (fun _ => hstep ticks scra m hka hsem_keep h4196a hma) (fun _ => ?_)
  refine head_wp_lshr_imm (va := cid) (c := 1) rfl rfl ?_; dsimp only
  have hc_id : (cid >>> (1 : Nat)).toNat < nc.toNat := by rw [scr_bv32_lshr1_nat]; omega
  refine scr_jnz_and_ne0 (fun hbin => ?_) (fun _ => ?_)
  · refine scr_jnz_eq_imm (fun hbvv2 => ?_) (fun _ => ?_)
    · refine head_wp_sext rfl (by decide) <| head_wp_lshr rfl rfl <|
        head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
      refine fidProp_call_add_ticks hTicks hmv_eq hFr hmin hma hka fun tk' mb hkb _ hmb => ?_
      refine hQret (cid >>> (1 : Nat)) _ mb hkb (fun hinv0 => ?_) hmb
      have hsem0 := hsema hinv0
      have ⟨hinv_tk, horig_tk⟩ :=
        dk6_inv_of_set_ticks (tk := tk') hka.buf (propWatchSem_inv hsem0).1
      have hconf := propWatchSem_bin_conflict hmva hnc_le (hnva ▸ hflit) hcid
        (by rw [← scr_getElem_getD hi21]; exact hbin)
        (by rw [← scr_getElem_getD hi21]) (hnva ▸ hblit)
        (by rw [← scr_getElem_getD hi9]; exact hbvv2) hsem0
      refine ⟨hinv_tk, dk6_origPres_trans (propWatchSem_inv hsem0).2 horig_tk, fun _ => ?_⟩
      have hsz_t : dk6Sz (scra.set fkhTicks tk') (cid >>> (1 : Nat)).toNat =
          dk6Sz scra (cid >>> (1 : Nat)).toNat := by
        dsimp only [dk6Sz, dk6Meta]
        rw [List.getElem?_set_ne (by unfold fkhTicks; omega), List.getElem?_set_ne (by decide)]
      have hlit_t : ∀ k, dk6Lit (scra.set fkhTicks tk') (cid >>> (1 : Nat)).toNat k =
          dk6Lit scra (cid >>> (1 : Nat)).toNat k := fun k => by
        dsimp only [dk6Lit, dk6Off]
        have hmv_t : (scra.set fkhTicks tk')[fkhMaxV]? = scra[fkhMaxV]? :=
          List.getElem?_set_ne (by decide)
        rw [hmv_t, List.getElem?_set_ne (by unfold fkhTicks; omega),
          List.getElem?_set_ne (by unfold fkhTicks; omega)]
      refine ⟨by rw [List.getElem?_set_ne (by decide)]; exact hconf.1, fun k hk => ?_⟩
      rw [hsz_t] at hk; obtain ⟨i, hi, heq⟩ := hconf.2 k hk
      refine ⟨i, by rw [List.getElem?_set_ne (by decide)]; exact hi, ?_⟩
      rw [hmv_eq, hlit_t k, List.getElem?_set_ne (by unfold fkhTicks; omega)]; exact heq
    · refine wp_join0 (fun m' => ∃ scrb, FidPropKeep scr0 mv.toNat scrb ∧
          (DefK6Inv scr0 → PropWatchSem scr0 scrb mv nc flit cid next) ∧
          scrb[4196]? = scr_in[4196]? ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) m')
        (fun _ mb ⟨scrb, hkb, hsemb, h4196b, hmb⟩ => by
          rw [Blocks.get_here]; exact hstep ticks scrb mb hkb hsemb h4196b hmb)
        (fun _ hJs => ?_)
      refine scr_jnz_eq_imm (fun hbvv0 => ?_)
        (fun _ => head_wp_jump rfl rfl (hJs m ⟨scra, hka, hsem_keep, h4196a, hma⟩))
      refine fidProp_call_assign hAssign hmv_eq hFr hma hka
        fun scrb mb hkb hfr hsem_a h4196_b hmb => ?_
      refine head_wp_jump rfl rfl (hJs mb ⟨scrb, hkb, fun hinv0 => ?_, h4196_b.trans h4196a, hmb⟩)
      have hsem0 := hsema hinv0
      have hpre := propWatchSem_bin_assign_pre hmva hnc_le (hnva ▸ hflit) hcid
        (by rw [← scr_getElem_getD hi21]; exact hbin)
        (by rw [← scr_getElem_getD hi21]) (hnva ▸ hblit)
        (by rw [← scr_getElem_getD hi9]; exact hbvv0) hsem0
      have ⟨hinvb, hvals_nz⟩ := hsem_a hpre
      have hsem_b := propWatchSem_assign_step hmva (hnva ▸ hflit) hsem0 hfr hinvb hvals_nz
      have hnext_b : next = scrb[4224 + 13 * mv.toNat + cid.toNat]?.getD 0#32 := by
        have h1 := hfr.2.2.2.2.2.2.1 (4224 + 13 * mv.toNat + cid.toNat) (by rw [hla]; omega)
        rw [hmva] at h1; rw [h1 (by omega) (by omega)]; exact hnext_gd
      exact propWatchSem_step_keep (fidPropKeep_mv hmv_eq hkb) hmv_hi hnc_le hcid hnext_b hsem_b
  · have hc4 : (cid >>> (1 : Nat)).toNat < 4 * mv.toNat := Nat.lt_of_lt_of_le hc_id hnc_le
    have hi29 := scr_reg_lt 29 4 hc4 hbgea
    have hi33 := scr_reg_lt 33 4 hc4 hbgea
    refine scr_off_load_wp (scr_off_k_add_lt 29 hi29 hcapa) hi29 hma ?_
    let off := scra[4224 + 29 * mv.toNat + (cid >>> (1 : Nat)).toNat]'hi29
    refine scr_off_load_wp (scr_off_k_add_lt 33 hi33 hcapa) hi33 hma ?_
    refine head_wp_and (va := scra[4224 + 33 * mv.toNat + (cid >>> (1 : Nat)).toNat]'hi33)
      (vb := 65535#32) rfl rfl ?_; dsimp only
    let sz := scra[4224 + 33 * mv.toNat + (cid >>> (1 : Nat)).toNat]'hi33 &&& 65535#32
    refine scr_jnz_ult_imm (fun _ => hstep ticks scra m hka hsem_keep h4196a hma) (fun hsz_ge => ?_)
    change 2 ≤ sz.toNat at hsz_ge
    refine head_wp_add (va := off) (vb := sz) rfl rfl ?_; dsimp only
    refine scr_jnz_ugt (fun _ => hstep ticks scra m hka hsem_keep h4196a hma) (fun _ => ?_)
    have hcl := hka.buf.2.2.2.2.2.2 (cid >>> (1 : Nat)).toNat (by
      have h1 := hka.nc_le; rw [hnc_eq] at h1; omega)
    have hk_ac : scra[fkhAcap]?.getD 0#32 = acap := by rw [hka.acap, hac_eq]
    dsimp only at hcl
    rw [hmva, hk_ac, ← scr_getElem_getD hi29, ← scr_getElem_getD hi33] at hcl
    have hos_le : off.toNat + sz.toNat ≤ acap.toNat := hcl.1
    have hsz_le : sz.toNat ≤ 65535 := scr_bv32_and_ffff_le _
    have hi_a0 : 4224 + 47 * mv.toNat + off.toNat < scra.length := by rw [hla]; omega
    have hi_a1 : 4224 + 47 * mv.toNat + off.toNat + 1 < scra.length := by rw [hla]; omega
    refine scr_off_load_wp (scr_off_k_add_lt 47 hi_a0 hcapa) hi_a0 hma ?_
    refine head_wp_add (va := 4224 + 47 * mv) (vb := off) rfl rfl ?_; dsimp only
    refine head_wp_add rfl rfl <|
      scr_ptr_wp (by
        dsimp only [Arg.val]
        exact scr_off_k_add2 (mv := mv) (a := off) (b := 1#32) 47
          (by change 4224 + 47 * mv.toNat + off.toNat + 1 < 2 ^ 32; omega)) <|
      scr_load_at_wp hi_a1 hma ?_
    refine head_wp_xor rfl rfl <| head_wp_xor rfl rfl ?_; dsimp only
    let l0 := scra[4224 + 47 * mv.toNat + off.toNat]'hi_a0
    let l1 := scra[4224 + 47 * mv.toNat + off.toNat + 1]'hi_a1
    let other := l0 ^^^ l1 ^^^ flit
    have hoth_eq : other =
        BitVec.ofNat 32 (dk6Lit scra (cid.toNat / 2) 0) ^^^
        BitVec.ofNat 32 (dk6Lit scra (cid.toNat / 2) 1) ^^^ flit := by
      have hoff_d : dk6Off scra (cid.toNat / 2) = off.toNat := by
        dsimp only [dk6Off]; rw [hmva, ← scr_bv32_lshr1_nat cid, ← scr_getElem_getD hi29]
      have hl0_d : BitVec.ofNat 32 (dk6Lit scra (cid.toNat / 2) 0) = l0 := by
        dsimp only [dk6Lit]; rw [hmva, hoff_d, Nat.add_zero, ← scr_getElem_getD hi_a0]
        exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l0.isLt])
      have hl1_d : BitVec.ofNat 32 (dk6Lit scra (cid.toNat / 2) 1) = l1 := by
        dsimp only [dk6Lit]; rw [hmva, hoff_d, ← scr_getElem_getD hi_a1]
        exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l1.isLt])
      rw [hl0_d, hl1_d]
    refine head_wp_shl_imm (va := nv) (c := 1) rfl rfl ?_; dsimp only
    refine scr_jnz_uge (fun _ => hstep ticks scra m hka hsem_keep h4196a hma) (fun hoth_sh => ?_)
    have hother_lt : other.toNat < 2 * nv.toNat := by
      rw [scr_bv32_shl1_nat (by omega)] at hoth_sh; exact hoth_sh
    have hi9o := scr_reg_lt 9 2 (Nat.lt_of_lt_of_le hother_lt (Nat.mul_le_mul_left 2 hnv_le)) hbgea
    refine head_wp_add (va := ticks) (vb := 1#64) rfl rfl ?_; dsimp only
    refine scr_off_load_wp (scr_off_k_add_lt 9 hi9o hcapa) hi9o hma ?_
    refine scr_jnz_eq_imm (fun _ => ?_) (fun _ => ?_)
    · refine scr_off_store_wp (scr_off_k_add_lt 21 hi21 hcapa) hi21 hma fun m' hm' => ?_
      refine hstep (ticks + 1#64) _ m'
        (fidPropKeep_set_noncl hmv_eq hka (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        (fun hinv0 =>
          propWatchSem_step_keep
            (fidPropKeep_mv hmv_eq
              (fidPropKeep_set_noncl hmv_eq hka (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
            hmv_hi hnc_le hcid (by rw [List.getElem?_set_ne (by omega)]; exact hnext_gd)
            (propWatchSem_wblit_ok hmva hmv_hi hnc_le (hnva ▸ hflit) hcid
              (hnva ▸ hother_lt) (hsema hinv0)))
        (by rw [List.getElem?_set_ne (by omega)]; exact h4196a) hm'
    · exact fidProp_repl_wp Γ Fr h hp R Q X scr0 scra mv4 flit cid prev next (wsteps + 1#32)
        other off sz (cid >>> (1 : Nat)) (ticks + 1#64) (props + 1#64) L2 m
        hTicks hAssign hFr hok h4214 hmv_lo hmv_hi hnv_le hnc_le hlen_scr hbge hcap_lt hmv4
        hflit hcid rfl hnext_gd
        (by rw [← scr_bv32_lshr1_nat cid]; exact scr_getElem_getD hi29)
        (by rw [← scr_bv32_lshr1_nat cid]; dsimp only [sz]; rw [← scr_getElem_getD hi33])
        hoth_eq hother_lt hsz_ge hsz_le hos_le hka hsema hma
        (fun scrb prev' mb hkb hsemb h4196b hmb =>
          head_wp_jump rfl rfl (hL2 (8 * mv.toNat - (wsteps + 1#32).toNat)
            (ticks + 1#64, props + 1#64, prev', next, wsteps + 1#32, ()) mb (by omega)
            ⟨scrb, hkb, hsemb, h4196b.trans h4196a, by omega, rfl, hmb⟩))
        (hQret (cid >>> (1 : Nat)))

end LeanQbe.T.Examples.Kissat.Proofs.Definition
