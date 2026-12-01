/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1AnalyzeHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1PropHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Helpers for `kissat_def_kitten_analyze` — Part 2 (`Proofs.Definition.Fa1AnalyzePost`)

Provides `fidAnaPostResExpr` and `fidAna_post_res_wp` over `(Eq (h.At hp) ⋆ array scr ⋆ R)` with
`framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

@[expose] public def fidAnaPostResExpr (pScr cHdr : BitVec 64)
    (mv nv uip : BitVec 32) : Expr Val Cont [Ty.bool] :=
  let o_mv4 : BitVec 32 := mv <<< 2
  let o_mv2 : BitVec 32 := mv <<< 1
  let o_seen : BitVec 32 := 4224 + 6 * mv
  let o_bump : BitVec 32 := 4224 + 7 * mv
  let o_kl : BitVec 32 := 4224 + 8 * mv
  fidScrImmPtr pScr 4208 fun p_55 => Expr.load i32 (Arg.var p_55) fun ld_5 =>
  Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p_56 =>
   Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p_57 =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                args := (Arg.var p_57.fst, Arg.var p_56.fst, ()) } fun p_58 =>
    Expr.jnz (Arg.var p_58.fst)
     (fidScrOffPtr pScr o_bump p_57.fst fun p => Expr.load i32 (Arg.var p) fun ld_6 =>
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
       Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                   args := (Arg.var p_57.fst, Arg.imm 1, ()) } fun p =>
       Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                  args := (Arg.var ld_6, Arg.var nv, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
       (fidScrOffPtr pScr o_seen ld_6 fun p =>
        fidScrOffPtr pScr o_seen ld_6 fun p_62 => Expr.load i32 (Arg.var p_62) fun ld =>
        Expr.let_ { sig := [i32], code := OpCode.not i32, args := (Arg.imm 2, ()) } fun p_63 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                    args := (Arg.var ld, Arg.var p_63.fst, ()) } fun p_64 =>
        Expr.store (Arg.var p_64.fst) (Arg.var p) (Expr.jump Js.fst ()))
       (Expr.jump Js.fst ()))
     (fidScrImmPtr pScr 4210 fun p_61 => Expr.load i32 (Arg.var p_61) fun ld_6 =>
      fidScrImmPtr pScr 4209 fun p_64 => Expr.load i32 (Arg.var p_64) fun ld_7 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                  args := (Arg.var uip, Arg.imm 4294967295, ()) } fun p_65 =>
      Expr.jnz (Arg.var p_65.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
       (Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                    args := (Arg.var nv, Arg.imm 1, ()) } fun p_66 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool (by decide),
                    args := (Arg.var uip, Arg.var p_66.fst, ()) } fun p_67 =>
        Expr.jnz (Arg.var p_67.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
         (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                      args := (Arg.var ld_6, Arg.var o_mv2, ()) } fun p_68 =>
          Expr.jnz (Arg.var p_68.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
           (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                        args := (Arg.var ld_7, Arg.imm 0, ()) } fun p_69 =>
            Expr.jnz (Arg.var p_69.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
             (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                          args := (Arg.var ld_7, Arg.var mv, ()) } fun p_70 =>
              Expr.jnz (Arg.var p_70.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
               (fidScrPtr pScr o_kl fun p_73 =>
                Expr.store (t := i32) (Arg.var uip) (Arg.var p_73)
                 (Expr.group (sig := [[i32, i32, i32]]) (fun Js => Blocks.cons (fun p_74 =>
                   Expr.let_ { sig := [i32, i32],
                               code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                               args := (Arg.var p_74.snd.snd.fst, Arg.var ld_7, ()) } fun p_75 =>
                   Expr.jnz (Arg.var p_75.fst)
                    (fidScrOffPtr pScr o_kl p_74.snd.snd.fst fun p =>
                     Expr.load i32 (Arg.var p) fun ld_8 =>
                     Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                                 args := (Arg.var ld_8, Arg.imm 1, ()) } fun p =>
                     Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun p =>
                      Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                  args := (Arg.var p_74.snd.snd.fst, Arg.imm 1, ()) } fun p_76 =>
                      Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p_76.fst, ()))
                      Blocks.nil) fun Js =>
                     Expr.let_ { sig := [i32, i32],
                                 code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                                 args := (Arg.var p.fst, Arg.var nv, ()) } fun p_76 =>
                     Expr.jnz (Arg.var p_76.fst)
                      (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                   args := (Arg.imm 4224, Arg.var p.fst, ()) } fun p =>
                       fidScrPtr pScr p.fst fun p => Expr.load i32 (Arg.var p) fun ld =>
                       Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun p =>
                        Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil)
                        fun Js =>
                       Expr.let_ { sig := [i32, i32],
                                   code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                                   args := (Arg.var ld, Arg.var p_74.fst, ()) } fun p =>
                       Expr.jnz (Arg.var p.fst)
                        (Expr.jump Js.fst (Arg.var ld, Arg.var p_74.snd.snd.fst, ()))
                        (Expr.jump Js.fst (Arg.var p_74.fst, Arg.var p_74.snd.fst, ())))
                      (Expr.jump Js.fst (Arg.var p_74.fst, Arg.var p_74.snd.fst, ())))
                    (Expr.group (sig := [[]]) (fun Js => Blocks.cons (fun _ =>
                      Expr.call (as := [i64, i32]) (bs := []) "kissat_def_kitten_backtrack"
                       (Arg.var cHdr, Arg.var p_74.fst, PUnit.unit) fun _ =>
                      Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p_78 =>
                       Expr.let_ { sig := [i32, i32],
                                   code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                                   args := (Arg.var p_78.fst, Arg.var p_56.fst, ()) } fun p_79 =>
                       Expr.jnz (Arg.var p_79.fst)
                        (fidScrOffPtr pScr o_bump p_78.fst fun p_83 =>
                         Expr.load i32 (Arg.var p_83) fun ld =>
                         Expr.call (as := [i64, i32]) (bs := []) "kissat_def_kitten_mtf"
                          (Arg.var cHdr, Arg.var ld, PUnit.unit) fun _ =>
                         Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                     args := (Arg.var p_78.fst, Arg.imm 1, ()) } fun p =>
                         Expr.jump Js.fst (Arg.var p.fst, ()))
                        (fidScrImmPtr pScr 4193 fun p_82 =>
                         Expr.load i32 (Arg.var p_82) fun ld_8 =>
                         fidScrImmPtr pScr 4206 fun p_85 =>
                         Expr.load i32 (Arg.var p_85) fun ld_9 =>
                         Expr.let_ { sig := [i32, i32],
                                     code := OpCode.cmp CmpOp.uge i32 Ty.bool (by decide),
                                     args := (Arg.var ld_8, Arg.var o_mv4, ()) } fun p_86 =>
                         Expr.jnz (Arg.var p_86.fst)
                          (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
                          (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                       args := (Arg.var ld_9, Arg.var ld_7, ()) } fun p_87 =>
                           Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                       args := (Arg.var p_87.fst, Arg.var ld_6, ()) } fun p_88 =>
                           fidScrImmPtr pScr 4207 fun p_91 =>
                           Expr.load i32 (Arg.var p_91) fun ld_10 =>
                           Expr.let_ { sig := [i32, i32],
                                       code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                                       args := (Arg.var p_88.fst, Arg.var ld_10, ()) } fun p_92 =>
                           Expr.jnz (Arg.var p_92.fst)
                            (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
                            (fidAnaCommitExpr pScr cHdr mv ld_6 ld_7 ld_8 ld_9 uip)))) Blocks.nil)
                       fun Js => Expr.jump Js.fst (Arg.imm 0, ())) Blocks.nil) fun Js =>
                     Expr.let_ { sig := [i32, i32],
                                 code := OpCode.cmp CmpOp.uge i32 Ty.bool (by decide),
                                 args := (Arg.var ld_7, Arg.imm 2, ()) } fun p =>
                     Expr.jnz (Arg.var p.fst)
                      (Expr.let_ { sig := [i32, i32],
                                   code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                                   args := (Arg.var p_74.snd.fst, Arg.imm 1, ()) } fun p =>
                       Expr.jnz (Arg.var p.fst)
                        (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                     args := (Arg.var o_kl, Arg.imm 1, ()) } fun p =>
                         fidScrPtr pScr p.fst fun p => Expr.load i32 (Arg.var p) fun ld_8 =>
                         Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                     args := (Arg.var o_kl, Arg.imm 1, ()) } fun p =>
                         fidScrPtr pScr p.fst fun p =>
                         fidScrOffPtr pScr o_kl p_74.snd.fst fun p_79 =>
                         Expr.load i32 (Arg.var p_79) fun ld_9 =>
                         Expr.store (Arg.var ld_9) (Arg.var p)
                          (fidScrOffPtr pScr o_kl p_74.snd.fst fun p =>
                           Expr.store (Arg.var ld_8) (Arg.var p) (Expr.jump Js.fst ())))
                        (Expr.jump Js.fst ()))
                      (Expr.jump Js.fst ()))) Blocks.nil) fun Js =>
                 Expr.jump Js.fst (Arg.imm 0, Arg.imm 1, Arg.imm 1, ())))))))))
    Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ())) Blocks.nil) fun Js =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
              args := (Arg.var ld_5, Arg.var mv, ()) } fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.var mv, ()))
    (Expr.jump Js.fst (Arg.var ld_5, ()))

public theorem fidAna_post_res_wp (Γ : Env) (Fr : Fa1Frame) (h : FullHdr) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [Ty.bool]) (X : XPost) (scr0 scr_in : List (BitVec 32))
    (nv uip : BitVec 32) (m_in : Mem 64)
    (hBt : Γ.Has "kissat_def_kitten_backtrack" (fa1KittenBacktrackSpecWith Fr))
    (hMtf : Γ.Has "kissat_def_kitten_mtf" (defKittenMtfSpecWith Fr))
    (hWatch : Γ.Has "kissat_def_kitten_watch" (defKittenWatchSpecWith Fr))
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0) (h4214 : 4214 < scr0.length) :
    let mv := scr0[4214]'h4214
    nv.toNat ≤ mv.toNat → FidAnaInv scr0 mv.toNat scr_in →
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in →
    (∀ (ok : Bool) (scrb : List (BitVec 32)) (mb : Mem 64),
      FidK6BufOk scrb → FidAnaPost scr0 mv.toNat scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → Q (ok, ()) mb) →
    wp Γ Q X (fidAnaPostResExpr h.scratch_buf hp mv nv uip) m_in := by
  intro mv hnv_le hkin hm_in hQret
  have hmv_eq : scr0[4214]?.getD 0#32 = mv := by
    rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  have hmv_lo : 256 ≤ mv.toNat := by
    have := fidK6BufOk_mv_lo hok; unfold fkhMaxV at this; rwa [hmv_eq] at this
  have hmv_hi : mv.toNat ≤ 8192 := by
    have := fidK6BufOk_mv_hi hok; unfold fkhMaxV at this; rwa [hmv_eq] at this
  have hcap_lt : scr0.length < 2 ^ 30 := fidK6BufOk_len_lt hok
  have hbge : 4224 + 45 * mv.toNat ≤ scr0.length := by
    have := fidK6BufOk_fit hok; unfold fkhMaxV at this; rw [hmv_eq] at this; omega
  have hlin : scr_in.length = scr0.length := hkin.1
  have h4208_lt : 4208 < scr_in.length := by omega
  dsimp only [fidAnaPostResExpr, fidScrPtr, fidScrOffPtr, fidScrImmPtr]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state1 (fun x : Val i32 => x)
        (fun nana m => nana.toNat ≤ mv.toNat ∧ m = m_in) ?_ ?_
      · rintro J nana m ⟨hnana_le, rfl⟩
        refine wp_loop_group (ts := [i32])
          (fun rem (j, ()) ma => ∃ scra : List (BitVec 32), FidAnaInv scr0 mv.toNat scra ∧
            j.toNat ≤ nana.toNat ∧ rem = nana.toNat - j.toNat ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) ma)
          ?_ (fun L1 hL1 => by
            sym =>
              fsteps
              ftactic =>
                exact hL1 nana.toNat (0#32, ()) m ⟨scr_in, hkin, by simp, rfl, hm_in⟩)
        rintro L1 rem1 ⟨j, ⟨⟩⟩ ma hL1 ⟨scra, hka, hj_le, hrem1, hma⟩
        subst hrem1
        have hla : scra.length = scr0.length := hka.1
        obtain ⟨hpost_a, hbuf_a⟩ := fidAnaInv_to_post_ok hok h4214 hmv_eq hmv_hi hka
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj_lt : j.toNat < nana.toNat := by assumption
              have hj1 : (j + 1#32).toNat = j.toNat + 1 := fa1_bv32_add1 (by omega)
              have hbp_n : (4224#32 + 7#32 * mv + j).toNat = 4224 + 7 * mv.toNat + j.toNat :=
                fa1_k6_off_add mv j (k := 7) hmv_hi (by decide) (by omega)
              have hbp_lt : (4224#32 + 7#32 * mv + j).toNat < scra.length := by
                rw [hla, hbp_n]; omega
              let v := scra[(4224#32 + 7#32 * mv + j).toNat]'hbp_lt
              let invJ2 : Mem 64 → Prop := fun mb => ∃ scrb : List (BitVec 32),
                FidAnaInv scr0 mv.toNat scrb ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb
              refine wp_join0 invJ2
                (fun _ mb ⟨scrb, hkb, hmb⟩ => by
                  sym =>
                    fsteps
                    ftactic =>
                      exact hL1 (nana.toNat - (j + 1#32).toNat) (j + 1#32, ()) mb
                        (by omega) ⟨scrb, hkb, by omega, rfl, hmb⟩)
                ?_
              intro J2 hJ2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hbp_mod : (4224 + 7 % 2 ^ 32 * mv.toNat + j.toNat) % 2 ^ 32 =
                        (4224#32 + 7#32 * mv + j).toNat := by
                      show (4224 + 7 * mv.toNat + j.toNat) % 2 ^ 32 = _
                      rw [hbp_n]; apply Nat.mod_eq_of_lt; omega
                    have hbp_get : scra[(4224 + 7 % 2 ^ 32 * mv.toNat + j.toNat) % 2 ^ 32]'(by
                        rw [hbp_mod]; exact hbp_lt) = v := by
                      rw [← Option.some_inj,
                        ← List.getElem?_eq_getElem (by rw [hbp_mod]; exact hbp_lt),
                        hbp_mod, List.getElem?_eq_getElem hbp_lt]
                    have hv_lt : v.toNat < nv.toNat := by
                      have hhc : (scra[(4224 + 7 % 2 ^ 32 * mv.toNat + j.toNat) % 2 ^ 32]'(by
                          rw [hbp_mod]; exact hbp_lt)).toNat < nv.toNat := by assumption
                      rwa [hbp_get] at hhc
                    have hsn_n : (4224#32 + 6#32 * mv + v).toNat =
                        4224 + 6 * mv.toNat + v.toNat :=
                      fa1_k6_off_add mv v (k := 6) hmv_hi (by decide) (by omega)
                    have hsn_lt : (4224#32 + 6#32 * mv + v).toNat < scra.length := by
                      rw [hla, hsn_n]; omega
                    sym =>
                      fsteps
                      ftactic =>
                        refine ⟨_, ?_, by framecalc⟩
                        exact fidAnaInv_eq_set (by assumption)
                          (Or.inr (Or.inr (Or.inl ⟨by rw [hsn_n]; omega,
                            by rw [hsn_n]; omega⟩))) hka
                · ftactic => exact ⟨scra, hka, hma⟩
          · ftactic => exact hQret false scra ma hbuf_a hpost_a hma
          · ftactic => exact hQret false scra ma hbuf_a hpost_a hma
          · ftactic => exact hQret false scra ma hbuf_a hpost_a hma
          · ftactic => exact hQret false scra ma hbuf_a hpost_a hma
          · ftactic => exact hQret false scra ma hbuf_a hpost_a hma
          · ftactic =>
              have h4210_lt : 4210 < scra.length := by omega
              have h4209_lt : 4209 < scra.length := by omega
              let nres := scra[4210]'h4210_lt
              let nkl := scra[4209]'h4209_lt
              have hnres_hi : nres.toNat ≤ 2 * mv.toNat := by
                have hnot : ¬ (mv <<< 1#32).toNat < (scra[16840 / 4]'h4210_lt).toNat := by
                  assumption
                change ¬ (mv <<< 1#32).toNat < nres.toNat at hnot
                rw [fa1_bv32_shl1 (x := mv) (by omega)] at hnot; omega
              have hnkl_lo : 1 ≤ nkl.toNat := by
                have hc' : scra[16836 / 4]'h4209_lt ≠ 0#32 := by assumption
                change nkl ≠ 0#32 at hc'
                exact Nat.pos_of_ne_zero
                  (fun h0 => hc' (BitVec.eq_of_toNat_eq (by simpa using h0)))
              have hnkl_hi : nkl.toNat ≤ mv.toNat := by
                have hnot : ¬ mv.toNat < (scra[16836 / 4]'h4209_lt).toNat := by assumption
                change ¬ mv.toNat < nkl.toNat at hnot
                omega
              have hkl0_n : (4224#32 + 8#32 * mv).toNat = 4224 + 8 * mv.toNat := by
                have h1 := fa1_k6_off_add mv 0#32 (k := 8) hmv_hi (by decide) (by decide)
                simp only [BitVec.add_zero, BitVec.toNat_ofNat] at h1; exact h1
              have hkl0_lt : (4224#32 + 8#32 * mv).toNat < scra.length := by
                rw [hla, hkl0_n]; omega
              let scrb0 := scra.set (4224#32 + 8#32 * mv).toNat uip
              have hkb : FidAnaInv scr0 mv.toNat scrb0 :=
                fidAnaInv_eq_set rfl (Or.inr (Or.inr (Or.inl ⟨by rw [hkl0_n]; omega,
                  by rw [hkl0_n]; omega⟩))) hka
              have hm_b0 : ∀ (x : List (BitVec 32)) (mx : Mem 64),
                  x = scrb0 → (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf x ⋆ R) mx →
                  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb0 ⋆ R) mx := by
                intro x mx rfl hmx; exact hmx
              refine wp_loop_group (ts := [i32, i32, i32])
                (fun rem (_, wi, r_j, ()) mb =>
                  1 ≤ r_j.toNat ∧ r_j.toNat ≤ nkl.toNat ∧ 1 ≤ wi.toNat ∧
                  (2 ≤ nkl.toNat → wi.toNat < nkl.toNat) ∧ rem = nkl.toNat - r_j.toNat ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb0 ⋆ R) mb)
                ?_ (fun L2 hL2 => by
                  sym =>
                    fsteps
                    ftactic =>
                      exact hL2 (nkl.toNat - 1) (0#32, 1#32, 1#32, ()) _
                        ⟨by simp, hnkl_lo, by simp, fun _ => by change 1 < nkl.toNat; omega,
                         by simp, hm_b0 _ _ (by subst_vars; rfl) (by framecalc)⟩)
              rintro L2 rem2 ⟨jlvl, wi, r_j, ⟨⟩⟩ mb hL2
                ⟨hr_lo, hr_le, hwi_lo, hwi_hi, hrem2, hmb⟩
              subst hrem2
              sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hr_lt : r_j.toNat < nkl.toNat := by assumption
                          have hr1 : (r_j + 1#32).toNat = r_j.toNat + 1 := fa1_bv32_add1 (by omega)
                          have hklr_n : (4224#32 + 8#32 * mv + r_j).toNat =
                              4224 + 8 * mv.toNat + r_j.toNat :=
                            fa1_k6_off_add mv r_j (k := 8) hmv_hi (by decide) (by omega)
                          have hklr_lt : (4224#32 + 8#32 * mv + r_j).toNat < scrb0.length := by
                            simp only [scrb0, List.length_set, hla, hklr_n]; omega
                          let lit := scrb0[(4224#32 + 8#32 * mv + r_j).toNat]'hklr_lt
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_state_pure (ts := [i32, i32])
                                (fun st : BitVec 32 × BitVec 32 => (st.1, st.2, ()))
                                (fun st => 1 ≤ st.2.toNat ∧
                                  (2 ≤ nkl.toNat → st.2.toNat < nkl.toNat))
                                ?_ ?_
                              · rintro _ ⟨jlvl', wi'⟩ ⟨hwi'_lo, hwi'_hi⟩
                                sym =>
                                  fsteps
                                  ftactic =>
                                    exact hL2 (nkl.toNat - (r_j + 1#32).toNat)
                                      (jlvl', wi', r_j + 1#32, ()) mb (by omega)
                                      ⟨by omega, by omega, hwi'_lo, hwi'_hi, rfl, hmb⟩
                              · intro J3 hJ3
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hklr_mod : (4224 + 8 % 2 ^ 32 * mv.toNat +
                                          r_j.toNat) % 2 ^ 32 =
                                          (4224#32 + 8#32 * mv + r_j).toNat := by
                                        show (4224 + 8 * mv.toNat + r_j.toNat) % 2 ^ 32 = _
                                        rw [hklr_n]; apply Nat.mod_eq_of_lt; omega
                                      have hklr_get : scrb0[(4224 + 8 % 2 ^ 32 * mv.toNat +
                                          r_j.toNat) % 2 ^ 32]'(by rw [hklr_mod]; exact hklr_lt) =
                                          lit := by
                                        rw [← Option.some_inj,
                                          ← List.getElem?_eq_getElem
                                            (by rw [hklr_mod]; exact hklr_lt),
                                          hklr_mod, List.getElem?_eq_getElem hklr_lt]
                                      have hv_lt : (lit >>> 1#32).toNat < nv.toNat := by
                                        have hhc : (scrb0[(4224 + 8 % 2 ^ 32 * mv.toNat +
                                            r_j.toNat) % 2 ^ 32]'(by
                                              rw [hklr_mod]; exact hklr_lt) >>>
                                            1#32).toNat < nv.toNat := by assumption
                                        rwa [hklr_get] at hhc
                                      have h4v_n : (4224#32 + (lit >>> 1#32)).toNat =
                                          4224 + (lit >>> 1#32).toNat := by
                                        have h1 := fa1_k6_off_add mv (lit >>> 1#32) (k := 0)
                                          hmv_hi (by decide) (by omega)
                                        rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.zero_mul,
                                          BitVec.add_zero, Nat.zero_mul, Nat.add_zero] at h1
                                        exact h1
                                      have h4v_lt : (4224#32 + (lit >>> 1#32)).toNat <
                                          scrb0.length := by
                                        simp only [scrb0, List.length_set, hla, h4v_n]; omega
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine wp_join_state_pure (ts := [i32, i32])
                                            (fun st : BitVec 32 × BitVec 32 => (st.1, st.2, ()))
                                            (fun st => 1 ≤ st.2.toNat ∧
                                              (2 ≤ nkl.toNat → st.2.toNat < nkl.toNat))
                                            ?_ ?_
                                          · rintro _ ⟨jlvl', wi'⟩ hst'
                                            sym =>
                                              fsteps
                                              ftactic => exact hJ3 (jlvl', wi') hst'
                                          · intro J4 hJ4
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  exact hJ4 (_, r_j) ⟨hr_lo, fun _ => hr_lt⟩
                                              · ftactic => exact hJ4 (jlvl, wi) ⟨hwi_lo, hwi_hi⟩
                                  · ftactic => exact hJ3 (jlvl, wi) ⟨hwi_lo, hwi_hi⟩
                      · ftactic =>
                          let invBt : Mem 64 → Prop := fun mc => ∃ scrc : List (BitVec 32),
                            FidAnaInv scr0 mv.toNat scrc ∧
                            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrc ⋆ R) mc
                          refine wp_join0 invBt ?_ ?_
                          · rintro _ mc ⟨scrc, hkc, hmc⟩
                            refine fidAna_call_backtrack hBt hFr hok h4214 hmv_eq hmv_hi hmc hkc ?_
                            intro scrd md hkd hmd
                            refine wp_loop_group (ts := [i32])
                              (fun rem (i, ()) me => ∃ scre : List (BitVec 32),
                                FidAnaInv scr0 mv.toNat scre ∧ i.toNat ≤ nana.toNat ∧
                                rem = nana.toNat - i.toNat ∧
                                (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scre ⋆ R) me)
                              ?_ (fun L3 hL3 => by
                                sym =>
                                  fsteps
                                  ftactic =>
                                    exact hL3 nana.toNat (0#32, ()) md
                                      ⟨scrd, hkd, by simp, rfl, hmd⟩)
                            rintro L3 rem3 ⟨i, ⟨⟩⟩ me hL3 ⟨scre, hke, hi_le, hrem3, hme⟩
                            subst hrem3
                            have hle : scre.length = scr0.length := hke.1
                            obtain ⟨hpost_e, hbuf_e⟩ :=
                              fidAnaInv_to_post_ok hok h4214 hmv_eq hmv_hi hke
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hi_lt : i.toNat < nana.toNat := by assumption
                                  have hi1 : (i + 1#32).toNat = i.toNat + 1 :=
                                    fa1_bv32_add1 (by omega)
                                  refine fidAna_call_mtf hMtf hFr hok h4214 hmv_eq hmv_hi
                                    (by framecalc) hke ?_
                                  intro scrf mf hkf hmf
                                  sym =>
                                    fsteps
                                    ftactic =>
                                      exact hL3 (nana.toNat - (i + 1#32).toNat) (i + 1#32, ())
                                        mf (by omega) ⟨scrf, hkf, by omega, rfl, hmf⟩
                              · ftactic => exact hQret false scre me hbuf_e hpost_e hme
                              · ftactic => exact hQret false scre me hbuf_e hpost_e hme
                              · ftactic =>
                                  have h4193_lt : 4193 < scre.length := by omega
                                  have h4206_lt : 4206 < scre.length := by omega
                                  have h4207_lt : 4207 < scre.length := by omega
                                  let nc := scre[4193]'h4193_lt
                                  let alen := scre[4206]'h4206_lt
                                  let acap := scre[4207]'h4207_lt
                                  have hnc_lt : nc.toNat < 4 * mv.toNat := by
                                    have hhc : ¬ (mv <<< 2#32).toNat ≤
                                        (scre[16772 / 4]'h4193_lt).toNat := by assumption
                                    change ¬ (mv <<< 2#32).toNat ≤ nc.toNat at hhc
                                    rw [fa1_bv32_shl2 (x := mv) (by omega)] at hhc; omega
                                  have h4206_e : alen = scre[fkhAlen]?.getD 0#32 := by
                                    unfold fkhAlen
                                    simp only [alen, List.getElem?_eq_getElem h4206_lt,
                                      Option.getD_some]
                                  have h4207_e : acap = scre[fkhAcap]?.getD 0#32 := by
                                    unfold fkhAcap
                                    simp only [acap, List.getElem?_eq_getElem h4207_lt,
                                      Option.getD_some]
                                  have halen_acap : alen.toNat ≤ acap.toNat := by
                                    have := fidK6BufOk_alen_le hbuf_e
                                    rwa [← h4206_e, ← h4207_e] at this
                                  have hacap_lt :
                                      acap.toNat + 4224 + 45 * mv.toNat ≤ scr0.length := by
                                    have h1 := fidK6BufOk_fit hok; unfold fkhMaxV fkhAcap at h1
                                    rw [hmv_eq, ← hke.2.2.2.1 4207 (by omega) (by omega)] at h1
                                    rw [show scre[4207]?.getD 0#32 = acap from by
                                      rw [List.getElem?_eq_getElem h4207_lt,
                                        Option.getD_some]] at h1
                                    omega
                                  have hal_sum : ((alen + nkl) + nres).toNat =
                                      alen.toNat + nkl.toNat + nres.toNat := by
                                    rw [BitVec.toNat_add, BitVec.toNat_add]
                                    have hs1 : alen.toNat + nkl.toNat < 2 ^ 32 := by omega
                                    rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt (by omega)]
                                  have halen_le :
                                      alen.toNat + nkl.toNat + nres.toNat ≤ acap.toNat := by
                                    have hnot : ¬ (scre[16828 / 4]'h4207_lt).toNat <
                                        ((scre[16824 / 4]'h4206_lt).toNat +
                                          (scra[16836 / 4]'h4209_lt).toNat +
                                          (scra[16840 / 4]'h4210_lt).toNat) % 2 ^ 32 := by
                                      assumption
                                    change ¬ acap.toNat <
                                      (alen.toNat + nkl.toNat + nres.toNat) % 2 ^ 32 at hnot
                                    have hal_sum' :
                                        (alen.toNat + nkl.toNat + nres.toNat) % 2 ^ 32 =
                                          alen.toNat + nkl.toNat + nres.toNat :=
                                      Nat.mod_eq_of_lt (by omega)
                                    rw [hal_sum'] at hnot; omega
                                  have hnc_eq : scr0[4193]? = some nc := by
                                    rw [← hke.2.1 4193 (by omega)]
                                    exact List.getElem?_eq_getElem h4193_lt
                                  have hac_eq : scr0[4207]? = some acap := by
                                    rw [← hke.2.2.2.1 4207 (by omega) (by omega)]
                                    exact List.getElem?_eq_getElem h4207_lt
                                  have hac_ge : scr0[4207]'(by
                                      have := fidK6BufOk_fit hok; unfold fkhMaxV at *
                                      omega) = acap :=
                                    Option.some.inj
                                      (by rw [← List.getElem?_eq_getElem, hac_eq])
                                  have hac_eq0 : scr0[4207]? = some (scr0[4207]'(by
                                      have := fidK6BufOk_fit hok; unfold fkhMaxV at *
                                      omega)) := List.getElem?_eq_getElem _
                                  rw [← hac_ge] at hacap_lt halen_le
                                  have hacap_lt' :
                                      4224 + 45 * (scr0[4214]'h4214).toNat +
                                        (scr0[4207]'(by
                                          have := fidK6BufOk_fit hok
                                          unfold fkhMaxV at *; omega)).toNat ≤
                                      scr0.length := by
                                    change 4224 + 45 * mv.toNat + _ ≤ scr0.length; omega
                                  exact fidAna_commit_wp Γ Fr h hp R Q X scr0 scre nres
                                    nkl nc alen uip me hWatch hAssign hFr hok h4214
                                    hmv_lo hmv_hi hacap_lt' hcap_lt hnc_eq hac_eq0
                                    hnc_lt hnkl_lo hnkl_hi hnres_hi halen_le hke hme
                                    hQret
                          · intro J4 hJ4
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have h2_nkl : 2 ≤ nkl.toNat := by assumption
                                  have hwi_lt : wi.toNat < nkl.toNat := hwi_hi h2_nkl
                                  have hl1_n : (4224#32 + 8#32 * mv + 1#32).toNat =
                                      4224 + 8 * mv.toNat + 1 :=
                                    fa1_k6_off_add mv 1#32 (k := 8) hmv_hi (by decide) (by decide)
                                  have hlw_n : (4224#32 + 8#32 * mv + wi).toNat =
                                      4224 + 8 * mv.toNat + wi.toNat :=
                                    fa1_k6_off_add mv wi (k := 8) hmv_hi (by decide) (by omega)
                                  have hl1_lt : (4224#32 + 8#32 * mv + 1#32).toNat <
                                      scrb0.length := by
                                    simp only [scrb0, List.length_set, hla, hl1_n]; omega
                                  have hlw_lt : (4224#32 + 8#32 * mv + wi).toNat <
                                      scrb0.length := by
                                    simp only [scrb0, List.length_set, hla, hlw_n]; omega
                                  have hlw_lt2 : (4224#32 + 8#32 * mv + wi).toNat <
                                      (scrb0.set (4224#32 + 8#32 * mv + 1#32).toNat
                                        (scrb0[(4224#32 + 8#32 * mv + wi).toNat]'hlw_lt)).length :=
                                    by simp only [scrb0, List.length_set, hla, hlw_n]; omega
                                  sym =>
                                    fsteps
                                    ftactic =>
                                      refine ⟨_, ?_, by framecalc⟩
                                      refine fidAnaInv_eq_set (by assumption)
                                        (Or.inr (Or.inr (Or.inl ⟨by rw [hlw_n]; omega,
                                          by rw [hlw_n]; omega⟩))) ?_
                                      exact fidAnaInv_eq_set (by assumption)
                                        (Or.inr (Or.inr (Or.inl ⟨by rw [hl1_n]; omega,
                                          by rw [hl1_n]; omega⟩))) hkb
                              · ftactic => exact ⟨scrb0, hkb, hmb⟩
                              · ftactic => exact ⟨scrb0, hkb, hmb⟩
      · intro J hJ
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨Nat.le_refl _, rfl⟩
          · ftactic =>
              have hc' : (scr_in[4208]'h4208_lt).toNat ≤ mv.toNat := by
                have hnot : ¬ mv.toNat < (scr_in[4208]'h4208_lt).toNat := by assumption
                omega
              exact ⟨hc', rfl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
