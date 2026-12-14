/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_save_core_to_top
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Analyze
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2FailCid
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2SaveCore
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.WnfLemmas
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# FrameCalc WP Proof of `kitten_save_core_to_top` (`Proofs.Kitten.kitten_save_core_to_top`)

Proves `Func.wp Γ kitten_save_core_to_top_body` against `kittenSaveCoreToTopSpec` under
canonical `framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Internal.Sat Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Src.Kitten

/-! ## 1. Main DFS Loop WP Proof -/

@[reducible] private noncomputable def kscDfsLoopExpr (E : KittenSub) (kPtr : BitVec 64)
    (alen sp0 top_end : BitVec 32) (Js_exit : Cont [i32, i32, i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i32, i32]])
    (fun Js_1 =>
      Blocks.cons
        (fun p =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
              args := (Arg.var p.snd.fst, Arg.var alen, ()) } fun p_49 =>
          Expr.jnz (Arg.var p_49.fst)
            (Expr.let_
              { sig := [i32, i32], code := OpCode.sub i32,
                args := (Arg.var p.snd.fst, Arg.imm 1, ()) } fun p_50 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_50.fst, ()) }
              fun p_51 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_51.fst, Arg.imm 4, ()) } fun p_52 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_52.fst, ()) }
              fun p_53 =>
            Expr.load i32 (Arg.var p_53.fst) fun ld =>
            Expr.group (sig := [[i32, i32, i32]])
              (fun _Js_2 =>
                Blocks.cons
                  (fun p_n =>
                    Expr.jump Js_1.fst
                      (Arg.var p_n.fst, Arg.var p_n.snd.fst, Arg.var p_n.snd.snd.fst, ()))
                  Blocks.nil)
              fun Js_2 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                    args := (Arg.var ld, Arg.imm 4294967295, ()) } fun p_54 =>
                Expr.jnz (Arg.var p_54.fst)
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                      args := (Arg.var p_50.fst, Arg.var alen, ()) } fun p_55 =>
                  Expr.jnz (Arg.var p_55.fst)
                    (Expr.jump Js_exit
                      (Arg.var p.fst, Arg.var p_50.fst, Arg.var p.snd.snd.fst, ()))
                    (Expr.let_
                      { sig := [i32, i32], code := OpCode.sub i32,
                        args := (Arg.var p_50.fst, Arg.imm 1, ()) } fun p_56 =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_56.fst, ()) }
                      fun p_57 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_57.fst, Arg.imm 4, ()) } fun p_58 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                          Arg.var p_58.fst, ()) } fun p_59 =>
                    Expr.load i32 (Arg.var p_59.fst) fun dc =>
                    Expr.group (sig := [[i32, i32]])
                      (fun _Js_p =>
                        Blocks.cons
                          (fun p_r =>
                            Expr.jump Js_2.fst
                              (Arg.var p_r.fst, Arg.var p_56.fst, Arg.var p_r.snd.fst, ()))
                          Blocks.nil)
                      fun Js_p =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var dc, ()) }
                          fun p_60 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_60.fst, Arg.imm 4, ()) } fun p_61 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)),
                              Arg.var p_61.fst, ()) } fun p_62 =>
                        Expr.load i32 (Arg.var p_62.fst) fun ld_4 =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.and i32,
                            args := (Arg.var ld_4, Arg.imm 32768, ()) } fun p_63 =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                            args := (Arg.var p_63.fst, Arg.imm 0, ()) } fun p_64 =>
                        Expr.jnz (Arg.var p_64.fst)
                          (Expr.group (sig := [[i32, i32]])
                            (fun _Js_3 =>
                              Blocks.cons
                                (fun p_w =>
                                  Expr.jump Js_p.fst (Arg.var p_w.fst, Arg.var p_w.snd.fst, ()))
                                Blocks.nil)
                            fun Js_w =>
                              Expr.let_
                                { sig := [i32, i32], code := OpCode.add i32,
                                  args := (Arg.var p_56.fst, Arg.imm 1, ()) } fun p_65 =>
                              Expr.let_
                                { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                                  args := (Arg.var p.snd.snd.fst, Arg.var p_65.fst, ()) }
                                fun p_66 =>
                              Expr.jnz (Arg.var p_66.fst)
                                (Expr.let_
                                  { sig := [i32], code := OpCode.zext 32 64,
                                    args := (Arg.var dc, ()) } fun p_67 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p_67.fst, Arg.imm 4, ()) } fun p_68 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)),
                                      Arg.var p_68.fst, ()) } fun p_69 =>
                                Expr.let_
                                  { sig := [i32], code := OpCode.zext 32 64,
                                    args := (Arg.var dc, ()) } fun p_70 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p_70.fst, Arg.imm 4, ()) } fun p_71 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)),
                                      Arg.var p_71.fst, ()) } fun p_72 =>
                                Expr.load i32 (Arg.var p_72.fst) fun ld_5 =>
                                Expr.let_
                                  { sig := [i32, i32], code := OpCode.or i32,
                                    args := (Arg.var ld_5, Arg.imm 32768, ()) } fun p_73 =>
                                Expr.store (Arg.var (t := i32) p_73.fst) (Arg.var p_69.fst)
                                  (Expr.let_
                                    { sig := [i32, i32], code := OpCode.sub i32,
                                      args := (Arg.var p.snd.snd.fst, Arg.imm 1, ()) } fun p_74 =>
                                  Expr.let_
                                    { sig := [i32], code := OpCode.zext 32 64,
                                      args := (Arg.var p_74.fst, ()) } fun p_75 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.mul i64,
                                      args := (Arg.var p_75.fst, Arg.imm 4, ()) } fun p_76 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                                        Arg.var p_76.fst, ()) } fun p_77 =>
                                  Expr.store (Arg.var (t := i32) dc) (Arg.var p_77.fst)
                                    (Expr.let_
                                      { sig := [i32, i32], code := OpCode.add i32,
                                        args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_c =>
                                    Expr.jump Js_w.fst (Arg.var p_c.fst, Arg.var p_74.fst, ()))))
                                (Expr.jump Js_w.fst (Arg.var p.fst, Arg.var p.snd.snd.fst, ())))
                          (Expr.jump Js_p.fst (Arg.var p.fst, Arg.var p.snd.snd.fst, ()))))
                  (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) }
                    fun p_55 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_55.fst, Arg.imm 4, ()) } fun p_56 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)),
                        Arg.var p_56.fst, ()) } fun p_57 =>
                  Expr.load i32 (Arg.var p_57.fst) fun ld_4 =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.and i32,
                      args := (Arg.var ld_4, Arg.imm 32768, ()) } fun p_58 =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                      args := (Arg.var p_58.fst, Arg.imm 0, ()) } fun p_59 =>
                  Expr.jnz (Arg.var p_59.fst)
                    (Expr.jump Js_1.fst
                      (Arg.var p.fst, Arg.var p_50.fst, Arg.var p.snd.snd.fst, ()))
                    (Expr.let_
                      { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var p_50.fst, Arg.imm 2, ()) } fun p_60 =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool rfl,
                        args := (Arg.var p_60.fst, Arg.var p.snd.snd.fst, ()) } fun p_61 =>
                    Expr.jnz (Arg.var p_61.fst)
                      (Expr.jump Js_exit
                        (Arg.var p.fst, Arg.var p_50.fst, Arg.var p.snd.snd.fst, ()))
                      (Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_50.fst, ()) }
                        fun p_62 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_62.fst, Arg.imm 4, ()) } fun p_63 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                            Arg.var p_63.fst, ()) } fun p_64 =>
                      Expr.store (Arg.var (t := i32) ld) (Arg.var p_64.fst)
                        (Expr.let_
                          { sig := [i32, i32], code := OpCode.add i32,
                            args := (Arg.var p_50.fst, Arg.imm 1, ()) } fun p_65 =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var p_65.fst, ()) } fun p_66 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_66.fst, Arg.imm 4, ()) } fun p_67 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                              Arg.var p_67.fst, ()) } fun p_68 =>
                        Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_68.fst)
                          (Expr.let_
                            { sig := [i32, i32], code := OpCode.add i32,
                              args := (Arg.var p_65.fst, Arg.imm 1, ()) } fun p_69 =>
                          Expr.group (sig := [[i32]])
                            (fun _Js_a =>
                              Blocks.cons
                                (fun p_70 =>
                                  Expr.jump Js_2.fst
                                    (Arg.var p.fst, Arg.var p_70.fst, Arg.var p.snd.snd.fst, ()))
                                Blocks.nil)
                            fun Js_a =>
                              Expr.let_
                                { sig := [i32, i32], code := OpCode.and i32,
                                  args := (Arg.var ld_4, Arg.imm 16384, ()) } fun p_70 =>
                              Expr.let_
                                { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                  args := (Arg.var p_70.fst, Arg.imm 0, ()) } fun p_71 =>
                              Expr.jnz (Arg.var p_71.fst)
                                (Expr.let_
                                  { sig := [i32, i32], code := OpCode.lshr i32,
                                    args := (Arg.var ld_4, Arg.imm 16, ()) } fun p_72 =>
                                Expr.let_
                                  { sig := [i32], code := OpCode.zext 32 64,
                                    args := (Arg.var ld, ()) } fun p_73 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p_73.fst, Arg.imm 4, ()) } fun p_74 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff)),
                                      Arg.var p_74.fst, ()) } fun p_75 =>
                                Expr.load i32 (Arg.var p_75.fst) fun ld_off =>
                                Expr.let_
                                  { sig := [i32, i32], code := OpCode.sub i32,
                                    args := (Arg.var ld_off, Arg.var p_72.fst, ()) } fun p_76 =>
                                kscAntLoopExpr E kPtr p_72.fst p_76.fst p_69.fst p.snd.snd.fst
                                  Js_a.fst)
                                (Expr.jump Js_a.fst (Arg.var p_69.fst, ()))))))))
            (Expr.jump Js_exit (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.var sp0, Arg.var top_end, ())

private structure KscState where
  core_cnt : BitVec 32
  sp : BitVec 32
  wr : BitVec 32
  clSz : List (BitVec 32)
  ar : List (BitVec 32)

set_option framecalc.foldPk false in
private theorem ksc_dfs_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {top_end sp0 : BitVec 32} {ar0 : List (BitVec 32)}
    {Js_exit : Cont [i32, i32, i32]} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (htop_le : top_end.toNat ≤ E.acap)
    (hdi0 : KscDfsInv E ks top_end 0#32 sp0 top_end ks.clSz ar0)
    (hm0 : KscMem E kPtr ks ks.clSz ar0 R m0)
    (hExit : ∀ core_cnt sp wr clSz ar m',
      KscDfsInv E ks top_end core_cnt sp wr clSz ar →
      KscMem E kPtr ks clSz ar R m' →
      Js_exit (core_cnt, sp, wr, ()) m') :
    wp Γ Q X (kscDfsLoopExpr E kPtr ks.alen sp0 top_end Js_exit) m0 := by
  have hac := kittenSub_acap_bounds hE
  have hmc := kittenSub_maxCl_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hnc_le := hcl.nc_le
  dsimp only [kscDfsLoopExpr]
  refine wp_while_state (ts := [i32, i32, i32]) (α := KscState)
    (fun s => (s.core_cnt, s.sp, s.wr, ()))
    (fun s => kscStackWeight ks s.ar ks.alen.toNat (s.sp.toNat - ks.alen.toNat))
    (fun s m => KscDfsInv E ks top_end s.core_cnt s.sp s.wr s.clSz s.ar ∧
      KscMem E kPtr ks s.clSz s.ar R m)
    (fun L hL =>
      wp_jump_state (proj := fun s : KscState => (s.core_cnt, s.sp, s.wr, ()))
        ⟨0#32, sp0, top_end, ks.clSz, ar0⟩ rfl (hL _ m0 ⟨hdi0, hm0⟩)) ?_
  rintro L ⟨core_cnt, sp, wr, clSz, ar⟩ m_i ⟨hdi, hm_i⟩ ih
  rw [Blocks.get_here]; dsimp only at hdi hm_i
  sym =>
    fstep
    ftactic =>
      refine ⟨fun hsp_t => ?_, fun _ => ?_⟩
      · have hsp_gt : ks.alen.toNat < sp.toNat := by
          simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hsp_t
        have hsp_sub : (sp - 1#32).toNat = sp.toNat - 1 := by
          have : sp.toNat ≤ top_end.toNat := by have := hdi.hwr_add; have := hdi.hsp_le_wr; omega
          unfold dimacsBound at hac; wnf_omega
        have hsp'_ar : (sp - 1#32).toNat < ar.length := by
          rw [hdi.har_len]; have := hdi.hwr_add; have := hdi.hsp_le_wr; omega
        sym =>
          fstep; fstep; fstep; fstep; fstep
          ftactic =>
            refine wp_unroll_group fun Js2 hJs2 => ?_
            have hCont : ∀ cc' sp' wr' cs' ar' m',
                kscStackWeight ks ar' ks.alen.toNat (sp'.toNat - ks.alen.toNat) <
                  kscStackWeight ks ar ks.alen.toNat (sp.toNat - ks.alen.toNat) →
                KscDfsInv E ks top_end cc' sp' wr' cs' ar' →
                KscMem E kPtr ks cs' ar' R m' →
                Js2 (cc', sp', wr', ()) m' := by
              intro cc' sp' wr' cs' ar' m' hlt hdi' hm'
              refine hJs2 (cc', sp', wr', ()) m' ?_
              clear hJs2
              rw [Blocks.get_here]; dsimp only
              sym => fstep; ftactic => exact ih ⟨cc', sp', wr', cs', ar'⟩ m' hlt ⟨hdi', hm'⟩
            clear hJs2
            sym =>
              fstep
              ftactic =>
                refine ⟨fun hff_t => ?_, fun hff_f => ?_⟩
                · have hcid_ff : ar[(sp - 1#32).toNat]'hsp'_ar = 0xFFFFFFFF#32 := by
                    simpa [Arg.val, liftCmp, CmpOp.evalBits] using hff_t
                  sym =>
                    fstep
                    ftactic =>
                      refine ⟨fun _ => ?_, fun hne_al => ?_⟩
                      · sym =>
                          fstep
                          ftactic =>
                            refine hExit core_cnt (sp - 1#32) wr clSz ar m_i ?_ hm_i
                            exact ⟨hdi.hclsz_len, hdi.har_len, hdi.hwr_add, by omega,
                              by have := hdi.hsp_le_wr; omega, hdi.har_old, hdi.har_above,
                              hdi.hcore_ok, fun i hi1 hi2 => hdi.hstk_ok i hi1 (by omega),
                              fun i hi1 hi2 => hdi.hstk_pair i hi1 (by omega), hdi.hclsz_eq⟩
                      · have hsp'_gt : ks.alen.toNat < (sp - 1#32).toNat := by
                          have hne : sp - 1#32 ≠ ks.alen := by
                            simpa [Arg.val, liftCmp, CmpOp.evalBits] using hne_al
                          have : (sp - 1#32).toNat ≠ ks.alen.toNat :=
                            fun heq => hne (BitVec.eq_of_toNat_eq heq)
                          omega
                        have hsp''_sub : (sp - 1#32 - 1#32).toNat = sp.toNat - 2 := by
                          unfold dimacsBound at hac
                          have : sp.toNat ≤ top_end.toNat := by
                            have := hdi.hwr_add; have := hdi.hsp_le_wr; omega
                          wnf_omega
                        have hsp''_ar : (sp - 1#32 - 1#32).toNat < ar.length := by
                          rw [hdi.har_len]; have := hdi.hwr_add; have := hdi.hsp_le_wr; omega
                        have hdc_lt : (ar[(sp - 1#32 - 1#32).toNat]'hsp''_ar).toNat <
                            ks.nc.toNat := by
                          have hp := hdi.hstk_pair (sp - 1#32 - 1#32).toNat (by omega) (by omega)
                            (by
                              have h1 : (sp - 1#32 - 1#32).toNat + 1 = (sp - 1#32).toNat := by omega
                              rw [h1, List.getElem?_eq_getElem hsp'_ar, Option.getD_some]
                              exact hcid_ff)
                          rwa [List.getElem?_eq_getElem hsp''_ar, Option.getD_some] at hp
                        have hdc_cs : (ar[(sp - 1#32 - 1#32).toNat]'hsp''_ar).toNat <
                            clSz.length := by rw [hdi.hclsz_len]; omega
                        have hw_dec : kscStackWeight ks ar ks.alen.toNat
                            ((sp - 1#32 - 1#32).toNat - ks.alen.toNat) <
                            kscStackWeight ks ar ks.alen.toNat (sp.toNat - ks.alen.toNat) := by
                          have hsp_eq : sp.toNat - ks.alen.toNat =
                              ((sp - 1#32 - 1#32).toNat - ks.alen.toNat) + 2 := by omega
                          rw [hsp_eq]; dsimp only [kscStackWeight]
                          have hidx : ks.alen.toNat + ((sp - 1#32 - 1#32).toNat - ks.alen.toNat) +
                              1 = (sp - 1#32).toNat := by omega
                          rw [hidx, List.getElem?_eq_getElem hsp'_ar, Option.getD_some, hcid_ff]
                          simp only [↓reduceIte]
                          omega
                        sym =>
                          fstep; fstep; fstep; fstep; fstep
                          ftactic =>
                            refine wp_unroll_group fun JsP hJsP => ?_
                            have hPop : ∀ cc' wr' cs' ar' m',
                                (∀ i < (sp - 1#32 - 1#32).toNat - ks.alen.toNat,
                                  ar'[ks.alen.toNat + i]? = ar[ks.alen.toNat + i]?) →
                                KscDfsInv E ks top_end cc' (sp - 1#32 - 1#32) wr' cs' ar' →
                                KscMem E kPtr ks cs' ar' R m' →
                                JsP (cc', wr', ()) m' := by
                              intro cc' wr' cs' ar' m' heq hdi' hm'
                              refine hJsP (cc', wr', ()) m' ?_
                              clear hJsP
                              rw [Blocks.get_here]; dsimp only
                              sym =>
                                fstep
                                ftactic =>
                                  refine hCont cc' (sp - 1#32 - 1#32) wr' cs' ar' m' ?_ hdi' hm'
                                  rw [kscStackWeight_congr heq]; exact hw_dec
                            clear hJsP
                            have hdi_pop : KscDfsInv E ks top_end core_cnt (sp - 1#32 - 1#32)
                                wr clSz ar :=
                              ⟨hdi.hclsz_len, hdi.har_len, hdi.hwr_add, by omega,
                               by have := hdi.hsp_le_wr; omega, hdi.har_old, hdi.har_above,
                               hdi.hcore_ok, fun i hi1 hi2 => hdi.hstk_ok i hi1 (by omega),
                               fun i hi1 hi2 => hdi.hstk_pair i hi1 (by omega), hdi.hclsz_eq⟩
                            sym =>
                              fstep; fstep; fstep; fstep; fstep; fstep
                              ftactic =>
                                refine ⟨fun hmk0_t => ?_, fun _ => ?_⟩
                                · have hmk0 :
                                      (clSz[(ar[(sp - 1#32 - 1#32).toNat]'hsp''_ar).toNat]'hdc_cs
                                        &&& 0x8000#32) = 0#32 := by
                                    simpa [Arg.val, liftCmp, CmpOp.evalBits] using hmk0_t
                                  refine wp_unroll_group fun JsW hJsW => ?_
                                  have hW : ∀ cc' wr' cs' ar' m',
                                      (∀ i < (sp - 1#32 - 1#32).toNat - ks.alen.toNat,
                                        ar'[ks.alen.toNat + i]? = ar[ks.alen.toNat + i]?) →
                                      KscDfsInv E ks top_end cc' (sp - 1#32 - 1#32) wr' cs' ar' →
                                      KscMem E kPtr ks cs' ar' R m' →
                                      JsW (cc', wr', ()) m' := by
                                    intro cc' wr' cs' ar' m' heq hdi' hm'
                                    refine hJsW (cc', wr', ()) m' ?_
                                    clear hJsW
                                    rw [Blocks.get_here]; dsimp only
                                    sym =>
                                      fstep
                                      ftactic => exact hPop cc' wr' cs' ar' m' heq hdi' hm'
                                  clear hJsW
                                  have hsp''1 : ((sp - 1#32 - 1#32) + 1#32).toNat =
                                      (sp - 1#32 - 1#32).toNat + 1 := by
                                    unfold dimacsBound at hac
                                    have : sp.toNat ≤ top_end.toNat := by
                                      have := hdi.hwr_add; have := hdi.hsp_le_wr; omega
                                    wnf_omega
                                  sym =>
                                    fstep; fstep
                                    ftactic =>
                                      refine ⟨fun hwr_t => ?_, fun _ => ?_⟩
                                      · have hwr_gt : (sp - 1#32 - 1#32).toNat + 1 < wr.toNat := by
                                          have hc :
                                              ((sp - 1#32 - 1#32) + 1#32).toNat < wr.toNat := by
                                            simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult]
                                              using hwr_t
                                          omega
                                        have hwr_sub : (wr - 1#32).toNat = wr.toNat - 1 := by
                                          unfold dimacsBound at hac
                                          have : wr.toNat ≤ top_end.toNat := by
                                            have := hdi.hwr_add; omega
                                          wnf_omega
                                        have hcc1 :
                                            (core_cnt + 1#32).toNat = core_cnt.toNat + 1 := by
                                          unfold dimacsBound at hac
                                          have : core_cnt.toNat < top_end.toNat := by
                                            have := hdi.hwr_add; omega
                                          wnf_omega
                                        have hwr'_ar : (wr - 1#32).toNat < ar.length := by
                                          rw [hdi.har_len]; have := hdi.hwr_add; omega
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            rename_i _ pCs pCs_h _ _ _ pAr pAr_h _ hm'
                                            clear hm_i
                                            let dc := ar[(sp - 1#32 - 1#32).toNat]'hsp''_ar
                                            let cs' := clSz.set dc.toNat
                                              (clSz[dc.toNat]'hdc_cs ||| 0x8000#32)
                                            let ar' := ar.set (wr - 1#32).toNat dc
                                            have hp1 : pCs = cs' := pCs_h
                                            have hp2 : pAr = ar' := pAr_h
                                            rw [hp1, hp2] at hm'
                                            have hcs_dc_eq : clSz[dc.toNat]'hdc_cs =
                                                ks.clSz[dc.toNat]?.getD 0#32 := by
                                              rcases hdi.hclsz_eq dc.toNat
                                                  (by have := hcl.nc_le; dsimp only [dc]
                                                      omega) with
                                                h1 | ⟨_, h2, _⟩
                                              · rw [List.getElem?_eq_getElem hdc_cs] at h1
                                                rw [← h1, Option.getD_some]
                                              · exfalso
                                                rw [List.getElem?_eq_getElem hdc_cs,
                                                  Option.some.injEq] at h2
                                                rw [h2] at hmk0
                                                exact ksc_or_core_nz _ hmk0
                                            refine hW (core_cnt + 1#32) (wr - 1#32) cs' ar' _
                                              (fun i hi => by
                                                dsimp only [ar']
                                                rw [List.getElem?_set_ne (by omega)])
                                              (ksc_dfs_inv_emit_core hdi_pop hwr_gt hwr_sub hcc1
                                                hdc_lt hdc_cs hwr'_ar hcs_dc_eq) hm'
                                      · sym =>
                                          fstep
                                          ftactic =>
                                            exact hW core_cnt wr clSz ar m_i (fun _ _ => rfl)
                                              hdi_pop hm_i
                                · sym =>
                                    fstep
                                    ftactic =>
                                      exact hPop core_cnt wr clSz ar m_i (fun _ _ => rfl)
                                        hdi_pop hm_i
                · have hcid_ne : ar[(sp - 1#32).toNat]'hsp'_ar ≠ 0xFFFFFFFF#32 := by
                    simpa [Arg.val, liftCmp, CmpOp.evalBits] using hff_f
                  have hcid_lt : (ar[(sp - 1#32).toNat]'hsp'_ar).toNat < ks.nc.toNat := by
                    have ho := hdi.hstk_ok (sp - 1#32).toNat (by omega) (by omega)
                    rw [List.getElem?_eq_getElem hsp'_ar, Option.getD_some] at ho
                    exact ho.resolve_left hcid_ne
                  have hcid_cs : (ar[(sp - 1#32).toNat]'hsp'_ar).toNat < clSz.length := by
                    rw [hdi.hclsz_len]; omega
                  have hw_pop : kscStackWeight ks ar ks.alen.toNat (sp.toNat - ks.alen.toNat) =
                      kscWeight ks (ar[(sp - 1#32).toNat]'hsp'_ar).toNat +
                        kscStackWeight ks ar ks.alen.toNat ((sp - 1#32).toNat - ks.alen.toNat) := by
                    have hlen_eq : sp.toNat - ks.alen.toNat =
                        ((sp - 1#32).toNat - ks.alen.toNat) + 1 := by omega
                    rw [hlen_eq]
                    cases hlen : (sp - 1#32).toNat - ks.alen.toNat with
                    | zero =>
                      dsimp only [kscStackWeight]
                      have h1 : ks.alen.toNat = (sp - 1#32).toNat := by omega
                      rw [h1, List.getElem?_eq_getElem hsp'_ar, Option.getD_some]
                      simp only [hcid_ne, ↓reduceIte, Nat.add_zero]
                    | succ k =>
                      dsimp only [kscStackWeight]
                      have h1 : ks.alen.toNat + k + 1 = (sp - 1#32).toNat := by omega
                      rw [h1, List.getElem?_eq_getElem hsp'_ar, Option.getD_some]
                      simp only [hcid_ne, ↓reduceIte]
                  sym =>
                    fstep; fstep; fstep; fstep; fstep; fstep
                    ftactic =>
                      refine ⟨fun _ => ?_, fun hmk0_f => ?_⟩
                      · sym =>
                          fstep
                          ftactic =>
                            have hge2 := kscWeight_ge_two ks (ar[(sp - 1#32).toNat]'hsp'_ar).toNat
                            refine ih ⟨core_cnt, sp - 1#32, wr, clSz, ar⟩ m_i
                              (by dsimp only; rw [hw_pop]; omega)
                              ⟨⟨hdi.hclsz_len, hdi.har_len, hdi.hwr_add,
                                by dsimp only; have := hdi.hal_le_sp; rw [hsp_sub]; omega,
                                by dsimp only; have := hdi.hsp_le_wr; rw [hsp_sub]; omega,
                                hdi.har_old, hdi.har_above, hdi.hcore_ok,
                                fun i hi1 hi2 => hdi.hstk_ok i hi1 (by rw [hsp_sub] at hi2; omega),
                                fun i hi1 hi2 =>
                                  hdi.hstk_pair i hi1 (by rw [hsp_sub] at hi2; omega),
                                hdi.hclsz_eq⟩, hm_i⟩
                      · have hmk0 : (clSz[(ar[(sp - 1#32).toNat]'hsp'_ar).toNat]'hcid_cs &&&
                            0x8000#32) = 0#32 := by
                          simpa [Arg.val, liftCmp, CmpOp.evalBits] using hmk0_f
                        have hcs_orig : clSz[(ar[(sp - 1#32).toNat]'hsp'_ar).toNat]'hcid_cs =
                            ks.clSz[(ar[(sp - 1#32).toNat]'hsp'_ar).toNat]?.getD 0#32 := by
                          rcases hdi.hclsz_eq (ar[(sp - 1#32).toNat]'hsp'_ar).toNat (by omega) with
                            h1 | ⟨_, h2, _⟩
                          · rw [List.getElem?_eq_getElem hcid_cs] at h1
                            rw [← h1, Option.getD_some]
                          · exfalso
                            rw [List.getElem?_eq_getElem hcid_cs, Option.some.injEq] at h2
                            rw [h2] at hmk0; exact ksc_or_core_nz _ hmk0
                        have hsp2_add : ((sp - 1#32) + 2#32).toNat = (sp - 1#32).toNat + 2 := by
                          unfold dimacsBound at hac
                          have : sp.toNat ≤ top_end.toNat := by
                            have := hdi.hwr_add; have := hdi.hsp_le_wr; omega
                          wnf_omega
                        sym =>
                          fstep; fstep
                          ftactic =>
                            refine ⟨fun _ => ?_, fun hov_f => ?_⟩
                            · sym =>
                                fstep
                                ftactic =>
                                  refine hExit core_cnt (sp - 1#32) wr clSz ar m_i ?_ hm_i
                                  exact ⟨hdi.hclsz_len, hdi.har_len, hdi.hwr_add, by omega,
                                    by have := hdi.hsp_le_wr; omega, hdi.har_old, hdi.har_above,
                                    hdi.hcore_ok, fun i hi1 hi2 => hdi.hstk_ok i hi1 (by omega),
                                    fun i hi1 hi2 => hdi.hstk_pair i hi1 (by omega), hdi.hclsz_eq⟩
                            · have hsp2_lt : (sp - 1#32).toNat + 2 < wr.toNat := by
                                have hc : ¬ wr.toNat ≤ ((sp - 1#32) + 2#32).toNat := by
                                  simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ule] using hov_f
                                omega
                              have hsp1_add :
                                  ((sp - 1#32) + 1#32).toNat = (sp - 1#32).toNat + 1 := by
                                unfold dimacsBound at hac; have := hdi.hwr_add; wnf_omega
                              have hsp1_1_add : (((sp - 1#32) + 1#32) + 1#32).toNat =
                                  (sp - 1#32).toNat + 2 := by
                                unfold dimacsBound at hac; have := hdi.hwr_add; wnf_omega
                              have hsp'1_ar : ((sp - 1#32) + 1#32).toNat < ar.length := by
                                rw [hdi.har_len, hsp1_add]; have := hdi.hwr_add; omega
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i _ pAr1 pAr1_h _ _ _ pAr2 pAr2_h _ hm2
                                  clear hm_i
                                  let cid_bv := ar[(sp - 1#32).toNat]'hsp'_ar
                                  let ar2 := (ar.set (sp - 1#32).toNat cid_bv).set
                                    ((sp - 1#32).toNat + 1) 0xFFFFFFFF#32
                                  have hpAr2 : pAr2 = ar2 := by
                                    dsimp only [ar2, cid_bv]; rw [pAr2_h, pAr1_h, hsp1_add]
                                  rw [hpAr2] at hm2
                                  have hdi2 : KscDfsInv E ks top_end core_cnt
                                      ((sp - 1#32) + 1#32 + 1#32) wr clSz ar2 :=
                                    ksc_dfs_inv_push_pair hdi hsp_gt hsp_sub hsp1_add hsp1_1_add
                                      (by omega) hsp'_ar hsp'1_ar hcid_ne hcid_lt
                                  have hw2 : kscStackWeight ks ar2 ks.alen.toNat
                                      (((sp - 1#32) + 1#32 + 1#32).toNat - ks.alen.toNat) =
                                      1 + kscStackWeight ks ar ks.alen.toNat
                                        ((sp - 1#32).toNat - ks.alen.toNat) := by
                                    have hsub : ((sp - 1#32) + 1#32 + 1#32).toNat - ks.alen.toNat =
                                        ((sp - 1#32).toNat - ks.alen.toNat) + 2 := by
                                      rw [hsp1_1_add]; omega
                                    have hsp_eq : ks.alen.toNat + ((sp - 1#32).toNat -
                                        ks.alen.toNat) = (sp - 1#32).toNat := by omega
                                    rw [hsub]; dsimp only [ar2]
                                    have hw_pair := @kscStackWeight_push_pair ks ar ks.alen.toNat
                                      ((sp - 1#32).toNat - ks.alen.toNat) cid_bv
                                      (by rw [hsp_eq]; exact hsp'_ar)
                                      (by rw [hsp_eq, ← hsp1_add]; exact hsp'1_ar)
                                    rw [hsp_eq] at hw_pair; exact hw_pair
                                  refine wp_unroll_group fun JsA hJsA => ?_
                                  have hAfter : ∀ sp' ar' m',
                                      kscStackWeight ks ar' ks.alen.toNat
                                        (sp'.toNat - ks.alen.toNat) <
                                        kscStackWeight ks ar ks.alen.toNat
                                          (sp.toNat - ks.alen.toNat) →
                                      KscDfsInv E ks top_end core_cnt sp' wr clSz ar' →
                                      KscMem E kPtr ks clSz ar' R m' →
                                      JsA (sp', ()) m' := by
                                    intro sp' ar' m' hlt hdi' hm'
                                    refine hJsA (sp', ()) m' ?_
                                    clear hJsA
                                    rw [Blocks.get_here]; dsimp only
                                    sym =>
                                      fstep
                                      ftactic =>
                                        exact hCont core_cnt sp' wr clSz ar' m' hlt hdi' hm'
                                  clear hJsA
                                  sym =>
                                    fstep; fstep
                                    ftactic =>
                                      refine ⟨fun hlrn_t => ?_, fun _ => ?_⟩
                                      · have hlrn_nz : (ks.clSz[cid_bv.toNat]?.getD 0#32 &&&
                                            0x4000#32) ≠ 0#32 := by
                                          have hc : (clSz[cid_bv.toNat]'hcid_cs &&& 16384#32) ≠
                                              0#32 := by
                                            simpa [cid_bv, Arg.val, liftCmp, CmpOp.evalBits]
                                              using hlrn_t
                                          rwa [← hcs_orig]
                                        have hwf := hcl.cl_wf cid_bv.toNat hcid_lt
                                        obtain ⟨hnant_le, _, hant_lt⟩ := hwf.2.2.2.2 hlrn_nz
                                        have hcid_co : cid_bv.toNat < ks.clOff.length := by
                                          dsimp only [cid_bv]; rw [hsh.clOff_len]
                                          have := hcl.nc_le; omega
                                        let nant_v := clSz[cid_bv.toNat]'hcid_cs >>> 16#32
                                        have hnant_eq : nant_v.toNat =
                                            (ks.clSz[cid_bv.toNat]?.getD 0#32 >>> 16).toNat := by
                                          dsimp only [nant_v]; rw [hcs_orig]; rfl
                                        have hoff_eq : (ks.clOff[cid_bv.toNat]'hcid_co).toNat =
                                            kittenClauseOff ks cid_bv.toNat := by
                                          unfold kittenClauseOff
                                          rw [List.getElem?_eq_getElem hcid_co, Option.getD_some]
                                        have haoff_sub :
                                            ((ks.clOff[cid_bv.toNat]'hcid_co) - nant_v).toNat =
                                            kittenClauseOff ks cid_bv.toNat - nant_v.toNat := by
                                          rw [BitVec.toNat_sub_of_le (by
                                            rw [BitVec.le_def, hoff_eq, hnant_eq]; exact hnant_le),
                                            hoff_eq]
                                        sym =>
                                          fstep; fstep; fstep; fstep; fstep; fstep
                                          ftactic =>
                                            refine ksc_ant_loop_wp hE hinv hmv htop_le hcid_lt
                                              (by change nant_v.toNat ≤ _
                                                  rw [hnant_eq]; exact hnant_le)
                                              haoff_sub
                                              (fun j hj => by
                                                change j < nant_v.toNat at hj
                                                change (ks.arena[kittenClauseOff ks cid_bv.toNat -
                                                  nant_v.toNat + j]?.getD 0#32).toNat <
                                                  cid_bv.toNat
                                                rw [hnant_eq] at hj ⊢; exact hant_lt j hj)
                                              hdi2 hm2 fun sp' ar' m' hdi' hw' hm' => ?_
                                            have hw_cid : kscWeight ks cid_bv.toNat =
                                                2 + kscAntRem ks (kittenClauseOff ks cid_bv.toNat)
                                                  nant_v.toNat 0 := by
                                              rw [kscWeight_eq]; dsimp only
                                              split
                                              · rw [hnant_eq, kscAntRem_zero]
                                                congr 1
                                                exact kscAntSum_eq_sum ks _ (kscWeight ks)
                                                  (fun _ _ => rfl) _ hant_lt
                                              · exact absurd hlrn_nz (by assumption)
                                            exact hAfter sp' ar' m'
                                              (by have hthis : kscStackWeight ks ar' ks.alen.toNat
                                                    (sp'.toNat - ks.alen.toNat) ≤
                                                    kscStackWeight ks ar2 ks.alen.toNat
                                                      (((sp - 1#32) + 1#32 + 1#32).toNat -
                                                        ks.alen.toNat) +
                                                      kscAntRem ks
                                                        (kittenClauseOff ks cid_bv.toNat)
                                                        nant_v.toNat 0 := hw'
                                                  dsimp only [cid_bv] at hw_cid hthis ⊢
                                                  rw [hw2] at hthis
                                                  rw [hw_pop, hw_cid]; omega) hdi' hm'
                                      · sym =>
                                          fstep
                                          ftactic =>
                                            have hge2 := kscWeight_ge_two ks cid_bv.toNat
                                            exact hAfter ((sp - 1#32) + 1#32 + 1#32) ar2 _
                                              (by dsimp only [cid_bv] at hge2
                                                  rw [hw2, hw_pop]; omega) hdi2 hm2
      · sym => fstep; ftactic => exact hExit core_cnt sp wr clSz ar m_i hdi hm_i

private theorem ksc_post_finish {P : (Nat → Bool) → Prop} {h : FullHdr} {hp : BitVec 64}
    {top_end : BitVec 32} {scr : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i32]}
    (hpre : KittenSaveCorePre P h scr top_end)
    (hQ : ∀ (core_cnt : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
      KittenSaveCorePost P h scr scr' top_end core_cnt →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q (core_cnt, ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks0 := kittenStateOfScratch L scr
    let E := kittenSubOf L ks0.max_v.toNat
    let kPtr := L.kPtr h.scratch_buf
    let R' := Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R
    ∀ (core_cnt : BitVec 32) (ar : List (BitVec 32)) (m' : Mem 64),
      ar.length = E.acap → core_cnt.toNat ≤ top_end.toNat →
      (0 < core_cnt.toNat → ks0.alen.toNat ≤ top_end.toNat - core_cnt.toNat) →
      (∀ i < ks0.alen.toNat, ar[i]? = ks0.arena[i]?) →
      (∀ i, top_end.toNat ≤ i → i < E.acap → ar[i]? = ks0.arena[i]?) →
      (∀ i < core_cnt.toNat, (ar[(top_end.toNat - core_cnt.toNat) + i]?.getD 0#32).toNat <
        ks0.nc.toNat) →
      KscMem E kPtr ks0 ks0.clSz ar R' m' → Q (core_cnt, ()) m' := by
  intro L ks0 E kPtr R' core_cnt ar m' har_len hcle hal_off har_pre har_abv hcore_ok hm'
  have hL : L.Valid := kittenLayoutOfCap_valid hpre.scr_ge hpre.scratch_cap_lt
  have hE : E.Valid := kittenSubOf_valid hL ks0.max_v.toNat
  have hEcap : E.cap = L := kittenSubOf_cap L ks0.max_v.toNat
  have hinv : KittenInv E.cap P ks0 := by rw [hEcap]; exact hpre.inv
  have hmv : ks0.max_v = E.mv32 := by
    apply BitVec.eq_of_toNat_eq; rw [kittenSub_mv32_toNat hE]
    exact (kittenSubOf_effV hpre.inv.heff).symm
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hac := kittenSub_acap_bounds hE
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hpre.scr_ge
  let ks' : KittenState := { ks0 with arena := ar }
  have hinv' : KittenInv E.cap P ks' := ksc_inv_of_arena_eq hE hinv hmv har_len har_pre
  have hsh' : ks'.ShapesOk E := kittenInv_shapes_at hE hinv' hmv
  have hkb_le : L.k6Base ≤ scr.length := by
    rw [hpre.scr_len, ← hL_scr]; unfold KittenLayout.scrLen; omega
  have htk_len : (scr.take L.k6Base).length = L.k6Base := List.length_take_of_le hkb_le
  let scr' := scr.take L.k6Base ++ kittenToSlab ks'
  have hscr'_len : scr'.length = h.scratch_cap.toNat := by
    dsimp only [scr']; rw [List.length_append, htk_len, kittenToSlab_length hE hsh', hEcap]
    unfold KittenLayout.scrLen at hL_scr; unfold KittenLayout.slabLen; omega
  have hpre_eq : ∀ i < L.k6Base, scr'[i]? = scr[i]? := fun i hi => by
    rw [List.getElem?_append_left (by rw [htk_len]; exact hi), List.getElem?_take_of_lt hi]
  have hof : kittenStateOfScratch L scr' = ks' := by
    unfold kittenStateOfScratch scr'
    have hdrop : (scr.take L.k6Base ++ kittenToSlab ks').drop L.k6Base = kittenToSlab ks' := by
      rw [List.drop_append_of_le_length (by rw [htk_len]; exact Nat.le_refl _)]; simp
    rw [hdrop, ← hEcap]; exact kittenOfSlab_toSlab hE hsh' hmv
  have hm_out : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' := by
    have hmK' := kscMem_to_kittenMem hm'
    dsimp only [R'] at hmK'
    have hm1 : (Eq (h.At hp) ⋆ ((array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆
        kittenMem E (E.cap.kPtr h.scratch_buf) ks') ⋆ R)) m' := by
      rw [hEcap]; fperm hmK'
    rw [kitten_append_eq_array_scratch hE (by rw [hEcap]; exact htk_len) hsh'] at hm1
    fperm hm1
  have hac_eq : ks0.acap.toNat = E.acap := by
    rw [hcl.acap_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold dimacsBound at hac; omega)]
  exact hQ core_cnt scr' m'
    ⟨hscr'_len, hpre_eq,
     by change KittenInv L P (kittenStateOfScratch L scr'); rw [hof, ← hEcap]; exact hinv',
     hcle, hal_off, by rw [hof], by rw [hof], by rw [hof], by rw [hof], by rw [hof],
     by rw [hof], by rw [hof], by rw [hof], by unfold kittenAssumpLits; rw [hof],
     by rw [hof], by rw [hof], by rw [hof], by rw [hof],
     by change kittenTailEq L ks0 (kittenStateOfScratch L scr'); rw [hof]
        exact ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
     fun i hi => by rw [hof]; exact har_pre i hi,
     fun i hi1 hi2 => by
       rw [hof]; exact har_abv i hi1 (by change i < ks0.acap.toNat at hi2; omega),
     fun i hi => by rw [hof]; exact hcore_ok i hi⟩ hm_out

private theorem ksc_kPtr_eq (h : FullHdr)
    (hL : (kittenLayoutOfCap h.scratch_cap.toNat).Valid) :
    h.scratch_buf +
      BitVec.setWidth 64 ((1280 : BitVec 32) +
        (BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)) <<<
          OfNat.ofNat 1)) * 4 =
      (kittenLayoutOfCap h.scratch_cap.toNat).kPtr h.scratch_buf := by
  have hL_mv : 512 ≤ (kittenLayoutOfCap h.scratch_cap.toNat).maxV ∧
      (kittenLayoutOfCap h.scratch_cap.toNat).maxV ≤ 8192 := ⟨hL.1, hL.2.1⟩
  have hmv_cap_eq : kittenMaxVars h.scratch_cap.toNat =
      (kittenLayoutOfCap h.scratch_cap.toNat).maxV := rfl
  dsimp only [KittenLayout.kPtr, KittenLayout.k6Base]
  have hmv_lt : (kittenLayoutOfCap h.scratch_cap.toNat).maxV < 2 ^ 30 := by omega
  rw [hmv_cap_eq]; grind

@[reducible] private noncomputable def kscMainBodyExpr (E : KittenSub) (kPtr : BitVec 64)
    (alen rref top_end : BitVec 32) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var alen, ()) } fun p_45 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_45.fst, Arg.imm 4, ()) }
    fun p_46 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_46.fst, ()) }
    fun p_47 =>
  Expr.store (t := i32) (Arg.var rref) (Arg.var p_47.fst)
    (Expr.let_
      { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var alen, Arg.imm 1, ()) }
      fun p_48 =>
    Expr.group (sig := [[i32, i32, i32]])
      (fun _ =>
        Blocks.cons
          (fun p => kscUnmarkLoopExpr E kPtr p.fst p.snd.snd.fst)
          Blocks.nil)
      fun JsExit => kscDfsLoopExpr E kPtr alen p_48.fst top_end JsExit.fst)

private theorem ksc_main_body_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks0 : KittenState} {top_end : BitVec 32} {R' : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks0) (hmv : ks0.max_v = E.mv32)
    (htop_le : top_end.toNat ≤ E.acap)
    (hrref_lt : (ks0.hdrTail[1]?.getD 0#32).toNat < ks0.nc.toNat)
    (htop_gt : ks0.alen.toNat + 4 < top_end.toNat)
    (hm_ksc : KscMem E kPtr ks0 ks0.clSz ks0.arena R' m0)
    (hQ_ar : ∀ (core_cnt : BitVec 32) (ar : List (BitVec 32)) (m' : Mem 64),
      ar.length = E.acap → core_cnt.toNat ≤ top_end.toNat →
      (0 < core_cnt.toNat → ks0.alen.toNat ≤ top_end.toNat - core_cnt.toNat) →
      (∀ i < ks0.alen.toNat, ar[i]? = ks0.arena[i]?) →
      (∀ i, top_end.toNat ≤ i → i < E.acap → ar[i]? = ks0.arena[i]?) →
      (∀ i < core_cnt.toNat, (ar[(top_end.toNat - core_cnt.toNat) + i]?.getD 0#32).toNat <
        ks0.nc.toNat) →
      KscMem E kPtr ks0 ks0.clSz ar R' m' → Q (core_cnt, ()) m') :
    wp Γ Q X (kscMainBodyExpr E kPtr ks0.alen (ks0.hdrTail[1]?.getD 0#32) top_end) m0 := by
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hac := kittenSub_acap_bounds hE
  have hal_ar : ks0.alen.toNat < ks0.arena.length := by rw [hsh.arena_len]; omega
  have hal1 : (ks0.alen + 1#32).toNat = ks0.alen.toNat + 1 := by
    unfold dimacsBound at hac
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  dsimp only [kscMainBodyExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ pAr0 pAr0_h _ hm1
      clear hm_ksc
      let ar0 := ks0.arena.set ks0.alen.toNat (ks0.hdrTail[1]?.getD 0#32)
      have hpAr0 : pAr0 = ar0 := pAr0_h
      rw [hpAr0] at hm1
      have hdi0 : KscDfsInv E ks0 top_end 0#32 (ks0.alen + 1#32) top_end ks0.clSz ar0 :=
        ⟨hsh.clSz_len, by simp [ar0, hsh.arena_len],
         by simp only [BitVec.toNat_zero, Nat.add_zero],
         by rw [hal1]; omega, by rw [hal1]; omega,
         fun i hi => by dsimp only [ar0]; rw [List.getElem?_set_ne (by omega)],
         fun i hi1 _ => by dsimp only [ar0]; rw [List.getElem?_set_ne (by omega)],
         fun _ hj => by simp only [BitVec.toNat_zero] at hj; omega,
         fun i hi1 hi2 => by
           rw [hal1] at hi2
           have heq : i = ks0.alen.toNat := by omega
           subst heq; right; dsimp only [ar0]
           rw [List.getElem?_set_self hal_ar, Option.getD_some]
           exact hrref_lt,
         fun i hi1 hi2 _ => by rw [hal1] at hi2; omega,
         fun _ _ => Or.inl rfl⟩
      refine wp_unroll_group fun JsExit hJsExit => ?_
      refine ksc_dfs_loop_wp hE hinv hmv htop_le hdi0 hm1
        fun core_cnt sp wr clSz ar m' hdi hm' => ?_
      refine hJsExit (core_cnt, sp, wr, ()) m' ?_
      clear hJsExit
      rw [Blocks.get_here]; dsimp only
      refine ksc_unmark_loop_wp hE hinv hmv htop_le hdi hm' fun m'' hm'' => ?_
      have hwr_eq : wr.toNat = top_end.toNat - core_cnt.toNat := by
        have := hdi.hwr_add; omega
      exact hQ_ar core_cnt ar m'' hdi.har_len
        (by have := hdi.hwr_add; omega)
        (fun _ => by have := hdi.hal_le_sp; have := hdi.hsp_le_wr; omega)
        hdi.har_old hdi.har_above
        (fun i hi => by rw [← hwr_eq]; exact hdi.hcore_ok i hi) hm''

private theorem ksc_ptr_setup_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks0 : KittenState} {top_end : BitVec 32} {R' : Mem 64 → Prop} {m0 : Mem 64}
    {body : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Val i32 → Expr Val Cont [i32]}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks0) (hmv : ks0.max_v = E.mv32)
    (hQ_zero : Q (0#32, ()) m0)
    (hm_ksc : KscMem E kPtr ks0 ks0.clSz ks0.arena R' m0)
    (hBody : ks0.alen.toNat + 4 < top_end.toNat →
      wp Γ Q X (body (kPtr + BitVec.ofNat 64 (4 * E.oClOff), ())
        (kPtr + BitVec.ofNat 64 (4 * E.oClSz), ())
        (kPtr + BitVec.ofNat 64 (4 * E.oArena), ()) ks0.alen) m0) :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 21, ()) } fun p_15 =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_15.fst, Arg.imm 4, ()) }
         fun p_16 =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p_16.fst, ()) }
         fun p_17 =>
       Expr.load i32 (Arg.var p_17.fst) fun ld_1 =>
       Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 23, ()) } fun p_18 =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_18.fst, Arg.imm 4, ()) }
         fun p_19 =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p_19.fst, ()) }
         fun p_20 =>
       Expr.load i32 (Arg.var p_20.fst) fun ld_2 =>
       Expr.let_
         { sig := [i32, i32], code := OpCode.mul i32, args := (Arg.imm 12, Arg.var ld_1, ()) }
         fun p_21 =>
       Expr.let_
         { sig := [i32, i32], code := OpCode.add i32, args := (Arg.imm 32, Arg.var p_21.fst, ()) }
         fun p_22 =>
       Expr.let_
         { sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var ld_1, Arg.imm 1, ()) }
         fun p_23 =>
       Expr.let_
         { sig := [i32, i32], code := OpCode.add i32,
           args := (Arg.var p_22.fst, Arg.var p_23.fst, ()) } fun p_24 =>
       Expr.let_
         { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var ld_2, Arg.imm 2, ()) }
         fun p_25 =>
       Expr.let_
         { sig := [i32, i32], code := OpCode.add i32,
           args := (Arg.var p_24.fst, Arg.var p_25.fst, ()) } fun p_26 =>
       Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_26.fst, ()) }
         fun p_27 =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_27.fst, Arg.imm 4, ()) }
         fun p_28 =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p_28.fst, ()) }
         fun p_29 =>
       Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_2, ()) } fun p_30 =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_30.fst, Arg.imm 4, ()) }
         fun p_31 =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var p_29.fst, Arg.var p_31.fst, ()) } fun p_32 =>
       Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_2, ()) } fun p_33 =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_33.fst, Arg.imm 4, ()) }
         fun p_34 =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var p_32.fst, Arg.var p_34.fst, ()) } fun p_35 =>
       Expr.let_
         { sig := [i32, i32], code := OpCode.mul i32, args := (Arg.imm 3, Arg.var ld_1, ()) }
         fun p_36 =>
       Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_36.fst, ()) }
         fun p_37 =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_37.fst, Arg.imm 4, ()) }
         fun p_38 =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var p_35.fst, Arg.var p_38.fst, ()) } fun p_39 =>
       Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 13, ()) } fun p_40 =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_40.fst, Arg.imm 4, ()) }
         fun p_41 =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p_41.fst, ()) }
         fun p_42 =>
       Expr.load i32 (Arg.var p_42.fst) fun ld_3 =>
       Expr.let_
         { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var ld_3, Arg.imm 4, ()) }
         fun p_43 =>
       Expr.let_
         { sig := [i32, i32], code := OpCode.cmp CmpOp.ule i32 Ty.bool rfl,
           args := (Arg.var top_end, Arg.var p_43.fst, ()) } fun p_44 =>
       Expr.jnz (Arg.var p_44.fst) (Expr.ret (Arg.imm 0, ()))
         (body p_29 p_32 p_39 ld_3)) m0 := by
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hac := kittenSub_acap_bounds hE
  have hkh : (kittenHdrWords ks0).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h13 : (kittenHdrWords ks0)[52 / 4]'(by rw [hkh]; decide) = ks0.alen := rfl
  have h21 : (kittenHdrWords ks0)[84 / 4]'(by rw [hkh]; decide) = E.mv32 := by rw [← hmv]; rfl
  have h23 : (kittenHdrWords ks0)[92 / 4]'(by rw [hkh]; decide) = E.mc32 := hcl.max_cl_eq
  have hptr_co := k2a_ptr_cloff kPtr hE
  have hptr_cs := kcf_ptr_clsz kPtr hE
  have hptr_wt := kcf_ptr_wtail kPtr hE
  have hptr_ar : kPtr + BitVec.ofNat 64 (4 * E.oWTail) +
      BitVec.setWidth 64 ((3 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oArena) := kcf_ptr_arena kPtr hE
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [h21, h23, h13, hptr_co, hptr_cs, hptr_wt, hptr_ar]
      have hal4 : (ks0.alen + 4#32).toNat = ks0.alen.toNat + 4 := by
        unfold dimacsBound at hac; have := hcl.alen_le
        rw [BitVec.toNat_add, show (4#32 : BitVec 32).toNat = 4 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have htop_gt : ks0.alen.toNat + 4 < top_end.toNat := by
        have hc : ¬ top_end.toNat ≤ ((kittenHdrWords ks0)[52 / 4] + 4#32).toNat := by assumption
        rw [h13] at hc; omega
      exact hBody htop_gt

public theorem kitten_save_core_to_top_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec) :
    ∀ args m Q X, kittenSaveCoreToTopSpec args m Q X →
      Func.wp Γ kitten_save_core_to_top_body args m Q X := by
  rintro ⟨hp, top_end, ⟨⟩⟩ m0 Q X ⟨P, h, scr, R, hpre, hm0, hQ⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks0 := kittenStateOfScratch L scr
  let E := kittenSubOf L ks0.max_v.toNat
  let kPtr := L.kPtr h.scratch_buf
  have hL : L.Valid := kittenLayoutOfCap_valid hpre.scr_ge hpre.scratch_cap_lt
  have hE : E.Valid := kittenSubOf_valid hL ks0.max_v.toNat
  have hEcap : E.cap = L := kittenSubOf_cap L ks0.max_v.toNat
  have hinv : KittenInv E.cap P ks0 := by rw [hEcap]; exact hpre.inv
  have hmv : ks0.max_v = E.mv32 := by
    apply BitVec.eq_of_toNat_eq; rw [kittenSub_mv32_toNat hE]
    exact (kittenSubOf_effV hpre.inv.heff).symm
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hac := kittenSub_acap_bounds hE
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hpre.scr_ge
  have hscr_len' : scr.length = L.scrLen := hpre.scr_len.trans hL_scr.symm
  have htop_le : top_end.toNat ≤ E.acap := by
    have h1 := hpre.top_le
    rw [hcl.acap_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold dimacsBound at hac; omega)] at h1
    exact h1
  have hQ_zero : Q (0#32, ()) m0 := by
    refine hQ 0#32 scr m0 ⟨hpre.scr_len, fun _ _ => rfl, hpre.inv, Nat.zero_le _,
      fun h0 => by simp only [BitVec.toNat_zero] at h0; omega,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      kittenTailEq_refl L ks0, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ hi => by simp only [BitVec.toNat_zero] at hi; omega⟩ hm0
  let R' : Mem 64 → Prop := Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R
  have hm_hdr : (Eq (h.At hp) ⋆ KscMem E kPtr ks0 ks0.clSz ks0.arena
      (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)) m0 := by
    have hm1 := hm0; rw [array_scratch_eq_kitten hL hscr_len'] at hm1
    change (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆
      kittenMem E kPtr ks0) ⋆ R) m0 at hm1
    have hm2 : (Eq (h.At hp) ⋆ (kittenMem E kPtr ks0 ⋆
        (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R))) m0 := by fperm hm1
    rwa [kittenMem_eq_kscMem] at hm2
  have hQ_ar : ∀ (core_cnt : BitVec 32) (ar : List (BitVec 32)) (m' : Mem 64),
      ar.length = E.acap → core_cnt.toNat ≤ top_end.toNat →
      (0 < core_cnt.toNat → ks0.alen.toNat ≤ top_end.toNat - core_cnt.toNat) →
      (∀ i < ks0.alen.toNat, ar[i]? = ks0.arena[i]?) →
      (∀ i, top_end.toNat ≤ i → i < E.acap → ar[i]? = ks0.arena[i]?) →
      (∀ i < core_cnt.toNat, (ar[(top_end.toNat - core_cnt.toNat) + i]?.getD 0#32).toNat <
        ks0.nc.toNat) →
      KscMem E kPtr ks0 ks0.clSz ar R' m' → Q (core_cnt, ()) m' :=
    ksc_post_finish hpre hQ
  have hkh : (kittenHdrWords ks0).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h13 : (kittenHdrWords ks0)[52 / 4]'(by rw [hkh]; decide) = ks0.alen := rfl
  have h21 : (kittenHdrWords ks0)[84 / 4]'(by rw [hkh]; decide) = E.mv32 := by rw [← hmv]; rfl
  have h23 : (kittenHdrWords ks0)[92 / 4]'(by rw [hkh]; decide) = E.mc32 := hcl.max_cl_eq
  have h26 : (kittenHdrWords ks0)[104 / 4]'(by rw [hkh]; decide) = ks0.hdrTail[1]?.getD 0#32 := by
    have h1 : 1 < ks0.hdrTail.length := by rw [hsh.hdrTail_len]; omega
    rw [List.getElem?_eq_getElem h1, Option.getD_some]; rfl
  have hkPtr_eq : h.scratch_buf +
      BitVec.setWidth 64 ((1280 : BitVec 32) +
        (BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)) <<<
          OfNat.ofNat 1)) * 4 =
      kPtr := ksc_kPtr_eq h hL
  have hptr_co := k2a_ptr_cloff kPtr hE
  have hptr_cs := kcf_ptr_clsz kPtr hE
  have hptr_wt := kcf_ptr_wtail kPtr hE
  have hptr_ar : kPtr + BitVec.ofNat 64 (4 * E.oWTail) +
      BitVec.setWidth 64 ((3 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oArena) := kcf_ptr_arena kPtr hE
  have hm_ksc : KscMem E kPtr ks0 ks0.clSz ks0.arena R' m0 := by
    unfold KscMem at hm_hdr ⊢; dsimp only [R']; fperm hm_hdr
  clear hm0 hL hEcap hL_scr hscr_len' hpre hQ
  revert hE hinv hmv hsh hcl hac htop_le hQ_zero hm_hdr hQ_ar hkh h13 h21 h23 h26 hkPtr_eq
    hptr_co hptr_cs hptr_wt hptr_ar hm_ksc
  generalize E = _E; generalize ks0 = _ks0; generalize kPtr = _kPtr; generalize R' = _R'
  clear R' kPtr ks0 E
  revert _R' _kPtr _ks0 _E
  intro E ks0 kPtr R' hE hinv hmv hsh hcl hac htop_le hQ_zero hm_hdr hQ_ar hkh h13 h21 h23
    h26 hkPtr_eq hptr_co hptr_cs hptr_wt hptr_ar hm_ksc
  dsimp only [Func.wp, kitten_save_core_to_top_body]
  sym =>
    fstep; fstep
    ftactic =>
      apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hMaxV
      dsimp only [kittenMaxVarsSpec]
      sym =>
        fstep; fstep
        ftactic =>
          refine ⟨fun _ => ?_, fun _ => ?_⟩
          · sym => fstep; ftactic => exact hQ_zero
          · sym =>
              fstep; fstep; fstep; fstep; fstep; fstep; fstep
              ftactic =>
                dsimp only
                rw [hkPtr_eq]
                clear hm_hdr
                sym =>
                  fstep; fstep; fstep; fstep; fstep
                  ftactic =>
                    refine ⟨fun _ => ?_, fun hrref_f => ?_⟩
                    · sym => fstep; ftactic => exact hQ_zero
                    · have hrref_ne : ks0.hdrTail[1]?.getD 0#32 ≠ 0xFFFFFFFF#32 := by
                        rw [h26] at hrref_f
                        simpa [Arg.val, liftCmp, CmpOp.evalBits] using hrref_f
                      have hrref_lt : (ks0.hdrTail[1]?.getD 0#32).toNat < ks0.nc.toNat := by
                        rcases hcl.fail_cid_ok with hff | hlt
                        · exfalso
                          have h1 : 1 < ks0.hdrTail.length := by rw [hsh.hdrTail_len]; omega
                          rw [List.getElem?_eq_getElem h1, Option.getD_some] at hff hrref_ne
                          exact hrref_ne hff
                        · exact hlt
                      refine ksc_ptr_setup_wp hE hinv hmv hQ_zero hm_ksc fun htop_gt => ?_
                      dsimp only
                      rw [h26]
                      exact ksc_main_body_wp hE hinv hmv htop_le hrref_lt htop_gt hm_ksc hQ_ar

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
