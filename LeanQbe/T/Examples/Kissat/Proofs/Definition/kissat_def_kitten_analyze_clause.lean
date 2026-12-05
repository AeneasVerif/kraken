/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze_clause
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_analyze_clause`
(`Proofs.Definition.kissat_def_kitten_analyze_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private def AnaClKeep (scr0 : List (BitVec 32)) (mv : Nat) (scr : List (BitVec 32)) : Prop :=
  scr.length = scr0.length ∧
  ∀ idx < scr0.length,
    idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
    (idx < 4224 + 6 * mv ∨ 4224 + 9 * mv ≤ idx) →
    (idx < 4224 + 43 * mv ∨ 4224 + 45 * mv ≤ idx) →
    scr[idx]? = scr0[idx]?

private theorem anaClKeep_eq_hdr {scr0 scra scr' : List (BitVec 32)} {mv idx : Nat}
    {v : BitVec 32} (heq : scr' = scra.set idx v)
    (hidx : idx = 16832 / 4 ∨ idx = 16836 / 4 ∨ idx = 16840 / 4 ∨ idx = 16848 / 4)
    (hk : AnaClKeep scr0 mv scra) :
    AnaClKeep scr0 mv scr' :=
  heq ▸ ⟨by simp [hk.1], fun i hi h08 h09 h10 h12 ha hb => by
    unfold fkhNana at h08; unfold fkhNkl at h09; unfold fkhNres at h10; unfold fkhOpen at h12
    rw [List.getElem?_set_ne (by rcases hidx with rfl | rfl | rfl | rfl <;> omega)]
    exact hk.2 i hi h08 h09 h10 h12 ha hb⟩

private theorem anaClKeep_eq_k {scr0 scra scr' : List (BitVec 32)} {mv : BitVec 32} (k : Nat)
    {x v : BitVec 32}
    (heq : scr' = scra.set (4224#32 + BitVec.ofNat 32 k * mv + x).toNat v)
    (hmv : mv.toNat ≤ 8192) (hk_bd : (6 ≤ k ∧ k ≤ 8) ∨ k = 43)
    (hx : x.toNat < 2 * mv.toNat) (hle : 6 ≤ k ∧ k ≤ 8 → x.toNat < mv.toNat)
    (hk : AnaClKeep scr0 mv.toNat scra) :
    AnaClKeep scr0 mv.toNat scr' := by
  refine heq ▸ ⟨by simp [hk.1], fun idx hi h08 h09 h10 h12 ha hb => ?_⟩
  have hne : (4224#32 + BitVec.ofNat 32 k * mv + x).toNat ≠ idx := by
    rw [fa1_k6_off_add mv x (k := k) hmv (by omega) (by omega)]
    rcases hk_bd with ⟨h1, h2⟩ | rfl
    · have := hle ⟨h1, h2⟩
      have hk_lo : 6 * mv.toNat ≤ k * mv.toNat := Nat.mul_le_mul_right mv.toNat h1
      have hk_hi : k * mv.toNat ≤ 8 * mv.toNat := Nat.mul_le_mul_right mv.toNat h2
      omega
    · omega
  rw [List.getElem?_set_ne hne]
  exact hk.2 idx hi h08 h09 h10 h12 ha hb

@[reducible] private def anaClImmPtr {ts : List Ty} (pScr : BitVec 64) (idx : BitVec 32)
    (k : Val i64 → Expr Val Cont ts) : Expr Val Cont ts :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm idx, ()) } fun p1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p1.fst, Arg.imm 4, ()) } fun p2 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var pScr, Arg.var p2.fst, ()) } fun p3 => k p3.fst

@[reducible] private def anaClIncImm (pScr : BitVec 64) (idx : BitVec 32)
    (k : Expr Val Cont []) : Expr Val Cont [] :=
  anaClImmPtr pScr idx fun pa =>
  anaClImmPtr pScr idx fun pb =>
  Expr.load i32 (Arg.var pb) fun ld =>
  Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
              args := (Arg.var ld, Arg.imm 1, ()) } fun p1 =>
  Expr.store (Arg.var p1.fst) (Arg.var pa) k

private def anaClVlvl0Expr (pScr : BitVec 64)
    (mv max_orig clvl o_rsn o_kl o_res l v vlvl : BitVec 32)
    (Jstep : Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump Jstep ()) Blocks.nil)
    fun Js =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
              args := (Arg.var vlvl, Arg.imm 0, ()) } fun p =>
  Expr.jnz (Arg.var p.fst)
    (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                 args := (Arg.var o_rsn, Arg.var v, ()) } fun p =>
     Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var pScr, Arg.var p.fst, ()) } fun p =>
     Expr.load i32 (Arg.var p.fst) fun ld =>
     Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump Js.fst ()) Blocks.nil)
       fun Js =>
     Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                 args := (Arg.var ld, Arg.imm 4294967295, ()) } fun p =>
     Expr.jnz (Arg.var p.fst)
       (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump Js.fst ()) Blocks.nil)
          fun Js =>
        anaClImmPtr pScr 4210 fun p1 =>
        Expr.load i32 (Arg.var p1) fun ld_1 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                    args := (Arg.var ld_1, Arg.var max_orig, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (anaClImmPtr pScr 4210 fun p2 =>
           Expr.load i32 (Arg.var p2) fun ld_2 =>
           Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var o_res, Arg.var ld_2, ()) } fun p =>
           Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                       args := (Arg.var p.fst, ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var pScr, Arg.var p.fst, ()) } fun p =>
           Expr.store (Arg.var ld) (Arg.var p.fst) (anaClIncImm pScr 4210 (Expr.jump Js.fst ())))
          (anaClImmPtr pScr 4210 fun p2 =>
           Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var max_orig, Arg.imm 1, ()) } fun p_1 =>
           Expr.store (Arg.var p_1.fst) (Arg.var p2) (Expr.jump Js.fst ())))
       (Expr.jump Js.fst ()))
    (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump Js.fst ()) Blocks.nil)
       fun Js =>
     Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                 args := (Arg.var vlvl, Arg.var clvl, ()) } fun p =>
     Expr.jnz (Arg.var p.fst)
       (anaClIncImm pScr 4212 (Expr.jump Js.fst ()))
       (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump Js.fst ()) Blocks.nil)
          fun Js =>
        anaClImmPtr pScr 4209 fun p1 =>
        Expr.load i32 (Arg.var p1) fun ld =>
        Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                    args := (Arg.var ld, Arg.var mv, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (anaClImmPtr pScr 4209 fun p2 =>
           Expr.load i32 (Arg.var p2) fun ld_1 =>
           Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var o_kl, Arg.var ld_1, ()) } fun p =>
           Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                       args := (Arg.var p.fst, ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var pScr, Arg.var p.fst, ()) } fun p =>
           Expr.store (Arg.var (t := i32) l) (Arg.var p.fst)
             (anaClIncImm pScr 4209 (Expr.jump Js.fst ())))
          (Expr.jump Js.fst ())))

private theorem anaCl_vlvl0_wp (Γ : Env) (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop)
    (Q : Post []) (X : XPost) (scr scr_in : List (BitVec 32))
    (mv nv clvl l v vlvl : BitVec 32) (ma : Mem 64) (Jstep : Cont [])
    (hmv_hi : mv.toNat ≤ 8192) (hnv_le : nv.toNat ≤ mv.toNat)
    (hbase : 4224 + 47 * mv.toNat ≤ scr.length) (hv_lt : v.toNat < nv.toNat)
    (hka : AnaClKeep scr mv.toNat scr_in)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) ma)
    (hJstep : ∀ mj, (∃ scrb : List (BitVec 32), AnaClKeep scr mv.toNat scrb ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mj) →
      wp Γ Q X (Expr.jump Jstep ()) mj) :
    wp Γ Q X (anaClVlvl0Expr h.scratch_buf mv (mv <<< 1#32) clvl (4224#32 + mv)
      (4224#32 + 8#32 * mv) (4224#32 + 43#32 * mv) l v vlvl Jstep) ma := by
  have hla : scr_in.length = scr.length := hka.1
  have h4210_lt : 4210 < scr_in.length := by omega
  have h4209_lt : 4209 < scr_in.length := by omega
  have h4212_lt : 4212 < scr_in.length := by omega
  let invA : Mem 64 → Prop := fun m1 =>
    ∃ scr1 : List (BitVec 32), AnaClKeep scr mv.toNat scr1 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1
  dsimp only [anaClVlvl0Expr, anaClImmPtr, anaClIncImm]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0 invA (fun _ mj h => by sym => fsteps; ftactic => exact hJstep mj h) ?_
      intro Js hJs
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hrs_n : (4224#32 + mv + v).toNat = 4224 + mv.toNat + v.toNat := by
              have h1 := fa1_k6_off_add mv v (k := 1) hmv_hi (by decide) (by omega)
              rw [show BitVec.ofNat 32 1 = 1#32 from rfl, BitVec.one_mul, Nat.one_mul] at h1
              exact h1
            have hrs_lt : (4224#32 + mv + v).toNat < scr_in.length := by rw [hla, hrs_n]; omega
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join0 invA ?_ ?_
                · rintro _ m5 h; sym => fsteps
                · intro J5 hJ5
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_join0 invA ?_ ?_
                        · rintro _ m6 h; sym => fsteps
                        · intro J6 hJ6
                          sym =>
                            fsteps
                            · ftactic =>
                                have hhc : (scr_in[4210]'h4210_lt).toNat <
                                    (mv <<< 1#32).toNat := by assumption
                                have hnres_lt : (scr_in[4210]'h4210_lt).toNat < 2 * mv.toNat := by
                                  rwa [fa1_bv32_shl1 (x := mv) (by omega)] at hhc
                                have hres_n :
                                    (4224#32 + 43#32 * mv + scr_in[4210]'h4210_lt).toNat =
                                      4224 + 43 * mv.toNat + (scr_in[4210]'h4210_lt).toNat :=
                                  fa1_k6_off_add mv _ (k := 43) hmv_hi (by decide) (by omega)
                                refine ⟨_, ?_, by framecalc⟩
                                refine anaClKeep_eq_hdr (by assumption)
                                  (Or.inr (Or.inr (Or.inl rfl))) ?_
                                exact anaClKeep_eq_k 43 (by assumption) hmv_hi (Or.inr rfl)
                                  (by omega) (fun _ => by omega) hka
                            · ftactic =>
                                refine ⟨_, anaClKeep_eq_hdr (by assumption)
                                  (Or.inr (Or.inr (Or.inl rfl))) hka, by framecalc⟩
                    · ftactic => exact ⟨scr_in, hka, hma⟩
        · ftactic =>
            refine wp_join0 invA ?_ ?_
            · rintro _ mj h; sym => fsteps
            · intro Js1 hJs1
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine ⟨_, anaClKeep_eq_hdr (by assumption)
                      (Or.inr (Or.inr (Or.inr rfl))) hka, by framecalc⟩
                · ftactic =>
                    refine wp_join0 invA ?_ ?_
                    · rintro _ mj h; sym => fsteps
                    · intro Js2 hJs2
                      sym =>
                        fsteps
                        · ftactic =>
                            have hhc : (scr_in[4209]'h4209_lt).toNat < mv.toNat := by assumption
                            have hkl_n : (4224#32 + 8#32 * mv + scr_in[4209]'h4209_lt).toNat =
                                4224 + 8 * mv.toNat + (scr_in[4209]'h4209_lt).toNat :=
                              fa1_k6_off_add mv _ (k := 8) hmv_hi (by decide) (by omega)
                            refine ⟨_, ?_, by framecalc⟩
                            refine anaClKeep_eq_hdr (by assumption) (Or.inr (Or.inl rfl)) ?_
                            exact anaClKeep_eq_k 8 (by assumption) hmv_hi
                              (Or.inl ⟨by omega, by omega⟩) (by omega) (fun _ => by omega) hka
                        · ftactic => exact ⟨scr_in, hka, hma⟩

@[reducible] private def anaClOffPtr {ts : List Ty} (pScr : BitVec 64) (base idx : Val i32)
    (k : Val i64 → Expr Val Cont ts) : Expr Val Cont ts :=
  Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
              args := (Arg.var base, Arg.var idx, ()) } fun p =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p1.fst, Arg.imm 4, ()) } fun p2 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var pScr, Arg.var p2.fst, ()) } fun p3 => k p3.fst

private def anaClLoopExpr (pScr : BitVec 64)
    (mv nv clvl off sz skip_v : BitVec 32) : Expr Val Cont [] :=
  let o_rsn := 4224#32 + mv
  let o_flags := 4224#32 + 6#32 * mv
  let o_ana := 4224#32 + 7#32 * mv
  let o_kl := 4224#32 + 8#32 * mv
  let o_res := 4224#32 + 43#32 * mv
  let o_arena := 4224#32 + 47#32 * mv
  Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                args := (Arg.var p.fst, Arg.var sz, ()) } fun p_1 =>
    Expr.jnz (Arg.var p_1.fst)
      (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                   args := (Arg.var o_arena, Arg.var off, ()) } fun p_2 =>
       anaClOffPtr pScr p_2.fst p.fst fun p_6 =>
       Expr.load i32 (Arg.var p_6) fun ld =>
       Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                   args := (Arg.var ld, Arg.imm 1, ()) } fun p_7 =>
       Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
         Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
         Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
       Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                   args := (Arg.var p_7.fst, Arg.var nv, ()) } fun p =>
       Expr.jnz (Arg.var p.fst)
         (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                      args := (Arg.var p_7.fst, Arg.var skip_v, ()) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (anaClOffPtr pScr o_flags p_7.fst fun p_f =>
             Expr.load i32 (Arg.var p_f) fun ld_1 =>
             Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                         args := (Arg.var ld_1, Arg.imm 2, ()) } fun p =>
             Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                         args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
             Expr.jnz (Arg.var p.fst)
               (anaClOffPtr pScr o_flags p_7.fst fun p_w =>
                anaClOffPtr pScr o_flags p_7.fst fun p_r =>
                Expr.load i32 (Arg.var p_r) fun ld_2 =>
                Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                            args := (Arg.var ld_2, Arg.imm 2, ()) } fun p =>
                Expr.store (Arg.var p.fst) (Arg.var p_w)
                  (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                     anaClOffPtr pScr 4224#32 p_7.fst fun p_l =>
                     Expr.load i32 (Arg.var p_l) fun ld_vlvl =>
                     anaClVlvl0Expr pScr mv (mv <<< 1#32) clvl o_rsn o_kl o_res
                       ld p_7.fst ld_vlvl Js.fst) Blocks.nil) fun Ja =>
                   anaClImmPtr pScr 4208 fun p1 =>
                   Expr.load i32 (Arg.var p1) fun ld_nana =>
                   Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool
                                 (by decide),
                               args := (Arg.var ld_nana, Arg.var mv, ()) } fun p =>
                   Expr.jnz (Arg.var p.fst)
                     (anaClImmPtr pScr 4208 fun p2 =>
                      Expr.load i32 (Arg.var p2) fun ld_nana2 =>
                      anaClOffPtr pScr o_ana ld_nana2 fun p_a =>
                      Expr.store (Arg.var p_7.fst) (Arg.var p_a)
                        (anaClIncImm pScr 4208 (Expr.jump Ja.fst ())))
                     (Expr.jump Ja.fst ())))
               (Expr.jump Js.fst ()))
            (Expr.jump Js.fst ()))
         (Expr.jump Js.fst ()))
      (Expr.ret ())) Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem anaCl_loop_wp (Γ : Env) (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop)
    (Q : Post []) (X : XPost) (scr scr1 : List (BitVec 32))
    (mv nv clvl off sz skip_v acap : BitVec 32) (m1 : Mem 64)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192) (hnv_le : nv.toNat ≤ mv.toNat)
    (hsz_le : sz.toNat ≤ 65535) (hos_le : off.toNat + sz.toNat ≤ acap.toNat)
    (hfit : 4224 + 47 * mv.toNat + acap.toNat ≤ scr.length)
    (hbase : 4224 + 47 * mv.toNat ≤ scr.length) (hlt30 : scr.length < 2 ^ 30)
    (hk1 : AnaClKeep scr mv.toNat scr1)
    (hm1 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
    (hQ_fin : ∀ (scrl : List (BitVec 32)) (ml : Mem 64),
      scrl.length = scr.length → AnaClKeep scr mv.toNat scrl →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrl ⋆ R) ml → Q () ml) :
    wp Γ Q X (anaClLoopExpr h.scratch_buf mv nv clvl off sz skip_v) m1 := by
  let invA : Mem 64 → Prop := fun m' =>
    ∃ scr' : List (BitVec 32), AnaClKeep scr mv.toNat scr' ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m'
  dsimp only [anaClLoopExpr, anaClOffPtr, anaClImmPtr, anaClIncImm]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_group (ts := [i32])
        (fun rem (i, ()) ml => ∃ scrl : List (BitVec 32),
          i.toNat ≤ sz.toNat ∧ rem = sz.toNat - i.toNat ∧
          AnaClKeep scr mv.toNat scrl ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrl ⋆ R) ml)
        ?_ (fun Li hLi => by
          sym =>
            fsteps
            ftactic => exact hLi sz.toNat (0#32, ()) m1 ⟨scr1, Nat.zero_le _, by simp, hk1, hm1⟩)
      rintro Li rem ⟨i, ⟨⟩⟩ ml hLi ⟨scrl, hi_le, hrem, hkl, hml⟩
      subst hrem
      have hll : scrl.length = scr.length := hkl.1
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hi_lt : i.toNat < sz.toNat := by assumption
            have hi1 : (i + 1#32).toNat = i.toNat + 1 := fa1_bv32_add1 (by omega)
            have har_n : (4224#32 + 47#32 * mv + off + i).toNat =
                4224 + 47 * mv.toNat + off.toNat + i.toNat :=
              fa1_k6_off_add2 mv off i hmv_hi (by decide) (by omega)
            have har_lt : (4224#32 + 47#32 * mv + off + i).toNat < scrl.length := by
              rw [hll, har_n]; omega
            let l := scrl[(4224#32 + 47#32 * mv + off + i).toNat]'har_lt
            let v := l >>> 1#32
            refine wp_join0 invA
              (fun _ mj ⟨scrj, hkj, hmj⟩ => by
                sym =>
                  fsteps
                  ftactic =>
                    exact hLi (sz.toNat - (i + 1#32).toNat) (i + 1#32, ()) mj
                      (by omega) ⟨scrj, by omega, rfl, hkj, hmj⟩)
              ?_
            intro Jstep hJstep
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have har_mod : (4224 + 47 % 2 ^ 32 * mv.toNat + off.toNat + i.toNat) % 2 ^ 32 =
                      (4224#32 + 47#32 * mv + off + i).toNat := by
                    rw [har_n]; apply Nat.mod_eq_of_lt; omega
                  have hget_l : scrl[(4224 + 47 % 2 ^ 32 * mv.toNat + off.toNat + i.toNat) %
                        2 ^ 32]'(by rw [har_mod]; exact har_lt) = l := by
                    rw [← Option.some_inj,
                      ← List.getElem?_eq_getElem (by rw [har_mod]; exact har_lt),
                      har_mod, List.getElem?_eq_getElem har_lt]
                  have hv_lt : v.toNat < nv.toNat := by
                    have hhc : (scrl[(4224 + 47 % 2 ^ 32 * mv.toNat + off.toNat + i.toNat) %
                          2 ^ 32]'(by rw [har_mod]; exact har_lt) >>> 1#32).toNat < nv.toNat := by
                      assumption
                    rw [hget_l] at hhc; exact hhc
                  have hfl_n : (4224#32 + 6#32 * mv + v).toNat = 4224 + 6 * mv.toNat + v.toNat :=
                    fa1_k6_off_add mv v (k := 6) hmv_hi (by decide) (by omega)
                  have hfl_lt : (4224#32 + 6#32 * mv + v).toNat < scrl.length := by
                    rw [hll, hfl_n]; omega
                  refine wp_join0 invA
                    (fun _ ma ⟨scra, hka, hma⟩ => by
                      have hla : scra.length = scr.length := hka.1
                      have hlvl_n : (4224#32 + v).toNat = 4224 + v.toNat := by
                        have h1 := fa1_k6_off_add mv v (k := 0) hmv_hi (by decide) (by omega)
                        rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.zero_mul,
                          BitVec.add_zero, Nat.zero_mul, Nat.add_zero] at h1
                        exact h1
                      have hlvl_lt : (4224#32 + v).toNat < scra.length := by
                        rw [hla, hlvl_n]; omega
                      sym =>
                        fsteps
                        ftactic =>
                          exact anaCl_vlvl0_wp Γ h hp R Q X scr scra mv nv clvl l v _ ma Jstep
                            hmv_hi hnv_le hbase hv_lt hka hma hJstep)
                    ?_
                  intro Ja hJa
                  sym =>
                    fsteps
                    · ftactic =>
                        refine ⟨_, ?_, by framecalc⟩
                        refine anaClKeep_eq_hdr (by assumption) (Or.inl rfl) ?_
                        refine anaClKeep_eq_k 7 (by assumption) hmv_hi
                          (Or.inl ⟨by decide, by decide⟩)
                          (Nat.lt_trans (by assumption) (by omega)) (fun _ => by assumption) ?_
                        exact anaClKeep_eq_k 6 (by assumption) hmv_hi
                          (Or.inl ⟨by decide, by decide⟩) (by omega)
                          (fun _ => Nat.lt_of_lt_of_le hv_lt hnv_le) hkl
                    · ftactic =>
                        refine ⟨_, ?_, by framecalc⟩
                        exact anaClKeep_eq_k 6 (by assumption) hmv_hi
                          (Or.inl ⟨by omega, by omega⟩) (by omega)
                          (fun _ => Nat.lt_of_lt_of_le hv_lt hnv_le) hkl
              · ftactic => exact ⟨scrl, hkl, hml⟩
              · ftactic => exact ⟨scrl, hkl, hml⟩
              · ftactic => exact ⟨scrl, hkl, hml⟩
        · ftactic => exact hQ_fin scrl ml hll hkl hml

/-- FrameCalc WP soundness proof of `kissat_def_kitten_analyze_clause` against
`defKittenAnalyzeClauseSpec`. -/
public theorem kissat_def_kitten_analyze_clause_wp (Γ : Env) :
    ∀ a m Q X, defKittenAnalyzeClauseSpec a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_clause_body a m Q X := by
  rintro ⟨hp, cid, skip_v, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hm, hQ⟩
  have hmv_lo : 256 ≤ (scr[fkhMaxV]?.getD 0#32).toNat := fidK6BufOk_mv_lo hok
  have hmv_hi : (scr[fkhMaxV]?.getD 0#32).toNat ≤ 8192 := fidK6BufOk_mv_hi hok
  have hfit : 4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + (scr[fkhAcap]?.getD 0#32).toNat ≤
      scr.length := fidK6BufOk_fit hok
  have hlt30 : scr.length < 2 ^ 30 := fidK6BufOk_len_lt hok
  have hnc_le : (scr[fkhNc]?.getD 0#32).toNat ≤ 4 * (scr[fkhMaxV]?.getD 0#32).toNat :=
    fidK6BufOk_nc_le hok
  have h4214 : 4214 < scr.length := by unfold fkhMaxV at *; omega
  have h4193 : 4193 < scr.length := by omega
  have h4192 : 4192 < scr.length := by omega
  have h4207 : 4207 < scr.length := by omega
  let mv := scr[4214]'h4214
  let nc := scr[4193]'h4193
  let nv := scr[4192]'h4192
  let acap := scr[4207]'h4207
  have hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv := by
    unfold fkhMaxV; rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  have hac_eq : scr[fkhAcap]?.getD 0#32 = acap := by
    unfold fkhAcap; rw [List.getElem?_eq_getElem h4207, Option.getD_some]
  have hnc_eq : scr[fkhNc]?.getD 0#32 = nc := by
    unfold fkhNc; rw [List.getElem?_eq_getElem h4193, Option.getD_some]
  rw [hmv_eq] at hmv_lo hmv_hi hfit hnc_le
  rw [hac_eq] at hfit
  rw [hnc_eq] at hnc_le
  have hret_noop : Q () m := hQ scr m rfl (fun _ _ _ _ _ _ _ _ => rfl) hm
  unfold Func.wp kissat_def_kitten_analyze_clause_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret_noop
    · ftactic => exact hret_noop
    · ftactic => exact hret_noop
    · ftactic => exact hret_noop
    · ftactic =>
        have hcid_lt : cid.toNat < nc.toNat := by
          have hnot : ¬ scr[16772 / 4].toNat ≤ cid.toNat := by assumption
          change ¬ nc.toNat ≤ cid.toNat at hnot; omega
        have hnv_le : nv.toNat ≤ mv.toNat := by
          have hnot : ¬ scr[16856 / 4].toNat < scr[16768 / 4].toNat := by assumption
          change ¬ mv.toNat < nv.toNat at hnot; omega
        have hco_n : (4224#32 + 29#32 * mv + cid).toNat = 4224 + 29 * mv.toNat + cid.toNat :=
          fa1_k6_off_add mv cid hmv_hi (by decide) (by omega)
        have hcm_n : (4224#32 + 33#32 * mv + cid).toNat = 4224 + 33 * mv.toNat + cid.toNat :=
          fa1_k6_off_add mv cid hmv_hi (by decide) (by omega)
        have hco_lt : (4224#32 + 29#32 * mv + cid).toNat < scr.length := by rw [hco_n]; omega
        have hcm_lt : (4224#32 + 33#32 * mv + cid).toNat < scr.length := by rw [hcm_n]; omega
        let off := scr[(4224#32 + 29#32 * mv + cid).toNat]'hco_lt
        let cm := scr[(4224#32 + 33#32 * mv + cid).toNat]'hcm_lt
        let sz := cm &&& 0xFFFF#32
        have hsz_le : sz.toNat ≤ 65535 := fa1_bv32_and_ffff_le cm
        have hcl_ok := hok.2.2.2.2.2.2 cid.toNat (by rw [hnc_eq]; exact hcid_lt)
        dsimp only at hcl_ok
        rw [hmv_eq, hac_eq] at hcl_ok
        have hoff_eq : scr[4224 + 29 * mv.toNat + cid.toNat]?.getD 0#32 = off := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          dsimp only [off]; congr 1; exact hco_n.symm
        have hcm_eq : scr[4224 + 33 * mv.toNat + cid.toNat]?.getD 0#32 = cm := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          dsimp only [cm]; congr 1; exact hcm_n.symm
        rw [hoff_eq, hcm_eq] at hcl_ok
        have hos_le : off.toNat + sz.toNat ≤ acap.toNat := hcl_ok.1
        have hbase : 4224 + 47 * mv.toNat ≤ scr.length := by omega
        have hQ_fin : ∀ (scrl : List (BitVec 32)) (ml : Mem 64),
            scrl.length = scr.length → AnaClKeep scr mv.toNat scrl →
            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrl ⋆ R) ml → Q () ml := by
          intro scrl ml hll hkl hml
          refine hQ scrl ml hll (fun idx hi h08 h09 h10 h12 ha hb => ?_) hml
          rw [hmv_eq] at ha hb
          exact hkl.2 idx hi h08 h09 h10 h12 ha hb
        clear hok hcl_ok hQ hret_noop hmv_eq hac_eq hnc_eq hoff_eq hcm_eq
        let invA : Mem 64 → Prop := fun m1 =>
          ∃ scr1 : List (BitVec 32), AnaClKeep scr mv.toNat scr1 ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1
        refine wp_join0 invA
          (fun _ m1 ⟨scr1, hk1, hm1⟩ => by
            dsimp only [Blocks.get]
            exact anaCl_loop_wp Γ h hp R Q X scr scr1 mv nv (scr[4195]'(by omega))
              off sz skip_v acap m1 hmv_lo hmv_hi hnv_le hsz_le hos_le hfit hbase hlt30
              hk1 hm1 hQ_fin)
          (fun J1 hJ1 => by
            sym =>
              fsteps
              · ftactic =>
                  have hhc : (scr[16840 / 4]).toNat <
                      (scr[16856 / 4] <<< 1#32).toNat := by assumption
                  change (scr[4210]'(by omega)).toNat < (mv <<< 1#32).toNat at hhc
                  have hnres_lt : (scr[4210]'(by omega)).toNat < 2 * mv.toNat := by
                    rwa [fa1_bv32_shl1 (x := mv) (by omega)] at hhc
                  have hres_n : (4224#32 + 43#32 * mv + scr[4210]'(by omega)).toNat =
                      4224 + 43 * mv.toNat + (scr[4210]'(by omega)).toNat :=
                    fa1_k6_off_add mv _ (k := 43) hmv_hi (by decide) (by omega)
                  refine ⟨_, ?_, by framecalc⟩
                  refine anaClKeep_eq_hdr (by assumption) (Or.inr (Or.inr (Or.inl rfl))) ?_
                  exact anaClKeep_eq_k 43 (by assumption) hmv_hi
                    (Or.inr rfl) (by omega) (fun _ => by omega)
                    ⟨rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
              · ftactic =>
                  exact ⟨_, anaClKeep_eq_hdr (by assumption) (Or.inr (Or.inr (Or.inl rfl)))
                    ⟨rfl, fun _ _ _ _ _ _ _ _ => rfl⟩, by framecalc⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Definition