/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_instantiate
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.VivRel
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.InstHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.InstCalls
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.FinishHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.CommitHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.CommitHelpers2
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_vivify_instantiate` (`Proofs.Vivify.kissat_vivify_instantiate`)
-/

set_option autoImplicit false set_option framecalc.check true
set_option framecalc.canonAddr true set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap open LeanQbe.T
open LeanQbe.T.FC open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Tiers open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

private theorem inst_lshr1 (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem inst_kp_false_lvl0 {vals : List (BitVec 8)} {lvl : List (BitVec 32)}
    {lit cl v : BitVec 32} (hdom : vals[cl.toNat]?.getD 0#8 = 0#8 ∨
      vals[cl.toNat]?.getD 0#8 = 1#8 ∨ vals[cl.toNat]?.getD 0#8 = 0xFF#8)
    (heq : v = cl) (hv : cl.toNat < vals.length) (hl : cl.toNat / 2 < lvl.length)
    (hs : (BitVec.signExtend 32 (vals[v.toNat]'(by rw [heq]; exact hv))).slt 0#32 = true)
    (hl0 : (lvl[v.toNat / 2]'(by rw [heq]; exact hl)) = 0#32) :
    instKeepPred vals lvl lit cl = false := by
  subst v
  have hv_ff := (inst_bv8_sext32_slt0_iff hdom).mp
    (by rwa [List.getElem?_eq_getElem hv, Option.getD_some])
  have hl_get : (lvl[cl.toNat / 2]?.getD 0#32).toNat = 0 := by
    rw [List.getElem?_eq_getElem hl, Option.getD_some, hl0]; rfl
  unfold instKeepPred; simp [hv_ff, hl_get]

private theorem inst_kp_true_lvl_ne {vals : List (BitVec 8)} {lvl : List (BitVec 32)}
    {lit cl v : BitVec 32} (hdom : vals[cl.toNat]?.getD 0#8 = 0#8 ∨
      vals[cl.toNat]?.getD 0#8 = 1#8 ∨ vals[cl.toNat]?.getD 0#8 = 0xFF#8)
    (hne : ¬cl = lit) (heq : v = cl) (hv : cl.toNat < vals.length)
    (hl : cl.toNat / 2 < lvl.length)
    (hs : (BitVec.signExtend 32 (vals[v.toNat]'(by rw [heq]; exact hv))).slt 0#32 = true)
    (hl_ne : ¬(lvl[v.toNat / 2]'(by rw [heq]; exact hl)) = 0#32) :
    instKeepPred vals lvl lit cl = true := by
  subst v
  have hv_ff := (inst_bv8_sext32_slt0_iff hdom).mp
    (by rwa [List.getElem?_eq_getElem hv, Option.getD_some])
  have hl_ne' : (lvl[cl.toNat / 2]?.getD 0#32).toNat ≠ 0 := by
    rw [List.getElem?_eq_getElem hl, Option.getD_some]
    intro h0; exact hl_ne (BitVec.eq_of_toNat_eq h0)
  unfold instKeepPred; simp [hne, hv_ff, hl_ne']

private theorem inst_kp_true_nslt {vals : List (BitVec 8)} {lvl : List (BitVec 32)}
    {lit cl v : BitVec 32} (hdom : vals[cl.toNat]?.getD 0#8 = 0#8 ∨
      vals[cl.toNat]?.getD 0#8 = 1#8 ∨ vals[cl.toNat]?.getD 0#8 = 0xFF#8)
    (hne : ¬cl = lit) (heq : v = cl) (hv : cl.toNat < vals.length)
    (hcf : (BitVec.signExtend 32 (vals[v.toNat]'(by rw [heq]; exact hv))).slt 0#32 = false) :
    instKeepPred vals lvl lit cl = true := by
  subst v
  have hvv := inst_bv8_sext32_slt0_iff hdom
  rw [List.getElem?_eq_getElem hv, Option.getD_some] at hvv
  have hv_nff : vals[cl.toNat]?.getD 0#8 ≠ 0xFF#8 := by
    rw [List.getElem?_eq_getElem hv, Option.getD_some]
    intro heqv; exact absurd (hcf.symm.trans (hvv.mpr heqv)) (by decide)
  unfold instKeepPred; simp [hne, hv_nff]

/-! ## 4. Branch A & Branch B WP Sub-Proofs -/

private theorem inst_bin_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {hp ar_ptr val_ptr
      lvl_ptr : BitVec 64} {cref old_sz lit : BitVec 32} {h : FullHdr} {ar : List (BitVec 32)}
      {vals : List (BitVec 8)} {lvl : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {K :
      Val i32 → Val i32 → Val i32 → Expr Val Cont [i64]} (hcv : h.cur_vars.toNat ≤
      h.max_vars.toNat) (hmv : h.max_vars.toNat < 2 * dimacsBound) (har_bd : cref.toNat + 3 +
      old_sz.toNat ≤ ar.length) (_har_max : cref.toNat + 3 + old_sz.toNat < 2 * dimacsBound)
      (hvals_len : vals.length = 2 * h.max_vars.toNat) (hlvl_len : lvl.length =
      h.max_vars.toNat) (hlits_lt : ∀ k < old_sz.toNat, (ar[cref.toNat + 3 + k]?.getD
      0#32).toNat < 2 * h.cur_vars.toNat) (hdom : ∀ q < 2 * h.cur_vars.toNat, vals[q]?.getD
      0#8 = 0#8 ∨ vals[q]?.getD 0#8 = 1#8 ∨ vals[q]?.getD 0#8 = 0xFF#8) (hle2 : (instKeptBv ar
      vals lvl lit cref.toNat old_sz.toNat).length ≤ 2) (hm : (Eq (h.At hp) ⋆ array (t := i32)
      ar_ptr ar ⋆ array (t := i8) val_ptr vals ⋆ array (t := i32) lvl_ptr lvl ⋆ R) m) (hK : ∀
      (b0 b1 ki : BitVec 32), ki.toNat = old_sz.toNat → (instKeptBv ar vals lvl lit cref.toNat
      old_sz.toNat = [] → b0 = 0xFFFFFFFF#32 ∧ b1 = 0xFFFFFFFF#32) → (∀ x, instKeptBv ar vals
      lvl lit cref.toNat old_sz.toNat = [x] → b0 = x ∧ b1 = 0xFFFFFFFF#32) → (∀ x y,
      instKeptBv ar vals lvl lit cref.toNat old_sz.toNat = [x, y] → b0 = x ∧ b1 = y) → wp Γ Q
      X (K b0 b1 ki) m) : wp Γ Q X (Expr.group (sig := [[i32, i32, i32]]) (fun J =>
      Blocks.cons (fun p => dfv (OpCode.cmp .ult i32 .bool (by decide)) (Arg.var
      p.snd.snd.fst, Arg.var old_sz, ()) fun p1 => Expr.jnz (Arg.var p1.fst) (dfv (OpCode.zext
      32 64) (Arg.var cref, ()) fun p2 => dfv (OpCode.add i64) (Arg.var p2.fst, Arg.imm 3, ())
      fun p3 => dfv (OpCode.zext 32 64) (Arg.var p.snd.snd.fst, ()) fun p4 => dfv (OpCode.add
      i64) (Arg.var p3.fst, Arg.var p4.fst, ()) fun p5 => dfv (OpCode.mul i64) (Arg.var
      p5.fst, Arg.imm 4, ()) fun p6 => dfv (OpCode.add i64) (Arg.var ar_ptr, Arg.var p6.fst,
      ()) fun p7 => Expr.load i32 (Arg.var p7.fst) fun ld => Expr.group (sig := [[i32, i32]])
      (fun _Js => Blocks.cons (fun ps => dfv (OpCode.add i32) (Arg.var p.snd.snd.fst, Arg.imm
      1, ()) fun p8 => Expr.jump J.fst (Arg.var ps.fst, Arg.var ps.snd.fst, Arg.var p8.fst,
      ())) Blocks.nil) fun Js => dfv (OpCode.cmp .ne i32 .bool (by decide)) (Arg.var ld,
      Arg.var lit, ()) fun p8 => Expr.jnz (Arg.var p8.fst) (Expr.group (sig := [[]]) (fun _Jk
      => Blocks.cons (fun _ => Expr.group (sig := [[i32, i32]]) (fun _Ju => Blocks.cons (fun
      pu => Expr.jump Js.fst (Arg.var pu.fst, Arg.var pu.snd.fst, ())) Blocks.nil) fun Ju =>
      dfv (OpCode.cmp .eq i32 .bool (by decide)) (Arg.var p.fst, Arg.imm 4294967295, ()) fun
      p9 => Expr.jnz (Arg.var p9.fst) (Expr.jump Ju.fst (Arg.var ld, Arg.var p.snd.fst, ()))
      (Expr.jump Ju.fst (Arg.var p.fst, Arg.var ld, ()))) Blocks.nil) fun Jk => dfv
      (OpCode.zext 32 64) (Arg.var ld, ()) fun p9 => dfv (OpCode.add i64) (Arg.var val_ptr,
      Arg.var p9.fst, ()) fun p10 => Expr.load i8 (Arg.var p10.fst) fun ldv => dfv
      (OpCode.trunc 32 8) (Arg.imm 0, ()) fun p11 => dfv (OpCode.sext 8 32) (Arg.var ldv, ())
      fun p12 => dfv (OpCode.sext 8 32) (Arg.var p11.fst, ()) fun p13 => dfv (OpCode.cmp .slt
      i32 .bool (by decide)) (Arg.var p12.fst, Arg.var p13.fst, ()) fun p14 => Expr.jnz
      (Arg.var p14.fst) (dfv (OpCode.lshr i32) (Arg.var ld, Arg.imm 1, ()) fun p15 => dfv
      (OpCode.zext 32 64) (Arg.var p15.fst, ()) fun p16 => dfv (OpCode.mul i64) (Arg.var
      p16.fst, Arg.imm 4, ()) fun p17 => dfv (OpCode.add i64) (Arg.var lvl_ptr, Arg.var
      p17.fst, ()) fun p18 => Expr.load i32 (Arg.var p18.fst) fun ldl => dfv (OpCode.cmp .eq
      i32 .bool (by decide)) (Arg.var ldl, Arg.imm 0, ()) fun p19 => Expr.jnz (Arg.var
      p19.fst) (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ())) (Expr.jump Jk.fst
      ())) (Expr.jump Jk.fst ())) (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ())))
      (K p.fst p.snd.fst p.snd.snd.fst)) Blocks.nil) fun J => Expr.jump J.fst (Arg.imm
      4294967295, Arg.imm 4294967295, Arg.imm 0, ())) m := by
  have hx_ne : ∀ i ≤ old_sz.toNat, ∀ z ∈ instKeptBv ar vals lvl lit cref.toNat i,
      z ≠ 0xFFFFFFFF#32 := by
    intro i hi z hz
    unfold instKeptBv at hz
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hz).1
    have hj_lt : j < old_sz.toNat := by
      have := List.mem_range.mp hj; omega
    have hlt := hlits_lt j hj_lt
    have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl
    intro heq; rw [heq, hff] at hlt
    unfold dimacsBound at hmv; omega
  refine wp_loop_inv (ts := [i32, i32, i32])
    (fun (b0, b1, ki, ()) mo => mo = m ∧ ki.toNat ≤ old_sz.toNat ∧
      (instKeptBv ar vals lvl lit cref.toNat ki.toNat = [] →
        b0 = 0xFFFFFFFF#32 ∧ b1 = 0xFFFFFFFF#32) ∧
      (∀ x, instKeptBv ar vals lvl lit cref.toNat ki.toNat = [x] → b0 = x ∧ b1 = 0xFFFFFFFF#32) ∧
      (∀ x y, instKeptBv ar vals lvl lit cref.toNat ki.toNat = [x, y] → b0 = x ∧ b1 = y))
    (fun (_, _, ki, ()) _ => old_sz.toNat - ki.toNat)
    (fun J hJ => hJ (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32, ()) m
      ⟨rfl, Nat.zero_le _, fun _ => ⟨rfl, rfl⟩,
       fun x hx => absurd hx (by simp [instKeptBv]),
       fun x y hxy => absurd hxy (by simp [instKeptBv])⟩)
    (fun J (b0, b1, ki, ()) mo ⟨hm_eq, hki, h1, h2, h3⟩ hrec => ?_)
  subst mo
  rw [Blocks.get_here]; dsimp only [dfv]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt_ki : ki.toNat < old_sz.toNat := by assumption
        have har_i : cref.toNat + 3 + ki.toNat < ar.length := by omega
        have har_i' : cref.toNat + ki.toNat + 3 < ar.length := by omega
        let cl := ar[cref.toNat + 3 + ki.toNat]'har_i
        have hcl_eq' : ar[cref.toNat + ki.toNat + 3]'har_i' = cl := by
          dsimp only [cl]; congr 1; omega
        have hcl_get : ar[cref.toNat + 3 + ki.toNat]?.getD 0#32 = cl := by
          rw [List.getElem?_eq_getElem har_i, Option.getD_some]
        have hcl_lt : cl.toNat < 2 * h.cur_vars.toNat := by
          have := hlits_lt ki.toNat hlt_ki; rwa [hcl_get] at this
        have hcl_v : cl.toNat < vals.length := by omega
        have hcl_l : (cl >>> 1#32).toNat < lvl.length := by rw [inst_lshr1]; omega
        have hcl_l2 : cl.toNat / 2 < lvl.length := by omega
        have hki1 : (ki + 1#32).toNat = ki.toNat + 1 := by bv_omega
        refine wp_join_group (ts := [i32, i32]) (fun (b0', b1', ()) mo => mo = m ∧
            (instKeptBv ar vals lvl lit cref.toNat (ki.toNat + 1) = [] →
              b0' = 0xFFFFFFFF#32 ∧ b1' = 0xFFFFFFFF#32) ∧
            (∀ x, instKeptBv ar vals lvl lit cref.toNat (ki.toNat + 1) = [x] →
              b0' = x ∧ b1' = 0xFFFFFFFF#32) ∧
            (∀ x y, instKeptBv ar vals lvl lit cref.toNat (ki.toNat + 1) = [x, y] →
              b0' = x ∧ b1' = y))
          (fun _ (b0', b1', ()) mo ⟨hmo_eq, hn1, hn2, hn3⟩ => by
            subst mo; rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic => rw [show (ki + 1 : BitVec 32) = ki + 1#32 from rfl, hki1]; omega
              · ftactic =>
                  rw [show (ki + 1 : BitVec 32) = ki + 1#32 from rfl, hki1]
                  exact ⟨rfl, by omega, hn1, hn2, hn3⟩)
          (fun _ hJs => ?_)
        have hsucc := instKeptBv_succ ar vals lvl lit cref.toNat ki.toNat
        rw [hcl_get] at hsucc
        have hle_succ : (instKeptBv ar vals lvl lit cref.toNat (ki.toNat + 1)).length ≤ 2 :=
          Nat.le_trans (instKeptBv_mono_len ar vals lvl lit cref.toNat (by omega)) hle2
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hcl_ne : ¬cl = lit := by
                intro h; apply (by assumption : ¬ar[cref.toNat + ki.toNat + 3]'har_i' = lit)
                rw [hcl_eq']; exact h
              refine wp_join0 (fun mo => mo = m ∧ instKeepPred vals lvl lit cl = true)
                (fun _ mo ⟨hmo, hkp⟩ => by
                  subst mo; rw [Blocks.get_here]; dsimp only
                  dsimp only at hsucc; simp only [hkp, ↓reduceIte] at hsucc
                  have hstep := inst_bin_step_inv (hx_ne ki.toNat (by omega)) h1 h2 h3
                    (by rw [← hsucc]; exact hle_succ)
                  dsimp only at hstep
                  refine wp_join_group (ts := [i32, i32]) (fun (b0', b1', ()) mo => mo = m ∧
                      (instKeptBv ar vals lvl lit cref.toNat (ki.toNat + 1) = [] →
                        b0' = 0xFFFFFFFF#32 ∧ b1' = 0xFFFFFFFF#32) ∧
                      (∀ x, instKeptBv ar vals lvl lit cref.toNat (ki.toNat + 1) = [x] →
                        b0' = x ∧ b1' = 0xFFFFFFFF#32) ∧
                      (∀ x y, instKeptBv ar vals lvl lit cref.toNat (ki.toNat + 1) = [x, y] →
                        b0' = x ∧ b1' = y))
                    (fun _ (b0', b1', ()) mo ⟨hmo, a1, a2, a3⟩ => by
                      subst mo; rw [Blocks.get_here]; dsimp only
                      exact hJs (b0', b1', ()) m ⟨rfl, a1, a2, a3⟩)
                    (fun _ hJu => by
                      dsimp only
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have heqb : b0 = 0xFFFFFFFF#32 := by assumption
                            have hif1 : (if b0 = 0xFFFFFFFF#32 then cl else b0) = cl :=
                              by simp only [heqb, ↓reduceIte]
                            have hif2 : (if b0 = 0xFFFFFFFF#32 then b1 else cl) = b1 :=
                              by simp only [heqb, ↓reduceIte]
                            rw [hif1, hif2] at hstep; rw [hsucc, hcl_eq']
                            exact ⟨rfl, hstep⟩
                        · ftactic =>
                            have hneb : ¬b0 = 0xFFFFFFFF#32 := by assumption
                            have hif1 : (if b0 = 0xFFFFFFFF#32 then cl else b0) = b0 :=
                              by simp only [hneb, ↓reduceIte]
                            have hif2 : (if b0 = 0xFFFFFFFF#32 then b1 else cl) = cl :=
                              by simp only [hneb, ↓reduceIte]
                            rw [hif1, hif2] at hstep; rw [hsucc, hcl_eq']
                            exact ⟨rfl, hstep⟩))
                (fun _ hJk => ?_)
              dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hkp_f := inst_kp_false_lvl0 (lit := lit) (hdom cl.toNat hcl_lt)
                      hcl_eq' hcl_v hcl_l2 (by assumption) (by assumption)
                    dsimp only at hsucc; simp only [hkp_f, Bool.false_eq_true, ↓reduceIte] at hsucc
                    rw [hsucc]; exact ⟨rfl, h1, h2, h3⟩
                · ftactic =>
                    exact ⟨rfl, inst_kp_true_lvl_ne (hdom cl.toNat hcl_lt) hcl_ne hcl_eq' hcl_v
                      hcl_l2 (by assumption) (by assumption)⟩
                · ftactic =>
                    exact ⟨rfl, inst_kp_true_nslt (hdom cl.toNat hcl_lt) hcl_ne hcl_eq' hcl_v
                      (by assumption)⟩
          · ftactic =>
              have hcl_eq : cl = lit := by
                simpa only [hcl_eq'] using
                  (by assumption : ar[cref.toNat + ki.toNat + 3]'har_i' = lit)
              have hkp_f : instKeepPred vals lvl lit cl = false := by simp [instKeepPred, hcl_eq]
              dsimp only at hsucc; simp only [hkp_f, Bool.false_eq_true, ↓reduceIte] at hsucc
              rw [hsucc]; exact ⟨rfl, h1, h2, h3⟩
    · ftactic =>
        have hge : ¬ki.toNat < old_sz.toNat := by assumption
        have hki_eq : ki.toNat = old_sz.toNat := by omega
        rw [hki_eq] at h1 h2 h3
        exact hK b0 b1 ki hki_eq h1 h2 h3

private theorem inst_bin_decr_garb_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF
      Nat} {F_cur : List (List Nat)} (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
      (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec) {hp : BitVec 64}
      {h0 h3c : FullHdr} {vs0 vs3 : ArrVals} {e0 e3 : List (BitVec 64)} {cref old_sz hdr0 b0
      b1 ki : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64} (hQ' : ∀ (rr : BitVec 64) (ext' :
      List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64), VivRel F0 F_cur hp h0
      vs0 e0 h' vs' ext' → (rr = 0#64 → h'.oom = 0#64) → h'.cur_level.toNat ≤
      h0.cur_level.toNat → (rr = 0#64 ∨ rr = 1#64 ∨ rr = 2#64 ∨ rr = 20#64) → (rr = 20#64 →
      F0.Unsat) → (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆
      R) m' → Q (rr, ()) m') (r3c : VivRel F0 F_cur hp h0 vs0 e0 h3c vs3 e3) (hdw0 :
      DenseWatchLargeOk h0 vs0) (hoom3 : h3c.oom = 0#64) (hdm3 : h3c.dense_mode = 0#64) (href3
      : cref.toNat ∈ arenaClauseRefs vs3.arena h3c.arena_len.toNat) (hhdr0 : hdr0 =
      vs3.arena[cref.toNat]?.getD 0#32) (_hold_sz : old_sz = vs3.arena[cref.toNat + 2]?.getD
      0#32) (har_bd : cref.toNat + 3 + old_sz.toNat ≤ vs3.arena.length) (har_max : cref.toNat
      + 3 + old_sz.toNat < 2 * dimacsBound) (hlits_ar : ∀ k < old_sz.toNat, ∀ hk : cref.toNat
      + 3 + k < vs3.arena.length, vs3.arena[cref.toNat + 3 + k].toNat < 2 *
      h3c.max_vars.toNat) (hb0 : b0 ≠ 0xFFFFFFFF#32) (hb1 : b1 ≠ 0xFFFFFFFF#32) (hb0_lt :
      b0.toNat < 2 * h3c.cur_vars.toNat) (hb1_lt : b1.toNat < 2 * h3c.cur_vars.toNat) (hb_ent
      : (cnfOfClauses F_cur).EntailsClause (cnfClause [b0.toNat, b1.toNat])) (hm : (Eq
      ((h3c.set_arena_garbage (h3c.arena_garbage + (3#64 + BitVec.setWidth 64 old_sz))).At hp)
      ⋆ array64 (hp - 2304#64) e3 ⋆ ArrSet (h3c.set_arena_garbage (h3c.arena_garbage + (3#64 +
      BitVec.setWidth 64 old_sz))) vivFullArrs
      { vs3 with arena := vs3.arena.set cref.toNat (hdr0 ||| 524288#32) } ⋆ R) m) : wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun _ => Expr.call
      "kissat_backtrack" (as := [i64, i64]) (bs := []) (Arg.var hp, Arg.imm 0, ()) fun _ =>
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.imm 1, ()))
      Blocks.nil) fun Jret1 => dfv (OpCode.cmp .ne i32 .bool (by decide)) (Arg.var b0, Arg.imm
      4294967295, ()) fun p => Expr.jnz (Arg.var p.fst) (dfv (OpCode.cmp .ne i32 .bool
      (by decide)) (Arg.var b1, Arg.imm 4294967295, ()) fun p => Expr.jnz (Arg.var p.fst)
      (Expr.call "kissat_new_binary_clause_impl" (as := [i64, i32, i32]) (bs := [i64])
      (Arg.var hp, Arg.var b0, Arg.var b1, ()) fun pr => dfv (OpCode.cmp .eq i64 .bool
      (by decide)) (Arg.var pr.fst, Arg.imm 20, ()) fun p => Expr.jnz (Arg.var p.fst)
      (Expr.ret (Arg.imm 20, ())) (dfv (OpCode.cmp .eq i64 .bool (by decide)) (Arg.var pr.fst,
      Arg.imm 2, ()) fun p => Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 2, ())) (Expr.jump
      Jret1.fst ()))) (Expr.jump Jret1.fst ())) (Expr.jump Jret1.fst ())) Blocks.nil) fun Jout
      => dfv (OpCode.and i32) (Arg.var hdr0, Arg.imm 4194304, ()) fun p => dfv (OpCode.cmp .ne
      i32 .bool (by decide)) (Arg.var p.fst, Arg.imm 0, ()) fun p => Expr.jnz (Arg.var p.fst)
      (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump Jout.fst (Arg.var
      ki, ())) Blocks.nil) fun J => dfv (OpCode.add i64) (Arg.var hp, Arg.imm 496, ()) fun p
      => Expr.load i64 (Arg.var p.fst) fun ld => dfv (OpCode.cmp .ugt i64 .bool (by decide))
      (Arg.var ld, Arg.imm 0, ()) fun p => Expr.jnz (Arg.var p.fst) (dfv (OpCode.add i64)
      (Arg.var hp, Arg.imm 496, ()) fun p => Expr.load i64 (Arg.var p.fst) fun ld => dfv
      (OpCode.sub i64) (Arg.var ld, Arg.imm 1, ()) fun p => dfv (OpCode.add i64) (Arg.var hp,
      Arg.imm 496, ()) fun p1 => Expr.store (Arg.var p.fst) (Arg.var p1.fst) (Expr.jump J.fst
      ())) (Expr.jump J.fst ())) (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => dfv
      (OpCode.add i64) (Arg.var hp, Arg.imm 800, ()) fun p => Expr.load i64 (Arg.var p.fst)
      fun ldf => Expr.group (sig := [[i32]]) (fun J => Blocks.cons (fun pk => dfv (OpCode.cmp
      .ult i32 .bool (by decide)) (Arg.var pk.fst, Arg.var old_sz, ()) fun p1 => Expr.jnz
      (Arg.var p1.fst) (dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun p2 => dfv (OpCode.add
      i64) (Arg.var p2.fst, Arg.imm 3, ()) fun p3 => dfv (OpCode.zext 32 64) (Arg.var pk.fst,
      ()) fun p4 => dfv (OpCode.add i64) (Arg.var p3.fst, Arg.var p4.fst, ()) fun p5 => dfv
      (OpCode.mul i64) (Arg.var p5.fst, Arg.imm 4, ()) fun p6 => dfv (OpCode.add i64) (Arg.var
      h3c.arena, Arg.var p6.fst, ()) fun p7 => Expr.load i32 (Arg.var p7.fst) fun ld => dfv
      (OpCode.lshr i32) (Arg.var ld, Arg.imm 1, ()) fun p8 => dfv (OpCode.zext 32 64) (Arg.var
      p8.fst, ()) fun p9 => dfv (OpCode.mul i64) (Arg.var p9.fst, Arg.imm 4, ()) fun p10 =>
      dfv (OpCode.add i64) (Arg.var ldf, Arg.var p10.fst, ()) fun p11 => dfv (OpCode.lshr i32)
      (Arg.var ld, Arg.imm 1, ()) fun p12 => dfv (OpCode.zext 32 64) (Arg.var p12.fst, ()) fun
      p13 => dfv (OpCode.mul i64) (Arg.var p13.fst, Arg.imm 4, ()) fun p14 => dfv (OpCode.add
      i64) (Arg.var ldf, Arg.var p14.fst, ()) fun p15 => Expr.load i32 (Arg.var p15.fst) fun
      ldfl => dfv (OpCode.or i32) (Arg.var ldfl, Arg.imm 16, ()) fun p16 => Expr.store
      (Arg.var p16.fst) (Arg.var p11.fst) (dfv (OpCode.add i32) (Arg.var pk.fst, Arg.imm 1,
      ()) fun p17 => Expr.jump J.fst (Arg.var p17.fst, ()))) (Expr.jump Jout.fst (Arg.var
      pk.fst, ()))) Blocks.nil) fun J => Expr.jump J.fst (Arg.imm 0, ())) Blocks.nil) fun J =>
      dfv (OpCode.add i64) (Arg.var hp, Arg.imm 488, ()) fun p => Expr.load i64 (Arg.var
      p.fst) fun ld => dfv (OpCode.cmp .ugt i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ())
      fun p => Expr.jnz (Arg.var p.fst) (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 488, ())
      fun p => Expr.load i64 (Arg.var p.fst) fun ld => dfv (OpCode.sub i64) (Arg.var ld,
      Arg.imm 1, ()) fun p => dfv (OpCode.add i64) (Arg.var hp, Arg.imm 488, ()) fun p1 =>
      Expr.store (Arg.var p.fst) (Arg.var p1.fst) (Expr.jump J.fst ())) (Expr.jump J.fst ())))
      m := by
  let ag' := h3c.arena_garbage + (3#64 + BitVec.setWidth 64 old_sz)
  let hag := h3c.set_arena_garbage ag'
  let ar_g := vs3.arena.set cref.toNat (hdr0 ||| 524288#32)
  let vs_g := { vs3 with arena := ar_g }
  have hb3c := r3c.bounds
  have hmv := hb3c.max_vars_lt; unfold dimacsBound at hmv
  have hfl_len : vs3.flags.length = h3c.max_vars.toNat := r3c.lens .flags (by decide)
  refine wp_join_group (ts := [i32])
    (fun (_, ()) mg => ∃ (fl' : List (BitVec 32)) (ni' nr' : BitVec 64),
      fl'.length = vs3.flags.length ∧
      (Eq (((hag.set_num_irred ni').set_num_redundant nr').At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
        ArrSet ((hag.set_num_irred ni').set_num_redundant nr') vivFullArrs
          { vs_g with flags := fl' } ⋆ R) mg)
    ?_ ?_
  · intro _ (_, ()) mg ⟨fl', ni', nr', hfl', hmg⟩
    rw [Blocks.get_here]; dsimp only [dfv]
    let h_g := (hag.set_num_irred ni').set_num_redundant nr'
    let vs_f := { vs_g with flags := fl' }
    have hb_g : DenseHdrBounds h_g :=
      viv_denseHdrBounds_of_same hb3c rfl rfl rfl rfl rfl rfl rfl rfl
    have hlen_g : ArrLensOk h_g vivFullArrs vs_f := by
      intro a ha; have h0 := r3c.lens a ha
      cases a <;> simp only [ArrVals.get, vs_f, vs_g, ar_g] at h0 ⊢
      all_goals first | exact (List.length_set ..).trans h0 | exact hfl'.trans h0 | exact h0
    have hcw_g : CoreWitnessInv F0 F_cur h_g { vs_f with arena := vs3.arena } :=
      viv_core_congr r3c.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hfd_g : VivFrameDecOk h_g vs_f :=
      viv_frameDecOk_congr r3c.fdec (Nat.le_refl _) rfl rfl rfl rfl rfl
    refine inst_bt_raw_call_wp hBt (Arg.imm 0) hb_g hlen_g hcw_g hfd_g hmg _
      fun h4 vs4 m4 hcfg4 hb4 hlen4 hcw4_pre hfd4 hcl4 hoom4 _ hcv4 hal4 hwl4 hdm4 hprob4
        hfl4 htl4 hmcl4 hext4 _ _ _ _ hun4 hm4 => ?_
    have hcl4_0 : h4.cur_level = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hcl4]; simp
    have har4 : vs4.arena = ar_g := hun4 .arena (by decide)
    have hcw4_ok := inst_bin_bt0_cw r3c hdw0 hdm3 hoom3 href3 hfl' hcfg4 hb4 hlen4 hcw4_pre
      hcl4_0 (hoom4.trans (by cases h3c; exact hoom3)) hcv4 hal4 hwl4 (hdm4.trans hdm3)
      hprob4 hfl4 htl4 hmcl4 hext4 (by unfold arenaHdr at *; rw [← hhdr0]; exact har4)
      (fun a ha => (hun4 a ha).trans (by
        cases a <;> simp only [ArrVals.get, vs_f, vs_g]
        all_goals first | exact har4.symm | rfl))
    obtain ⟨r4, _, _, hcw4, _, _, _, hoom4', _⟩ := hcw4_ok
    refine wp_join0 (fun mj => ∃ h5 vs5, VivRel F0 F_cur hp h0 vs0 e0 h5 vs5 e3 ∧
        h5.cur_level.toNat ≤ h0.cur_level.toNat ∧
        (Eq (h5.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆ ArrSet h5 vivFullArrs vs5 ⋆ R) mj)
      ?_ ?_
    · rintro _ mj ⟨h5, vs5, r5, hcl5, hmj⟩
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        ftactic =>
          exact hQ' 1#64 e3 h5 vs5 mj r5 (fun h => absurd h (by decide)) hcl5
            (Or.inr (Or.inl rfl)) (fun h => absurd h (by decide)) hmj
    · intro _ _
      sym =>
        fsteps_nogrp
        ftactic =>
          have hsub_bin : addBinArrs ⊆ vivFullArrs := by decide
          have hhm4 := viv_carve_x hsub_bin vivFullArrs_nodup (by decide) hm4
          refine viv_add_bin_call_wp hBin (by decide) (List.Subset.refl _) hb4
            (viv_arrLensOk_subset hsub_bin hlen4)
            (Forward.coreWitnessInv_to_clauseTrailOk hcw4) hcl4_0 (hdm4.trans hdm3) hcw4.watches
            (by rw [hcv4]; exact hb0_lt) (by rw [hcv4]; exact hb1_lt) hb_ent hhm4
            fun br h5 vs5 m5 hcfg45 hb5 hlen5 hct5 hcl5 hdm5 hcv5 hal5 hprob5 hfl5 htl5
              hmcl5 hextl5 hdw5 _ _ har5 hmw5 hun5 hgu23_5 _ h205 h25 hm5 => ?_
          have hm5' := viv_merge_x hsub_bin vivFullArrs_nodup (by decide) hcfg45 hun5 hm5
          have hlen5_f := viv_arrLensOk_merge hcfg45 hlen4 hlen5 hun5
          have r5 := inst_add_bin_viv_rel r4 hcfg45 hb5 hlen5_f hct5 hcl5 hdm5 hcv5 hal5 hprob5
            hfl5 htl5 hmcl5 hextl5 hdw5 har5 (by rw [har5]; exact hmw5) hun5 hgu23_5
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hQ' 20#64 e3 h5 vs5 m5 r5 (fun h => absurd h (by decide))
                  (by rw [hcl5]; exact Nat.zero_le _) (Or.inr (Or.inr (Or.inr rfl)))
                  (fun _ => (h205 (by assumption)).1) hm5'
            · ftactic =>
                exact hQ' 2#64 e3 h5 vs5 m5 r5 (fun h => absurd h (by decide))
                  (by rw [hcl5]; exact Nat.zero_le _) (Or.inr (Or.inr (Or.inl rfl)))
                  (fun h => absurd h (by decide)) hm5'
            · ftactic => exact ⟨h5, vs5, r5, by rw [hcl5]; exact Nat.zero_le _, hm5'⟩
  · intro Jout hJout
    dsimp only [dfv]
    have hni_id : hag.set_num_irred hag.num_irred = hag := by cases h3c; rfl
    have hnr_id : hag.set_num_redundant hag.num_redundant = hag := by cases h3c; rfl
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_join0 (fun mg => ∃ nr',
            (Eq ((hag.set_num_redundant nr').At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
              ArrSet (hag.set_num_redundant nr') vivFullArrs vs_g ⋆ R) mg)
            (fun _ mg ⟨nr', hmg⟩ => by
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hc : (hag.set_num_irred hag.num_irred).set_num_redundant nr' =
                      hag.set_num_redundant nr' := by cases h3c; rfl
                  exact ⟨vs3.flags, hag.num_irred, nr', rfl, by rw [hc]; exact hmg⟩)
            (fun _ hJ => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have har_eq : ArrSet hag vivFullArrs vs_g =
                        ArrSet (hag.set_num_redundant (hag.num_redundant - 1#64))
                          vivFullArrs vs_g := ArrSet.congr_hdr (by cases h3c; rfl)
                    exact ⟨hag.num_redundant - 1#64, by rw [har_eq] at *; framecalc⟩
                · ftactic => exact ⟨hag.num_redundant, by rw [hnr_id]; exact hm⟩)
      · ftactic =>
          refine wp_join0 (fun mg => ∃ ni',
            (Eq ((hag.set_num_irred ni').At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
              ArrSet (hag.set_num_irred ni') vivFullArrs vs_g ⋆ R) mg)
            (fun _ mg ⟨ni', hmg⟩ => by
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hsub_af : ([.arena, .flags] : List ArrayFieldTag) ⊆ vivFullArrs := by decide
                  have hhm_c := viv_carve_x hsub_af vivFullArrs_nodup (by decide) hmg
                  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hhm_c
                  have har_eq_pt : (hag.set_num_irred ni').arena = h3c.arena := by cases h3c; rfl
                  have hfl_eq_pt : (hag.set_num_irred ni').flags = h3c.flags := by cases h3c; rfl
                  rw [har_eq_pt, hfl_eq_pt] at hhm_c
                  have hhm_c' : (array (t := i32) h3c.arena ar_g ⋆
                      array (t := i32) h3c.flags vs3.flags ⋆
                      (Eq ((hag.set_num_irred ni').At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
                        ArrSet (hag.set_num_irred ni')
                          (vivFullArrs.filter (· ∉ [.arena, .flags])) vs_g ⋆ R)) mg := by
                    framecalc using hhm_c
                  have har_g_len : ar_g.length = vs3.arena.length := by simp [ar_g]
                  have hlits_g : ∀ k < old_sz.toNat, ∀ hk : cref.toNat + 3 + k < ar_g.length,
                      ar_g[cref.toNat + 3 + k].toNat < 2 * h3c.max_vars.toNat := by
                    intro k hk hka
                    have hne : cref.toNat + 3 + k ≠ cref.toNat := by omega
                    have hka3 : cref.toNat + 3 + k < vs3.arena.length := by omega
                    have := hlits_ar k hk hka3
                    dsimp only [ar_g]; rwa [List.getElem_set_ne hne.symm]
                  refine inst_flags_loop_i32_wp hfl_len hmv (by omega) har_max hlits_g hhm_c'
                    fun k_out fl' m' hfl' hmo => ?_
                  have hvs_rem : ArrSet (hag.set_num_irred ni')
                      (vivFullArrs.filter (· ∉ [.arena, .flags])) vs_g =
                      ArrSet (hag.set_num_irred ni')
                      (vivFullArrs.filter (· ∉ [.arena, .flags])) { vs_g with flags := fl' } := by
                    refine ArrSet.congr_vals fun a ha => ?_
                    simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
                      decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at ha
                    cases a <;> first | rfl | exact absurd ha.2 (by decide)
                  have hm_f : (Eq ((hag.set_num_irred ni').At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
                      ArrSet (hag.set_num_irred ni') vivFullArrs
                        { vs_g with flags := fl' } ⋆ R) m' := by
                    rw [ArrSet.carve [ArrayFieldTag.arena, .flags] hsub_af vivFullArrs_nodup
                      (by decide)]
                    simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
                    rw [har_eq_pt, hfl_eq_pt, ← hvs_rem]; framecalc using hmo
                  have hc : (hag.set_num_irred ni').set_num_redundant hag.num_redundant =
                      hag.set_num_irred ni' := by cases h3c; rfl
                  exact hJout (k_out, ()) m'
                    ⟨fl', ni', hag.num_redundant, hfl', by rw [hc]; exact hm_f⟩)
            (fun _ hJ => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have har_eq : ArrSet hag vivFullArrs vs_g =
                        ArrSet (hag.set_num_irred (hag.num_irred - 1#64))
                          vivFullArrs vs_g := ArrSet.congr_hdr (by cases h3c; rfl)
                    exact ⟨hag.num_irred - 1#64, by rw [har_eq] at *; framecalc⟩
                · ftactic => exact ⟨hag.num_irred, by rw [hni_id]; exact hm⟩)

private theorem inst_filter_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {hp ar_ptr val_ptr
    lvl_ptr : BitVec 64} {cref old_sz lit : BitVec 32} {h : FullHdr} {ar : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {K : Val
    i32 → Val i32 → Expr Val Cont [i64]} (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (_hmv :
    h.max_vars.toNat < 2 * dimacsBound) (har_bd : cref.toNat + 3 + old_sz.toNat ≤ ar.length)
    (_har_max : cref.toNat + 3 + old_sz.toNat < 2 * dimacsBound) (hvals_len : vals.length = 2 *
    h.max_vars.toNat) (hlvl_len : lvl.length = h.max_vars.toNat) (hlits_lt : ∀ k < old_sz.toNat,
    (ar[cref.toNat + 3 + k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) (hdom : ∀ q < 2 *
    h.cur_vars.toNat, vals[q]?.getD 0#8 = 0#8 ∨ vals[q]?.getD 0#8 = 1#8 ∨ vals[q]?.getD 0#8 =
    0xFF#8) (hm : (Eq (h.At hp) ⋆ array (t := i32) ar_ptr ar ⋆ array (t := i8) val_ptr vals ⋆
    array (t := i32) lvl_ptr lvl ⋆ R) m)
    (hK : ∀ (new_sz ki : BitVec 32) (arC : List (BitVec 32)) (m' : Mem 64),
      let keptBv := instKeptBv ar vals lvl lit cref.toNat old_sz.toNat
      new_sz.toNat = keptBv.length → arC.length = ar.length →
      (∀ j < new_sz.toNat, arC[cref.toNat + 3 + j]? = keptBv[j]?) →
      (∀ i, i < cref.toNat + 3 ∨ cref.toNat + 3 + new_sz.toNat ≤ i → arC[i]? = ar[i]?) →
      (Eq (h.At hp) ⋆ array (t := i32) ar_ptr arC ⋆ array (t := i8) val_ptr vals ⋆
        array (t := i32) lvl_ptr lvl ⋆ R) m' →
      wp Γ Q X (K new_sz ki) m') :
    wp Γ Q X (Expr.group (sig := [[i32, i32]]) (fun J => Blocks.cons (fun p =>
      dfv (OpCode.cmp .ult i32 .bool (by decide)) (Arg.var p.snd.fst, Arg.var old_sz, ())
        fun p1 => Expr.jnz (Arg.var p1.fst) (dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun p2 =>
         dfv (OpCode.add i64) (Arg.var p2.fst, Arg.imm 3, ()) fun p3 =>
         dfv (OpCode.zext 32 64) (Arg.var p.snd.fst, ()) fun p4 =>
         dfv (OpCode.add i64) (Arg.var p3.fst, Arg.var p4.fst, ()) fun p5 =>
         dfv (OpCode.mul i64) (Arg.var p5.fst, Arg.imm 4, ()) fun p6 =>
         dfv (OpCode.add i64) (Arg.var ar_ptr, Arg.var p6.fst, ()) fun p7 =>
         Expr.load i32 (Arg.var p7.fst) fun ld =>
         Expr.group (sig := [[i32]]) (fun _Js => Blocks.cons (fun ps =>
           dfv (OpCode.add i32) (Arg.var p.snd.fst, Arg.imm 1, ()) fun p8 =>
           Expr.jump J.fst (Arg.var ps.fst, Arg.var p8.fst, ())) Blocks.nil) fun Js =>
         dfv (OpCode.cmp .ne i32 .bool (by decide)) (Arg.var ld, Arg.var lit, ()) fun p8 =>
         Expr.jnz (Arg.var p8.fst) (Expr.group (sig := [[]]) (fun _Jk => Blocks.cons (fun _ =>
              dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun p9 =>
              dfv (OpCode.add i64) (Arg.var p9.fst, Arg.imm 3, ()) fun p10 =>
              dfv (OpCode.zext 32 64) (Arg.var p.fst, ()) fun p11 =>
              dfv (OpCode.add i64) (Arg.var p10.fst, Arg.var p11.fst, ()) fun p12 =>
              dfv (OpCode.mul i64) (Arg.var p12.fst, Arg.imm 4, ()) fun p13 =>
              dfv (OpCode.add i64) (Arg.var ar_ptr, Arg.var p13.fst, ()) fun p14 =>
              Expr.store (Arg.var ld) (Arg.var p14.fst)
                (dfv (OpCode.add i32) (Arg.var p.fst, Arg.imm 1, ()) fun p15 =>
                 Expr.jump Js.fst (Arg.var p15.fst, ()))) Blocks.nil) fun Jk =>
            dfv (OpCode.zext 32 64) (Arg.var ld, ()) fun p9 =>
            dfv (OpCode.add i64) (Arg.var val_ptr, Arg.var p9.fst, ()) fun p10 =>
            Expr.load i8 (Arg.var p10.fst) fun ldv =>
            dfv (OpCode.trunc 32 8) (Arg.imm 0, ()) fun p11 =>
            dfv (OpCode.sext 8 32) (Arg.var ldv, ()) fun p12 =>
            dfv (OpCode.sext 8 32) (Arg.var p11.fst, ()) fun p13 =>
            dfv (OpCode.cmp .slt i32 .bool (by decide)) (Arg.var p12.fst, Arg.var p13.fst, ())
              fun p14 => Expr.jnz (Arg.var p14.fst)
              (dfv (OpCode.lshr i32) (Arg.var ld, Arg.imm 1, ()) fun p15 =>
               dfv (OpCode.zext 32 64) (Arg.var p15.fst, ()) fun p16 =>
               dfv (OpCode.mul i64) (Arg.var p16.fst, Arg.imm 4, ()) fun p17 =>
               dfv (OpCode.add i64) (Arg.var lvl_ptr, Arg.var p17.fst, ()) fun p18 =>
               Expr.load i32 (Arg.var p18.fst) fun ldl =>
               dfv (OpCode.cmp .eq i32 .bool (by decide)) (Arg.var ldl, Arg.imm 0, ()) fun p19 =>
               Expr.jnz (Arg.var p19.fst)
                 (Expr.jump Js.fst (Arg.var p.fst, ())) (Expr.jump Jk.fst ()))
              (Expr.jump Jk.fst ())) (Expr.jump Js.fst (Arg.var p.fst, ())))
        (K p.fst p.snd.fst)) Blocks.nil)
      fun J => Expr.jump J.fst (Arg.imm 0, Arg.imm 0, ())) m := by
  refine wp_loop_inv (ts := [i32, i32])
    (fun (nsz, ki, ()) mo => ∃ arC : List (BitVec 32), ki.toNat ≤ old_sz.toNat ∧
      nsz.toNat ≤ ki.toNat ∧ nsz.toNat = (instKeptBv ar vals lvl lit cref.toNat ki.toNat).length ∧
      arC.length = ar.length ∧ (∀ j < nsz.toNat, arC[cref.toNat + 3 + j]? =
        (instKeptBv ar vals lvl lit cref.toNat ki.toNat)[j]?) ∧
      (∀ i, i < cref.toNat + 3 ∨ cref.toNat + 3 + nsz.toNat ≤ i → arC[i]? = ar[i]?) ∧
      (Eq (h.At hp) ⋆ array (t := i32) ar_ptr arC ⋆ array (t := i8) val_ptr vals ⋆
        array (t := i32) lvl_ptr lvl ⋆ R) mo)
    (fun (_, ki, ()) _ => old_sz.toNat - ki.toNat) (fun J hJ => hJ (0#32, 0#32, ()) m
      ⟨ar, Nat.zero_le _, Nat.zero_le _, rfl, rfl,
       fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, hm⟩)
    (fun J (nsz, ki, ()) mo ⟨arC, hki, hnsz_ki, hnsz_len, harC_len, hin, hout, hmo⟩ hrec => ?_)
  rw [Blocks.get_here]; dsimp only [dfv]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt_ki : ki.toNat < old_sz.toNat := by assumption
        have har_i : cref.toNat + 3 + ki.toNat < arC.length := by omega
        have har_i' : cref.toNat + ki.toNat + 3 < arC.length := by omega
        have hcl_eq : arC[cref.toNat + 3 + ki.toNat]'har_i =
            ar[cref.toNat + 3 + ki.toNat]'(by omega) := by
          have := hout (cref.toNat + 3 + ki.toNat) (Or.inr (by omega))
          rw [List.getElem?_eq_getElem har_i, List.getElem?_eq_getElem (by omega)] at this
          exact Option.some.inj this
        let cl := ar[cref.toNat + 3 + ki.toNat]'(by omega)
        have hcl_eq' : arC[cref.toNat + ki.toNat + 3]'har_i' = cl := by
          dsimp only [cl]; rw [← hcl_eq]; congr 1; omega
        have hcl_get : ar[cref.toNat + 3 + ki.toNat]?.getD 0#32 = cl := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hcl_lt : cl.toNat < 2 * h.cur_vars.toNat := by
          have := hlits_lt ki.toNat hlt_ki; rwa [hcl_get] at this
        have hcl_v : cl.toNat < vals.length := by omega
        have hcl_l : (cl >>> 1#32).toNat < lvl.length := by rw [inst_lshr1]; omega
        have hcl_l2 : cl.toNat / 2 < lvl.length := by omega
        have hki1 : (ki + 1#32).toNat = ki.toNat + 1 := by bv_omega
        refine wp_join_group (ts := [i32])
          (fun (nsz', ()) mo' => ∃ arC' : List (BitVec 32), nsz'.toNat ≤ ki.toNat + 1 ∧
            nsz'.toNat = (instKeptBv ar vals lvl lit cref.toNat (ki.toNat + 1)).length ∧
            arC'.length = ar.length ∧ (∀ j < nsz'.toNat, arC'[cref.toNat + 3 + j]? =
              (instKeptBv ar vals lvl lit cref.toNat (ki.toNat + 1))[j]?) ∧
            (∀ i, i < cref.toNat + 3 ∨ cref.toNat + 3 + nsz'.toNat ≤ i → arC'[i]? = ar[i]?) ∧
            (Eq (h.At hp) ⋆ array (t := i32) ar_ptr arC' ⋆ array (t := i8) val_ptr vals ⋆
              array (t := i32) lvl_ptr lvl ⋆ R) mo')
          (fun _ (nsz', ()) mo' ⟨arC', hnk, hnlen, harC'_len, hin', hout', hmo'⟩ => by
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic => rw [show (ki + 1 : BitVec 32) = ki + 1#32 from rfl, hki1]; omega
              · ftactic =>
                  rw [show (ki + 1 : BitVec 32) = ki + 1#32 from rfl, hki1]
                  exact ⟨arC', by omega, hnk, hnlen, harC'_len, hin', hout', hmo'⟩)
          (fun _ hJs => ?_)
        have hsucc := instKeptBv_succ ar vals lvl lit cref.toNat ki.toNat
        rw [hcl_get] at hsucc
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hcl_ne : ¬cl = lit := by
                intro h; apply (by assumption : ¬arC[cref.toNat + ki.toNat + 3]'har_i' = lit)
                rw [hcl_eq']; exact h
              refine wp_join0 (fun mo' =>
                  (Eq (h.At hp) ⋆ array (t := i32) ar_ptr arC ⋆ array (t := i8) val_ptr vals ⋆
                    array (t := i32) lvl_ptr lvl ⋆ R) mo' ∧ instKeepPred vals lvl lit cl = true)
                (fun _ mo' ⟨hmo', hkp⟩ => by
                  rw [Blocks.get_here]; dsimp only
                  have hidx_ar : cref.toNat + 3 + nsz.toNat < arC.length := by omega
                  have hnsz1 : (nsz + 1 : BitVec 32).toNat = nsz.toNat + 1 := by bv_omega
                  dsimp only at hsucc; simp only [hkp, ↓reduceIte] at hsucc
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      let arC' := arC.set (cref.toNat + 3 + nsz.toNat) cl
                      refine ⟨arC', by rw [hnsz1]; omega,
                        by rw [hnsz1, hsucc, List.length_append, List.length_singleton]; omega,
                        by simp [arC', harC_len], fun j hj => ?_, fun i hi => ?_,
                        by dsimp only [arC', cl]; rw [← hcl_eq]; framecalc⟩
                      · rw [hnsz1] at hj
                        rcases (by omega : j < nsz.toNat ∨ j = nsz.toNat) with hj' | rfl
                        · rw [hsucc, List.getElem?_append_left (by omega)]
                          have hne : cref.toNat + 3 + j ≠ cref.toNat + 3 + nsz.toNat := by omega
                          dsimp only [arC']
                          rw [List.getElem?_set_ne hne.symm, hin j hj']
                        · rw [hsucc, List.getElem?_append_right (by omega), ← hnsz_len,
                            Nat.sub_self]
                          dsimp only [arC']
                          rw [List.getElem?_set_self hidx_ar]; rfl
                      · rw [hnsz1] at hi
                        have hne : i ≠ cref.toNat + 3 + nsz.toNat := by
                          rcases hi with h1 | h2 <;> omega
                        dsimp only [arC']
                        rw [List.getElem?_set_ne hne.symm, hout i (by
                          rcases hi with h1 | h2
                          · exact Or.inl (by omega)
                          · exact Or.inr (by omega))])
                (fun _ hJk => ?_)
              dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hkp_f := inst_kp_false_lvl0 (lit := lit) (hdom cl.toNat hcl_lt)
                      hcl_eq' hcl_v hcl_l2 (by assumption) (by assumption)
                    dsimp only at hsucc; simp only [hkp_f, Bool.false_eq_true, ↓reduceIte] at hsucc
                    rw [hsucc]; exact ⟨arC, by omega, hnsz_len, harC_len, hin, hout, hmo⟩
                · ftactic =>
                    exact ⟨hmo, inst_kp_true_lvl_ne (hdom cl.toNat hcl_lt) hcl_ne hcl_eq' hcl_v
                      hcl_l2 (by assumption) (by assumption)⟩
                · ftactic =>
                    exact ⟨hmo, inst_kp_true_nslt (hdom cl.toNat hcl_lt) hcl_ne hcl_eq' hcl_v
                      (by assumption)⟩
          · ftactic =>
              have hcl_eq'' : cl = lit := by
                simpa only [hcl_eq'] using
                  (by assumption : arC[cref.toNat + ki.toNat + 3]'har_i' = lit)
              have hkp_f : instKeepPred vals lvl lit cl = false := by
                unfold instKeepPred; simp [hcl_eq'']
              dsimp only at hsucc; simp only [hkp_f, Bool.false_eq_true, ↓reduceIte] at hsucc
              rw [hsucc]
              exact ⟨arC, by omega, hnsz_len, harC_len, hin, hout, hmo⟩
    · ftactic =>
        have hge : ¬ki.toNat < old_sz.toNat := by assumption
        have hki_eq : ki.toNat = old_sz.toNat := by omega
        rw [hki_eq] at hnsz_len hin
        exact hK nsz ki arC mo hnsz_len harC_len hin hout hmo

private theorem inst_push_two_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat} {F_cur
      : List (List Nat)} (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) (hPush :
      Γ.Has "kissat_push_watch" pushWatchSpec) {hp : BitVec 64} {h0 h5 : FullHdr} {vs0 vs7 :
      ArrVals} {e0 e3 : List (BitVec 64)} {cref : BitVec 32} {R : Mem 64 → Prop} {m7 : Mem 64}
      (hQ' : ∀ (rr : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals) (m' :
      Mem 64), VivRel F0 F_cur hp h0 vs0 e0 h' vs' ext' → (rr = 0#64 → h'.oom = 0#64) →
      h'.cur_level.toNat ≤ h0.cur_level.toNat → (rr = 0#64 ∨ rr = 1#64 ∨ rr = 2#64 ∨ rr =
      20#64) → (rr = 20#64 → F0.Unsat) → (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet
      h' vivFullArrs vs' ⋆ R) m' → Q (rr, ()) m') (r7 : VivRel F0 F_cur hp h0 vs0 e0 h5 vs7
      e3) (hdw0 : DenseWatchLargeOk h0 vs0) (hb5 : DenseHdrBounds h5) (hlen7 : ArrLensOk h5
      vivFullArrs vs7) (ha7 : ArenaClausesInv F_cur h5.cur_vars.toNat h5.arena_len.toNat
      vs7.arena) (hnd7 : ArenaVarsNodup h5.arena_len.toNat vs7.arena) (hdm5' : h5.dense_mode =
      0#64) (hoom5' : h5.oom = 0#64) (hcl5_le : h5.cur_level.toNat ≤ h0.cur_level.toNat)
      (href7 : cref.toNat ∈ arenaClauseRefs vs7.arena h5.arena_len.toNat) (hgarb7 :
      arenaClauseGarb vs7.arena cref.toNat = false) (_hsz7_ge2 : 2 ≤ arenaClauseSize vs7.arena
      cref.toNat) (habs5 : ∀ l < 2 * h5.cur_vars.toNat, ∀ pr ∈ arenaWatchLargePairs
      vs7.watch_stk (watchOff vs7.watch_vec l) (watchSize vs7.watch_vec l), pr.2 ≠ cref) (hmw7
      : ModeWatchesInv F_cur h5.cur_vars.toNat h5.arena_len.toNat h5.wlen.toNat h5.dense_mode
      vs7.arena vs7.watch_vec vs7.watch_stk) (hm7 : (Eq (h5.At hp) ⋆ array64 (hp - 2304#64) e3
      ⋆ ArrSet h5 vivFullArrs vs7 ⋆ R) m7) : wp Γ Q X (dfv (OpCode.zext 32 64) (Arg.var cref,
      ()) fun p => dfv (OpCode.add i64) (Arg.var p.fst, Arg.imm 3, ()) fun p => dfv
      (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p => dfv (OpCode.add i64) (Arg.var
      h5.arena, Arg.var p.fst, ()) fun p => Expr.load i32 (Arg.var p.fst) fun l0 => dfv
      (OpCode.zext 32 64) (Arg.var cref, ()) fun p => dfv (OpCode.add i64) (Arg.var p.fst,
      Arg.imm 4, ()) fun p => dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p => dfv
      (OpCode.add i64) (Arg.var h5.arena, Arg.var p.fst, ()) fun p => Expr.load i32 (Arg.var
      p.fst) fun l1 => Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => dfv
      (OpCode.add i64) (Arg.var hp, Arg.imm 760, ()) fun p => Expr.store (Arg.imm (t := i64)
      1) (Arg.var p.fst) (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.ret
      (Arg.imm 2, ())) Blocks.nil) fun J2 => dfv (OpCode.add i64) (Arg.var hp, Arg.imm 160,
      ()) fun p => Expr.load i64 (Arg.var p.fst) fun ld => dfv (OpCode.cmp .ne i64 .bool
      (by decide)) (Arg.var ld, Arg.imm 0, ()) fun p => Expr.jnz (Arg.var p.fst) (Expr.call
      "kissat_backtrack" (as := [i64, i64]) (bs := []) (Arg.var hp, Arg.imm 0, ()) fun _ =>
      Expr.jump J2.fst ()) (Expr.jump J2.fst ()))) Blocks.nil) fun Joom => dfv (OpCode.and
      i32) (Arg.var l1, Arg.imm 2147483647, ()) fun p => Expr.call "kissat_push_watch"
      (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) (Arg.var hp, Arg.var l0, Arg.var
      p.fst, Arg.var cref, Arg.imm 2, ()) fun ok1 => Expr.jnz (Arg.var ok1.fst) (dfv
      (OpCode.and i32) (Arg.var l0, Arg.imm 2147483647, ()) fun p => Expr.call
      "kissat_push_watch" (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) (Arg.var hp,
      Arg.var l1, Arg.var p.fst, Arg.var cref, Arg.imm 2, ()) fun ok2 => Expr.jnz (Arg.var
      ok2.fst) (Expr.ret (Arg.imm 1, ())) (Expr.jump Joom.fst ())) (Expr.jump Joom.fst ())) m7
      := by
  have hwf7 := ha7.refs_wf cref.toNat href7
  have hal7_len : vs7.arena.length = h5.arena_cap.toNat := hlen7 .arena (by decide)
  have hal7 : h5.arena_len.toNat ≤ vs7.arena.length := hal7_len ▸ hb5.arena_len_le
  have hbd7 : cref.toNat + 3 + arenaClauseSize vs7.arena cref.toNat ≤ vs7.arena.length := by
    have := Nat.le_trans hwf7.2.2.1 hwf7.2.2.2.1; omega
  have hl3 : cref.toNat + 3 < vs7.arena.length := by omega
  have hl4 : cref.toNat + 4 < vs7.arena.length := by omega
  let l0 := vs7.arena[cref.toNat + 3]'hl3
  let l1 := vs7.arena[cref.toNat + 4]'hl4
  have hl0_lt : l0.toNat < 2 * h5.cur_vars.toNat := ha7.lits_lt cref.toNat href7 hgarb7 _
      ((arenaClauseLits_mem_iff hbd7).mpr ⟨0, by omega, by rw [List.getElem?_eq_getElem hl3]; rfl⟩)
  have hl1_lt : l1.toNat < 2 * h5.cur_vars.toNat := ha7.lits_lt cref.toNat href7 hgarb7 _
      ((arenaClauseLits_mem_iff hbd7).mpr ⟨1, by omega, by rw [List.getElem?_eq_getElem hl4]; rfl⟩)
  have hl0_ne : l0 ≠ l1 := by
    intro heq
    have hnd_v := hnd7 cref.toNat href7 hgarb7
    have h0m : arenaClauseLits vs7.arena cref.toNat =
        [l0.toNat, l1.toNat] ++ (arenaClauseLits vs7.arena cref.toNat).drop 2 := by
      unfold arenaClauseLits
      have htk : ((vs7.arena.drop (cref.toNat + 3)).take
          (arenaClauseSize vs7.arena cref.toNat)).length =
          arenaClauseSize vs7.arena cref.toNat := by
        rw [List.length_take, List.length_drop]; omega
      rcases h_l : (vs7.arena.drop (cref.toNat + 3)).take
          (arenaClauseSize vs7.arena cref.toNat) with _ | ⟨a, _ | ⟨b, tl⟩⟩
      · rw [h_l] at htk; simp at htk; omega
      · rw [h_l] at htk; simp at htk; omega
      · have h0 := congrArg (·[0]?) h_l
        have h1 := congrArg (·[1]?) h_l
        simp only [List.getElem?_take_of_lt (by omega : 0 < arenaClauseSize vs7.arena cref.toNat),
          List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hl3] at h0
        simp only [List.getElem?_take_of_lt (by omega : 1 < arenaClauseSize vs7.arena cref.toNat),
          List.getElem?_drop, show cref.toNat + 3 + 1 = cref.toNat + 4 by omega,
          List.getElem?_eq_getElem hl4] at h1
        change some l0 = some a at h0; change some l1 = some b at h1
        cases h0; cases h1; simp [List.map_cons]
    rw [h0m, List.map_append, List.map_cons, List.map_cons, List.map_nil] at hnd_v
    cases hnd_v with | cons h12 _ => exact h12 (l1.toNat / 2) (by simp) (by rw [heq])
  have hhm7 := inst_view_ar hm7
  sym =>
    fsteps_nogrp
    ftactic =>
      have hhm7' : (Eq (h5.At hp) ⋆ ArrSet h5 vivFullArrs vs7 ⋆
          (array64 (hp - 2304#64) e3 ⋆ R)) m7 := by
        have := inst_fold_ar hhm7; framecalc using this
      have hsub_pw : [.watch_vec, .watch_stk, .wsort] ⊆ vivFullArrs := by decide
      have hb_31 : l1.toNat < 2 ^ 31 := Nat.lt_of_lt_of_le hl1_lt (by
        have := hb5.cur_vars_le; have := hb5.max_vars_lt; unfold dimacsBound at *; omega)
      have hbits1 := inst_bv32_lt_2_31_bits hb_31
      have hcref_lt : cref.toNat < 0x80000000 := by
        have := hwf7.2.2.1; have := hwf7.2.2.2.1
        have := hb5.arena_len_le; have := hb5.arena_cap_lt; unfold dimacsBound at *; omega
      have hcref_ne : cref ≠ 0xFFFFFFFF#32 := fun heq => by
        rw [heq] at hcref_lt; exact absurd hcref_lt (by decide)
      have hmw7_w : WatchesInv F_cur h5.cur_vars.toNat h5.arena_len.toNat h5.wlen.toNat vs7.arena
          vs7.watch_vec vs7.watch_stk := by
        simp only [ModeWatchesInv, hdm5', ↓reduceIte] at hmw7; exact hmw7
      exact wp_join0 (fun mo => ∃ ho vo, VivRel F0 F_cur hp h0 vs0 e0 ho vo e3 ∧
          ho.cur_level.toNat ≤ h0.cur_level.toNat ∧
          (Eq (ho.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆ ArrSet ho vivFullArrs vo ⋆ R) mo)
        (fun _ mo ⟨ho, vo, ro, hclo, hmo⟩ => by
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic =>
              have hcfg_o : ho.CfgEq (ho.set_oom 1#64) := by cases ho; rfl
              exact inst_oom_ret2_wp hBt hQ' ro hclo
                (by rw [← ArrSet.congr_hdr hcfg_o]; framecalc))
        (fun _ hJoom => by
          dsimp only [dfv]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine viv_push_watch_one_wp hPush vivFullArrs_nodup hsub_pw hb5 hlen7
                hbits1.2.2 hbits1.2.1 hcref_ne hcref_lt href7 hmw7_w hhm7'
                fun ok1 wlen8 wus8 wv8 ws8 wso8 m8 hcfg78 hb8 hlen8 hwat8 hpw1 hm8 => ?_
              let h8 := (h5.set_wlen wlen8).set_wusable wus8
              let vs8 := { vs7 with watch_vec := wv8, watch_stk := ws8, wsort := wso8 }
              have hm8' : (Eq (h8.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
                  ArrSet h8 vivFullArrs vs8 ⋆ R) m8 := by framecalc using hm8
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hok1 : ok1 = true := by assumption
                    rw [hok1] at hpw1
                    have hb0_31 : l0.toNat < 2 ^ 31 := Nat.lt_of_lt_of_le hl0_lt (by
                      have := hb5.cur_vars_le; have := hb5.max_vars_lt
                      unfold dimacsBound at *; omega)
                    have hbits0 := inst_bv32_lt_2_31_bits hb0_31
                    have href8 : cref.toNat ∈ arenaClauseRefs vs8.arena h8.arena_len.toNat := href7
                    refine viv_push_watch_one_wp hPush vivFullArrs_nodup hsub_pw hb8 hlen8
                      hbits0.2.2 hbits0.2.1 hcref_ne hcref_lt href8 hwat8 (by framecalc using hm8)
                      fun ok2 wlen9 wus9 wv9 ws9 wso9 m9 hcfg89 hb9 hlen9 hwat9 hpw2 hm9 => ?_
                    let h9 := (h8.set_wlen wlen9).set_wusable wus9
                    let vs9 := { vs8 with watch_vec := wv9, watch_stk := ws9, wsort := wso9 }
                    have hm9' : (Eq (h9.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
                        ArrSet h9 vivFullArrs vs9 ⋆ R) m9 := by framecalc using hm9
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hok2 : ok2 = true := by assumption
                          rw [hok2] at hpw2
                          have r9 := inst_push_two_rel r7 hdw0 hdm5' hoom5' href7 hgarb7 habs5
                            hl0_lt hl1_lt (by rw [List.getElem?_eq_getElem hl3, Option.getD_some])
                            (by rw [List.getElem?_eq_getElem hl4, Option.getD_some]) hl0_ne hwat8
                            rfl rfl hpw1 hb8 hlen8 rfl rfl hpw2 hwat9 hb9 hlen9
                          exact hQ' 1#64 e3 h9 vs9 m9 r9.1 (fun h => absurd h (by decide))
                            (by rw [r9.2]; exact hcl5_le) (Or.inr (Or.inl rfl))
                            (fun h => absurd h (by decide)) hm9'
                      · ftactic =>
                          have hnok2 : ok2 = false := by assumption
                          rw [hnok2] at hpw2
                          have hdw8 : DenseWatchLargeOk h5 vs7 → DenseWatchLargeOk h8 vs8 :=
                            fun hdw5 => viv_denseWatchLargeOk_push_one_ok
                              (fun pr hmem heq => habs5 _ hl0_lt pr hmem heq)
                              hdw5 hdm5' hdm5' rfl rfl hoom5' hoom5' rfl rfl href7 hl0_lt
                              (by rw [hbits1.1]; exact hl1_lt) hbits1.2.1
                              (Or.inl (by rw [List.getElem?_eq_getElem hl3, Option.getD_some]))
                              hmw7_w hpw1
                          have hdw9 : DenseWatchLargeOk h5 vs7 → DenseWatchLargeOk h9 vs9 :=
                            fun hdw5 => inst_denseWatchLargeOk_push_false (hdw8 hdw5) hdm5' hdm5'
                              rfl rfl (fun _ => hoom5') rfl hl1_lt hpw2
                          have hcfg79 : h5.CfgEq h9 := FullHdr.CfgEq.trans hcfg78 hcfg89
                          have hmv79 : h9.max_vars = h5.max_vars :=
                            congrArg FullHdrCfg.max_vars hcfg79
                          have hcw9 := inst_cw_with_watches (h := h5) (h' := h9) (B := vs9)
                            r7.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                            (by simp only [ModeWatchesInv, show h9.dense_mode = 0#64 from hdm5',
                                ↓reduceIte]; exact hwat9)
                          have r9 : VivRel F0 F_cur hp h0 vs0 e0 h9 vs9 e3 :=
                            r7.trans ⟨hcfg79, r7.m6, vivM6Rel_refl e3, hb9,
                              viv_capBounds_of_cfgEq hcfg79 r7.cap, hlen9, hcw9,
                              viv_frameDecOk_congr r7.fdec (Nat.le_refl _) rfl rfl rfl rfl rfl,
                              r7.nodup, by rw [hmv79]; exact r7.lm, by rw [hmv79]; exact r7.mrk,
                              hdm5', rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, hdw9, rfl, rfl,
                              fun a ha => by
                                cases a <;> first | rfl | exact absurd (by decide) ha, rfl⟩
                          exact ⟨h9, vs9, r9, hcl5_le, hm9'⟩
                · ftactic =>
                    have hnok1 : ok1 = false := by assumption
                    rw [hnok1] at hpw1
                    have hdw8 : DenseWatchLargeOk h5 vs7 → DenseWatchLargeOk h8 vs8 := fun hdw5 =>
                      inst_denseWatchLargeOk_push_false hdw5 hdm5' hdm5' rfl rfl
                        (fun _ => hoom5') rfl hl0_lt hpw1
                    have hmv78 : h8.max_vars = h5.max_vars := congrArg FullHdrCfg.max_vars hcfg78
                    have hcw8 := inst_cw_with_watches (h := h5) (h' := h8) (B := vs8) r7.core rfl
                      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                      (by simp only [ModeWatchesInv, show h8.dense_mode = 0#64 from hdm5',
                          ↓reduceIte]; exact hwat8)
                    have r8 : VivRel F0 F_cur hp h0 vs0 e0 h8 vs8 e3 :=
                      r7.trans ⟨hcfg78, r7.m6, vivM6Rel_refl e3, hb8,
                        viv_capBounds_of_cfgEq hcfg78 r7.cap, hlen8, hcw8,
                        viv_frameDecOk_congr r7.fdec (Nat.le_refl _) rfl rfl rfl rfl rfl,
                        r7.nodup, by rw [hmv78]; exact r7.lm, by rw [hmv78]; exact r7.mrk, hdm5',
                        rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, hdw8, rfl, rfl,
                        fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha, rfl⟩
                    exact ⟨h8, vs8, r8, hcl5_le, hm8'⟩)

private abbrev instShrinkTailExpr (hp ar_ptr : BitVec 64) (cref sz : BitVec 32) : Expr Val Cont
    [i64] :=
  dfv (OpCode.add i64) (Arg.var hp, Arg.imm 160, ()) fun p => Expr.load i64 (Arg.var p.fst) fun ld
  => dfv (OpCode.sub i64) (Arg.var ld, Arg.imm 2, ()) fun p => Expr.call "kissat_backtrack"
  (as := [i64, i64]) (bs := []) (Arg.var hp, Arg.var p.fst, ()) fun _ => Expr.call
  "kissat_vivify_unreason" (as := [i64, i32]) (bs := []) (Arg.var hp, Arg.var cref, ()) fun _ =>
  dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun p => dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm
  4, ()) fun p => dfv (OpCode.add i64) (Arg.var ar_ptr, Arg.var p.fst, ()) fun p => dfv
  (OpCode.mul i64) (Arg.imm 3, Arg.imm 4, ()) fun p1 => dfv (OpCode.add i64) (Arg.var p.fst,
  Arg.var p1.fst, ()) fun p => Expr.call "kissat_vivify_best_watch_slice"
  (as := [i64, i64, i32, i32]) (bs := []) (Arg.var hp, Arg.var p.fst, Arg.imm 0, Arg.var sz, ())
  fun _ => dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun p => dfv (OpCode.mul i64) (Arg.var
  p.fst, Arg.imm 4, ()) fun p => dfv (OpCode.add i64) (Arg.var ar_ptr, Arg.var p.fst, ()) fun p =>
  dfv (OpCode.mul i64) (Arg.imm 3, Arg.imm 4, ()) fun p1 => dfv (OpCode.add i64) (Arg.var p.fst,
  Arg.var p1.fst, ()) fun p => Expr.call "kissat_vivify_best_watch_slice"
  (as := [i64, i64, i32, i32]) (bs := []) (Arg.var hp, Arg.var p.fst, Arg.imm 1, Arg.var sz, ())
  fun _ => dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun p => dfv (OpCode.add i64) (Arg.var
  p.fst, Arg.imm 3, ()) fun p => dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p => dfv
  (OpCode.add i64) (Arg.var ar_ptr, Arg.var p.fst, ()) fun p => Expr.load i32 (Arg.var p.fst) fun
  l0 => dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun p => dfv (OpCode.add i64) (Arg.var p.fst,
  Arg.imm 4, ()) fun p => dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p => dfv
  (OpCode.add i64) (Arg.var ar_ptr, Arg.var p.fst, ()) fun p => Expr.load i32 (Arg.var p.fst) fun
  l1 => Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => dfv (OpCode.add i64) (Arg.var hp,
  Arg.imm 760, ()) fun p => Expr.store (Arg.imm (t := i64) 1) (Arg.var p.fst) (Expr.group
  (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.imm 2, ())) Blocks.nil) fun J2 =>
  dfv (OpCode.add i64) (Arg.var hp, Arg.imm 160, ()) fun p => Expr.load i64 (Arg.var p.fst) fun ld
  => dfv (OpCode.cmp .ne i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ()) fun p => Expr.jnz
  (Arg.var p.fst) (Expr.call "kissat_backtrack" (as := [i64, i64]) (bs := []) (Arg.var hp, Arg.imm
  0, ()) fun _ => Expr.jump J2.fst ()) (Expr.jump J2.fst ()))) Blocks.nil) fun Joom => dfv
  (OpCode.and i32) (Arg.var l1, Arg.imm 2147483647, ()) fun p => Expr.call "kissat_push_watch"
  (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) (Arg.var hp, Arg.var l0, Arg.var p.fst,
  Arg.var cref, Arg.imm 2, ()) fun ok1 => Expr.jnz (Arg.var ok1.fst) (dfv (OpCode.and i32)
  (Arg.var l0, Arg.imm 2147483647, ()) fun p => Expr.call "kissat_push_watch"
  (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) (Arg.var hp, Arg.var l1, Arg.var p.fst,
  Arg.var cref, Arg.imm 2, ()) fun ok2 => Expr.jnz (Arg.var ok2.fst) (Expr.ret (Arg.imm 1, ()))
  (Expr.jump Joom.fst ())) (Expr.jump Joom.fst ())

private theorem inst_shrink_post_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat} {F_cur
    : List (List Nat)} (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) (hUnreason :
    Γ.Has "kissat_vivify_unreason" vivUnreasonSpec) (hBestWatchSlice : Γ.Has
    "kissat_vivify_best_watch_slice" vivBestWatchSliceSpec) (hPush : Γ.Has "kissat_push_watch"
    pushWatchSpec) {hp : BitVec 64} {h0 h_uw : FullHdr} {vs0 vs_uw : ArrVals} {e0 e3 : List
    (BitVec 64)} {cref new_sz : BitVec 32} {ar_fin fl' gu' : List (BitVec 32)} {R : Mem 64 →
    Prop} {m : Mem 64} (hQ' : ∀ (rr : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' :
    ArrVals) (m' : Mem 64), VivRel F0 F_cur hp h0 vs0 e0 h' vs' ext' → (rr = 0#64 → h'.oom =
    0#64) → h'.cur_level.toNat ≤ h0.cur_level.toNat → (rr = 0#64 ∨ rr = 1#64 ∨ rr = 2#64 ∨ rr =
    20#64) → (rr = 20#64 → F0.Unsat) → (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h'
    vivFullArrs vs' ⋆ R) m' → Q (rr, ()) m') (r_uw : VivRel F0 F_cur hp h0 vs0 e0 h_uw vs_uw e3)
    (hdw0 : DenseWatchLargeOk h0 vs0) (hfl' : fl'.length = vs_uw.flags.length) (hgu' :
    gu'.length = 64) (hgu23_eq : gu'[23]? = vs_uw.glue_used[23]?) (hdm_uw : h_uw.dense_mode =
    0#64) (hoom_uw : h_uw.oom = 0#64) (hcl_le0 : h_uw.cur_level.toNat ≤ h0.cur_level.toNat)
    (href_uw : cref.toNat ∈ arenaClauseRefs vs_uw.arena h_uw.arena_len.toNat) (habs : ∀ l < 2 *
    h_uw.cur_vars.toNat, ∀ pr ∈ arenaWatchLargePairs vs_uw.watch_stk (watchOff vs_uw.watch_vec
    l) (watchSize vs_uw.watch_vec l), pr.2 ≠ cref) (hsz3 : 3 ≤ new_sz.toNat) (hsz_lt :
    new_sz.toNat < arenaClauseSize vs_uw.arena cref.toNat) (hsz_mv : new_sz.toNat ≤
    h_uw.max_vars.toNat) (nhdr : BitVec 32) (hhdr_eq : ar_fin[cref.toNat]? = some nhdr)
    (hbits : let mid := if arenaHdr vs_uw.arena cref.toNat &&& 8388608#32 = 0#32
               then arenaHdr vs_uw.arena cref.toNat ||| 8388608#32
               else arenaHdr vs_uw.arena cref.toNat
             nhdr &&& 524288#32 = mid &&& 524288#32 ∧ nhdr &&& 8388608#32 = mid &&& 8388608#32 ∧
               nhdr &&& 4194304#32 = mid &&& 4194304#32 ∧
               nhdr &&& 2097152#32 = mid &&& 2097152#32 ∧
               nhdr &&& 16777216#32 = mid &&& 16777216#32)
    (hpos' : ar_fin[cref.toNat + 1]? = some 2#32) (hsz' : ar_fin[cref.toNat + 2]? = some new_sz)
    (hshrk0 : arenaHdr vs_uw.arena cref.toNat &&& 8388608#32 = 0#32 →
      ar_fin[cref.toNat + 3 + arenaClauseSize vs_uw.arena cref.toNat - 1]? = some 4294967295#32 ∧
      ∀ i, cref.toNat + 3 + new_sz.toNat ≤ i →
        i < cref.toNat + 3 + arenaClauseSize vs_uw.arena cref.toNat - 1 →
        ar_fin[i]?.getD 4294967295#32 ≠ 4294967295#32)
    (hshrk1 : arenaHdr vs_uw.arena cref.toNat &&& 8388608#32 ≠ 0#32 →
      ∀ i, cref.toNat + 3 + new_sz.toNat ≤ i →
        i < cref.toNat + 3 + arenaClauseSize vs_uw.arena cref.toNat →
        ar_fin[i]?.getD 4294967295#32 ≠ 4294967295#32)
    (har_len : ar_fin.length = vs_uw.arena.length)
    (hout : ∀ i, i < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs_uw.arena cref.toNat ≤ i →
      ar_fin[i]? = vs_uw.arena[i]?)
    (hlits_lt : ∀ l ∈ arenaClauseLits ar_fin cref.toNat, l < 2 * h_uw.cur_vars.toNat)
    (hlits_nd : (List.map (· / 2) (arenaClauseLits ar_fin cref.toNat)).Nodup)
    (hlits_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar_fin cref.toNat)))
    (hgarb_fin : arenaClauseGarb ar_fin cref.toNat = false)
    (hm : (Eq (h_uw.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
      ArrSet h_uw vivFullArrs { vs_uw with arena := ar_fin, flags := fl', glue_used := gu' } ⋆
      R) m) :
    wp Γ Q X (instShrinkTailExpr hp h_uw.arena cref new_sz) m := by
  let vs_in := { vs_uw with arena := ar_fin, flags := fl', glue_used := gu' }
  have hb_uw := r_uw.bounds
  have hlen_in : ArrLensOk h_uw vivFullArrs vs_in := by
    intro a ha; have h0 := r_uw.lens a ha
    cases a <;> simp only [ArrVals.get, vs_in] at h0 ⊢
    all_goals first | exact h0 | exact har_len.trans h0 | exact hfl'.trans h0 | exact hgu'
  have hcw_in : CoreWitnessInv F0 F_cur h_uw { vs_in with arena := vs_uw.arena } :=
    viv_core_congr r_uw.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  sym =>
    fsteps_nogrp
    ftactic =>
      refine inst_bt_raw_call_wp hBt _ hb_uw hlen_in hcw_in r_uw.fdec hm _
        fun h4 vs4 m4 hcfg4 hb4 hlen4 hcw4_pre hfd4 hcl4 hoom4 _ hcv4 hal4 hwl4 hdm4 hprob4
          hfl4 htl4 hmcl4 hext4 _ _ _ _ hun4 hm4 => ?_
      have hcl4_le : h4.cur_level.toNat ≤ h_uw.cur_level.toNat := by
        rw [hcl4]; exact Nat.min_le_left _ _
      sym =>
        fsteps_nogrp
        ftactic =>
          refine inst_unreason_raw_call_wp hUnreason hb4 hlen4 hcw4_pre hfd4 hm4 _
            fun h5 vs5 m5 hcfg45 hb5 hlen5 hcw5_pre hfd5 hna5 hcl5_le hdm5 hcv5 hal5 hwl5
              hprob5 hfl5 htl5 hmcl5 hext5 hoom5 hinc5 hun5 hm5 => ?_
          have hcl5_le : h5.cur_level.toNat ≤ h0.cur_level.toNat := by omega
          have hcfg_uw5 := FullHdr.CfgEq.trans hcfg4 hcfg45
          have hun_tot : ∀ a : ArrayFieldTag, a ∉ vivUnreasonArrs → vs5.get a = vs_in.get a :=
            fun a ha => (hun5 a ha).trans (hun4 a ha)
          have hpost5 := inst_shrink_post_unreason r_uw hdw0 hdm_uw hoom_uw href_uw habs hsz3 hsz_lt
            nhdr hhdr_eq hbits hpos' hsz' hshrk0 hshrk1 har_len hout hlits_lt hlits_nd hlits_ent
            hgarb_fin hcfg_uw5 hb5 hlen5 hcw5_pre hfd5 hna5 (hdm5.trans hdm4) (hcv5.trans hcv4)
            (hal5.trans hal4) (hwl5.trans hwl4) (hprob5.trans hprob4) (hfl5.trans hfl4)
            (htl5.trans htl4) (hmcl5.trans hmcl4) (hext5.trans hext4) (hoom5.trans hoom4)
            hgu23_eq hun_tot
          obtain ⟨r5, ha5, hnd5, habs5, hdm5', hoom5', href5, hgarb5⟩ := hpost5
          have hsz5_eq : arenaClauseSize vs5.arena cref.toNat = new_sz.toNat := by
            have har5 : vs5.arena = ar_fin := hun_tot .arena (by decide)
            unfold arenaClauseSize; rw [har5, hsz', Option.getD_some]
          have hal5_len : vs5.arena.length = h5.arena_cap.toNat := hlen5 .arena (by decide)
          have := hb5.arena_len_le
          have hlits5_lt : ∀ k < new_sz.toNat,
              (vs5.arena[cref.toNat + 3 + k]?.getD 0#32).toNat < 2 * h5.cur_vars.toNat := by
            intro k hk
            have hwf5 := ha5.refs_wf cref.toNat href5
            have hbd5 : cref.toNat + 3 + arenaClauseSize vs5.arena cref.toNat ≤
                vs5.arena.length := by
              have := Nat.le_trans hwf5.2.2.1 hwf5.2.2.2.1; omega
            exact ha5.lits_lt cref.toNat href5 hgarb5 _
              ((arenaClauseLits_mem_iff hbd5).mpr ⟨k, by rw [hsz5_eq]; exact hk, rfl⟩)
          have hmv5 : h5.max_vars = h_uw.max_vars := congrArg FullHdrCfg.max_vars hcfg_uw5
          have har5_ptr : h5.arena = h_uw.arena := by cases h_uw; simp_all [FullHdr.CfgEq]
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [← har5_ptr]
              refine inst_bws_call_wp hBestWatchSlice 0#32 hb5 hlen5 ha5 hnd5 href5 hgarb5
                hsz5_eq (by change 0 < new_sz.toNat; omega) (by rw [hmv5]; exact hsz_mv)
                hlits5_lt hm5 _ fun ar6 m6 har6_len ha6 hnd6 hrefs6 hperm6 hout6 hm6 => ?_
              let vs6 := { vs5 with arena := ar6 }
              have href6 : cref.toNat ∈ arenaClauseRefs vs6.arena h5.arena_len.toNat := by
                change cref.toNat ∈ arenaClauseRefs ar6 h5.arena_len.toNat; rw [hrefs6]; exact href5
              have hgarb6 : arenaClauseGarb vs6.arena cref.toNat = false := by
                unfold arenaClauseGarb arenaHdr
                rw [hout6 cref.toNat (Or.inl (by omega))]; exact hgarb5
              have hsz6_eq : arenaClauseSize vs6.arena cref.toNat = new_sz.toNat := by
                unfold arenaClauseSize
                rw [show vs6.arena[cref.toNat + 2]? = vs5.arena[cref.toNat + 2]? from
                  hout6 _ (Or.inl (by omega))]
                exact hsz5_eq
              have hlits6_lt : ∀ k < new_sz.toNat,
                  (vs6.arena[cref.toNat + 3 + k]?.getD 0#32).toNat < 2 * h5.cur_vars.toNat := by
                intro k hk
                have hwf6 := ha6.refs_wf cref.toNat href6
                have hal6 : h5.arena_len.toNat ≤ ar6.length := by
                  have h5a : vs5.arena.length = h5.arena_cap.toNat := r5.lens .arena (by decide)
                  have := r5.bounds.arena_len_le; omega
                have hbd6 : cref.toNat + 3 + arenaClauseSize vs6.arena cref.toNat ≤
                    vs6.arena.length :=
                  Nat.le_trans hwf6.2.2.1 (Nat.le_trans hwf6.2.2.2.1 hal6)
                exact ha6.lits_lt cref.toNat href6 hgarb6 _
                  ((arenaClauseLits_mem_iff hbd6).mpr ⟨k, by rw [hsz6_eq]; exact hk, rfl⟩)
              have hlen6 : ArrLensOk h5 vivFullArrs vs6 := viv_arrLensOk_set_arena hlen5
                (har6_len.trans (hlen5 .arena (by decide)))
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine inst_bws_call_wp hBestWatchSlice 1#32 hb5 hlen6 ha6 hnd6 href6 hgarb6
                    hsz6_eq (by change 1 < new_sz.toNat; omega) (by rw [hmv5]; exact hsz_mv)
                    hlits6_lt hm6 _ fun ar7 m7 har7_len ha7 hnd7 hrefs7 hperm7 hout7 hm7 => ?_
                  let vs7 := { vs6 with arena := ar7 }
                  have href7 : cref.toNat ∈ arenaClauseRefs vs7.arena h5.arena_len.toNat := by
                    change cref.toNat ∈ arenaClauseRefs ar7 h5.arena_len.toNat; rw [hrefs7]
                    exact href6
                  have hgarb7 : arenaClauseGarb vs7.arena cref.toNat = false := by
                    unfold arenaClauseGarb arenaHdr
                    rw [hout7 cref.toNat (Or.inl (by omega))]; exact hgarb6
                  have hsz7_eq : arenaClauseSize vs7.arena cref.toNat = new_sz.toNat := by
                    unfold arenaClauseSize
                    rw [show vs7.arena[cref.toNat + 2]? = vs6.arena[cref.toNat + 2]? from
                      hout7 _ (Or.inl (by omega))]
                    exact hsz6_eq
                  have hlen7 : ArrLensOk h5 vivFullArrs vs7 := viv_arrLensOk_set_arena hlen6
                    (har7_len.trans (hlen6 .arena (by decide)))
                  have hmw7 : ModeWatchesInv F_cur h5.cur_vars.toNat h5.arena_len.toNat
                      h5.wlen.toNat h5.dense_mode vs7.arena vs7.watch_vec vs7.watch_stk :=
                    viv_modeWatchesInv_with_refs r5.core.watches hdm5' (hrefs7.trans hrefs6)
                  have hcw7 := viv_cw_update_arena_watches (h' := h5) (vs' := vs7) r5.core
                    (fun idx hidx => hna5 idx hidx)
                    rfl rfl rfl rfl (fun hi => r5.core.inconsistent_sound hi)
                    rfl rfl rfl rfl rfl rfl (hrefs7.trans hrefs6) (fun r hr hrc => by
                      have hwf_c := r5.core.arena.refs_wf cref.toNat href5
                      have hwf_r := r5.core.arena.refs_wf r hr
                      have hdj := Forward.arenaRefs_disjoint href5 hr (Ne.symm hrc)
                      have heq : ∀ j, r ≤ j → j < r + 3 + arenaClauseSize vs5.arena r →
                          ar7[j]? = vs5.arena[j]? := fun j hj1 hj2 =>
                        (hout7 j (by rcases hdj with h1 | h2 <;> omega)).trans
                          (hout6 j (by rcases hdj with h1 | h2 <;> omega))
                      have hsz_r : arenaClauseSize ar7 r = arenaClauseSize vs5.arena r := by
                        unfold arenaClauseSize; rw [heq (r + 2) (by omega) (by omega)]
                      have hg_r : arenaClauseGarb ar7 r = arenaClauseGarb vs5.arena r := by
                        unfold arenaClauseGarb arenaHdr; rw [heq r (by omega) (by omega)]
                      have hbd0 : r + 3 + arenaClauseSize vs5.arena r ≤ vs5.arena.length := by
                        have := Nat.le_trans hwf_r.2.2.1 hwf_r.2.2.2.1; omega
                      have hbd1 : r + 3 + arenaClauseSize ar7 r ≤ ar7.length := by
                        rw [hsz_r, har7_len, har6_len]; exact hbd0
                      exact ⟨arenaClauseLits_eq_of_hold hbd0 hbd1 hsz_r (fun j hj =>
                        heq (r + 3 + j) (by omega) (by omega)), hg_r⟩)
                    ha7 hmw7 (by
                      intro r hr hng
                      rw [hrefs7, hrefs6] at hr; by_cases hrc : r = cref.toNat
                      · have h0 := (hout7 r (Or.inl (by omega))).trans
                          (hout6 r (Or.inl (by omega)))
                        have h1 := (hout7 (r + 1) (Or.inl (by omega))).trans
                          (hout6 (r + 1) (Or.inl (by omega)))
                        have h2 := (hout7 (r + 2) (Or.inl (by omega))).trans
                          (hout6 (r + 2) (Or.inl (by omega)))
                        rw [h1, h2]; exact r5.core.srch_ok r hr (by
                          change ((ar7[r]?.getD 0#32 &&& 524288#32) != 0#32) = false at hng
                          rw [h0] at hng; exact hng)
                      · have hwf_c := r5.core.arena.refs_wf cref.toNat href5
                        have hwf_r := r5.core.arena.refs_wf r hr
                        have hdj := Forward.arenaRefs_disjoint href5 hr (Ne.symm hrc)
                        have h0 := (hout7 r (by rcases hdj with h1 | h2 <;> omega)).trans
                          (hout6 r (by rcases hdj with h1 | h2 <;> omega))
                        have h1 := (hout7 (r + 1) (by rcases hdj with h1 | h2 <;> omega)).trans
                          (hout6 (r + 1) (by rcases hdj with h1 | h2 <;> omega))
                        have h2 := (hout7 (r + 2) (by rcases hdj with h1 | h2 <;> omega)).trans
                          (hout6 (r + 2) (by rcases hdj with h1 | h2 <;> omega))
                        rw [h1, h2]; exact r5.core.srch_ok r hr (by
                          change ((ar7[r]?.getD 0#32 &&& 524288#32) != 0#32) = false at hng
                          rw [h0] at hng; exact hng))
                  have hdw7 : DenseWatchLargeOk h5 vs5 → DenseWatchLargeOk h5 vs7 := fun hdw5 => by
                    refine inst_denseWatchLargeOk_of_absent_other hdw5 rfl rfl rfl
                      (fun ho => ho) rfl rfl (hrefs7.trans hrefs6)
                      (fun l hl pr hmem heq => habs5 l hl pr hmem (BitVec.eq_of_toNat_eq heq))
                      fun r hr hrc => ?_
                    have hwf_c := r5.core.arena.refs_wf cref.toNat href5
                    have hwf_r := r5.core.arena.refs_wf r hr
                    have hdj := Forward.arenaRefs_disjoint href5 hr (Ne.symm hrc)
                    refine ⟨?_, ?_, ?_⟩
                    · unfold arenaClauseGarb arenaHdr
                      rw [(hout7 r (by rcases hdj with h1 | h2 <;> omega)).trans
                        (hout6 r (by rcases hdj with h1 | h2 <;> omega))]
                    · rw [(hout7 (r + 3) (by rcases hdj with h1 | h2 <;> omega)).trans
                        (hout6 (r + 3) (by rcases hdj with h1 | h2 <;> omega))]
                    · rw [(hout7 (r + 4) (by rcases hdj with h1 | h2 <;> omega)).trans
                        (hout6 (r + 4) (by rcases hdj with h1 | h2 <;> omega))]
                  have r7 : VivRel F0 F_cur hp h0 vs0 e0 h5 vs7 e3 :=
                    r5.trans ⟨FullHdr.CfgEq.refl h5, r5.m6, vivM6Rel_refl e3, hb5,
                      r5.cap, hlen7, hcw7, r5.fdec, hnd7, r5.lm, r5.mrk, r5.dm, rfl, rfl,
                      Nat.le_refl _, rfl, rfl, rfl, rfl, hdw7, hrefs7.trans hrefs6, rfl,
                      fun a ha => by
                        have hna : a ≠ .arena := fun h => ha (h ▸ by decide)
                        cases a <;> first | rfl | exact absurd rfl hna, rfl⟩
                  exact inst_push_two_wp hBt hPush hQ' r7 hdw0 hb5 hlen7 ha7 hnd7 hdm5' hoom5'
                    hcl5_le href7 hgarb7 (by rw [hsz7_eq]; omega) habs5 hmw7 hm7

/-! ## 5. Top-Level Proof `kissat_vivify_instantiate_wp` -/

private abbrev instBinTailExpr (hp ar_ptr : BitVec 64) (cref old_sz hdr0 b0 b1 ki : BitVec 32) :
    Expr Val Cont [i64] :=
  dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun p_c64 => dfv (OpCode.mul i64) (Arg.var p_c64.fst,
  Arg.imm 4, ()) fun p_cm => dfv (OpCode.add i64) (Arg.var ar_ptr, Arg.var p_cm.fst, ()) fun p_ca
  => dfv (OpCode.or i32) (Arg.var hdr0, Arg.imm 524288, ()) fun p_gh => Expr.store (Arg.var
  p_gh.fst) (Arg.var p_ca.fst) (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 472, ()) fun p_ag =>
  Expr.load i64 (Arg.var p_ag.fst) fun ag0 => dfv (OpCode.add i64) (Arg.var ag0, Arg.imm 3, ())
  fun p_sz3 => dfv (OpCode.zext 32 64) (Arg.var old_sz, ()) fun p_osz => dfv (OpCode.add i64)
  (Arg.var p_sz3.fst, Arg.var p_osz.fst, ()) fun p_ag1 => dfv (OpCode.add i64) (Arg.var hp,
  Arg.imm 472, ()) fun p_ag2 => Expr.store (Arg.var p_ag1.fst) (Arg.var p_ag2.fst) (Expr.group
  (sig := [[i32]]) (fun _ => Blocks.cons (fun _ => Expr.call "kissat_backtrack" (as := [i64, i64])
  (bs := []) (Arg.var hp, Arg.imm 0, ()) fun _ => Expr.group (sig := [[]]) (fun _ => Blocks.cons
  (fun _ => Expr.ret (Arg.imm 1, ())) Blocks.nil) fun Jret1 => dfv (OpCode.cmp .ne i32 .bool
  (by decide)) (Arg.var b0, Arg.imm 4294967295, ()) fun p_n0 => Expr.jnz (Arg.var p_n0.fst) (dfv
  (OpCode.cmp .ne i32 .bool (by decide)) (Arg.var b1, Arg.imm 4294967295, ()) fun p_n1 => Expr.jnz
  (Arg.var p_n1.fst) (Expr.call "kissat_new_binary_clause_impl" (as := [i64, i32, i32])
  (bs := [i64]) (Arg.var hp, Arg.var b0, Arg.var b1, ()) fun pr => dfv (OpCode.cmp .eq i64 .bool
  (by decide)) (Arg.var pr.fst, Arg.imm 20, ()) fun p20 => Expr.jnz (Arg.var p20.fst) (Expr.ret
  (Arg.imm 20, ())) (dfv (OpCode.cmp .eq i64 .bool (by decide)) (Arg.var pr.fst, Arg.imm 2, ())
  fun p2 => Expr.jnz (Arg.var p2.fst) (Expr.ret (Arg.imm 2, ())) (Expr.jump Jret1.fst ())))
  (Expr.jump Jret1.fst ())) (Expr.jump Jret1.fst ())) Blocks.nil) fun Jout => dfv (OpCode.and i32)
  (Arg.var hdr0, Arg.imm 4194304, ()) fun prd => dfv (OpCode.cmp .ne i32 .bool (by decide))
  (Arg.var prd.fst, Arg.imm 0, ()) fun prd0 => Expr.jnz (Arg.var prd0.fst) (Expr.group
  (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump Jout.fst (Arg.var ki, ())) Blocks.nil)
  fun J => dfv (OpCode.add i64) (Arg.var hp, Arg.imm 496, ()) fun p1 => Expr.load i64 (Arg.var
  p1.fst) fun ld => dfv (OpCode.cmp .ugt i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ()) fun p2
  => Expr.jnz (Arg.var p2.fst) (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 496, ()) fun p3 =>
  Expr.load i64 (Arg.var p3.fst) fun ld1 => dfv (OpCode.sub i64) (Arg.var ld1, Arg.imm 1, ()) fun
  p4 => dfv (OpCode.add i64) (Arg.var hp, Arg.imm 496, ()) fun p5 => Expr.store (Arg.var p4.fst)
  (Arg.var p5.fst) (Expr.jump J.fst ())) (Expr.jump J.fst ())) (Expr.group (sig := [[]]) (fun _ =>
  Blocks.cons (fun _ => dfv (OpCode.add i64) (Arg.var hp, Arg.imm 800, ()) fun pf => Expr.load i64
  (Arg.var pf.fst) fun ldf => Expr.group (sig := [[i32]]) (fun Jf => Blocks.cons (fun pk => dfv
  (OpCode.cmp .ult i32 .bool (by decide)) (Arg.var pk.fst, Arg.var old_sz, ()) fun pf1 => Expr.jnz
  (Arg.var pf1.fst) (dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun pf2 => dfv (OpCode.add i64)
  (Arg.var pf2.fst, Arg.imm 3, ()) fun pf3 => dfv (OpCode.zext 32 64) (Arg.var pk.fst, ()) fun pf4
  => dfv (OpCode.add i64) (Arg.var pf3.fst, Arg.var pf4.fst, ()) fun pf5 => dfv (OpCode.mul i64)
  (Arg.var pf5.fst, Arg.imm 4, ()) fun pf6 => dfv (OpCode.add i64) (Arg.var ar_ptr, Arg.var
  pf6.fst, ()) fun pf7 => Expr.load i32 (Arg.var pf7.fst) fun ldl => dfv (OpCode.lshr i32)
  (Arg.var ldl, Arg.imm 1, ()) fun pf8 => dfv (OpCode.zext 32 64) (Arg.var pf8.fst, ()) fun pf9 =>
  dfv (OpCode.mul i64) (Arg.var pf9.fst, Arg.imm 4, ()) fun pf10 => dfv (OpCode.add i64) (Arg.var
  ldf, Arg.var pf10.fst, ()) fun pf11 => dfv (OpCode.lshr i32) (Arg.var ldl, Arg.imm 1, ()) fun
  pf12 => dfv (OpCode.zext 32 64) (Arg.var pf12.fst, ()) fun pf13 => dfv (OpCode.mul i64) (Arg.var
  pf13.fst, Arg.imm 4, ()) fun pf14 => dfv (OpCode.add i64) (Arg.var ldf, Arg.var pf14.fst, ())
  fun pf15 => Expr.load i32 (Arg.var pf15.fst) fun ldfl => dfv (OpCode.or i32) (Arg.var ldfl,
  Arg.imm 16, ()) fun pf16 => Expr.store (Arg.var pf16.fst) (Arg.var pf11.fst) (dfv (OpCode.add
  i32) (Arg.var pk.fst, Arg.imm 1, ()) fun pf17 => Expr.jump Jf.fst (Arg.var pf17.fst, ())))
  (Expr.jump Jout.fst (Arg.var pk.fst, ()))) Blocks.nil) fun Jf => Expr.jump Jf.fst (Arg.imm 0,
  ())) Blocks.nil) fun J => dfv (OpCode.add i64) (Arg.var hp, Arg.imm 488, ()) fun p1 => Expr.load
  i64 (Arg.var p1.fst) fun ld => dfv (OpCode.cmp .ugt i64 .bool (by decide)) (Arg.var ld, Arg.imm
  0, ()) fun p2 => Expr.jnz (Arg.var p2.fst) (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 488, ())
  fun p3 => Expr.load i64 (Arg.var p3.fst) fun ld1 => dfv (OpCode.sub i64) (Arg.var ld1, Arg.imm
  1, ()) fun p4 => dfv (OpCode.add i64) (Arg.var hp, Arg.imm 488, ()) fun p5 => Expr.store
  (Arg.var p4.fst) (Arg.var p5.fst) (Expr.jump J.fst ())) (Expr.jump J.fst ()))))

private abbrev instBranchBinExpr (hp ar_ptr vals_ptr lvl_ptr : BitVec 64) (cref lit old_sz hdr0 :
    BitVec 32) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32, i32, i32]]) (fun J => Blocks.cons (fun p => dfv (OpCode.cmp .ult i32
  .bool (by decide)) (Arg.var p.snd.snd.fst, Arg.var old_sz, ()) fun p1 => Expr.jnz (Arg.var
  p1.fst) (dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun p2 => dfv (OpCode.add i64) (Arg.var
  p2.fst, Arg.imm 3, ()) fun p3 => dfv (OpCode.zext 32 64) (Arg.var p.snd.snd.fst, ()) fun p4 =>
  dfv (OpCode.add i64) (Arg.var p3.fst, Arg.var p4.fst, ()) fun p5 => dfv (OpCode.mul i64)
  (Arg.var p5.fst, Arg.imm 4, ()) fun p6 => dfv (OpCode.add i64) (Arg.var ar_ptr, Arg.var p6.fst,
  ()) fun p7 => Expr.load i32 (Arg.var p7.fst) fun ld => Expr.group (sig := [[i32, i32]]) (fun _Js
  => Blocks.cons (fun ps => dfv (OpCode.add i32) (Arg.var p.snd.snd.fst, Arg.imm 1, ()) fun p8 =>
  Expr.jump J.fst (Arg.var ps.fst, Arg.var ps.snd.fst, Arg.var p8.fst, ())) Blocks.nil) fun Js =>
  dfv (OpCode.cmp .ne i32 .bool (by decide)) (Arg.var ld, Arg.var lit, ()) fun p8 => Expr.jnz
  (Arg.var p8.fst) (Expr.group (sig := [[]]) (fun _Jk => Blocks.cons (fun _ => Expr.group
  (sig := [[i32, i32]]) (fun _Ju => Blocks.cons (fun pu => Expr.jump Js.fst (Arg.var pu.fst,
  Arg.var pu.snd.fst, ())) Blocks.nil) fun Ju => dfv (OpCode.cmp .eq i32 .bool (by decide))
  (Arg.var p.fst, Arg.imm 4294967295, ()) fun p9 => Expr.jnz (Arg.var p9.fst) (Expr.jump Ju.fst
  (Arg.var ld, Arg.var p.snd.fst, ())) (Expr.jump Ju.fst (Arg.var p.fst, Arg.var ld, ())))
  Blocks.nil) fun Jk => dfv (OpCode.zext 32 64) (Arg.var ld, ()) fun p9 => dfv (OpCode.add i64)
  (Arg.var vals_ptr, Arg.var p9.fst, ()) fun p10 => Expr.load i8 (Arg.var p10.fst) fun ldv => dfv
  (OpCode.trunc 32 8) (Arg.imm 0, ()) fun p11 => dfv (OpCode.sext 8 32) (Arg.var ldv, ()) fun p12
  => dfv (OpCode.sext 8 32) (Arg.var p11.fst, ()) fun p13 => dfv (OpCode.cmp .slt i32 .bool
  (by decide)) (Arg.var p12.fst, Arg.var p13.fst, ()) fun p14 => Expr.jnz (Arg.var p14.fst) (dfv
  (OpCode.lshr i32) (Arg.var ld, Arg.imm 1, ()) fun p15 => dfv (OpCode.zext 32 64) (Arg.var
  p15.fst, ()) fun p16 => dfv (OpCode.mul i64) (Arg.var p16.fst, Arg.imm 4, ()) fun p17 => dfv
  (OpCode.add i64) (Arg.var lvl_ptr, Arg.var p17.fst, ()) fun p18 => Expr.load i32 (Arg.var
  p18.fst) fun ldl => dfv (OpCode.cmp .eq i32 .bool (by decide)) (Arg.var ldl, Arg.imm 0, ()) fun
  p19 => Expr.jnz (Arg.var p19.fst) (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ()))
  (Expr.jump Jk.fst ())) (Expr.jump Jk.fst ())) (Expr.jump Js.fst (Arg.var p.fst, Arg.var
  p.snd.fst, ()))) (instBinTailExpr hp ar_ptr cref old_sz hdr0 p.fst p.snd.fst p.snd.snd.fst))
  Blocks.nil) fun J => Expr.jump J.fst (Arg.imm 4294967295, Arg.imm 4294967295, Arg.imm 0, ())

private theorem inst_branch_bin_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
      {F_cur : List (List Nat)} (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) (hBin
      : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec) {hp : BitVec 64} {h0 h3
      : FullHdr} {vs0 vs3 : ArrVals} {e0 e3 : List (BitVec 64)} {cref lit hdr0 old_sz : BitVec
      32} {tmp0 : List (BitVec 32)} {R : Mem 64 → Prop} {m3 : Mem 64} (hQ' : ∀ (rr : BitVec
      64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64), VivRel F0
      F_cur hp h0 vs0 e0 h' vs' ext' → (rr = 0#64 → h'.oom = 0#64) → h'.cur_level.toNat ≤
      h0.cur_level.toNat → (rr = 0#64 ∨ rr = 1#64 ∨ rr = 2#64 ∨ rr = 20#64) → (rr = 20#64 →
      F0.Unsat) → (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆
      R) m' → Q (rr, ()) m') (r3 : VivRel F0 F_cur hp h0 vs0 e0 h3 vs3 e3) (hdw :
      DenseWatchLargeOk h0 vs0) (hoom3 : h3.oom = 0#64) (href3 : cref.toNat ∈ arenaClauseRefs
      vs3.arena h3.arena_len.toNat) (_hng3 : arenaClauseGarb vs3.arena cref.toNat = false)
      (hcref_lt3 : cref.toNat < vs3.arena.length) (hcref2_lt3 : cref.toNat + 2 <
      vs3.arena.length) (hhdr0_eq : hdr0 = vs3.arena[cref.toNat]'hcref_lt3) (hold_sz_eq :
      old_sz = vs3.arena[cref.toNat + 2]'hcref2_lt3) (hbd_c : cref.toNat + 3 + arenaClauseSize
      vs3.arena cref.toNat < 2 * dimacsBound ∧ cref.toNat + 3 + arenaClauseSize vs3.arena
      cref.toNat ≤ vs3.arena.length ∧ 2 ≤ arenaClauseSize vs3.arena cref.toNat ∧ (∀ l ∈
      arenaClauseLits vs3.arena cref.toNat, l < 2 * h3.cur_vars.toNat) ∧ (∀ k <
      arenaClauseSize vs3.arena cref.toNat, (vs3.arena[cref.toNat + 3 + k]?.getD 0#32).toNat <
      2 * h3.cur_vars.toNat) ∧ (∀ k < arenaClauseSize vs3.arena cref.toNat,
      vs3.arena[cref.toNat + 3 + k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)) (hkept :
      (cnfOfClauses F_cur).EntailsClause (cnfClause ((instKeptBv vs3.arena vs3.values
      vs3.level lit cref.toNat (arenaClauseSize vs3.arena cref.toNat)).map BitVec.toNat)) ∧
      (((instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat (arenaClauseSize vs3.arena
      cref.toNat)).map BitVec.toNat).map (· / 2)).Nodup ∧ (∀ l ∈ (instKeptBv vs3.arena
      vs3.values vs3.level lit cref.toNat (arenaClauseSize vs3.arena cref.toNat)).map
      BitVec.toNat, l < 2 * h3.cur_vars.toNat) ∧ h3.cur_level.toNat - 1 ≤ (instKeptBv
      vs3.arena vs3.values vs3.level lit cref.toNat (arenaClauseSize vs3.arena
      cref.toNat)).length ∧ (instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat
      (arenaClauseSize vs3.arena cref.toNat)).length < arenaClauseSize vs3.arena cref.toNat ∧
      (h3.cur_level.toNat ≤ tmp0.length → ∀ l ∈ (instKeptBv vs3.arena vs3.values vs3.level lit
      cref.toNat (arenaClauseSize vs3.arena cref.toNat)).map BitVec.toNat, l ∈ (tmp0.take
      (h3.cur_level.toNat - 1)).map BitVec.toNat)) (htm0 : h3.cur_level.toNat ≤ tmp0.length)
      (hcl3_3 : h3.cur_level = 3#64) (hm_ar3 : (Eq ((h3.set_viv_cnt (h3.viv_cnt + 1#64)).At
      hp) ⋆ array (t := i32) h3.arena vs3.arena ⋆ (array64 (hp - 2304#64) e3 ⋆ ArrSet h3
      instRestAr vs3 ⋆ R)) m3) : wp Γ Q X (instBranchBinExpr hp h3.arena h3.values h3.level
      cref lit old_sz hdr0) m3 := by
  let h3c := h3.set_viv_cnt (h3.viv_cnt + 1#64)
  have r3c : VivRel F0 F_cur hp h0 vs0 e0 h3c vs3 e3 := viv_rel_viv_cnt r3
  have hb3c := r3c.bounds
  have hhdr0_get : vs3.arena[cref.toNat]?.getD 0#32 = hdr0 := by
    rw [hhdr0_eq, List.getElem?_eq_getElem hcref_lt3, Option.getD_some]
  have hold_sz_get : vs3.arena[cref.toNat + 2]?.getD 0#32 = old_sz := by
    rw [hold_sz_eq, List.getElem?_eq_getElem hcref2_lt3, Option.getD_some]
  have hold_sz_nat : old_sz.toNat = arenaClauseSize vs3.arena cref.toNat := by
    unfold arenaClauseSize; rw [hold_sz_get]
  have hkept_len2 : (instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat
      old_sz.toNat).length = 2 := by
    have h2_le : 2 ≤ (instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat
        (arenaClauseSize vs3.arena cref.toNat)).length := by
      have := hkept.2.2.2.1; rw [hcl3_3] at this; exact this
    have h_le2 := instKeptBv_len_le_two hkept.2.1 fun l hl => by
      simpa [hcl3_3] using hkept.2.2.2.2.2 htm0 l hl
    rw [hold_sz_nat]; omega
  have hm3v := inst_view3 (inst_fold_ar hm_ar3)
  rw [show h3.arena = h3c.arena by rfl, show h3.values = h3c.values by rfl,
    show h3.level = h3c.level by rfl] at hm3v ⊢
  refine inst_bin_loop_wp (cref := cref) (old_sz := old_sz) (lit := lit)
    (K := instBinTailExpr hp h3c.arena cref old_sz hdr0) hb3c.cur_vars_le hb3c.max_vars_lt
    (by rw [hold_sz_nat]; exact hbd_c.2.1) (by rw [hold_sz_nat]; exact hbd_c.1)
    (show vs3.values.length = 2 * h3c.max_vars.toNat from r3c.lens .values (by decide))
    (show vs3.level.length = h3c.max_vars.toNat from r3c.lens .level (by decide))
    (fun k hk => by rw [hold_sz_nat] at hk; exact hbd_c.2.2.2.2.1 k hk)
    r3c.core.vals_domain (by rw [hkept_len2]; omega) hm3v fun b0 b1 ki hki h1 h2 h3_fn => ?_
  have hpair := inst_bin_pair_eq hkept_len2 h3_fn
  rw [hold_sz_nat] at hpair
  have hff32 : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl
  have hb0_ne : b0 ≠ 0xFFFFFFFF#32 := fun hb => by
    have h0lt := hkept.2.2.1 b0.toNat (by rw [hpair]; simp); rw [hb, hff32] at h0lt
    have := r3.bounds.cur_vars_le; have := r3.bounds.max_vars_lt; unfold dimacsBound at *; omega
  have hb1_ne : b1 ≠ 0xFFFFFFFF#32 := fun hb => by
    have h1lt := hkept.2.2.1 b1.toNat (by rw [hpair]; simp); rw [hb, hff32] at h1lt
    have := r3.bounds.cur_vars_le; have := r3.bounds.max_vars_lt; unfold dimacsBound at *; omega
  clear hm3v
  obtain ⟨hv, hhv, hm_hv⟩ : ∃ hv : FullHdr, hv = h3c ∧
      (Eq (hv.At hp) ⋆ array (t := i32) hv.arena vs3.arena ⋆
        (array64 (hp - 2304#64) e3 ⋆ ArrSet h3 instRestAr vs3 ⋆ R)) m3 :=
    ⟨h3c, rfl, by rw [show h3c.arena = h3.arena by cases h3; rfl]; exact hm_ar3⟩
  clear hm_ar3
  rw [← hhv]
  sym =>
    fsteps_nogrp
    ftactic =>
      subst hhv
      refine inst_bin_decr_garb_tail_wp hBt hBin hQ' r3c hdw hoom3 r3c.dm href3
        hhdr0_get.symm hold_sz_get.symm (by rw [hold_sz_nat]; exact hbd_c.2.1)
        (by rw [hold_sz_nat]; exact hbd_c.1) (fun k hk hka => by
          rw [hold_sz_nat] at hk; have hlt := hbd_c.2.2.2.2.1 k hk
          rw [List.getElem?_eq_getElem hka, Option.getD_some] at hlt
          have := hb3c.cur_vars_le; change _ < 2 * h3c.cur_vars.toNat at hlt; omega)
        hb0_ne hb1_ne
        (by change b0.toNat < 2 * h3.cur_vars.toNat; exact hkept.2.2.1 _ (by rw [hpair]; simp))
        (by change b1.toNat < 2 * h3.cur_vars.toNat; exact hkept.2.2.1 _ (by rw [hpair]; simp))
        (by have := hkept.1; rw [hpair] at this; exact this) (inst_fold_ar ?_)
      rw [show (h3c.set_arena_garbage (h3c.arena_garbage +
          (3#64 + BitVec.setWidth 64 old_sz))).arena = h3c.arena by cases h3; rfl]
      rw [← BitVec.add_assoc]
      rw [← ‹_ = vs3.arena.set cref.toNat (hdr0 ||| 524288#32)›]
      unfold instRestAr; rename_i hm_post
      exact (by framecalc using hm_post)

private theorem inst_shrink_ar_fin_ok {F_cur : List (List Nat)} {h3 : FullHdr} {vs3 : ArrVals}
    {cref lit hdr0 old_sz new_sz : BitVec 32} {arC : List (BitVec 32)} (hhdr0_get :
    vs3.arena[cref.toNat]?.getD 0#32 = hdr0) (hold_sz_nat : old_sz.toNat = arenaClauseSize
    vs3.arena cref.toNat) (hcref_lt3 : cref.toNat < vs3.arena.length) (hng3 : arenaClauseGarb
    vs3.arena cref.toNat = false) (hbd_c : cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat
    < 2 * dimacsBound ∧ cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ vs3.arena.length
    ∧ 2 ≤ arenaClauseSize vs3.arena cref.toNat ∧ (∀ l ∈ arenaClauseLits vs3.arena cref.toNat, l
    < 2 * h3.cur_vars.toNat) ∧ (∀ k < arenaClauseSize vs3.arena cref.toNat,
    (vs3.arena[cref.toNat + 3 + k]?.getD 0#32).toNat < 2 * h3.cur_vars.toNat) ∧ (∀ k <
    arenaClauseSize vs3.arena cref.toNat, vs3.arena[cref.toNat + 3 + k]?.getD 0xFFFFFFFF#32 ≠
    0xFFFFFFFF#32)) (hkept : (cnfOfClauses F_cur).EntailsClause (cnfClause ((instKeptBv
    vs3.arena vs3.values vs3.level lit cref.toNat (arenaClauseSize vs3.arena cref.toNat)).map
    BitVec.toNat)) ∧ (((instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat
    (arenaClauseSize vs3.arena cref.toNat)).map BitVec.toNat).map (· / 2)).Nodup ∧ (∀ l ∈
    (instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat (arenaClauseSize vs3.arena
    cref.toNat)).map BitVec.toNat, l < 2 * h3.cur_vars.toNat) ∧ h3.cur_level.toNat - 1 ≤
    (instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat (arenaClauseSize vs3.arena
    cref.toNat)).length ∧ (instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat
    (arenaClauseSize vs3.arena cref.toNat)).length < arenaClauseSize vs3.arena cref.toNat)
    (hnsz_len : new_sz.toNat = (instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat
    old_sz.toNat).length) (harC_len : arC.length = vs3.arena.length) (hin : ∀ j < new_sz.toNat,
    arC[cref.toNat + 3 + j]? = (instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat
    old_sz.toNat)[j]?) (hout_c : ∀ i, i < cref.toNat + 3 ∨ cref.toNat + 3 + new_sz.toNat ≤ i →
    arC[i]? = vs3.arena[i]?)
    (hnsz_ge3 : 3 ≤ new_sz.toNat) :
    let ar2 := (arC.set (cref.toNat + 2) new_sz).set (cref.toNat + 1) 2#32
    let nh0 := if hdr0 &&& 4194304#32 ≠ 0#32 ∧ new_sz.toNat ≤ (hdr0 &&& 524287#32).toNat
      then (hdr0 &&& ~~~524287#32) ||| ((new_sz - 1#32) &&& 524287#32) else hdr0
    let nh1 := if nh0 &&& 8388608#32 = 0#32 then nh0 ||| 8388608#32 else nh0
    ∀ (ar_s : List (BitVec 32)), ar_s.length = vs3.arena.length →
      (nh0 &&& 8388608#32 = 0#32 →
        ar_s = ar2.set (cref.toNat + 3 + old_sz.toNat - 1) 4294967295#32) →
      (nh0 &&& 8388608#32 ≠ 0#32 → ar_s = ar2) →
      let ar_fin := ar_s.set cref.toNat nh1
      let mid := if arenaHdr vs3.arena cref.toNat &&& 8388608#32 = 0#32
                 then arenaHdr vs3.arena cref.toNat ||| 8388608#32
                 else arenaHdr vs3.arena cref.toNat
      ar_fin.length = vs3.arena.length ∧ ar_fin[cref.toNat]? = some nh1 ∧
        (nh1 &&& 524288#32 = mid &&& 524288#32 ∧ nh1 &&& 8388608#32 = mid &&& 8388608#32 ∧
         nh1 &&& 4194304#32 = mid &&& 4194304#32 ∧ nh1 &&& 2097152#32 = mid &&& 2097152#32 ∧
         nh1 &&& 16777216#32 = mid &&& 16777216#32) ∧
        ar_fin[cref.toNat + 1]? = some 2#32 ∧ ar_fin[cref.toNat + 2]? = some new_sz ∧
        (arenaHdr vs3.arena cref.toNat &&& 8388608#32 = 0#32 →
          ar_fin[cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat - 1]? =
            some 4294967295#32 ∧
          ∀ i, cref.toNat + 3 + new_sz.toNat ≤ i →
            i < cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat - 1 →
            ar_fin[i]?.getD 4294967295#32 ≠ 4294967295#32) ∧
        (arenaHdr vs3.arena cref.toNat &&& 8388608#32 ≠ 0#32 →
          ∀ i, cref.toNat + 3 + new_sz.toNat ≤ i →
            i < cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat →
            ar_fin[i]?.getD 4294967295#32 ≠ 4294967295#32) ∧
        (∀ i, i < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ i →
          ar_fin[i]? = vs3.arena[i]?) ∧
        (∀ l ∈ arenaClauseLits ar_fin cref.toNat, l < 2 * h3.cur_vars.toNat) ∧
        (List.map (· / 2) (arenaClauseLits ar_fin cref.toNat)).Nodup ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar_fin cref.toNat)) ∧
        arenaClauseGarb ar_fin cref.toNat = false := by
  intro ar2 nh0 nh1 ar_s hars_len hs0 hs1 ar_fin mid
  let keptBv := instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat old_sz.toNat
  have hnew_lt_old : new_sz.toNat < old_sz.toNat := by
    have := hkept.2.2.2.2; rw [← hold_sz_nat] at this; rw [hnsz_len]; exact this
  have har2_len : ar2.length = vs3.arena.length := by simp [ar2, harC_len]
  have hcref2_lt : cref.toNat + 2 < arC.length := by omega
  have hcref1_lt : cref.toNat + 1 < (arC.set (cref.toNat + 2) new_sz).length := by simp; omega
  have hcref_ars : cref.toNat < ar_s.length := by rw [hars_len]; exact hcref_lt3
  have har2_pos : ar2[cref.toNat + 1]? = some 2#32 := by
    dsimp only [ar2]; rw [List.getElem?_set_self hcref1_lt]
  have har2_sz : ar2[cref.toNat + 2]? = some new_sz := by
    dsimp only [ar2]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hcref2_lt]
  have har2_in : ∀ j < new_sz.toNat, ar2[cref.toNat + 3 + j]? = keptBv[j]? := fun j hj => by
    dsimp only [ar2]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), hin j hj]
  have har2_out : ∀ i, i < cref.toNat + 1 ∨ (i ≠ cref.toNat + 1 ∧ i ≠ cref.toNat + 2 ∧
      (i < cref.toNat + 3 ∨ cref.toNat + 3 + new_sz.toNat ≤ i)) →
      ar2[i]? = vs3.arena[i]? := fun i hi => by
    dsimp only [ar2]; rcases hi with h1 | ⟨hn1, hn2, h34⟩
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        hout_c i (Or.inl (by omega))]
    · rw [List.getElem?_set_ne hn1.symm, List.getElem?_set_ne hn2.symm, hout_c i h34]
  have har_fin_len : ar_fin.length = vs3.arena.length := by simp [ar_fin, hars_len]
  have hbits := viv_bv32_glue_shrk_bits hdr0 new_sz
  have hgl_iff : nh0 &&& 8388608#32 = 0#32 ↔ hdr0 &&& 8388608#32 = 0#32 := hbits.2.2.2.2.2
  have hhdr_fin : ar_fin[cref.toNat]? = some nh1 := by
    dsimp only [ar_fin]; rw [List.getElem?_set_self hcref_ars]
  have hpos_fin : ar_fin[cref.toNat + 1]? = some 2#32 := by
    dsimp only [ar_fin]; rw [List.getElem?_set_ne (by omega)]
    by_cases h8 : nh0 &&& 8388608#32 = 0#32
    · rw [hs0 h8, List.getElem?_set_ne (by omega)]; exact har2_pos
    · rw [hs1 h8]; exact har2_pos
  have hsz_fin : ar_fin[cref.toNat + 2]? = some new_sz := by
    dsimp only [ar_fin]; rw [List.getElem?_set_ne (by omega)]
    by_cases h8 : nh0 &&& 8388608#32 = 0#32
    · rw [hs0 h8, List.getElem?_set_ne (by omega)]; exact har2_sz
    · rw [hs1 h8]; exact har2_sz
  have hshrk0_fin : arenaHdr vs3.arena cref.toNat &&& 8388608#32 = 0#32 →
      ar_fin[cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat - 1]? = some 4294967295#32 ∧
      ∀ i, cref.toNat + 3 + new_sz.toNat ≤ i →
        i < cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat - 1 →
        ar_fin[i]?.getD 4294967295#32 ≠ 4294967295#32 := by
    intro h8
    have h8' : hdr0 &&& 8388608#32 = 0#32 := by simpa only [arenaHdr, hhdr0_get] using h8
    have hs_eq := hs0 (hgl_iff.mpr h8')
    have hidx_lt : cref.toNat + 3 + old_sz.toNat - 1 < ar2.length := by
      rw [har2_len]; rw [← hold_sz_nat] at hbd_c; omega
    rw [← hold_sz_nat]
    refine ⟨?_, fun i hi1 hi2 => ?_⟩
    · dsimp only [ar_fin]
      rw [List.getElem?_set_ne (by omega), hs_eq, List.getElem?_set_self hidx_lt]
    · dsimp only [ar_fin]
      rw [List.getElem?_set_ne (by omega), hs_eq, List.getElem?_set_ne (by omega),
        har2_out i (Or.inr ⟨by omega, by omega, Or.inr hi1⟩)]
      have hki := hbd_c.2.2.2.2.2 (i - (cref.toNat + 3)) (by rw [← hold_sz_nat]; omega)
      simpa only [show cref.toNat + 3 + (i - (cref.toNat + 3)) = i by omega] using hki
  have hshrk1_fin : arenaHdr vs3.arena cref.toNat &&& 8388608#32 ≠ 0#32 →
      ∀ i, cref.toNat + 3 + new_sz.toNat ≤ i →
        i < cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat →
        ar_fin[i]?.getD 4294967295#32 ≠ 4294967295#32 := by
    intro h8 i hi1 hi2
    have h8' : hdr0 &&& 8388608#32 ≠ 0#32 := by simpa only [arenaHdr, hhdr0_get] using h8
    have hn8 : nh0 &&& 8388608#32 ≠ 0#32 := fun h => h8' (hgl_iff.mp h)
    rw [← hold_sz_nat] at hi2
    dsimp only [ar_fin]
    rw [List.getElem?_set_ne (by omega), hs1 hn8,
      har2_out i (Or.inr ⟨by omega, by omega, Or.inr hi1⟩)]
    have hki := hbd_c.2.2.2.2.2 (i - (cref.toNat + 3)) (by rw [← hold_sz_nat]; omega)
    simpa only [show cref.toNat + 3 + (i - (cref.toNat + 3)) = i by omega] using hki
  have hout_fin : ∀ i, i < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ i →
      ar_fin[i]? = vs3.arena[i]? := by
    intro i hi
    rw [← hold_sz_nat] at hi
    have hne_c : i ≠ cref.toNat := by rcases hi with h1 | h2 <;> omega
    have hne_end : i ≠ cref.toNat + 3 + old_sz.toNat - 1 := by
      rcases hi with h1 | h2 <;> omega
    have hout2 : i < cref.toNat + 1 ∨ (i ≠ cref.toNat + 1 ∧ i ≠ cref.toNat + 2 ∧
        (i < cref.toNat + 3 ∨ cref.toNat + 3 + new_sz.toNat ≤ i)) := by
      rcases hi with h1 | h2; · left; omega
      · right; exact ⟨by omega, by omega, Or.inr (by omega)⟩
    dsimp only [ar_fin]
    rw [List.getElem?_set_ne hne_c.symm]; by_cases h8 : nh0 &&& 8388608#32 = 0#32
    · rw [hs0 h8, List.getElem?_set_ne hne_end.symm]; exact har2_out i hout2
    · rw [hs1 h8]; exact har2_out i hout2
  have hlits_fin_eq : arenaClauseLits ar_fin cref.toNat = keptBv.map BitVec.toNat := by
    unfold arenaClauseLits
    have hsz_e : arenaClauseSize ar_fin cref.toNat = new_sz.toNat := by
      unfold arenaClauseSize; rw [hsz_fin, Option.getD_some]
    rw [hsz_e]
    have hbd_f : cref.toNat + 3 + new_sz.toNat ≤ ar_fin.length := by omega
    refine List.ext_getElem? fun j => ?_; by_cases hj : j < new_sz.toNat
    · rw [List.getElem?_map, List.getElem?_take_of_lt hj, List.getElem?_drop, List.getElem?_map]
      have h_in_fin : ar_fin[cref.toNat + 3 + j]? = keptBv[j]? := by
        dsimp only [ar_fin]; rw [List.getElem?_set_ne (by omega)]
        by_cases h8 : nh0 &&& 8388608#32 = 0#32
        · rw [hs0 h8, List.getElem?_set_ne (by omega)]; exact har2_in j hj
        · rw [hs1 h8]; exact har2_in j hj
      rw [h_in_fin]
    · rw [List.getElem?_map, List.getElem?_eq_none (by simp [List.length_take]; omega),
        Option.map_none, List.getElem?_map,
        List.getElem?_eq_none (by rw [← hnsz_len]; omega), Option.map_none]
  have hgarb_fin : arenaClauseGarb ar_fin cref.toNat = false := by
    unfold arenaClauseGarb arenaHdr
    rw [hhdr_fin, Option.getD_some]
    have h524 : nh1 &&& 524288#32 = arenaHdr vs3.arena cref.toNat &&& 524288#32 := by
      have h1 : nh1 &&& 524288#32 = mid &&& 524288#32 := by
        simpa only [nh1, nh0, BitVec.le_def, mid, arenaHdr, hhdr0_get] using hbits.1
      rw [h1]; dsimp only [mid]
      by_cases hm8 : arenaHdr vs3.arena cref.toNat &&& 8388608#32 = 0#32 <;>
        simp only [hm8, ↓reduceIte]
      exact (viv_bv32_bit_disj _ 524288#32 8388608#32 (by decide)).1
    rw [h524]; exact hng3
  have hbits' : nh1 &&& 524288#32 = mid &&& 524288#32 ∧
      nh1 &&& 8388608#32 = mid &&& 8388608#32 ∧ nh1 &&& 4194304#32 = mid &&& 4194304#32 ∧
      nh1 &&& 2097152#32 = mid &&& 2097152#32 ∧ nh1 &&& 16777216#32 = mid &&& 16777216#32 := by
    simpa only [nh1, nh0, BitVec.le_def, mid, arenaHdr, hhdr0_get] using ⟨hbits.1, hbits.2.1,
      hbits.2.2.1, hbits.2.2.2.1, hbits.2.2.2.2.1⟩
  have hkv : keptBv = instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat
      (arenaClauseSize vs3.arena cref.toNat) := by
    dsimp only [keptBv]; rw [hold_sz_nat]
  refine ⟨har_fin_len, hhdr_fin, hbits', hpos_fin, hsz_fin, hshrk0_fin, hshrk1_fin, hout_fin,
    ?_, ?_, ?_, hgarb_fin⟩
  · rw [hlits_fin_eq, hkv]; exact hkept.2.2.1
  · rw [hlits_fin_eq, hkv]; exact hkept.2.1
  · rw [hlits_fin_eq, hkv]; exact hkept.1

private theorem inst_shrink_unwatch_elim_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF
    Nat} {F_cur : List (List Nat)} (hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec) {hp :
    BitVec 64} {h0 h3 : FullHdr} {vs0 vs3 : ArrVals} {e0 e3 : List (BitVec 64)} {cref hdr0
    old_sz l0 : BitVec 32} {R : Mem 64 → Prop} {m3 : Mem 64} {K : Expr Val Cont [i64]} (r3c :
    VivRel F0 F_cur hp h0 vs0 e0 (h3.set_viv_cnt (h3.viv_cnt + 1#64)) vs3 e3) (hdw :
    DenseWatchLargeOk h0 vs0) (hoom3 : h3.oom = 0#64) (href3 : cref.toNat ∈ arenaClauseRefs
    vs3.arena h3.arena_len.toNat) (hng3 : arenaClauseGarb vs3.arena cref.toNat = false)
    (hcref3_lt3 : cref.toNat + 3 < vs3.arena.length) (hl0_eq : l0 = vs3.arena[cref.toNat +
    3]'hcref3_lt3) (hold_sz_nat : old_sz.toNat = arenaClauseSize vs3.arena cref.toNat) (hbd_c :
    cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat < 2 * dimacsBound ∧ cref.toNat + 3 +
    arenaClauseSize vs3.arena cref.toNat ≤ vs3.arena.length ∧ 2 ≤ arenaClauseSize vs3.arena
    cref.toNat ∧ (∀ l ∈ arenaClauseLits vs3.arena cref.toNat, l < 2 * h3.cur_vars.toNat) ∧ (∀ k
    < arenaClauseSize vs3.arena cref.toNat, (vs3.arena[cref.toNat + 3 + k]?.getD 0#32).toNat < 2
    * h3.cur_vars.toNat) ∧ (∀ k < arenaClauseSize vs3.arena cref.toNat, vs3.arena[cref.toNat + 3
    + k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)) (hm_ar3 : (Eq ((h3.set_viv_cnt (h3.viv_cnt +
    1#64)).At hp) ⋆ array (t := i32) h3.arena vs3.arena ⋆ (array64 (hp - 2304#64) e3 ⋆ ArrSet h3
    instRestAr vs3 ⋆ R)) m3)
    (hK : ∀ (wus4 : BitVec 64) (wv4 ws4 fl0' : List (BitVec 32)) (m4' : Mem 64),
      let h3c := h3.set_viv_cnt (h3.viv_cnt + 1#64)
      let h_uw := h3c.set_wusable wus4
      let vs_uw' := { vs3 with watch_vec := wv4, watch_stk := ws4, flags := fl0' }
      h3c.CfgEq h_uw → DenseHdrBounds h_uw →
      ArrLensOk h_uw vivFullArrs { vs3 with watch_vec := wv4, watch_stk := ws4 } →
      ModeWatchesInv F_cur h_uw.cur_vars.toNat h_uw.arena_len.toNat h_uw.wlen.toNat h_uw.dense_mode
        vs3.arena wv4 ws4 →
      (DenseWatchLargeOk h_uw { vs3 with watch_vec := wv4, watch_stk := ws4 } ∧
        ∀ l < 2 * h_uw.cur_vars.toNat, ∀ pr ∈ arenaWatchLargePairs ws4 (watchOff wv4 l)
          (watchSize wv4 l), pr.2 ≠ cref) →
      fl0'.length = vs3.flags.length →
      (Eq (h_uw.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆ ArrSet h_uw vivFullArrs vs_uw' ⋆ R) m4' →
      wp Γ Q X K m4') :
    wp Γ Q X (Expr.call "kissat_unwatch_large" (as := [i64, i32, i32]) (bs := [])
         (Arg.var hp, Arg.var l0, Arg.var cref, ()) fun _ =>
       dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun p =>
       dfv (OpCode.add i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
       dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
       dfv (OpCode.add i64) (Arg.var h3.arena, Arg.var p.fst, ()) fun p =>
       Expr.load i32 (Arg.var p.fst) fun ld =>
       Expr.call "kissat_unwatch_large" (as := [i64, i32, i32]) (bs := [])
         (Arg.var hp, Arg.var ld, Arg.var cref, ()) fun _ =>
       vivCommitElimCIfExpr hp h3.arena cref hdr0 old_sz K) m3 := by
  let h3c := h3.set_viv_cnt (h3.viv_cnt + 1#64)
  have hb3c := r3c.bounds
  have hm_pre := inst_fold_ar hm_ar3
  clear hm_ar3
  have h3_max_ar : cref.toNat + 4 < 2 * dimacsBound := by
    have := hbd_c.1; have := hbd_c.2.2.1; omega
  have h3_4_lt : cref.toNat + 4 < vs3.arena.length := by
    have := hbd_c.1; have := hbd_c.2.1; have := hbd_c.2.2.1; omega
  have hal30 : h3c.arena_len.toNat < 2 ^ 30 := by
    have h1 := hb3c.arena_len_le; have h2 := hb3c.arena_cap_lt; unfold dimacsBound at h2
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_trans h2 (by decide))
  have hcr30 : (cref &&& 0xC0000000#32) = 0#32 :=
    viv_bv32_bit30_31_zero_of_lt (by unfold dimacsBound at h3_max_ar; omega)
  have hl0_lt3 : l0.toNat < 2 * h3c.cur_vars.toNat := by
    rw [hl0_eq]
    exact r3c.core.arena.lits_lt cref.toNat href3 hng3 _
      ((arenaClauseLits_mem_iff hbd_c.2.1).mpr ⟨0, by omega, by
        rw [List.getElem?_eq_getElem hcref3_lt3]; rfl⟩)
  have hl1_lt3 : (vs3.arena[cref.toNat + 4]'h3_4_lt).toNat < 2 * h3c.cur_vars.toNat :=
    r3c.core.arena.lits_lt cref.toNat href3 hng3 _
      ((arenaClauseLits_mem_iff hbd_c.2.1).mpr ⟨1, by omega, by
        rw [List.getElem?_eq_getElem h3_4_lt]; rfl⟩)
  have hwat0 : WatchesInv F_cur h3c.cur_vars.toNat h3c.arena_len.toNat h3c.wlen.toNat
      vs3.arena vs3.watch_vec vs3.watch_stk := by
    simpa [ModeWatchesInv, r3c.dm] using r3c.core.watches
  rw [ArrSet.congr_hdr (show h3.CfgEq h3c by cases h3; rfl)] at hm_pre
  refine viv_unwatch_one_wp hUnw vivFullArrs_nodup (by decide) hb3c r3c.lens
    r3c.core.watches (by framecalc using hm_pre)
    fun wus1 wv1 ws1 m1 _ hb1 hlen1 hwat1 hsub1_fn habs1_fn hm1 => ?_
  let h_u1 := h3c.set_wusable wus1
  let vs_u1 := { vs3 with watch_vec := wv1, watch_stk := ws1 }
  have hm1' : (Eq (h_u1.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
      ArrSet h_u1 vivFullArrs vs_u1 ⋆ R) m1 := by framecalc using hm1
  have hm1_ar := inst_view_ar hm1'
  clear hm1'
  clear hm1
  have har_ptr1 : h3.arena = h_u1.arena := by cases h3; rfl
  have hidx4 : ((BitVec.setWidth 64 cref + 4#64) * 4#64).toNat / 4 = cref.toNat + 4 :=
    viv_commit_word_off cref 4 h3_max_ar
  rw [har_ptr1]
  sym =>
    fsteps_nogrp
    ftactic =>
      have hm1_full := inst_fold_ar hm1_ar
      clear hm1_ar
      refine viv_unwatch_one_wp hUnw vivFullArrs_nodup (by decide) hb1 hlen1 hwat1
        (by framecalc using hm1_full)
        fun wus4 wv4 ws4 m4 _ hb_uw hlen_uw hmw_uw hsub2_fn habs2_fn hm4 => ?_
      have h_uw_eq : ((h3.set_viv_cnt (h3.viv_cnt + 1#64)).set_wusable wus1).set_wusable wus4 =
          h3c.set_wusable wus4 := by cases h3; rfl
      let h_uw := h3c.set_wusable wus4
      let vs_uw := { vs3 with watch_vec := wv4, watch_stk := ws4 }
      rw [h_uw_eq] at hb_uw hlen_uw hmw_uw hm4
      change ArrLensOk h_uw vivFullArrs vs_uw at hlen_uw
      change (Eq (h_uw.At hp) ⋆ ArrSet h_uw vivFullArrs vs_uw ⋆
        (array64 (hp - 2304#64) e3 ⋆ R)) m4 at hm4
      have hdw4_ok : DenseWatchLargeOk h_uw vs_uw ∧ ∀ l < 2 * h_uw.cur_vars.toNat,
            ∀ pr ∈ arenaWatchLargePairs vs_uw.watch_stk (watchOff vs_uw.watch_vec l)
              (watchSize vs_uw.watch_vec l), pr.2 ≠ cref := by
        have hdw3 := r3c.dw hdw
        have hsub1 := hsub1_fn r3c.dm F_cur h3c.arena_len.toNat vs3.arena hal30 hwat0
        have habs1 := habs1_fn hl0_lt3 hcr30 r3c.dm F_cur h3c.arena_len.toNat vs3.arena
          hal30 hwat0 (hdw3 r3c.dm _ hl0_lt3).1
        have hdm_u1 : h_u1.dense_mode = 0#64 := by cases h3; exact r3c.dm
        change ((h3.set_viv_cnt (h3.viv_cnt + 1#64)).set_wusable wus1).dense_mode = 0#64 at hdm_u1
        have hwat1' : WatchesInv F_cur h_u1.cur_vars.toNat h_u1.arena_len.toNat
            h_u1.wlen.toNat vs_u1.arena vs_u1.watch_vec vs_u1.watch_stk := by
          simpa [ModeWatchesInv, hdm_u1] using hwat1
        have hsub2 := hsub2_fn hdm_u1 F_cur h_u1.arena_len.toNat vs_u1.arena hal30 hwat1'
        have habs2 := habs2_fn hl1_lt3 hcr30 hdm_u1 F_cur h_u1.arena_len.toNat vs_u1.arena
          hal30 hwat1' ((hsub1 _ hl1_lt3).map _ |>.nodup (hdw3 r3c.dm _ hl1_lt3).1)
        exact viv_denseWatchLargeOk_unwatch_two (h2 := h_uw) (vs2 := vs_uw)
          hdw3 r3c.dm hoom3 hng3 hl0_lt3 hl1_lt3
          (by rw [hl0_eq, List.getElem?_eq_getElem hcref3_lt3, Option.getD_some])
          (by rw [List.getElem?_eq_getElem h3_4_lt, Option.getD_some])
          hsub1 habs1 hsub2 habs2 rfl rfl rfl (by cases h3; exact r3c.dm)
      have hsub_cm : vivCommitArrs ⊆ vivFullArrs := by decide
      have hm4' : (Eq (h_uw.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
          ArrSet h_uw vivFullArrs vs_uw ⋆ R) m4 := by framecalc using hm4
      have hmc4 := viv_carve_x hsub_cm vivFullArrs_nodup (by decide) hm4'
      have hlen_uwc := viv_arrLensOk_subset hsub_cm hlen_uw
      have hcfg_full_uw : h3c.CfgEq h_uw := by cases h3; rfl
      refine viv_commit_elim_c_if_wp hb_uw hlen_uwc (by cases h3; rfl)
        (by rw [hold_sz_nat]; exact hbd_c.2.1) (by rw [hold_sz_nat]; exact hbd_c.1)
        (fun k hk hk_lt => by
          rw [hold_sz_nat] at hk
          have hk_lt2 := hbd_c.2.2.2.2.1 k hk
          rw [List.getElem?_eq_getElem hk_lt, Option.getD_some] at hk_lt2
          rw [show (h3c.set_wusable wus4).max_vars = h3.max_vars by cases h3; rfl]
          have hcv : h3.cur_vars.toNat ≤ h3.max_vars.toNat := by
            rw [show h3.cur_vars.toNat = h3c.cur_vars.toNat by cases h3; rfl,
              show h3.max_vars.toNat = h3c.max_vars.toNat by cases h3; rfl]
            exact hb3c.cur_vars_le
          omega)
        hmc4 fun fl0' m4' hfl0' hm4' => ?_
      exact hK wus4 wv4 ws4 fl0' m4' hcfg_full_uw hb_uw hlen_uw
        hmw_uw hdw4_ok hfl0' (viv_merge_x hsub_cm vivFullArrs_nodup vivCommitArrs_nodup
          hcfg_full_uw (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)
          (by framecalc using hm4'))

private abbrev instShrinkCommitExpr (hp ar_ptr : BitVec 64) (cref hdr0 old_sz new_sz ki : BitVec
    32) : Expr Val Cont [i64] :=
  dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun pa1 => dfv (OpCode.add i64) (Arg.var pa1.fst,
  Arg.imm 2, ()) fun pa2 => dfv (OpCode.mul i64) (Arg.var pa2.fst, Arg.imm 4, ()) fun pa3 => dfv
  (OpCode.add i64) (Arg.var ar_ptr, Arg.var pa3.fst, ()) fun pa4 => Expr.store (Arg.var (t := i32)
  new_sz) (Arg.var pa4.fst) (dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun pb1 => dfv (OpCode.add
  i64) (Arg.var pb1.fst, Arg.imm 1, ()) fun pb2 => dfv (OpCode.mul i64) (Arg.var pb2.fst, Arg.imm
  4, ()) fun pb3 => dfv (OpCode.add i64) (Arg.var ar_ptr, Arg.var pb3.fst, ()) fun pb4 =>
  Expr.store (Arg.imm (t := i32) 2) (Arg.var pb4.fst) (Expr.group (sig := [[i32]]) (fun Jg =>
  Blocks.cons (fun pg => Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun ps => dfv
  (OpCode.zext 32 64) (Arg.var cref, ()) fun ph1 => dfv (OpCode.mul i64) (Arg.var ph1.fst, Arg.imm
  4, ()) fun ph2 => dfv (OpCode.add i64) (Arg.var ar_ptr, Arg.var ph2.fst, ()) fun ph3 =>
  Expr.store (Arg.var ps.fst) (Arg.var ph3.fst) (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons
  (fun _ => instShrinkTailExpr hp ar_ptr cref new_sz) Blocks.nil) fun Jout => dfv (OpCode.and i32)
  (Arg.var ps.fst, Arg.imm 4194304, ()) fun pm => dfv (OpCode.cmp .eq i32 .bool (by decide))
  (Arg.var pm.fst, Arg.imm 0, ()) fun pm0 => Expr.jnz (Arg.var pm0.fst) (Expr.group
  (sig := [[i32]]) (fun J => Blocks.cons (fun pk => dfv (OpCode.cmp .ult i32 .bool (by decide))
  (Arg.var pk.fst, Arg.var new_sz, ()) fun p1 => Expr.jnz (Arg.var p1.fst) (dfv (OpCode.zext 32
  64) (Arg.var cref, ()) fun p2 => dfv (OpCode.add i64) (Arg.var p2.fst, Arg.imm 3, ()) fun p3 =>
  dfv (OpCode.zext 32 64) (Arg.var pk.fst, ()) fun p4 => dfv (OpCode.add i64) (Arg.var p3.fst,
  Arg.var p4.fst, ()) fun p5 => dfv (OpCode.mul i64) (Arg.var p5.fst, Arg.imm 4, ()) fun p6 => dfv
  (OpCode.add i64) (Arg.var ar_ptr, Arg.var p6.fst, ()) fun p7 => Expr.load i32 (Arg.var p7.fst)
  fun ld => Expr.call "kissat_mark_added_literal" (as := [i64, i32]) (bs := []) (Arg.var hp,
  Arg.var ld, ()) fun _ => dfv (OpCode.add i32) (Arg.var pk.fst, Arg.imm 1, ()) fun p8 =>
  Expr.jump J.fst (Arg.var p8.fst, ())) (Expr.jump Jout.fst (Arg.var pk.fst, ()))) Blocks.nil) fun
  J => Expr.jump J.fst (Arg.imm 0, ())) (Expr.jump Jout.fst (Arg.var ki, ())))) Blocks.nil) fun Js
  => dfv (OpCode.and i32) (Arg.var pg.fst, Arg.imm 8388608, ()) fun ps1 => dfv (OpCode.cmp .eq i32
  .bool (by decide)) (Arg.var ps1.fst, Arg.imm 0, ()) fun ps2 => Expr.jnz (Arg.var ps2.fst) (dfv
  (OpCode.zext 32 64) (Arg.var cref, ()) fun p1 => dfv (OpCode.add i64) (Arg.var p1.fst, Arg.imm
  3, ()) fun p2 => dfv (OpCode.zext 32 64) (Arg.var old_sz, ()) fun p3 => dfv (OpCode.add i64)
  (Arg.var p2.fst, Arg.var p3.fst, ()) fun p4 => dfv (OpCode.sub i64) (Arg.var p4.fst, Arg.imm 1,
  ()) fun p5 => dfv (OpCode.mul i64) (Arg.var p5.fst, Arg.imm 4, ()) fun p6 => dfv (OpCode.add
  i64) (Arg.var ar_ptr, Arg.var p6.fst, ()) fun p7 => Expr.store (Arg.imm (t := i32) 4294967295)
  (Arg.var p7.fst) (dfv (OpCode.or i32) (Arg.var pg.fst, Arg.imm 8388608, ()) fun p8 => Expr.jump
  Js.fst (Arg.var p8.fst, ()))) (Expr.jump Js.fst (Arg.var pg.fst, ()))) Blocks.nil) fun Jg => dfv
  (OpCode.and i32) (Arg.var hdr0, Arg.imm 4194304, ()) fun pq1 => dfv (OpCode.cmp .ne i32 .bool
  (by decide)) (Arg.var pq1.fst, Arg.imm 0, ()) fun pq2 => Expr.jnz (Arg.var pq2.fst) (dfv
  (OpCode.and i32) (Arg.var hdr0, Arg.imm 524287, ()) fun pq3 => Expr.group (sig := [[i32]]) (fun
  Ji => Blocks.cons (fun pi => Expr.jump Jg.fst (Arg.var pi.fst, ())) Blocks.nil) fun Ji => dfv
  (OpCode.cmp .uge i32 .bool (by decide)) (Arg.var pq3.fst, Arg.var new_sz, ()) fun pq4 =>
  Expr.jnz (Arg.var pq4.fst) (dfv (OpCode.not i32) (Arg.imm 524287, ()) fun pq5 => dfv (OpCode.and
  i32) (Arg.var hdr0, Arg.var pq5.fst, ()) fun pq6 => dfv (OpCode.sub i32) (Arg.var new_sz,
  Arg.imm 1, ()) fun pq7 => dfv (OpCode.and i32) (Arg.var pq7.fst, Arg.imm 524287, ()) fun pq8 =>
  dfv (OpCode.or i32) (Arg.var pq6.fst, Arg.var pq8.fst, ()) fun pq9 => Expr.jump Ji.fst (Arg.var
  pq9.fst, ())) (Expr.jump Ji.fst (Arg.var hdr0, ()))) (Expr.jump Jg.fst (Arg.var hdr0, ()))))

private abbrev instBranchShrinkExpr (hp ar_ptr vals_ptr lvl_ptr : BitVec 64) (cref lit hdr0 old_sz
    l0 : BitVec 32) : Expr Val Cont [i64] :=
  Expr.call "kissat_unwatch_large" (as := [i64, i32, i32]) (bs := []) (Arg.var hp, Arg.var l0,
  Arg.var cref, ()) fun _ => dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun p => dfv (OpCode.add
  i64) (Arg.var p.fst, Arg.imm 4, ()) fun p => dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())
  fun p => dfv (OpCode.add i64) (Arg.var ar_ptr, Arg.var p.fst, ()) fun p => Expr.load i32
  (Arg.var p.fst) fun ld => Expr.call "kissat_unwatch_large" (as := [i64, i32, i32]) (bs := [])
  (Arg.var hp, Arg.var ld, Arg.var cref, ()) fun _ => vivCommitElimCIfExpr hp ar_ptr cref hdr0
  old_sz (Expr.group (sig := [[i32, i32]]) (fun Jl => Blocks.cons (fun p => dfv (OpCode.cmp .ult
  i32 .bool (by decide)) (Arg.var p.snd.fst, Arg.var old_sz, ()) fun p1 => Expr.jnz (Arg.var
  p1.fst) (dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun p2 => dfv (OpCode.add i64) (Arg.var
  p2.fst, Arg.imm 3, ()) fun p3 => dfv (OpCode.zext 32 64) (Arg.var p.snd.fst, ()) fun p4 => dfv
  (OpCode.add i64) (Arg.var p3.fst, Arg.var p4.fst, ()) fun p5 => dfv (OpCode.mul i64) (Arg.var
  p5.fst, Arg.imm 4, ()) fun p6 => dfv (OpCode.add i64) (Arg.var ar_ptr, Arg.var p6.fst, ()) fun
  p7 => Expr.load i32 (Arg.var p7.fst) fun ld => Expr.group (sig := [[i32]]) (fun Js =>
  Blocks.cons (fun ps => dfv (OpCode.add i32) (Arg.var p.snd.fst, Arg.imm 1, ()) fun p8 =>
  Expr.jump Jl.fst (Arg.var ps.fst, Arg.var p8.fst, ())) Blocks.nil) fun Js => dfv (OpCode.cmp .ne
  i32 .bool (by decide)) (Arg.var ld, Arg.var lit, ()) fun p8 => Expr.jnz (Arg.var p8.fst)
  (Expr.group (sig := [[]]) (fun Jk => Blocks.cons (fun _ => dfv (OpCode.zext 32 64) (Arg.var
  cref, ()) fun p9 => dfv (OpCode.add i64) (Arg.var p9.fst, Arg.imm 3, ()) fun p10 => dfv
  (OpCode.zext 32 64) (Arg.var p.fst, ()) fun p11 => dfv (OpCode.add i64) (Arg.var p10.fst,
  Arg.var p11.fst, ()) fun p12 => dfv (OpCode.mul i64) (Arg.var p12.fst, Arg.imm 4, ()) fun p13 =>
  dfv (OpCode.add i64) (Arg.var ar_ptr, Arg.var p13.fst, ()) fun p14 => Expr.store (Arg.var ld)
  (Arg.var p14.fst) (dfv (OpCode.add i32) (Arg.var p.fst, Arg.imm 1, ()) fun p15 => Expr.jump
  Js.fst (Arg.var p15.fst, ()))) Blocks.nil) fun Jk => dfv (OpCode.zext 32 64) (Arg.var ld, ())
  fun p9 => dfv (OpCode.add i64) (Arg.var vals_ptr, Arg.var p9.fst, ()) fun p10 => Expr.load i8
  (Arg.var p10.fst) fun ldv => dfv (OpCode.trunc 32 8) (Arg.imm 0, ()) fun p11 => dfv (OpCode.sext
  8 32) (Arg.var ldv, ()) fun p12 => dfv (OpCode.sext 8 32) (Arg.var p11.fst, ()) fun p13 => dfv
  (OpCode.cmp .slt i32 .bool (by decide)) (Arg.var p12.fst, Arg.var p13.fst, ()) fun p14 =>
  Expr.jnz (Arg.var p14.fst) (dfv (OpCode.lshr i32) (Arg.var ld, Arg.imm 1, ()) fun p15 => dfv
  (OpCode.zext 32 64) (Arg.var p15.fst, ()) fun p16 => dfv (OpCode.mul i64) (Arg.var p16.fst,
  Arg.imm 4, ()) fun p17 => dfv (OpCode.add i64) (Arg.var lvl_ptr, Arg.var p17.fst, ()) fun p18 =>
  Expr.load i32 (Arg.var p18.fst) fun ldl => dfv (OpCode.cmp .eq i32 .bool (by decide)) (Arg.var
  ldl, Arg.imm 0, ()) fun p19 => Expr.jnz (Arg.var p19.fst) (Expr.jump Js.fst (Arg.var p.fst, ()))
  (Expr.jump Jk.fst ())) (Expr.jump Jk.fst ())) (Expr.jump Js.fst (Arg.var p.fst, ())))
  (instShrinkCommitExpr hp ar_ptr cref hdr0 old_sz p.fst p.snd.fst)) Blocks.nil) fun Jl =>
  Expr.jump Jl.fst (Arg.imm 0, Arg.imm 0, ()))

private theorem inst_branch_shrink_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
      {F_cur : List (List Nat)} (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) (hUnw
      : Γ.Has "kissat_unwatch_large" unwatchLargeSpec) (hMarkAdded : Γ.Has
      "kissat_mark_added_literal" Limits.markAddedLiteralSpec) (hUnreason : Γ.Has
      "kissat_vivify_unreason" vivUnreasonSpec) (hBestWatchSlice : Γ.Has
      "kissat_vivify_best_watch_slice" vivBestWatchSliceSpec) (hPush : Γ.Has
      "kissat_push_watch" pushWatchSpec) {hp : BitVec 64} {h0 h3 : FullHdr} {vs0 vs3 :
      ArrVals} {e0 e3 : List (BitVec 64)} {cref lit hdr0 old_sz l0 : BitVec 32} {R : Mem 64 →
      Prop} {m3 : Mem 64} (hQ' : ∀ (rr : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr)
      (vs' : ArrVals) (m' : Mem 64), VivRel F0 F_cur hp h0 vs0 e0 h' vs' ext' → (rr = 0#64 →
      h'.oom = 0#64) → h'.cur_level.toNat ≤ h0.cur_level.toNat → (rr = 0#64 ∨ rr = 1#64 ∨ rr =
      2#64 ∨ rr = 20#64) → (rr = 20#64 → F0.Unsat) → (Eq (h'.At hp) ⋆ array64 (hp - 2304#64)
      ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' → Q (rr, ()) m') (r3 : VivRel F0 F_cur hp h0
      vs0 e0 h3 vs3 e3) (hdw : DenseWatchLargeOk h0 vs0) (hoom3 : h3.oom = 0#64) (href3 :
      cref.toNat ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat) (hng3 : arenaClauseGarb
      vs3.arena cref.toNat = false) (hcref_lt3 : cref.toNat < vs3.arena.length) (hcref2_lt3 :
      cref.toNat + 2 < vs3.arena.length) (hcref3_lt3 : cref.toNat + 3 < vs3.arena.length)
      (hhdr0_eq : hdr0 = vs3.arena[cref.toNat]'hcref_lt3) (hold_sz_eq : old_sz =
      vs3.arena[cref.toNat + 2]'hcref2_lt3) (hl0_eq : l0 = vs3.arena[cref.toNat +
      3]'hcref3_lt3) (hbd_c : cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat < 2 *
      dimacsBound ∧ cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ vs3.arena.length ∧
      2 ≤ arenaClauseSize vs3.arena cref.toNat ∧ (∀ l ∈ arenaClauseLits vs3.arena cref.toNat,
      l < 2 * h3.cur_vars.toNat) ∧ (∀ k < arenaClauseSize vs3.arena cref.toNat,
      (vs3.arena[cref.toNat + 3 + k]?.getD 0#32).toNat < 2 * h3.cur_vars.toNat) ∧ (∀ k <
      arenaClauseSize vs3.arena cref.toNat, vs3.arena[cref.toNat + 3 + k]?.getD 0xFFFFFFFF#32
      ≠ 0xFFFFFFFF#32)) (hkept : (cnfOfClauses F_cur).EntailsClause (cnfClause ((instKeptBv
      vs3.arena vs3.values vs3.level lit cref.toNat (arenaClauseSize vs3.arena
      cref.toNat)).map BitVec.toNat)) ∧ (((instKeptBv vs3.arena vs3.values vs3.level lit
      cref.toNat (arenaClauseSize vs3.arena cref.toNat)).map BitVec.toNat).map (· / 2)).Nodup
      ∧ (∀ l ∈ (instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat (arenaClauseSize
      vs3.arena cref.toNat)).map BitVec.toNat, l < 2 * h3.cur_vars.toNat) ∧ h3.cur_level.toNat
      - 1 ≤ (instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat (arenaClauseSize
      vs3.arena cref.toNat)).length ∧ (instKeptBv vs3.arena vs3.values vs3.level lit
      cref.toNat (arenaClauseSize vs3.arena cref.toNat)).length < arenaClauseSize vs3.arena
      cref.toNat) (hcl3_ge4 : 4 ≤ h3.cur_level.toNat) (hdm3 : h3.dense_mode = 0#64) (hcl3_le :
      h3.cur_level.toNat ≤ h0.cur_level.toNat) (hm_ar3 : (Eq ((h3.set_viv_cnt (h3.viv_cnt +
      1#64)).At hp) ⋆ array (t := i32) h3.arena vs3.arena ⋆ (array64 (hp - 2304#64) e3 ⋆
      ArrSet h3 instRestAr vs3 ⋆ R)) m3) : wp Γ Q X (instBranchShrinkExpr hp h3.arena
      h3.values h3.level cref lit hdr0 old_sz l0) m3 := by
  let h3c := h3.set_viv_cnt (h3.viv_cnt + 1#64)
  have r3c : VivRel F0 F_cur hp h0 vs0 e0 h3c vs3 e3 := viv_rel_viv_cnt r3
  have hb3c := r3c.bounds
  have hhdr0_get : vs3.arena[cref.toNat]?.getD 0#32 = hdr0 := by
    rw [hhdr0_eq, List.getElem?_eq_getElem hcref_lt3, Option.getD_some]
  have hold_sz_get : vs3.arena[cref.toNat + 2]?.getD 0#32 = old_sz := by
    rw [hold_sz_eq, List.getElem?_eq_getElem hcref2_lt3, Option.getD_some]
  have hold_sz_nat : old_sz.toNat = arenaClauseSize vs3.arena cref.toNat := by
    unfold arenaClauseSize; rw [hold_sz_get]
  refine inst_shrink_unwatch_elim_wp hUnw r3c hdw hoom3 href3 hng3 hcref3_lt3 hl0_eq
    hold_sz_nat hbd_c hm_ar3 fun wus4 wv4 ws4 fl0' m4' hcfg_full_uw hb_uw hlen_uw hmw_uw hdw4_ok
      hfl0' hm_uw_full => ?_
  let h_uw := h3c.set_wusable wus4
  let vs_uw' := { vs3 with watch_vec := wv4, watch_stk := ws4, flags := fl0' }
  have r_uw : VivRel F0 F_cur hp h0 vs0 e0 h_uw vs_uw' e3 := inst_uw_rel r3c hdw4_ok.1 hb_uw
      (viv_arrLensOk_subset (by decide) (viv_arrLensOk_with_tag hlen_uw fun a _ => by
        cases a <;> simp only [ArrVals.get] <;> first | rfl | exact hfl0'))
      hmw_uw hfl0'
  have hm3_uw := inst_view3 hm_uw_full
  clear hm_uw_full
  refine inst_filter_loop_wp (cref := cref) (old_sz := old_sz) (lit := lit)
    (K := instShrinkCommitExpr hp h3.arena cref hdr0 old_sz)
    hb_uw.cur_vars_le hb_uw.max_vars_lt
    (by dsimp only [vs_uw']; rw [hold_sz_nat]; exact hbd_c.2.1)
    (by rw [hold_sz_nat]; exact hbd_c.1)
    (r_uw.lens .values (by decide)) (r_uw.lens .level (by decide))
    (fun k hk => by dsimp only [vs_uw']; rw [hold_sz_nat] at hk; exact hbd_c.2.2.2.2.1 k hk)
    r_uw.core.vals_domain hm3_uw fun new_sz ki arC mC hnsz_len harC_len hin hout_c hmC => ?_
  let keptBv := instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat old_sz.toNat
  change new_sz.toNat = keptBv.length at hnsz_len
  change ∀ j < new_sz.toNat, arC[cref.toNat + 3 + j]? = keptBv[j]? at hin
  have hnsz_ge3 : 3 ≤ new_sz.toNat := by
    rw [hnsz_len]; dsimp only [keptBv]; rw [hold_sz_nat]; have := hkept.2.2.2.1; omega
  have hnsz_mv : new_sz.toNat ≤ h_uw.max_vars.toNat := by
    rw [hnsz_len]; dsimp only [keptBv]; rw [hold_sz_nat]
    exact Nat.le_trans (inst_nodup_div2_len_le hkept.2.1 hkept.2.2.1)
      (by rw [show h3.cur_vars = h_uw.cur_vars from by rfl]; exact hb_uw.cur_vars_le)
  have hm_ar := inst_view_ar (inst_fold3 (by
    change (Eq (h_uw.At hp) ⋆ array (t := i32) h_uw.arena arC ⋆
      array (t := i8) h_uw.values ({ vs_uw' with arena := arC }).values ⋆
      array (t := i32) h_uw.level ({ vs_uw' with arena := arC }).level ⋆
      (array64 (hp - 2304#64) e3 ⋆ ArrSet h_uw instRest3 { vs_uw' with arena := arC } ⋆ R)) mC
    exact hmC))
  rw [show h_uw.arena = h3.arena from rfl] at hm_ar
  clear hmC
  unfold instShrinkCommitExpr; dsimp only [dfv]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i pk1 hpk1 _ _ m_ar2 pk2 hpk2 _ hm2
      rw [hpk2, hpk1] at hm2
      let ar2 := (arC.set (cref.toNat + 2) new_sz).set (cref.toNat + 1) 2#32
      have har2_len : ar2.length = vs3.arena.length := by simp [ar2, harC_len]
      have hm_ar2 : (Eq (h_uw.At hp) ⋆ array (t := i32) h3.arena ar2 ⋆
          (array64 (hp - 2304#64) e3 ⋆ ArrSet h_uw instRestAr vs_uw' ⋆ R)) m_ar2 := by
        dsimp only [ar2]; framecalc using hm2
      let nh0_ref : BitVec 32 :=
        if hdr0 &&& 4194304#32 ≠ 0#32 ∧ new_sz.toNat ≤ (hdr0 &&& 524287#32).toNat
        then (hdr0 &&& ~~~524287#32) ||| ((new_sz - 1#32) &&& 524287#32) else hdr0
      refine wp_join_group (ts := [i32]) (fun (nh0, ()) mo => nh0 = nh0_ref ∧
          (Eq (h_uw.At hp) ⋆ array (t := i32) h3.arena ar2 ⋆
            (array64 (hp - 2304#64) e3 ⋆ ArrSet h_uw instRestAr vs_uw' ⋆ R)) mo) ?_ ?_
      · intro _ (nh0, ()) mo ⟨hnh0, hmo⟩
        subst hnh0
        rw [Blocks.get_here]; dsimp only [dfv]
        let nh1_ref : BitVec 32 :=
          if nh0_ref &&& 8388608#32 = 0#32 then nh0_ref ||| 8388608#32 else nh0_ref
        refine wp_join_group (ts := [i32])
          (fun (nh1, ()) mo => ∃ ar_s : List (BitVec 32), nh1 = nh1_ref ∧
            ar_s.length = vs3.arena.length ∧ (nh0_ref &&& 8388608#32 = 0#32 →
              ar_s = ar2.set (cref.toNat + 3 + old_sz.toNat - 1) 4294967295#32) ∧
            (nh0_ref &&& 8388608#32 ≠ 0#32 → ar_s = ar2) ∧
            (Eq (h_uw.At hp) ⋆ array (t := i32) h3.arena ar_s ⋆
              (array64 (hp - 2304#64) e3 ⋆ ArrSet h_uw instRestAr vs_uw' ⋆ R)) mo) ?_ ?_
        · intro _ (nh1, ()) mo ⟨ar_s, hnh1, hars_len, hs0, hs1, hmo⟩
          subst hnh1
          rw [Blocks.get_here]; dsimp only [dfv]
          have hcref_ars : cref.toNat < ar_s.length := by rw [hars_len]; exact hcref_lt3
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m_s ar_s' har_eq har_l hm_s
              rw [har_eq] at hm_s
              obtain ⟨har_fin_len, hhdr_fin, hbits, hpos_fin, hsz_fin, hshrk0_fin, hshrk1_fin,
                hout_fin, hlits_lt, hlits_nd, hlits_ent, hgarb_fin⟩ :=
                inst_shrink_ar_fin_ok hhdr0_get hold_sz_nat hcref_lt3 hng3 hbd_c hkept hnsz_len
                  harC_len hin hout_c hnsz_ge3 ar_s hars_len hs0 hs1
              have har_ptr_uw : h_uw.arena = h3.arena := rfl
              have hm_s' : (Eq (h_uw.At hp) ⋆
                  array (t := i32) h_uw.arena (ar_s.set cref.toNat nh1_ref) ⋆
                  (array64 (hp - 2304#64) e3 ⋆ ArrSet h_uw instRestAr vs_uw' ⋆ R)) m_s := by
                rw [har_ptr_uw]; framecalc using hm_s
              have hm_fin := inst_fold_ar hm_s'
              have hnsz_lt : new_sz.toNat < old_sz.toNat := by
                rw [hnsz_len]; dsimp only [keptBv]; rw [hold_sz_nat]; exact hkept.2.2.2.2
              let vs_fin : ArrVals := { vs_uw' with arena := ar_s.set cref.toNat nh1_ref }
              have hm_fin' : (Eq (h_uw.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆
                  ArrSet h_uw vivFullArrs vs_fin ⋆ R) m_s := by
                dsimp only [vs_fin]; exact hm_fin
              refine inst_mark_added_loop_wp hMarkAdded (h := h_uw) (vs := vs_fin)
                (cref := cref) (new_sz := new_sz) hb_uw (by
                  intro a ha; have h0 := r_uw.lens a ha
                  cases a <;> simp only [vs_fin, ArrVals.get] at h0 ⊢
                  all_goals first | exact h0 | exact har_fin_len.trans h0)
                (by dsimp only [vs_fin]; rw [List.length_set, hars_len]
                    have := hbd_c.2.1; rw [← hold_sz_nat] at this; omega)
                (by have := hbd_c.1; rw [← hold_sz_nat] at this; omega) hm_fin' _
                fun fl'' gu'' m'' hfl'' hgu'' hgu23'' hm'' => ?_
              rw [← har_ptr_uw]
              exact inst_shrink_post_wp hBt hUnreason hBestWatchSlice hPush hQ' r_uw hdw
                hfl'' hgu'' hgu23'' (by cases h3; exact hdm3) hoom3 hcl3_le href3
                (by exact hdw4_ok.2) hnsz_ge3 (by rw [← hold_sz_nat]; exact hnsz_lt)
                hnsz_mv nh1_ref hhdr_fin hbits hpos_fin hsz_fin hshrk0_fin hshrk1_fin
                har_fin_len hout_fin hlits_lt hlits_nd hlits_ent hgarb_fin hm''
        · intro _Js _hJs
          dsimp only [dfv]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have h8 : nh0_ref &&& 8388608#32 = 0#32 := by assumption
                have hidx_lt : cref.toNat + 3 + old_sz.toNat - 1 < ar2.length := by
                  rw [har2_len]; have := hbd_c.2.1; rw [hold_sz_nat]; omega
                refine ⟨ar2.set (cref.toNat + 3 + old_sz.toNat - 1) 4294967295#32,
                  by dsimp only [nh1_ref]; simp only [h8, ↓reduceIte]; rfl,
                  by simp [har2_len], fun _ => rfl, fun h => absurd h8 h, ?_⟩
                rename_i pk hpk _ hm_p
                rw [show cref.toNat + 3 + old_sz.toNat - 1 = cref.toNat + old_sz.toNat + 2
                  by omega]
                rw [← hpk]; framecalc using hm_p
            · ftactic =>
                have h8 : nh0_ref &&& 8388608#32 ≠ 0#32 := by assumption
                exact ⟨ar2, by dsimp only [nh1_ref]; simp only [h8, ↓reduceIte],
                  har2_len, fun h => absurd h h8, fun _ => rfl, hmo⟩
      · intro Jg hJg
        dsimp only [dfv]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hred : hdr0 &&& 4194304#32 ≠ 0#32 := by assumption
              have hmod : (hdr0 &&& 524287#32).toNat = hdr0.toNat % 2 ^ 19 := by
                simpa [BitVec.toNat_and] using Nat.and_two_pow_sub_one_eq_mod hdr0.toNat 19
              refine wp_join_group (ts := [i32]) (fun (x, ()) mo => x = nh0_ref ∧
                  (Eq (h_uw.At hp) ⋆ array (t := i32) h3.arena ar2 ⋆
                    (array64 (hp - 2304#64) e3 ⋆ ArrSet h_uw instRestAr vs_uw' ⋆ R)) mo)
                (fun _ (x, ()) mo ⟨hx, hmo⟩ => by
                  rw [Blocks.get_here]; exact hJg (x, ()) mo ⟨hx, hmo⟩)
                (fun _ _hJi => by
                  dsimp only [dfv]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hle : new_sz.toNat ≤ hdr0.toNat % 2 ^ 19 := by assumption
                        have hle' : new_sz.toNat ≤ (hdr0 &&& 524287#32).toNat := by omega
                        exact ⟨by
                          dsimp only [nh0_ref]
                          simp only [hred, hle', and_self, not_false_eq_true, ↓reduceIte]
                          rfl, hm_ar2⟩
                    · ftactic =>
                        have hlt : hdr0.toNat % 2 ^ 19 < new_sz.toNat := by assumption
                        have hlt' : ¬new_sz.toNat ≤ (hdr0 &&& 524287#32).toNat := by omega
                        exact ⟨by
                          dsimp only [nh0_ref]
                          simp only [hred, hlt', and_false, not_false_eq_true, ↓reduceIte],
                          hm_ar2⟩)
          · ftactic =>
              have hnr0 : hdr0 &&& 4194304#32 = 0#32 := by assumption
              exact ⟨by
                dsimp only [nh0_ref]
                simp only [hnr0, not_true_eq_false, false_and, ↓reduceIte], hm_ar2⟩

private theorem inst_bd_c_of_cb {F_cur : List (List Nat)} {h3 : FullHdr} {vs3 : ArrVals} {cref
      : Nat} (ha : ArenaClausesInv F_cur h3.cur_vars.toNat h3.arena_len.toNat vs3.arena) (hb :
      DenseHdrBounds h3) (hal : h3.arena_len.toNat ≤ vs3.arena.length) (href : cref ∈
      arenaClauseRefs vs3.arena h3.arena_len.toNat) (hng : arenaClauseGarb vs3.arena cref =
      false) : cref + 3 + arenaClauseSize vs3.arena cref < 2 * dimacsBound ∧ cref + 3 +
      arenaClauseSize vs3.arena cref ≤ vs3.arena.length ∧ 2 ≤ arenaClauseSize vs3.arena cref ∧
      (∀ l ∈ arenaClauseLits vs3.arena cref, l < 2 * h3.cur_vars.toNat) ∧ (∀ k <
      arenaClauseSize vs3.arena cref, (vs3.arena[cref + 3 + k]?.getD 0#32).toNat < 2 *
      h3.cur_vars.toNat) ∧ ∀ k < arenaClauseSize vs3.arena cref, vs3.arena[cref + 3 + k]?.getD
      4294967295#32 ≠ 4294967295#32 := by
  have hcb := viv_arena_clause_bounds ha hal
    (by have := hb.arena_len_le; have := hb.arena_cap_lt; unfold dimacsBound at *; omega)
    (by have := hb.cur_vars_le; have := hb.max_vars_lt; unfold dimacsBound at *; omega) href hng
  exact ⟨(by have := hcb.1; have := hb.arena_len_le; have := hb.arena_cap_lt
             unfold dimacsBound at *; omega),
    Nat.le_trans hcb.1 hal, (by have := hcb.2.1; omega),
    ha.lits_lt cref href hng, hcb.2.2.2.2.2.2.1, fun k hk => by
      have h0 := hcb.2.2.2.2.2.2.2.1 k hk
      have hlt : cref + 3 + k < vs3.arena.length := by have := Nat.le_trans hcb.1 hal; omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some] at h0 ⊢; exact h0⟩

private abbrev instPostPropExpr (hp ar_ptr vals_ptr lvl_ptr hdr_ptr : BitVec 64) (cref lit :
    BitVec 32) : Expr Val Cont [i64] :=
  Expr.load i32 (Arg.var hdr_ptr) fun hdr0 => dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun p =>
  dfv (OpCode.add i64) (Arg.var p.fst, Arg.imm 2, ()) fun p => dfv (OpCode.mul i64) (Arg.var
  p.fst, Arg.imm 4, ()) fun p => dfv (OpCode.add i64) (Arg.var ar_ptr, Arg.var p.fst, ()) fun p =>
  Expr.load i32 (Arg.var p.fst) fun old_sz => dfv (OpCode.add i64) (Arg.var hp, Arg.imm 1056, ())
  fun p => Expr.load i64 (Arg.var p.fst) fun vcnt => dfv (OpCode.add i64) (Arg.var vcnt, Arg.imm
  1, ()) fun p => dfv (OpCode.add i64) (Arg.var hp, Arg.imm 1056, ()) fun p1 => Expr.store
  (Arg.var p.fst) (Arg.var p1.fst) (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 160, ()) fun p =>
  Expr.load i64 (Arg.var p.fst) fun cur_lv => dfv (OpCode.cmp .eq i64 .bool (by decide)) (Arg.var
  cur_lv, Arg.imm 3, ()) fun p => Expr.jnz (Arg.var p.fst) (instBranchBinExpr hp ar_ptr vals_ptr
  lvl_ptr cref lit old_sz hdr0) (dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun p => dfv
  (OpCode.add i64) (Arg.var p.fst, Arg.imm 3, ()) fun p => dfv (OpCode.mul i64) (Arg.var p.fst,
  Arg.imm 4, ()) fun p => dfv (OpCode.add i64) (Arg.var ar_ptr, Arg.var p.fst, ()) fun p =>
  Expr.load i32 (Arg.var p.fst) fun l0 => instBranchShrinkExpr hp ar_ptr vals_ptr lvl_ptr cref lit
  hdr0 old_sz l0))

private theorem inst_post_prop_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat} {F_cur
      : List (List Nat)} (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) (hUnw :
      Γ.Has "kissat_unwatch_large" unwatchLargeSpec) (hBin : Γ.Has
      "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec) (hMarkAdded : Γ.Has
      "kissat_mark_added_literal" Limits.markAddedLiteralSpec) (hUnreason : Γ.Has
      "kissat_vivify_unreason" vivUnreasonSpec) (hBestWatchSlice : Γ.Has
      "kissat_vivify_best_watch_slice" vivBestWatchSliceSpec) (hPush : Γ.Has
      "kissat_push_watch" pushWatchSpec) {hp vals_ptr lvl_ptr : BitVec 64} {h0 h3 : FullHdr}
      {vs0 vs3 : ArrVals} {e0 e3 : List (BitVec 64)} {cref lit : BitVec 32} {tmp0 : List
      (BitVec 32)} {R : Mem 64 → Prop} {m3 : Mem 64} (hQ' : ∀ (rr : BitVec 64) (ext' : List
      (BitVec 64)) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64), VivRel F0 F_cur hp h0 vs0 e0
      h' vs' ext' → (rr = 0#64 → h'.oom = 0#64) → h'.cur_level.toNat ≤ h0.cur_level.toNat →
      (rr = 0#64 ∨ rr = 1#64 ∨ rr = 2#64 ∨ rr = 20#64) → (rr = 20#64 → F0.Unsat) → (Eq (h'.At
      hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' → Q (rr, ()) m')
      (r3 : VivRel F0 F_cur hp h0 vs0 e0 h3 vs3 e3) (hdw : DenseWatchLargeOk h0 vs0) (hoom3 :
      h3.oom = 0#64) (href3 : cref.toNat ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat) (hng3
      : arenaClauseGarb vs3.arena cref.toNat = false) (hcref_lt3 : cref.toNat <
      vs3.arena.length) (hcref2_lt3 : cref.toNat + 2 < vs3.arena.length) (hcref3_lt3 :
      cref.toNat + 3 < vs3.arena.length) (hval_ptr : vals_ptr = h3.values) (hlvl_ptr : lvl_ptr
      = h3.level) (hbd_c : cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat < 2 *
      dimacsBound ∧ cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ vs3.arena.length ∧
      2 ≤ arenaClauseSize vs3.arena cref.toNat ∧ (∀ l ∈ arenaClauseLits vs3.arena cref.toNat,
      l < 2 * h3.cur_vars.toNat) ∧ (∀ k < arenaClauseSize vs3.arena cref.toNat,
      (vs3.arena[cref.toNat + 3 + k]?.getD 0#32).toNat < 2 * h3.cur_vars.toNat) ∧ (∀ k <
      arenaClauseSize vs3.arena cref.toNat, vs3.arena[cref.toNat + 3 + k]?.getD 0xFFFFFFFF#32
      ≠ 0xFFFFFFFF#32)) (hkept : (cnfOfClauses F_cur).EntailsClause (cnfClause ((instKeptBv
      vs3.arena vs3.values vs3.level lit cref.toNat (arenaClauseSize vs3.arena
      cref.toNat)).map BitVec.toNat)) ∧ (((instKeptBv vs3.arena vs3.values vs3.level lit
      cref.toNat (arenaClauseSize vs3.arena cref.toNat)).map BitVec.toNat).map (· / 2)).Nodup
      ∧ (∀ l ∈ (instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat (arenaClauseSize
      vs3.arena cref.toNat)).map BitVec.toNat, l < 2 * h3.cur_vars.toNat) ∧ h3.cur_level.toNat
      - 1 ≤ (instKeptBv vs3.arena vs3.values vs3.level lit cref.toNat (arenaClauseSize
      vs3.arena cref.toNat)).length ∧ (instKeptBv vs3.arena vs3.values vs3.level lit
      cref.toNat (arenaClauseSize vs3.arena cref.toNat)).length < arenaClauseSize vs3.arena
      cref.toNat ∧ (h3.cur_level.toNat ≤ tmp0.length → ∀ l ∈ (instKeptBv vs3.arena vs3.values
      vs3.level lit cref.toNat (arenaClauseSize vs3.arena cref.toNat)).map BitVec.toNat, l ∈
      (tmp0.take (h3.cur_level.toNat - 1)).map BitVec.toNat)) (htm0 : h3.cur_level.toNat ≤
      tmp0.length) (hcl3_ge3 : 3 ≤ h3.cur_level.toNat) (hcl3_le : h3.cur_level.toNat ≤
      h0.cur_level.toNat) (hm_ar3 : (Eq (h3.At hp) ⋆ array (t := i32) h3.arena vs3.arena ⋆
      (array64 (hp - 2304#64) e3 ⋆ ArrSet h3 instRestAr vs3 ⋆ R)) m3) : wp Γ Q X
      (instPostPropExpr hp h3.arena vals_ptr lvl_ptr (h3.arena + BitVec.setWidth 64 cref * 4)
      cref lit) m3 := by
  subst hval_ptr; subst hlvl_ptr
  unfold instPostPropExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m' hm3
        have hcl3c_3 : (h3.set_viv_cnt (h3.viv_cnt + 1#64)).cur_level = 3#64 := by assumption
        have hcl3_3 : h3.cur_level = 3#64 := by cases h3; exact hcl3c_3
        refine inst_branch_bin_wp hBt hBin hQ' r3 hdw hoom3
          href3 hng3 hcref_lt3 hcref2_lt3
          (lit := lit) (hdr0 := vs3.arena[cref.toNat]'hcref_lt3)
          (old_sz := vs3.arena[cref.toNat + 2]'hcref2_lt3) (m3 := m')
          rfl rfl hbd_c hkept htm0 hcl3_3 ?_
        unfold instRestAr; simp only [sep_assoc] at hm3 ⊢; exact hm3
    · ftactic =>
        rename_i m' hm3
        have hcl3c_ne3 : ¬(h3.set_viv_cnt (h3.viv_cnt + 1#64)).cur_level = 3#64 := by assumption
        have hcl3_ge4 : 4 ≤ h3.cur_level.toNat := by
          have : h3.cur_level.toNat ≠ 3 := fun h =>
            hcl3c_ne3 (BitVec.eq_of_toNat_eq (by cases h3; exact h))
          omega
        refine inst_branch_shrink_wp hBt hUnw hMarkAdded hUnreason
          hBestWatchSlice hPush hQ' r3 hdw hoom3 href3 hng3
          hcref_lt3 hcref2_lt3 hcref3_lt3
          (lit := lit) (hdr0 := vs3.arena[cref.toNat]'hcref_lt3)
          (old_sz := vs3.arena[cref.toNat + 2]'hcref2_lt3)
          (l0 := vs3.arena[cref.toNat + 3]'hcref3_lt3) (m3 := m')
          rfl rfl rfl hbd_c ⟨hkept.1, hkept.2.1, hkept.2.2.1, hkept.2.2.2.1, hkept.2.2.2.2.1⟩
          hcl3_ge4 r3.dm hcl3_le ?_
        unfold instRestAr; simp only [sep_assoc] at hm3 ⊢; exact hm3

private abbrev instPropTailExpr (hp vals_ptr lvl_ptr : BitVec 64) (cref lit : BitVec 32) (a_cref :
    Arg Val i64) : Expr Val Cont [i64] :=
  Expr.call "kissat_propagate_ignore" (as := [i64, i64]) (bs := [i64]) (Arg.var hp, a_cref, ())
  fun pr => dfv (OpCode.cmp .eq i64 .bool (by decide)) (Arg.var pr.fst, Arg.imm 2, ()) fun p_1 =>
  Expr.jnz (Arg.var p_1.fst) (Expr.call "kissat_backtrack" (as := [i64, i64]) (bs := []) (Arg.var
  hp, Arg.imm 0, ()) fun _ => Expr.ret (Arg.imm 2, ())) (dfv (OpCode.cmp .ne i64 .bool
  (by decide)) (Arg.var pr.fst, Arg.imm 1, ()) fun p => Expr.jnz (Arg.var p.fst) (Expr.group
  (sig := [[i64]]) (fun Js => Blocks.cons (fun p => Expr.call "kissat_backtrack"
  (as := [i64, i64]) (bs := []) (Arg.var hp, Arg.var p.fst, ()) fun _ => Expr.ret (Arg.imm 0, ()))
  Blocks.nil) fun Js => dfv (OpCode.add i64) (Arg.var hp, Arg.imm 160, ()) fun p => Expr.load i64
  (Arg.var p.fst) fun ld => dfv (OpCode.cmp .ule i64 .bool (by decide)) (Arg.imm 2, Arg.var ld,
  ()) fun p => Expr.jnz (Arg.var p.fst) (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 160, ()) fun p
  => Expr.load i64 (Arg.var p.fst) fun ld => dfv (OpCode.sub i64) (Arg.var ld, Arg.imm 2, ()) fun
  p => Expr.jump Js.fst (Arg.var p.fst, ())) (Expr.jump Js.fst (Arg.imm 0, ()))) (dfv (OpCode.add
  i64) (Arg.var hp, Arg.imm 112, ()) fun p => Expr.load i64 (Arg.var p.fst) fun ar_ptr => dfv
  (OpCode.zext 32 64) (Arg.var cref, ()) fun p => dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4,
  ()) fun p => dfv (OpCode.add i64) (Arg.var ar_ptr, Arg.var p.fst, ()) fun p => instPostPropExpr
  hp ar_ptr vals_ptr lvl_ptr p.fst cref lit))

private theorem inst_prop_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat} {F_cur
      : List (List Nat)} (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) (hProp :
      Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec) (hUnw : Γ.Has "kissat_unwatch_large"
      unwatchLargeSpec) (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec)
      (hMarkAdded : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec) (hUnreason
      : Γ.Has "kissat_vivify_unreason" vivUnreasonSpec) (hBestWatchSlice : Γ.Has
      "kissat_vivify_best_watch_slice" vivBestWatchSliceSpec) (hPush : Γ.Has
      "kissat_push_watch" pushWatchSpec) {hp vals_ptr lvl_ptr : BitVec 64} {h0 h2 : FullHdr}
      {vs0 vs2 : ArrVals} {e0 e2 : List (BitVec 64)} {cref sz lit : BitVec 32} {tmp0 : List
      (BitVec 32)} {R : Mem 64 → Prop} {m2 : Mem 64} (hQ' : ∀ (rr : BitVec 64) (ext' : List
      (BitVec 64)) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64), VivRel F0 F_cur hp h0 vs0 e0
      h' vs' ext' → (rr = 0#64 → h'.oom = 0#64) → h'.cur_level.toNat ≤ h0.cur_level.toNat →
      (rr = 0#64 ∨ rr = 1#64 ∨ rr = 2#64 ∨ rr = 20#64) → (rr = 20#64 → F0.Unsat) → (Eq (h'.At
      hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' → Q (rr, ()) m')
      (r2' : VivRel F0 F_cur hp h0 vs0 e0 h2 vs2 e2) (hdw : DenseWatchLargeOk h0 vs0) (hoom2 :
      h2.oom = 0#64) (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat) (hng2
      : arenaClauseGarb vs2.arena cref.toNat = false) (hval_ptr : vals_ptr = h2.cfg.values)
      (hlvl_ptr : lvl_ptr = h2.cfg.level) (hcl2 : h2.cur_level.toNat = sz.toNat) (hsz_ge : 3 ≤
      sz.toNat) (hcl2_le : sz.toNat ≤ h0.cur_level.toNat) (htm0 : sz.toNat ≤ tmp0.length)
      (hfdec_top2 : vs2.frame_dec[sz.toNat]?.getD 0#32 = lit) (hlit_mem2 : lit.toNat ∈
      arenaClauseLits vs2.arena cref.toNat) (har_sub_2 : ∀ l ∈ arenaClauseLits vs2.arena
      cref.toNat, l ∈ (tmp0.take sz.toNat).map BitVec.toNat ∨ vs2.values[l]?.getD 0#8 = 255#8
      ∧ (vs2.level[l / 2]?.getD 0#32).toNat = 0) (htmp_top : tmp0[sz.toNat - 1]? = some lit)
      (hfdec_mem2 : ∀ L, 1 ≤ L → L < sz.toNat → (vs2.frame_dec[L]?.getD 0#32).toNat ^^^ 1 ∈
      arenaClauseLits vs2.arena cref.toNat) (hm2 : (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) e2
      ⋆ ArrSet h2 vivFullArrs vs2 ⋆ R) m2) : wp Γ Q X (instPropTailExpr hp vals_ptr lvl_ptr
      cref lit (Arg.var (BitVec.setWidth 64 cref))) m2 := by
  unfold instPropTailExpr
  refine viv_rel_prop_call hProp _ r2' hdw (by framecalc using hm2) _
    fun pr e3 h3 vs3 m3 r3 hvp hign hm3 => ?_
  have hcl3 : h3.cur_level.toNat = sz.toNat := by
    rw [show h3.cur_level = h2.cur_level from hvp.cur_level]; exact hcl2
  have hcl3_le : h3.cur_level.toNat ≤ h0.cur_level.toNat := by omega
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine inst_bt_rel_call_wp hBt _ r3 hm3 _ fun h4 vs4 m4 r4 hcl4 _ _ _ hm4 => ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hQ' 2#64 e3 h4 vs4 m4 r4 (fun h => absurd h (by decide))
              (by rw [hcl4]; simp [Arg.val]) (Or.inr (Or.inr (Or.inl rfl)))
              (fun h => absurd h (by decide)) hm4
    · ftactic =>
        have hoom3 : h3.oom = 0#64 := by
          rcases hvp.ret with rfl | rfl | rfl
          · exact (hvp.on_0 rfl).2.2 hoom2
          · exact (hvp.on_1 rfl).1
          · exact absurd rfl (by assumption)
        refine wp_join_group (ts := [i64])
          (fun (btl, ()) mo => btl.toNat ≤ h3.cur_level.toNat ∧
            (Eq (h3.At hp) ⋆ array64 (hp - 2304#64) e3 ⋆ ArrSet h3 vivFullArrs vs3 ⋆ R) mo)
          (fun _ (btl, ()) mo ⟨_, hmo⟩ => by
            rw [Blocks.get_here]
            refine inst_bt_rel_call_wp hBt _ r3 hmo _ fun h4 vs4 m4 r4 hcl4 hoom4 _ _ hm4 => ?_
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hQ' 0#64 e3 h4 vs4 m4 r4 (fun _ => hoom4.trans hoom3)
                  (by rw [hcl4]; omega) (Or.inl rfl) (fun h => absurd h (by decide)) hm4)
          (fun _ hJs => ?_)
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine ⟨?_, hm3⟩
              have : (2#64 : BitVec 64) ≤ h3.cur_level := by assumption
              bv_omega
    · ftactic =>
        have hpr1 : pr = 1#64 := by assumption
        have hon1 := hvp.on_1 hpr1
        have hoom3 : h3.oom = 0#64 := hon1.1
        have hconf3 : VivConflictOk F_cur h3 vs3 := hon1.2
        have hal3_len : vs3.arena.length = h3.arena_cap.toNat := r3.lens .arena (by decide)
        have hal3 : h3.arena_len.toNat ≤ vs3.arena.length := hal3_len ▸ r3.bounds.arena_len_le
        have href3 : cref.toNat ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat :=
          Eq.mpr (congrArg (cref.toNat ∈ ·) r3.refs)
            (Eq.mp (congrArg (cref.toNat ∈ ·) r2'.refs) href2)
        have hperm_cref := hvp.arena_perm.2 cref.toNat href2
        have hng3 : arenaClauseGarb vs3.arena cref.toNat = false := hperm_cref.2.1.trans hng2
        have hfdec_3 : vs3.frame_dec = vs2.frame_dec := hvp.unowned .frame_dec (by decide)
        have hfdec_top : vs3.frame_dec[h3.cur_level.toNat]?.getD 0#32 = lit := by
          rw [hfdec_3, hcl3]; exact hfdec_top2
        have hlit_mem3 : lit.toNat ∈ arenaClauseLits vs3.arena cref.toNat := by
          rw [hperm_cref.2.2.mem_iff]; exact hlit_mem2
        have har_sub3 : ∀ l ∈ arenaClauseLits vs3.arena cref.toNat,
            l ∈ (tmp0.take h3.cur_level.toNat).map BitVec.toNat ∨
            vs3.values[l]?.getD 0#8 = 255#8 ∧ (vs3.level[l / 2]?.getD 0#32).toNat = 0 := by
          intro l hl
          rw [hperm_cref.2.2.mem_iff] at hl
          rcases har_sub_2 l hl with hmem | ⟨hv0, hl0⟩
          · left; rwa [hcl3]
          · right
            have hll : l < 2 * h3.cur_vars.toNat := by
              rw [hvp.hdr.cur_vars]
              exact r2'.core.arena.lits_lt cref.toNat href2 hng2 l hl
            exact inst_prop_lvl0_pres hvp (by rw [hvp.hdr.cur_vars] at hll; exact hll) hv0 hl0
        have hfdec_mem3 : ∀ L, 1 ≤ L → L < h3.cur_level.toNat →
            (vs3.frame_dec[L]?.getD 0#32).toNat ^^^ 1 ∈ arenaClauseLits vs3.arena cref.toNat := by
          intro L h1L hL
          rw [hfdec_3, hperm_cref.2.2.mem_iff]
          exact hfdec_mem2 L h1L (by rw [hcl3] at hL; exact hL)
        have hkept := instKeptBv_props r3.core r3.nodup r3.fdec hconf3 hal3 href3 hng3
          (by omega) hfdec_top hlit_mem3 har_sub3
          (fun hl => by
            rw [← Option.some_inj, ← List.getElem?_eq_getElem (by omega), hcl3]
            exact htmp_top)
          hfdec_mem3
        have hb3c := r3.bounds
        have hbd_c := inst_bd_c_of_cb r3.core.arena hb3c hal3 href3 hng3
        have hcref_lt3 : cref.toNat < vs3.arena.length := by omega
        have hcref2_lt3 : cref.toNat + 2 < vs3.arena.length := by omega
        have hcref3_lt3 : cref.toNat + 3 < vs3.arena.length := by
          have := hbd_c.1; have := hbd_c.2.1; have := hbd_c.2.2.1; omega
        have hval3 : vals_ptr = h3.values := by
          rw [hval_ptr, show h2.cfg.values = h3.cfg.values from
            (congrArg FullHdrCfg.values hvp.hdr.cfg).symm]
        have hlvl3 : lvl_ptr = h3.level := by
          rw [hlvl_ptr, show h2.cfg.level = h3.cfg.level from
            (congrArg FullHdrCfg.level hvp.hdr.cfg).symm]
        have hm_ar3 := inst_view_ar (hA := h3) hm3
        clear hm3
        rw [show (h3.arena + BitVec.setWidth 64 cref * 4, ()).fst =
            h3.arena + BitVec.setWidth 64 cref * 4 from rfl]
        exact inst_post_prop_wp hBt hUnw hBin hMarkAdded hUnreason hBestWatchSlice hPush hQ'
          r3 hdw hoom3 href3 hng3 hcref_lt3 hcref2_lt3 hcref3_lt3 hval3 hlvl3
          hbd_c hkept (by rw [hcl3]; exact htm0) (by omega) hcl3_le hm_ar3

private abbrev instPostAssignExpr (hp vals_ptr lvl_ptr : BitVec 64) (cref lit : BitVec 32) : Expr
    Val Cont [i64] :=
  dfv (OpCode.add i64) (Arg.var hp, Arg.imm 528, ()) fun p => Expr.store (Arg.imm (t := i64) 0)
  (Arg.var p.fst) (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 176, ()) fun p => Expr.store (Arg.imm
  (t := i64) 4294967295) (Arg.var p.fst) (dfv (OpCode.zext 32 64) (Arg.var cref, ()) fun p =>
  instPropTailExpr hp vals_ptr lvl_ptr cref lit (Arg.var p.fst)))

private theorem inst_post_assign_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
      {F_cur : List (List Nat)} (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
      (hProp : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec) (hUnw : Γ.Has
      "kissat_unwatch_large" unwatchLargeSpec) (hBin : Γ.Has "kissat_new_binary_clause_impl"
      Spec.Clause.addBinSpec) (hMarkAdded : Γ.Has "kissat_mark_added_literal"
      Limits.markAddedLiteralSpec) (hUnreason : Γ.Has "kissat_vivify_unreason"
      vivUnreasonSpec) (hBestWatchSlice : Γ.Has "kissat_vivify_best_watch_slice"
      vivBestWatchSliceSpec) (hPush : Γ.Has "kissat_push_watch" pushWatchSpec) {hp : BitVec
      64} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {e0 e2 : List (BitVec 64)} {cref sz lit :
      BitVec 32} {R : Mem 64 → Prop} {m2 : Mem 64} (hQ' : ∀ (rr : BitVec 64) (ext' : List
      (BitVec 64)) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64), VivRel F0 F_cur hp h0 vs0 e0
      h' vs' ext' → (rr = 0#64 → h'.oom = 0#64) → h'.cur_level.toNat ≤ h0.cur_level.toNat →
      (rr = 0#64 ∨ rr = 1#64 ∨ rr = 2#64 ∨ rr = 20#64) → (rr = 20#64 → F0.Unsat) → (Eq (h'.At
      hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' → Q (rr, ()) m')
      (r2 : VivRel F0 F_cur hp h0 vs0 e0 h2 vs2 e2) (hdw : DenseWatchLargeOk h0 vs0) (hoom2 :
      h2.oom = 0#64) (href : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) (hng2
      : arenaClauseGarb vs2.arena cref.toNat = false) (hval_ptr : h0.values = h2.cfg.values)
      (hlvl_ptr : h0.level = h2.cfg.level) (hcl2 : h2.cur_level.toNat = sz.toNat) (hsz_ge : 3
      ≤ sz.toNat) (hcl2_le : sz.toNat ≤ h0.cur_level.toNat) (htm0 : sz.toNat ≤
      vs0.tmp_lits.length) (hfdec_top2 : vs2.frame_dec[sz.toNat]?.getD 0#32 = lit) (hlit_mem2
      : lit.toNat ∈ arenaClauseLits vs2.arena cref.toNat) (har_sub_2 : ∀ l ∈ arenaClauseLits
      vs2.arena cref.toNat, l ∈ (vs0.tmp_lits.take sz.toNat).map BitVec.toNat ∨
      vs2.values[l]?.getD 0#8 = 255#8 ∧ (vs2.level[l / 2]?.getD 0#32).toNat = 0) (htmp_top :
      vs0.tmp_lits[sz.toNat - 1]? = some lit) (hfdec_mem2 : ∀ L, 1 ≤ L → L < sz.toNat →
      (vs2.frame_dec[L]?.getD 0#32).toNat ^^^ 1 ∈ arenaClauseLits vs2.arena cref.toNat) (hm2 :
      (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) e2 ⋆ ArrSet h2 vivFullArrs vs2 ⋆ R) m2) : wp Γ Q
      X (instPostAssignExpr hp h0.values h0.level cref lit) m2 := by
  unfold instPostAssignExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m2' hm2'
      have r2' := viv_rel_confl_hdr (a := 0#64) (b := 4294967295#64) r2
      rw [show (BitVec.setWidth 64 cref, ()).fst = BitVec.setWidth 64 cref from rfl]
      exact inst_prop_tail_wp hBt hProp hUnw hBin hMarkAdded hUnreason
        hBestWatchSlice hPush hQ' (tmp0 := vs0.tmp_lits) (m2 := m2') r2' hdw
        (by cases h2; exact hoom2)
        (Eq.mpr (congrArg (cref.toNat ∈ ·) r2'.refs) href)
        hng2 (by cases h2; exact hval_ptr) (by cases h2; exact hlvl_ptr)
        (by cases h2; exact hcl2)
        hsz_ge hcl2_le htm0 hfdec_top2 hlit_mem2 har_sub_2 htmp_top hfdec_mem2
        (by framecalc using hm2')

private theorem inst_assign_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
      {F_cur : List (List Nat)} (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
      (hAssign : Γ.Has "kissat_assign" Backtrack.assignSpec) (hProp : Γ.Has
      "kissat_propagate_ignore" vivPropIgnoreSpec) (hUnw : Γ.Has "kissat_unwatch_large"
      unwatchLargeSpec) (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec)
      (hMarkAdded : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec) (hUnreason
      : Γ.Has "kissat_vivify_unreason" vivUnreasonSpec) (hBestWatchSlice : Γ.Has
      "kissat_vivify_best_watch_slice" vivBestWatchSliceSpec) (hPush : Γ.Has
      "kissat_push_watch" pushWatchSpec) {hp : BitVec 64} {h0 h1 : FullHdr} {vs0 vs1 :
      ArrVals} {ext : List (BitVec 64)} {cref sz lit : BitVec 32} {R : Mem 64 → Prop} {m1 :
      Mem 64} (hQ' : ∀ (rr : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' :
      ArrVals) (m' : Mem 64), VivRel F0 F_cur hp h0 vs0 ext h' vs' ext' → (rr = 0#64 → h'.oom
      = 0#64) → h'.cur_level.toNat ≤ h0.cur_level.toNat → (rr = 0#64 ∨ rr = 1#64 ∨ rr = 2#64 ∨
      rr = 20#64) → (rr = 20#64 → F0.Unsat) → (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
      ArrSet h' vivFullArrs vs' ⋆ R) m' → Q (rr, ()) m') (r1 : VivRel F0 F_cur hp h0 vs0 ext
      h1 vs1 ext) (hdw : DenseWatchLargeOk h0 vs0) (hw : CoreWitnessInv F0 F_cur h0 vs0)
      (hsz_ge : 3 ≤ sz.toNat) (hcl1' : h1.cur_level.toNat = sz.toNat - 1) (hcl1_le :
      h1.cur_level.toNat ≤ h0.cur_level.toNat) (hnl1 : h1.cur_level.toNat + 1 ≤
      h1.max_vars.toNat) (hft1 : vs1.frame_trail.length = h1.max_vars.toNat + 1) (hfd1_len :
      vs1.frame_dec.length = h1.max_vars.toNat + 1) (hidx : (h1.cur_level + 1#64).toNat =
      h1.cur_level.toNat + 1) (hoom1' : h1.oom = 0#64) (hmv1 : h1.max_vars = h0.max_vars)
      (hcv1 : h1.cur_vars = h0.cur_vars) (href : cref.toNat ∈ arenaClauseRefs vs0.arena
      h0.arena_len.toNat) (hng : arenaClauseGarb vs0.arena cref.toNat = false) (har1 :
      vs1.arena = vs0.arena) (hfd1 : vs1.frame_dec = vs0.frame_dec) (hlit_lt : lit.toNat < 2 *
      h0.cur_vars.toNat) (hlit1 : lit.toNat < 2 * h1.cur_vars.toNat) (hlit_mem : lit.toNat ∈
      arenaClauseLits vs0.arena cref.toNat) (hval0 : vs1.values[lit.toNat]?.getD 0#8 = 0#8)
      (hlvl0_1 : ∀ l, l < 2 * h0.cur_vars.toNat → vs0.values[l]?.getD 0#8 = 255#8 →
      (vs0.level[l / 2]?.getD 0#32).toNat = 0 → vs1.values[l]?.getD 0#8 = 255#8 ∧ (vs1.level[l
      / 2]?.getD 0#32).toNat = 0) (har_sub : ∀ l ∈ arenaClauseLits vs0.arena cref.toNat, l ∈
      (vs0.tmp_lits.take sz.toNat).map BitVec.toNat ∨ vs0.values[l]?.getD 0#8 = 255#8 ∧
      (vs0.level[l / 2]?.getD 0#32).toNat = 0) (hfdec_mem0 : ∀ L, 1 ≤ L → L <
      h0.cur_level.toNat → (vs0.frame_dec[L]?.getD 0#32).toNat ^^^ 1 ∈ arenaClauseLits
      vs0.arena cref.toNat) (htmp_top : vs0.tmp_lits[sz.toNat - 1]? = some lit) (hsz_le_cl :
      sz.toNat ≤ h0.cur_level.toNat) (htmp_len : sz.toNat ≤ vs0.tmp_lits.length) (hm2 : (Eq
      (h1.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h1 vivFullArrs vs1 ⋆ R) m1) : wp Γ Q X
      (Expr.store (Arg.var (t := i32) (BitVec.setWidth 32 h1.trail_end)) (Arg.var
      (h1.frame_trail + (h1.cur_level + 1#64) * 4#64)) (dfv (OpCode.mul i64) (Arg.var
      (h1.cur_level + 1#64), Arg.imm 4, ()) fun p => dfv (OpCode.add i64) (Arg.var
      h1.frame_dec, Arg.var p.fst, ()) fun p => Expr.store (Arg.var (t := i32) lit) (Arg.var
      p.fst) (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 160, ()) fun p => Expr.store (Arg.var
      (t := i64) (h1.cur_level + 1#64)) (Arg.var p.fst) (Expr.call "kissat_assign"
      (as := [i64, i32, i32]) (bs := []) (Arg.var hp, Arg.var lit, Arg.imm 4294967295, ()) fun
      _ => instPostAssignExpr hp h0.values h0.level cref lit)))) m1 := by
  have hm3 := viv_frame_carve hm2
  sym =>
    fsteps_nogrp
    ftactic =>
      have har_sub_1 : ∀ l ∈ arenaClauseLits vs1.arena cref.toNat,
          l ∈ (vs0.tmp_lits.take sz.toNat).map BitVec.toNat ∨
          vs1.values[l]?.getD 0#8 = 255#8 ∧ (vs1.level[l / 2]?.getD 0#32).toNat = 0 := by
        intro l hl; rw [har1] at hl; rcases har_sub l hl with hmem | ⟨hv0, hl0⟩
        · exact Or.inl hmem
        · exact Or.inr (hlvl0_1 l (hw.arena.lits_lt cref.toNat href hng l hl) hv0 hl0)
      let vs1a : ArrVals :=
        { vs1 with
          frame_trail := vs1.frame_trail.set (h1.cur_level + 1#64).toNat
            (BitVec.setWidth 32 h1.trail_end),
          frame_dec := vs1.frame_dec.set (h1.cur_level + 1#64).toNat lit }
      let av := assignVals (h1.set_cur_level (h1.cur_level + 1#64)) vs1a lit 0xFFFFFFFF#32
      have hlvl0_asn : ∀ l ∈ arenaClauseLits vs1.arena cref.toNat,
          l ∈ (vs0.tmp_lits.take sz.toNat).map BitVec.toNat ∨
          av.values[l]?.getD 0#8 = 255#8 ∧ (av.level[l / 2]?.getD 0#32).toNat = 0 := by
        intro l hl; rcases har_sub_1 l hl with hmem | ⟨hv0, hl0⟩
        · exact Or.inl hmem
        · right
          have hll : l < 2 * h1.cur_vars.toNat := by
            rw [hcv1]; rw [har1] at hl; exact hw.arena.lits_lt cref.toNat href hng l hl
          exact inst_assign_lvl0_pres r1.core hlit1 hval0 l hll hv0 hl0
      refine viv_rel_assign_call (R := R) hAssign (Arg.var (t := i32) lit) (Arg.imm 4294967295)
        r1 rfl hlit1 hval0 ?_ _ fun m2 r2 hnl2 hm2 => ?_
      · rw [hidx]
        exact viv_frame_merge (h := h1) (vs := vs1) (by cases h1; rfl)
          (by simp only [Arg.val]; framecalc)
      · exact inst_post_assign_wp hBt hProp hUnw hBin hMarkAdded hUnreason
          hBestWatchSlice hPush hQ' r2 hdw
          (by cases h1; exact hoom1')
          href
          (by dsimp only [assignVals, vs1a]; rw [har1]; exact hng)
          (by cases h0; exact (congrArg FullHdrCfg.values r2.cfg).symm)
          (by cases h0; exact (congrArg FullHdrCfg.level r2.cfg).symm)
          (by
            have hcl2' : (assignHdrSet (h1.set_cur_level (h1.cur_level + 1#64))
              (Arg.var (t := i32) lit).val vs1a.flags
              (BitVec.ofNat 32 (h1.set_cur_level
                (h1.cur_level + 1#64)).cur_level.toNat)).cur_level =
              h1.cur_level + 1#64 := by cases h1; rfl
            rw [hcl2', hidx, hcl1']; omega)
          hsz_ge hsz_le_cl htmp_len
          (by
            dsimp only [assignVals, vs1a]
            rw [← show h1.cur_level.toNat + 1 = sz.toNat by omega, ← hidx]
            rw [List.getElem?_set_self (by rw [hfd1_len]; omega), Option.getD_some]
            rfl)
          (by dsimp only [assignVals, vs1a]; rw [har1]; exact hlit_mem)
          hlvl0_asn htmp_top
          (fun L h1L hL => by
            dsimp only [assignVals, vs1a]
            rw [List.getElem?_set_ne (by omega), hfd1, har1]
            exact hfdec_mem0 L h1L (by omega))
          hm2

public theorem kissat_vivify_instantiate_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hAssign : Γ.Has "kissat_assign" Backtrack.assignSpec)
    (hProp : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    (hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec)
    (hMarkAdded : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec)
    (hUnreason : Γ.Has "kissat_vivify_unreason" vivUnreasonSpec)
    (hBestWatchSlice : Γ.Has "kissat_vivify_best_watch_slice" vivBestWatchSliceSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec) :
    ∀ a m Q X, vivInstSpec a m Q X → Func.wp Γ kissat_vivify_instantiate_body a m Q X := by
  rintro ⟨hp, cref, sz, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, ext, h, vs, R, hm6, hbd, hcap, hlen, hw, hfd, hnd, hdw, hlm, hmrk, hdm, hoom0,
      href, hng, hsize, hsz, hnd_tmp, htmp_sub, har_sub, hdec, hm, hQ⟩
  have r0 : VivRel F0 F_cur hp h vs ext h vs ext :=
    VivRel.refl hm6 hbd hcap hlen hw hfd hnd hlm hmrk hdm
  have hQ' : ∀ (rr : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64), VivRel F0 F_cur hp h vs ext h' vs' ext' →
      (rr = 0#64 → h'.oom = 0#64) → h'.cur_level.toNat ≤ h.cur_level.toNat →
      (rr = 0#64 ∨ rr = 1#64 ∨ rr = 2#64 ∨ rr = 20#64) → (rr = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      Q (rr, ()) m' := fun rr ext' h' vs' m' rel hoom' hcl' hr h20 hm' =>
    hQ rr ext' h' vs' m' rel.cfg rel.m6 rel.m6_rel rel.bounds rel.lens rel.core rel.fdec
      rel.nodup rel.lm rel.mrk rel.dm rel.cv rel.prob rel.fuel hcl' rel.alen rel.tl rel.mcl
      rel.extl hoom' rel.dw rel.refs rel.rr rel.unowned rel.gu23 hr h20 hm'
  clear hQ
  unfold Func.wp kissat_vivify_instantiate_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ' 0#64 ext h vs m r0 (fun _ => hoom0) (Nat.le_refl _) (Or.inl rfl)
          (fun h => absurd h (by decide)) hm
    · ftactic =>
        exact hQ' 0#64 ext h vs m r0 (fun _ => hoom0) (Nat.le_refl _) (Or.inl rfl)
          (fun h => absurd h (by decide)) hm
    · ftactic =>
        have hcl_gt2 : ¬h.cur_level ≤ 2#64 := by assumption
        have h1 : h.cur_level = BitVec.setWidth 64 sz := by assumption
        have hcur_eq : h.cur_level.toNat = sz.toNat := by
          rw [h1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans sz.isLt (by decide))]
        have hgt2 : 2 < h.cur_level.toNat := by bv_omega
        have hsz_ge : 3 ≤ sz.toNat := by omega
        have htmp_len : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
        have hsz1 : (sz - 1#32).toNat = sz.toNat - 1 := by bv_omega
        have hlast_lt : sz.toNat - 1 < vs.tmp_lits.length := by omega
        let lit : BitVec 32 := vs.tmp_lits[sz.toNat - 1]'hlast_lt
        have hlit_mem : lit.toNat ∈ arenaClauseLits vs.arena cref.toNat := by
          apply htmp_sub
          rw [List.mem_map]
          refine ⟨lit, ?_, rfl⟩
          have htk : (vs.tmp_lits.take sz.toNat)[sz.toNat - 1]? = some lit := by
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlast_lt]
          exact List.mem_of_getElem? htk
        have hmx := hbd.max_vars_lt; unfold dimacsBound at hmx
        have hcv := hbd.cur_vars_le
        have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat :=
          hw.arena.lits_lt cref.toNat href hng _ hlit_mem
        have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
        have hlvl_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
        have hrsn_len : vs.reason.length = h.max_vars.toNat := hlen .reason (by decide)
        have hlit_v : lit.toNat < vs.values.length := by omega
        have hlit_div : (lit >>> 1#32).toNat = lit.toNat / 2 := inst_lshr1 lit
        have hlit_l : (lit >>> 1#32).toNat < vs.level.length := by omega
        have hlit_r : (lit >>> 1#32).toNat < vs.reason.length := by omega
        have hfdec_mem0 := inst_dec_neg_mem_of_hdec hw hfd (hdec hcur_eq)
        have hm1 := inst_view4 hm; clear hm
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hbv_target : (h.cur_level - 1#64).toNat = sz.toNat - 1 := by bv_omega
              refine inst_bt_rel_call_wp hBt _ r0 (inst_fold4 hm1) _
                fun h1 vs1 m1 r1 hcl1 hoom1 hlvl0_1 hun1 hm1' => ?_
              have hoom1' : h1.oom = 0#64 := hoom1.trans hoom0
              have hcl1' : h1.cur_level.toNat = sz.toNat - 1 := by
                dsimp only [Arg.val] at hcl1
                rw [hcl1, show (h.cur_level - 1 : BitVec 64).toNat =
                  (h.cur_level - 1#64).toNat from rfl, hbv_target, hcur_eq]; omega
              have hcl1_le : h1.cur_level.toNat ≤ h.cur_level.toNat := by omega
              have htmp1 : vs1.tmp_lits = vs.tmp_lits := hun1 .tmp_lits (by decide)
              have har1 : vs1.arena = vs.arena := hun1 .arena (by decide)
              have hfd1 : vs1.frame_dec = vs.frame_dec := hun1 .frame_dec (by decide)
              rw [← ArrSet.congr_hdr r1.cfg] at hm1'
              have hm2 := inst_view4 hm1'; clear hm1'
              have hmv1 : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars r1.cfg
              have hcv1 : h1.cur_vars = h.cur_vars := r1.cv
              have hv1 : vs1.values.length = 2 * h.max_vars.toNat := by
                rw [← hmv1]; exact r1.lens .values (by decide)
              have hlit_v1 : lit.toNat < vs1.values.length := by omega
              have hret0 : ∀ m', (Eq (h1.At hp) ⋆ array (t := i32) h.tmp_lits vs1.tmp_lits ⋆
                  array (t := i8) h.values vs1.values ⋆ array (t := i32) h.level vs1.level ⋆
                  array (t := i32) h.reason vs1.reason ⋆
                  (array64 (hp - 2304#64) ext ⋆ ArrSet h instRest4 vs1 ⋆ R)) m' →
                  Q (0#64, ()) m' := fun m' hm' => by
                have hf := inst_fold4 hm'; rw [ArrSet.congr_hdr r1.cfg] at hf
                exact hQ' 0#64 ext h1 vs1 m' r1 (fun _ => hoom1') hcl1_le (Or.inl rfl)
                  (fun h => absurd h (by decide)) hf
              sym =>
                fsteps_nogrp
                · ftactic => exact hret0 m1 hm2
                · ftactic =>
                    have hnl1 : h1.cur_level.toNat + 1 ≤ h1.max_vars.toNat := by
                      rw [hcl1', hmv1]; omega
                    have hft1 : vs1.frame_trail.length = h1.max_vars.toNat + 1 :=
                      r1.lens .frame_trail (by decide)
                    have hfd1_len : vs1.frame_dec.length = h1.max_vars.toNat + 1 :=
                      r1.lens .frame_dec (by decide)
                    have hf := inst_fold4 hm2
                    rw [ArrSet.congr_hdr r1.cfg] at hf
                    clear hm2
                    have hidx : (h1.cur_level + 1#64).toNat = h1.cur_level.toNat + 1 := by
                      have := hmx; rw [← hmv1] at this; bv_omega
                    have hlit1 : lit.toNat < 2 * h1.cur_vars.toNat := by rw [hcv1]; exact hlit_lt
                    have hval0 : vs1.values[lit.toNat]?.getD 0#8 = 0#8 := by
                      rw [List.getElem?_eq_getElem hlit_v1, Option.getD_some]
                      have hse : BitVec.signExtend 32 (vs1.values[lit.toNat]'hlit_v1) = 0#32 :=
                        by assumption
                      ext i hi; have h1 := congrArg (fun x : BitVec 32 => x[i]'(by omega)) hse
                      simpa [BitVec.getElem_signExtend, hi] using h1
                    have hhtmp : vs.tmp_lits[sz.toNat - 1]? = some lit :=
                      List.getElem?_eq_getElem hlast_lt
                    rw [show (BitVec.setWidth 32 h1.trail_end, ()).fst =
                        BitVec.setWidth 32 h1.trail_end from rfl,
                      show (h1.frame_trail + (h1.cur_level + 1) * 4, ()).fst =
                        h1.frame_trail + (h1.cur_level + 1#64) * 4#64 from rfl,
                      show (h1.cur_level + 1, ()).fst = h1.cur_level + 1#64 from rfl,
                      show (hp, cref, sz, ()).fst = hp from rfl,
                      show (hp, cref, sz, ()).snd.fst = cref from rfl]
                    have H_assign := inst_assign_tail_wp (X := X) hBt hAssign hProp hUnw hBin
                      hMarkAdded hUnreason hBestWatchSlice hPush hQ' r1 hdw hw hsz_ge hcl1' hcl1_le
                      hnl1 hft1 hfd1_len hidx hoom1' hmv1 hcv1 href hng har1 hfd1 hlit_lt hlit1
                      hlit_mem hval0 hlvl0_1 har_sub hfdec_mem0 hhtmp (by omega) (by omega) hf
                    exact H_assign
          all_goals
            exact hQ' 0#64 ext h vs m r0 (fun _ => hoom0) (Nat.le_refl _) (Or.inl rfl)
              (fun h => absurd h (by decide)) (inst_fold4 hm1)
