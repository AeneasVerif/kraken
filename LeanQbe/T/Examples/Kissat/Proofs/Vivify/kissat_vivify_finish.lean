/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_finish
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.FinishHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.InstHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_vivify_finish` (`Proofs.Vivify.kissat_vivify_finish`)

Post-loop deduction dispatch, subsumption promotion / glue lowering, shrinkability check, commit,
deletion, instantiation, and 2WL re-establishment, threaded through `VivRel`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify

/-! ## 1. Shared Shapes -/

public abbrev finMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (e : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) e ⋆ ArrSet h vivFullArrs vs ⋆ R

public abbrev FinQ (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr)
    (vs0 : ArrVals) (e0 : List (BitVec 64)) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (rr : BitVec 64) (e' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    VivRel F0 F_cur hp h0 vs0 e0 h' vs' e' →
    h'.cur_level.toNat ≤ h0.cur_level.toNat →
    (rr = 1#64 ∨ rr = 2#64 ∨ rr = 20#64) → (rr = 20#64 → F0.Unsat) →
    finMem hp h' vs' e' R m' → Q (rr, ()) m'

public abbrev FinInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr)
    (vs0 : ArrVals) (e0 e : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (h' : FullHdr) (vs' : ArrVals),
    VivRel F0 F_cur hp h0 vs0 e0 h' vs' e ∧
    h'.cur_level.toNat ≤ h0.cur_level.toNat ∧
    finMem hp h' vs' e R m

private theorem bv32_and_or_mask (x y a b mk : BitVec 32)
    (h1 : (a &&& mk) = mk) (h2 : (b &&& mk) = 0#32) :
    (((x &&& a) ||| (y &&& b)) &&& mk) = (x &&& mk) := by
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc, h1, BitVec.and_assoc, h2,
    BitVec.and_zero, BitVec.or_zero]

private theorem bv32_and_mask (x a mk : BitVec 32) (h1 : (a &&& mk) = mk) :
    ((x &&& a) &&& mk) = (x &&& mk) := by
  rw [BitVec.and_assoc, h1]

/-! ## 2. Conditional Backtrack & Mark-Garbage Return -/

public abbrev finCondBtExpr (hp : Val i64) (confl : Val .bool) (J : Cont []) :
    Expr Val Cont [i64] :=
  Expr.jnz (Arg.var confl)
    (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 160, ()) fun p =>
     Expr.load i64 (Arg.var p.fst) fun ld =>
     dfv (OpCode.cmp .ugt i64 .bool (by decide)) (Arg.var ld, Arg.imm 0, ()) fun cnd =>
     Expr.jnz (Arg.var cnd.fst)
       (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 160, ()) fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld2 =>
        dfv (OpCode.sub i64) (Arg.var ld2, Arg.imm 1, ()) fun tgt =>
        Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
          (Arg.var hp, Arg.var tgt.fst, ()) fun _ => Expr.jump J ())
       (Expr.jump J ()))
    (Expr.jump J ())

public theorem fin_cond_bt_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {e0 e : List (BitVec 64)} {R : Mem 64 → Prop} {confl : Val .bool}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} {J : Cont []}
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e) (hcl : h.cur_level.toNat ≤ h0.cur_level.toNat)
    (hm : finMem hp h vs e R m)
    (hJ : ∀ m', FinInv F0 F_cur hp h0 vs0 e0 e R m' → J () m') :
    wp Γ Q X (finCondBtExpr hp confl J) m := by
  dsimp only [finCondBtExpr, dfv, finMem] at hm ⊢
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine viv_rel_bt_call hBt _ r hm _ fun h' vs' m' r' hmin _ _ hm' => ?_
        sym =>
          fsteps_nogrp
          ftactic => exact ⟨h', vs', r', by omega, hm'⟩
    all_goals ftactic => exact ⟨h, vs, r, hcl, hm⟩

public abbrev finMarkBtRet1Expr (hp : Val i64) (cref : Val i32) (confl : Val .bool) :
    Expr Val Cont [i64] :=
  dfv (OpCode.add i64) (Arg.var hp, Arg.imm 1056, ()) fun p1 =>
  Expr.load i64 (Arg.var p1.fst) fun ld =>
  dfv (OpCode.add i64) (Arg.var ld, Arg.imm 1, ()) fun p2 =>
  dfv (OpCode.add i64) (Arg.var hp, Arg.imm 1056, ()) fun p3 =>
  Expr.store (Arg.var p2.fst) (Arg.var p3.fst)
    (Expr.call (as := [i64, i32]) (bs := []) "kissat_vivify_mark_garbage"
       (Arg.var hp, Arg.var cref, ()) fun _ =>
     Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
       Expr.ret (Arg.imm 1, ())) Blocks.nil) fun J20 =>
     finCondBtExpr hp confl J20.fst)

public theorem fin_mark_bt_ret1_wp {Γ : Env}
    (hMark : Γ.Has "kissat_vivify_mark_garbage" vivMarkGarbSpec)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {e0 e : List (BitVec 64)} {R : Mem 64 → Prop} {cref : Val i32}
    {confl : Val .bool} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hQ : FinQ F0 F_cur hp h0 vs0 e0 R Q)
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e) (hcl : h.cur_level.toNat ≤ h0.cur_level.toNat)
    (hcr0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hm : finMem hp h vs e R m) :
    wp Γ Q X (finMarkBtRet1Expr hp cref confl) m := by
  dsimp only [finMarkBtRet1Expr, dfv, finMem] at hm ⊢
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_v hm_v
      let hv := h.set_viv_cnt (h.viv_cnt + 1#64)
      have hcv : h.CfgEq hv := by cases h; rfl
      have rv := r.hdr hcv (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
        (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
        (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
        (by cases h; rfl)
      have hmv' : finMem hp hv vs e R m_v := by
        dsimp only [finMem]; rw [← ArrSet.congr_hdr hcv]; framecalc using hm_v
      refine viv_rel_markgarb_call hMark (Arg.var cref) rv (rv.refs_mem hcr0) hmv' _
        fun h1 vs1 m1 r1 hcl1 hm1 => ?_
      have hcl1' : h1.cur_level.toNat ≤ h0.cur_level.toNat := Nat.le_trans hcl1 hcl
      refine wp_join0 (FinInv F0 F_cur hp h0 vs0 e0 e R) ?_ ?_
      · intro _ m2 ⟨h2, vs2, r2, hcl2, hm2⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hQ 1#64 e h2 vs2 m2 r2 hcl2 (Or.inl rfl)
              (fun h => absurd h (by decide)) hm2
      · intro _ hJ20
        exact fin_cond_bt_wp hBt r1 hcl1' hm1 hJ20

/-! ## 3. Subsumption Promotion Loop -/

public abbrev finPromoLoopExpr (hp pArena pFlags sub_ref : Val i64) (ssz : Val i32)
    (Jexit : Cont []) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]]) (fun J45 => Blocks.cons (fun p46 =>
    dfv (OpCode.cmp .ult i32 .bool (by decide)) (Arg.var p46.fst, Arg.var ssz, ()) fun p47 =>
    Expr.jnz (Arg.var p47.fst)
      (dfv (OpCode.add i64) (Arg.var sub_ref, Arg.imm 3, ()) fun p48 =>
       dfv (OpCode.zext 32 64) (Arg.var p46.fst, ()) fun p49 =>
       dfv (OpCode.add i64) (Arg.var p48.fst, Arg.var p49.fst, ()) fun p50 =>
       dfv (OpCode.mul i64) (Arg.var p50.fst, Arg.imm 4, ()) fun p51 =>
       dfv (OpCode.add i64) (Arg.var pArena, Arg.var p51.fst, ()) fun p52 =>
       Expr.load i32 (Arg.var p52.fst) fun ld53 =>
       dfv (OpCode.lshr i32) (Arg.var ld53, Arg.imm 1, ()) fun p56 =>
       dfv (OpCode.zext 32 64) (Arg.var p56.fst, ()) fun p57 =>
       dfv (OpCode.mul i64) (Arg.var p57.fst, Arg.imm 4, ()) fun p58 =>
       dfv (OpCode.add i64) (Arg.var pFlags, Arg.var p58.fst, ()) fun p59 =>
       dfv (OpCode.lshr i32) (Arg.var ld53, Arg.imm 1, ()) fun p60 =>
       dfv (OpCode.zext 32 64) (Arg.var p60.fst, ()) fun p61 =>
       dfv (OpCode.mul i64) (Arg.var p61.fst, Arg.imm 4, ()) fun p62 =>
       dfv (OpCode.add i64) (Arg.var pFlags, Arg.var p62.fst, ()) fun p63 =>
       Expr.load i32 (Arg.var p63.fst) fun ld64 =>
       dfv (OpCode.or i32) (Arg.var ld64, Arg.imm 16, ()) fun p65 =>
       Expr.store (Arg.var p65.fst) (Arg.var p59.fst)
         (Expr.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
            (Arg.var hp, Arg.var ld53, ()) fun _ =>
          dfv (OpCode.add i32) (Arg.var p46.fst, Arg.imm 1, ()) fun p68 =>
          Expr.jump J45.fst (Arg.var p68.fst, ())))
      (Expr.jump Jexit ())) Blocks.nil) fun J45 =>
  Expr.jump J45.fst (Arg.imm 0, ())

public theorem fin_promo_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hMarkAdded : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {hp sref : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)}
    {R : Mem 64 → Prop} {ssz : Val i32} {Jexit : Cont []} {m : Mem 64}
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e)
    (hov : sref.toNat + 3 + ssz.toNat < 2 ^ 64)
    (hlits : ∀ k < ssz.toNat, sref.toNat + 3 + k < vs.arena.length ∧
      (vs.arena[sref.toNat + 3 + k]?.getD 0#32).toNat / 2 < vs.flags.length)
    (hm : finMem hp h vs e R m)
    (hJ : ∀ (vs' : ArrVals) (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 e0 h vs' e → finMem hp h vs' e R m' → Jexit () m') :
    wp Γ Q X (finPromoLoopExpr hp h0.arena h.flags sref ssz Jexit) m := by
  have har_ptr : h.arena = h0.arena := congrArg FullHdrCfg.arena r.cfg
  have hfl_len0 : vs.flags.length = h.max_vars.toNat := r.lens .flags (by decide)
  refine wp_loop_inv (ts := [i32])
    (fun (k, ()) mo => ∃ vs' : ArrVals, k.toNat ≤ ssz.toNat ∧
      vs'.arena = vs.arena ∧
      VivRel F0 F_cur hp h0 vs0 e0 h vs' e ∧
      finMem hp h vs' e R mo)
    (fun (k, ()) _ => ssz.toNat - k.toNat) (fun Js hJs => ?_) (fun Js a mo hinv hrec => ?_)
  · exact hJs (0#32, ()) m ⟨vs, Nat.zero_le _, rfl, r, hm⟩
  · obtain ⟨k, ⟨⟩⟩ := a
    obtain ⟨vs', hk, har_eq, r', hmo⟩ := hinv
    rw [Blocks.get_here]; dsimp only [dfv]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hc : k.toNat < ssz.toNat := by assumption
          obtain ⟨hidx, hvar⟩ := hlits k.toNat hc
          have hfl_len' : vs'.flags.length = h.max_vars.toNat := r'.lens .flags (by decide)
          have hidx_eq : (sref + 3#64 + k.setWidth 64).toNat = sref.toNat + 3 + k.toNat := by
            have : (k.setWidth 64).toNat = k.toNat := by
              simp only [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
            bv_omega
          have hidx' : (sref + 3#64 + k.setWidth 64).toNat < vs'.arena.length := by
            rw [har_eq]; omega
          have hv2 : (vs'.arena[sref.toNat + k.toNat + 3]'(by rw [har_eq]; omega)).toNat / 2 <
              vs'.flags.length := by
            rw [hfl_len', ← hfl_len0]
            have h1 := List.getElem?_eq_getElem (l := vs.arena) (i := sref.toNat + k.toNat + 3)
              (by omega)
            rw [show sref.toNat + 3 + k.toNat = sref.toNat + k.toNat + 3 by omega, h1,
              Option.getD_some] at hvar
            simpa only [har_eq] using hvar
          have hmo_v := fin_viewF (fin_viewA hmo)
          rw [har_ptr] at hmo_v
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m1 pk pk_h _ hm1
              subst pk_h
              let fl1 := vs'.flags.set
                ((vs'.arena[sref.toNat + k.toNat + 3]'(by rw [har_eq]; omega)).toNat / 2)
                (vs'.flags[
                  (vs'.arena[sref.toNat + k.toNat + 3]'(by rw [har_eq]; omega)).toNat / 2]'hv2 |||
                  16#32)
              have hm1' : finMem hp h { vs' with flags := fl1 } e R m1 := by
                rw [← har_ptr] at hm1
                exact fin_foldAF (by framecalc using hm1)
              have r1 := viv_rel_flags (fl := fl1) r' (List.length_set ..)
              refine viv_rel_mark_added_call hMarkAdded _ r1 hm1' _ fun fl2 gu2 m2 r2 hm2 => ?_
              sym =>
                fsteps_nogrp
                · ftactic => bv_omega
                · ftactic =>
                    exact ⟨{ vs' with flags := fl2, glue_used := gu2 }, by bv_omega,
                      har_eq, r2, hm2⟩
      · ftactic => exact hJ vs' mo r' hmo

/-! ## 4. Subsumption Branch: Glue Lowering & Irredundant Promotion -/

private theorem fin_hdr_get {ar : List (BitVec 32)} {s : Nat} (hs : s < ar.length) :
    arenaHdr ar s = ar[s]'hs := by
  unfold arenaHdr; rw [List.getElem?_eq_getElem hs, Option.getD_some]

private theorem fin_view {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e) (hm : finMem hp h vs e R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h0.arena vs.arena ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h0 finRestA vs ⋆ R)) m := by
  dsimp only [finMem] at hm
  rw [← ArrSet.congr_hdr r.cfg] at hm
  exact fin_viewA hm

private theorem fin_unview {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h0.arena vs.arena ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h0 finRestA vs ⋆ R)) m) :
    finMem hp h vs e R m := by
  have hf := fin_foldA hm
  rw [ArrSet.congr_hdr r.cfg] at hf
  exact hf

private theorem fin_back {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e)
    (hcl : h.cur_level.toNat ≤ h0.cur_level.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h0.arena vs.arena ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h0 finRestA vs ⋆ R)) m) :
    FinInv F0 F_cur hp h0 vs0 e0 e R m :=
  ⟨h, vs, r, hcl, fin_unview r hm⟩

private theorem fin_back_set {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} {sref : Nat} {v : BitVec 32} (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e)
    (hcl : h.cur_level.toNat ≤ h0.cur_level.toNat)
    (href : sref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (h19 : (v &&& 0x00080000#32) = (arenaHdr vs.arena sref &&& 0x00080000#32))
    (h23 : (v &&& 0x00800000#32) = (arenaHdr vs.arena sref &&& 0x00800000#32))
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h0.arena (vs.arena.set sref v) ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h0 finRestA vs ⋆ R)) m) :
    FinInv F0 F_cur hp h0 vs0 e0 e R m := by
  have hf := fin_foldA hm
  rw [ArrSet.congr_hdr r.cfg] at hf
  exact ⟨h, _, (viv_rel_arena_hdr r href h19 h23).1, hcl, hf⟩

public abbrev finSubGlueExpr (pArena sub_ref : Val i64) (hdr : Val i32) (is_red : Val .bool)
    (ld25 : Val i32) (J26 : Cont []) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
    Expr.jump J26 ()) Blocks.nil) fun J28 =>
  Expr.jnz (Arg.var is_red)
    (dfv (OpCode.and i32) (Arg.var ld25, Arg.imm 4194304, ()) fun p29 =>
     dfv (OpCode.cmp .ne i32 .bool (by decide)) (Arg.var p29.fst, Arg.imm 0, ()) fun p30 =>
     Expr.jnz (Arg.var p30.fst)
       (dfv (OpCode.and i32) (Arg.var hdr, Arg.imm 524287, ()) fun p31 =>
        dfv (OpCode.and i32) (Arg.var ld25, Arg.imm 524287, ()) fun p32 =>
        Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
          Expr.jump J28.fst ()) Blocks.nil) fun J33 =>
        dfv (OpCode.cmp .ult i32 .bool (by decide))
          (Arg.var p31.fst, Arg.var p32.fst, ()) fun p34 =>
        Expr.jnz (Arg.var p34.fst)
          (dfv (OpCode.mul i64) (Arg.var sub_ref, Arg.imm 4, ()) fun p35 =>
           dfv (OpCode.add i64) (Arg.var pArena, Arg.var p35.fst, ()) fun p36 =>
           dfv (OpCode.not i32) (Arg.imm 524287, ()) fun p37 =>
           dfv (OpCode.and i32) (Arg.var ld25, Arg.var p37.fst, ()) fun p38 =>
           dfv (OpCode.or i32) (Arg.var p38.fst, Arg.var p31.fst, ()) fun p39 =>
           Expr.store (Arg.var p39.fst) (Arg.var p36.fst) (Expr.jump J33.fst ()))
          (Expr.jump J33.fst ()))
       (Expr.jump J28.fst ()))
    (Expr.jump J28.fst ())

public theorem fin_sub_glue_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)}
    {R : Mem 64 → Prop} {sub_ref : Val i64} {hdr : Val i32} {is_red : Val .bool} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {J26 : Cont []}
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e) (hcl : h.cur_level.toNat ≤ h0.cur_level.toNat)
    (hsin : sub_ref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hsar : sub_ref.toNat < vs.arena.length)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h0.arena vs.arena ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h0 finRestA vs ⋆ R)) m)
    (hJ26 : ∀ m', FinInv F0 F_cur hp h0 vs0 e0 e R m' → J26 () m') :
    wp Γ Q X (finSubGlueExpr h0.arena sub_ref hdr is_red (vs.arena[sub_ref.toNat]'hsar) J26)
      m := by
  have hback : FinInv F0 F_cur hp h0 vs0 e0 e R m := fin_back r hcl hm
  have hget := fin_hdr_get hsar
  refine wp_join0 (FinInv F0 F_cur hp h0 vs0 e0 e R)
    (fun _ m' hinv => by rw [Blocks.get_here]; exact hJ26 m' hinv)
    (fun _ hJ28 => ?_)
  dsimp only [dfv]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join0 (FinInv F0 F_cur hp h0 vs0 e0 e R)
          (fun _ m' hinv => by rw [Blocks.get_here]; exact hJ28 m' hinv)
          (fun _ hJ33 => ?_)
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i pk pk_h _ hmn
              subst pk_h
              exact fin_back_set
                (v := vs.arena[sub_ref.toNat]'hsar &&& ~~~524287#32 ||| hdr &&& 524287#32) r hcl
                hsin
                (by rw [hget]; exact bv32_and_or_mask _ _ _ _ _ (by decide) (by decide))
                (by rw [hget]; exact bv32_and_or_mask _ _ _ _ _ (by decide) (by decide))
                (by framecalc using hmn)
          · ftactic => exact hback
    all_goals ftactic => exact hback

public abbrev finSubFlagsExpr (hp pArena sub_ref : Val i64) (J26 : Cont []) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
     dfv (OpCode.add i64) (Arg.var hp, Arg.imm 488, ()) fun p35 =>
     Expr.load i64 (Arg.var p35.fst) fun ld36 =>
     dfv (OpCode.add i64) (Arg.var ld36, Arg.imm 1, ()) fun p37 =>
     dfv (OpCode.add i64) (Arg.var hp, Arg.imm 488, ()) fun p38 =>
     Expr.store (Arg.var p37.fst) (Arg.var p38.fst)
       (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 800, ()) fun p39 =>
        Expr.load i64 (Arg.var p39.fst) fun ld40 =>
        dfv (OpCode.add i64) (Arg.var sub_ref, Arg.imm 2, ()) fun p41 =>
        dfv (OpCode.mul i64) (Arg.var p41.fst, Arg.imm 4, ()) fun p42 =>
        dfv (OpCode.add i64) (Arg.var pArena, Arg.var p42.fst, ()) fun p43 =>
        Expr.load i32 (Arg.var p43.fst) fun ld44 =>
        finPromoLoopExpr hp pArena ld40 sub_ref ld44 J26)) Blocks.nil) fun J34 =>
  dfv (OpCode.add i64) (Arg.var hp, Arg.imm 496, ()) fun p35 =>
  Expr.load i64 (Arg.var p35.fst) fun ld36 =>
  dfv (OpCode.cmp .ugt i64 .bool (by decide)) (Arg.var ld36, Arg.imm 0, ()) fun p37 =>
  Expr.jnz (Arg.var p37.fst)
    (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 496, ()) fun p38 =>
     Expr.load i64 (Arg.var p38.fst) fun ld39 =>
     dfv (OpCode.sub i64) (Arg.var ld39, Arg.imm 1, ()) fun p40 =>
     dfv (OpCode.add i64) (Arg.var hp, Arg.imm 496, ()) fun p41 =>
     Expr.store (Arg.var p40.fst) (Arg.var p41.fst) (Expr.jump J34.fst ()))
    (Expr.jump J34.fst ())

public theorem fin_sub_flags_wp {Γ : Env}
    (hMarkAdded : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {e0 e : List (BitVec 64)}
    {R : Mem 64 → Prop} {sub_ref : Val i64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {J26 : Cont []}
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e) (hcl : h.cur_level.toNat ≤ h0.cur_level.toNat)
    (hsin : sub_ref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hsng : arenaClauseGarb vs.arena sub_ref.toNat = false)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h0.arena vs.arena ⋆
      (array64 (hp - 2304#64) e ⋆ ArrSet h0 finRestA vs ⋆ R)) m)
    (hJ26 : ∀ m', FinInv F0 F_cur hp h0 vs0 e0 e R m' → J26 () m') :
    wp Γ Q X (finSubFlagsExpr hp h0.arena sub_ref J26) m := by
  have hdb : DenseHdrBounds h := r.bounds
  obtain ⟨hbd, hlits⟩ := viv_promo_lits r hsin hsng
  have hal_ar : vs.arena.length = h.arena_cap.toNat := r.lens .arena (by decide)
  have hmx := hdb.arena_cap_lt; unfold dimacsBound at hmx
  have hs2 : sub_ref.toNat + 2 < vs.arena.length := by omega
  refine wp_join0 (fun m34 => ∃ nr : BitVec 64,
      (Eq ((h.set_num_redundant nr).At hp) ⋆ array (t := i32) h0.arena vs.arena ⋆
        (array64 (hp - 2304#64) e ⋆ ArrSet h0 finRestA vs ⋆ R)) m34)
    (fun _ m34 ⟨nr, hm34⟩ => ?_) (fun _ hJ34 => ?_)
  · rw [Blocks.get_here]; dsimp only [dfv]
    clear hm
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i mm hmn
        let h3 := (h.set_num_redundant nr).set_num_irred (h.num_irred + 1#64)
        have hc3 : h.CfgEq h3 := by cases h; rfl
        have r3 := r.hdr hc3 (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
          (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
          (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
          (by cases h; rfl)
        have hfl3 : h3.flags = h.flags := by cases h; rfl
        have hsz_eq : (vs.arena[sub_ref.toNat + 2]'hs2).toNat =
            arenaClauseSize vs.arena sub_ref.toNat := by
          unfold arenaClauseSize; rw [List.getElem?_eq_getElem hs2, Option.getD_some]
        have hm3 : finMem hp h3 vs e R mm := by
          have hmn' : (Eq (h3.At hp) ⋆ array (t := i32) h0.arena vs.arena ⋆
              (array64 (hp - 2304#64) e ⋆ ArrSet h0 finRestA vs ⋆ R)) mm := by
            framecalc using hmn
          have hf := fin_foldA hmn'
          rw [ArrSet.congr_hdr (r.cfg.trans hc3)] at hf
          exact hf
        rw [← hfl3]
        refine fin_promo_loop_wp hMarkAdded r3 (by omega)
          (fun k hk => hlits k (hsz_eq ▸ hk)) hm3 fun vs' m' r' hm' => ?_
        exact hJ26 m' ⟨h3, vs', r', hcl, hm'⟩
  · dsimp only [dfv]
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨h.num_redundant - 1#64, by framecalc⟩
      · ftactic => exact ⟨h.num_redundant, hm⟩

public abbrev finSubBranchExpr (hp pArena sub_ref : Val i64) (cref hdr : Val i32)
    (is_red confl : Val .bool) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
    finMarkBtRet1Expr hp cref confl) Blocks.nil) fun J19 =>
  dfv (OpCode.add i64) (Arg.var hp, Arg.imm 48, ()) fun p20 =>
  Expr.load i64 (Arg.var p20.fst) fun ld21 =>
  dfv (OpCode.cmp .ult i64 .bool (by decide)) (Arg.var sub_ref, Arg.var ld21, ()) fun p22 =>
  Expr.jnz (Arg.var p22.fst)
    (dfv (OpCode.mul i64) (Arg.var sub_ref, Arg.imm 4, ()) fun p23 =>
     dfv (OpCode.add i64) (Arg.var pArena, Arg.var p23.fst, ()) fun p24 =>
     Expr.load i32 (Arg.var p24.fst) fun ld25 =>
     Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
       Expr.jump J19.fst ()) Blocks.nil) fun J26 =>
     Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
       finSubGlueExpr pArena sub_ref hdr is_red ld25 J26.fst) Blocks.nil) fun J27 =>
     Expr.jnz (Arg.var is_red)
       (Expr.jump J27.fst ())
       (dfv (OpCode.and i32) (Arg.var ld25, Arg.imm 4194304, ()) fun p28 =>
        dfv (OpCode.cmp .ne i32 .bool (by decide)) (Arg.var p28.fst, Arg.imm 0, ()) fun p29 =>
        Expr.jnz (Arg.var p29.fst)
          (dfv (OpCode.mul i64) (Arg.var sub_ref, Arg.imm 4, ()) fun p30 =>
           dfv (OpCode.add i64) (Arg.var pArena, Arg.var p30.fst, ()) fun p31 =>
           dfv (OpCode.not i32) (Arg.imm 4194304, ()) fun p32 =>
           dfv (OpCode.and i32) (Arg.var ld25, Arg.var p32.fst, ()) fun p33 =>
           Expr.store (Arg.var p33.fst) (Arg.var p31.fst)
             (finSubFlagsExpr hp pArena sub_ref J26.fst))
          (Expr.jump J27.fst ())))
    (Expr.jump J19.fst ())

public theorem fin_sub_branch_wp {Γ : Env}
    (hMark : Γ.Has "kissat_vivify_mark_garbage" vivMarkGarbSpec)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hMarkAdded : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h1 : FullHdr}
    {vs0 vs1 : ArrVals} {e0 e : List (BitVec 64)} {R : Mem 64 → Prop} {sub_ref : Val i64}
    {cref hdr : Val i32} {is_red confl : Val .bool} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hQ : FinQ F0 F_cur hp h0 vs0 e0 R Q)
    (r1 : VivRel F0 F_cur hp h0 vs0 e0 h1 vs1 e) (hcl1 : h1.cur_level.toNat ≤ h0.cur_level.toNat)
    (hcr0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hsub : sub_ref ≠ 0xFFFFFFFFFFFFFFFE#64 →
      sub_ref.toNat ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat ∧
      arenaClauseGarb vs1.arena sub_ref.toNat = false)
    (hm1 : finMem hp h1 vs1 e R m1) :
    wp Γ Q X (finSubBranchExpr hp h0.arena sub_ref cref hdr is_red confl) m1 := by
  have hdb : DenseHdrBounds h1 := r1.bounds
  have hal_ar : vs1.arena.length = h1.arena_cap.toNat := r1.lens .arena (by decide)
  have hmx := hdb.arena_cap_lt; unfold dimacsBound at hmx
  have hback : FinInv F0 F_cur hp h0 vs0 e0 e R m1 := ⟨h1, vs1, r1, hcl1, hm1⟩
  have hmc := fin_view r1 hm1
  clear hm1
  refine wp_join0 (FinInv F0 F_cur hp h0 vs0 e0 e R)
    (fun _ m' ⟨h', vs', r', hcl', hm'⟩ => by
      rw [Blocks.get_here]; exact fin_mark_bt_ret1_wp hMark hBt hQ r' hcl' hcr0 hm')
    (fun _ hJ19 => ?_)
  dsimp only [dfv]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt : sub_ref.toNat < h1.arena_len.toNat := by assumption
        have hne2 : sub_ref ≠ 0xFFFFFFFFFFFFFFFE#64 := by
          intro hs; subst hs; have := hdb.arena_len_le
          have hv : (0xFFFFFFFFFFFFFFFE#64 : BitVec 64).toNat = 2 ^ 64 - 2 := by decide
          omega
        obtain ⟨hsin, hsng⟩ := hsub hne2
        have hsar : sub_ref.toNat < vs1.arena.length := by have := hdb.arena_len_le; omega
        have hget := fin_hdr_get hsar
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join0 (FinInv F0 F_cur hp h0 vs0 e0 e R)
              (fun _ m' hinv => by rw [Blocks.get_here]; exact hJ19 m' hinv)
              (fun _ hJ26 => ?_)
            refine wp_join0 (fun m' => m' = m1)
              (fun _ m' hm' => by
                subst hm'; rw [Blocks.get_here]; exact fin_sub_glue_wp r1 hcl1 hsin hsar hmc hJ26)
              (fun _ hJ27 => ?_)
            sym =>
              fsteps_nogrp
              · ftactic => rfl
              · ftactic =>
                  rename_i pk pk_h _ hmn
                  subst pk_h
                  have hu := viv_rel_arena_hdr
                    (v := vs1.arena[sub_ref.toNat]'hsar &&& ~~~4194304#32) r1 hsin
                    (by rw [hget]; exact bv32_and_mask _ _ _ (by decide))
                    (by rw [hget]; exact bv32_and_mask _ _ _ (by decide))
                  have hsin2 : sub_ref.toNat ∈ arenaClauseRefs
                      (vs1.arena.set sub_ref.toNat (vs1.arena[sub_ref.toNat]'hsar &&&
                        ~~~4194304#32)) h1.arena_len.toNat := by
                    rw [hu.1.refs, ← r1.refs]; exact hsin
                  refine fin_sub_flags_wp hMarkAdded hu.1 hcl1 hsin2 ((hu.2 _ hsin).1.trans hsng)
                    ?_ hJ26
                  rw [fin_rest_set]; framecalc using hmn
              · ftactic => rfl
    · ftactic => exact hback

/-! ## 5. Shrinkability Scan (Read-Only) -/

private abbrev finShrinkArrs : List ArrayFieldTag := [.tmp_lits, .values, .mark, .reason]

private theorem fin_shrink_sub (h : FullHdr) (vs : ArrVals) :
    ArrSet h finShrinkArrs vs =
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i8) h.values vs.values ⋆
       array (t := i8) h.mark vs.mark ⋆ array (t := i32) h.reason vs.reason) := by
  simp only [finShrinkArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

public abbrev finShrinkableExpr (hp : Val i64) (nsz olen : Val i32) (has_ded confl : Val .bool)
    (Jout : Cont [.bool]) : Expr Val Cont [i64] :=
  Expr.jnz (Arg.var has_ded)
    (dfv (OpCode.cmp .ult i32 .bool (by decide)) (Arg.var olen, Arg.var nsz, ()) fun p15 =>
     Expr.jnz (Arg.var p15.fst)
       (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 136, ()) fun p16 =>
        Expr.load i64 (Arg.var p16.fst) fun ld =>
        dfv (OpCode.add i64) (Arg.var hp, Arg.imm 64, ()) fun p17 =>
        Expr.load i64 (Arg.var p17.fst) fun ld5 =>
        dfv (OpCode.add i64) (Arg.var hp, Arg.imm 72, ()) fun p18 =>
        Expr.load i64 (Arg.var p18.fst) fun ld6 =>
        dfv (OpCode.add i64) (Arg.var hp, Arg.imm 88, ()) fun p19 =>
        Expr.load i64 (Arg.var p19.fst) fun ld7 =>
        Expr.group (sig := [[.bool, i32, i32]]) (fun _ => Blocks.cons (fun p =>
          Expr.jump Jout (Arg.var p.fst, ())) Blocks.nil) fun Jbrk =>
        Expr.group (sig := [[i32, i32]]) (fun Jlp => Blocks.cons (fun p20 =>
          dfv (OpCode.cmp .ult i32 .bool (by decide))
            (Arg.var p20.snd.fst, Arg.var nsz, ()) fun p21 =>
          Expr.jnz (Arg.var p21.fst)
            (dfv (OpCode.zext 32 64) (Arg.var p20.snd.fst, ()) fun p22 =>
             dfv (OpCode.mul i64) (Arg.var p22.fst, Arg.imm 4, ()) fun p23 =>
             dfv (OpCode.add i64) (Arg.var ld, Arg.var p23.fst, ()) fun p24 =>
             Expr.load i32 (Arg.var p24.fst) fun sl =>
             dfv (OpCode.zext 32 64) (Arg.var sl, ()) fun p25 =>
             dfv (OpCode.add i64) (Arg.var ld5, Arg.var p25.fst, ()) fun p26 =>
             Expr.load i8 (Arg.var p26.fst) fun sv =>
             dfv (OpCode.trunc 32 8) (Arg.imm 0, ()) fun p27 =>
             dfv (OpCode.sext 8 32) (Arg.var sv, ()) fun p28 =>
             dfv (OpCode.sext 8 32) (Arg.var p27.fst, ()) fun p29 =>
             dfv (OpCode.cmp .eq i32 .bool (by decide))
               (Arg.var p28.fst, Arg.var p29.fst, ()) fun p30 =>
             Expr.jnz (Arg.var p30.fst)
               (Expr.jump Jbrk.fst (Arg.imm true, Arg.var p20.fst, Arg.var p20.snd.fst, ()))
               (Expr.group (sig := [[.bool, i32]]) (fun _ => Blocks.cons (fun p =>
                  dfv (OpCode.add i32) (Arg.var p20.snd.fst, Arg.imm 1, ()) fun p31 =>
                  Expr.jump Jlp.fst (Arg.var p.snd.fst, Arg.var p31.fst, ())) Blocks.nil) fun Jc =>
                dfv (OpCode.trunc 32 8) (Arg.imm 0, ()) fun p31 =>
                dfv (OpCode.sext 8 32) (Arg.var sv, ()) fun p32 =>
                dfv (OpCode.sext 8 32) (Arg.var p31.fst, ()) fun p33 =>
                dfv (OpCode.cmp .sgt i32 .bool (by decide))
                  (Arg.var p32.fst, Arg.var p33.fst, ()) fun p34 =>
                Expr.jnz (Arg.var p34.fst)
                  (Expr.jnz (Arg.var confl)
                     (Expr.jump Jbrk.fst
                       (Arg.imm true, Arg.var p20.fst, Arg.var p20.snd.fst, ()))
                     (dfv (OpCode.cmp .ugt i32 .bool (by decide))
                        (Arg.var p20.fst, Arg.imm 0, ()) fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (Expr.jump Jbrk.fst
                          (Arg.imm true, Arg.var p20.fst, Arg.var p20.snd.fst, ()))
                        (dfv (OpCode.add i32) (Arg.var p20.fst, Arg.imm 1, ()) fun p =>
                         Expr.jump Jc.fst (Arg.imm false, Arg.var p.fst, ()))))
                  (dfv (OpCode.lshr i32) (Arg.var sl, Arg.imm 1, ()) fun p =>
                   dfv (OpCode.zext 32 64) (Arg.var p.fst, ()) fun p35 =>
                   dfv (OpCode.add i64) (Arg.var ld6, Arg.var p35.fst, ()) fun p36 =>
                   Expr.load i8 (Arg.var p36.fst) fun mv =>
                   dfv (OpCode.trunc 32 8) (Arg.imm 0, ()) fun p37 =>
                   dfv (OpCode.zext 8 32) (Arg.var mv, ()) fun p38 =>
                   dfv (OpCode.zext 8 32) (Arg.var p37.fst, ()) fun p39 =>
                   dfv (OpCode.cmp .eq i32 .bool (by decide))
                     (Arg.var p38.fst, Arg.var p39.fst, ()) fun p40 =>
                   Expr.jnz (Arg.var p40.fst)
                     (Expr.jump Jbrk.fst
                       (Arg.imm true, Arg.var p20.fst, Arg.var p20.snd.fst, ()))
                     (dfv (OpCode.zext 32 64) (Arg.var p.fst, ()) fun p =>
                      dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
                      dfv (OpCode.add i64) (Arg.var ld7, Arg.var p.fst, ()) fun p =>
                      Expr.load i32 (Arg.var p.fst) fun rv =>
                      dfv (OpCode.cmp .ne i32 .bool (by decide))
                        (Arg.var rv, Arg.imm 4294967295, ()) fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (Expr.jump Jbrk.fst
                          (Arg.imm true, Arg.var p20.fst, Arg.var p20.snd.fst, ()))
                        (Expr.jump Jc.fst (Arg.imm false, Arg.var p20.fst, ()))))))
            (Expr.jump Jbrk.fst (Arg.imm false, Arg.var p20.fst, Arg.var p20.snd.fst, ())))
          Blocks.nil) fun Jlp =>
        Expr.jump Jlp.fst (Arg.imm 0, Arg.imm 0, ()))
       (Expr.jump Jout (Arg.imm false, ())))
    (Expr.jump Jout (Arg.imm false, ()))

public theorem fin_shrinkable_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h1 : FullHdr} {vs0 vs1 : ArrVals} {e0 e1 : List (BitVec 64)}
    {R : Mem 64 → Prop} {nsz olen : Val i32} {has_ded confl : Val .bool} {m1 : Mem 64}
    {Jout : Cont [.bool]}
    (r1 : VivRel F0 F_cur hp h0 vs0 e0 h1 vs1 e1)
    (hsz1 : nsz.toNat ≤ h1.max_vars.toNat)
    (htmp_lt : ∀ k < nsz.toNat, (vs1.tmp_lits[k]?.getD 0#32).toNat < 2 * h1.cur_vars.toNat)
    (hm1 : finMem hp h1 vs1 e1 R m1)
    (hJout : ∀ (shr : Bool), (shr = true → has_ded = true ∧ olen.toNat < nsz.toNat) →
      Jout (shr, ()) m1) :
    wp Γ Q X (finShrinkableExpr hp nsz olen has_ded confl Jout) m1 := by
  have hdb := r1.bounds
  have hmv := hdb.max_vars_lt; unfold dimacsBound at hmv
  have hcv := hdb.cur_vars_le
  have htl : vs1.tmp_lits.length = h1.max_vars.toNat := r1.lens .tmp_lits (by decide)
  have hvl : vs1.values.length = 2 * h1.max_vars.toNat := r1.lens .values (by decide)
  have hml : vs1.mark.length = h1.max_vars.toNat := r1.lens .mark (by decide)
  have hrl : vs1.reason.length = h1.max_vars.toNat := r1.lens .reason (by decide)
  have hm_c := viv_carve_x (sub := finShrinkArrs) (by decide) vivFullArrs_nodup (by decide) hm1
  rw [fin_shrink_sub] at hm_c
  clear hm1
  dsimp only [finShrinkableExpr, dfv]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hhd : has_ded = true := by assumption
        have hol : olen.toNat < nsz.toNat := by assumption
        refine wp_join_group (ts := [.bool, i32, i32]) (fun (_, _, _, ()) m' => m' = m1) ?_ ?_
        · intro _ (shr, _, _, ()) m' hm'
          subst m'; rw [Blocks.get_here]; exact hJout shr (fun _ => ⟨hhd, hol⟩)
        · intro _ hJbrk
          refine wp_loop_inv (ts := [i32, i32])
            (fun (_, si, ()) ml => si.toNat ≤ nsz.toNat ∧ ml = m1)
            (fun (_, si, ()) _ => nsz.toNat - si.toNat)
            (fun _ hLp => hLp (0#32, 0#32, ()) m1 ⟨Nat.zero_le _, rfl⟩)
            (fun _ (ci, si, ()) ml ⟨hsi_le, hml_eq⟩ hrec => ?_)
          subst ml
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hsi_lt : si.toNat < nsz.toNat := by assumption
                have hsi_t : si.toNat < vs1.tmp_lits.length := by omega
                have hsl_lt : (vs1.tmp_lits[si.toNat]'hsi_t).toNat < 2 * h1.cur_vars.toNat := by
                  have h := htmp_lt si.toNat hsi_lt
                  rwa [List.getElem?_eq_getElem hsi_t, Option.getD_some] at h
                have hsl_v : (vs1.tmp_lits[si.toNat]'hsi_t).toNat < vs1.values.length := by omega
                have hvar_m : (vs1.tmp_lits[si.toNat]'hsi_t).toNat / 2 < vs1.mark.length := by omega
                have hvar_r :
                    (vs1.tmp_lits[si.toNat]'hsi_t).toNat / 2 < vs1.reason.length := by omega
                sym =>
                  fsteps_nogrp
                  · ftactic => rfl
                  · ftactic =>
                      refine wp_join_group (ts := [.bool, i32]) (fun (_, _, ()) mc => mc = m1) ?_ ?_
                      · intro _ (_, ci', ()) mc hmc
                        subst mc; rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic => bv_omega
                          · ftactic => exact ⟨by bv_omega, rfl⟩
                      · intro _ hJc
                        sym =>
                          fsteps_nogrp
                          all_goals ftactic => rfl
            · ftactic => rfl
    · ftactic => intro h; cases h
    · ftactic => intro h; cases h

/-! ## 6. Non-Subsumption Branch: Commit, Delete, Instantiate, Re-establish -/

public abbrev finReestRetExpr (hp : Val i64) (cref : Val i32) (rv : Val i64) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
    Expr.ret (Arg.var rv, ())) Blocks.nil) fun J =>
  dfv (OpCode.cmp .eq i64 .bool (by decide)) (Arg.var rv, Arg.imm 1, ()) fun peq =>
  Expr.jnz (Arg.var peq.fst)
    (Expr.call (as := [i64, i32]) (bs := []) "kissat_vivify_reestablish"
       (Arg.var hp, Arg.var cref, ()) fun _ => Expr.jump J.fst ())
    (Expr.jump J.fst ())

public theorem fin_reest_ret_wp {Γ : Env}
    (hReest : Γ.Has "kissat_vivify_reestablish" vivReestablishSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {e0 e : List (BitVec 64)} {R : Mem 64 → Prop} {cref : Val i32}
    {rv : Val i64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hQ : FinQ F0 F_cur hp h0 vs0 e0 R Q)
    (r : VivRel F0 F_cur hp h0 vs0 e0 h vs e) (hcl : h.cur_level.toNat ≤ h0.cur_level.toNat)
    (hcr0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hr : rv = 1#64 ∨ rv = 2#64 ∨ rv = 20#64) (h20 : rv = 20#64 → F0.Unsat)
    (hm : finMem hp h vs e R m) :
    wp Γ Q X (finReestRetExpr hp cref rv) m := by
  refine wp_join0 (FinInv F0 F_cur hp h0 vs0 e0 e R)
    (fun _ m' ⟨h', vs', r', hcl', hm'⟩ => by
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        ftactic => exact hQ rv e h' vs' m' r' hcl' hr h20 hm')
    (fun _ hJ => ?_)
  dsimp only [dfv]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine viv_rel_reest_call hReest (Arg.var cref) r (r.refs_mem hcr0) hm _
          fun h' vs' m' r' hcl' hm' => ?_
        sym =>
          fsteps_nogrp
          ftactic => exact ⟨h', vs', r', Nat.le_trans hcl' hcl, hm'⟩
    · ftactic => exact ⟨h, vs, r, hcl, hm⟩

public abbrev finNonsubTailExpr (hp level_after : Val i64) (cref sz implied : Val i32)
    (confl : Val .bool) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
      Expr.call (as := [i64, i32]) (bs := []) "kissat_vivify_reestablish"
        (Arg.var hp, Arg.var cref, ()) fun _ => Expr.ret (Arg.imm 1, ())) Blocks.nil) fun J22 =>
    Expr.jnz (Arg.var confl)
      (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 160, ()) fun p18 =>
       Expr.load i64 (Arg.var p18.fst) fun ld5 =>
       dfv (OpCode.cmp .ugt i64 .bool (by decide)) (Arg.var ld5, Arg.imm 0, ()) fun p19 =>
       Expr.jnz (Arg.var p19.fst)
         (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 160, ()) fun p20 =>
          Expr.load i64 (Arg.var p20.fst) fun ld6 =>
          dfv (OpCode.cmp .eq i64 .bool (by decide))
            (Arg.var ld6, Arg.var level_after, ()) fun p21 =>
          Expr.jnz (Arg.var p21.fst)
            (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 160, ()) fun p22 =>
             Expr.load i64 (Arg.var p22.fst) fun ld =>
             dfv (OpCode.sub i64) (Arg.var ld, Arg.imm 1, ()) fun p23 =>
             Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
               (Arg.var hp, Arg.var p23.fst, ()) fun _ => Expr.jump J22.fst ())
            (Expr.jump J22.fst ()))
         (Expr.jump J22.fst ()))
      (Expr.jump J22.fst ())) Blocks.nil) fun J21 =>
  dfv (OpCode.cmp .eq i32 .bool (by decide)) (Arg.var implied, Arg.imm 4294967295, ()) fun p17 =>
  Expr.jnz (Arg.var p17.fst)
    (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 160, ()) fun p18 =>
     Expr.load i64 (Arg.var p18.fst) fun ld =>
     dfv (OpCode.zext 32 64) (Arg.var sz, ()) fun p19 =>
     dfv (OpCode.cmp .eq i64 .bool (by decide)) (Arg.var ld, Arg.var p19.fst, ()) fun p20 =>
     Expr.jnz (Arg.var p20.fst)
       (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 160, ()) fun p21 =>
        Expr.load i64 (Arg.var p21.fst) fun ld =>
        dfv (OpCode.cmp .ugt i64 .bool (by decide)) (Arg.var ld, Arg.imm 2, ()) fun p22 =>
        Expr.jnz (Arg.var p22.fst)
          (Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_vivify_instantiate"
             (Arg.var hp, Arg.var cref, Arg.var sz, ()) fun p23 =>
           dfv (OpCode.cmp .ne i64 .bool (by decide))
             (Arg.var p23.fst, Arg.imm 0, ()) fun p24 =>
           Expr.jnz (Arg.var p24.fst)
             (finReestRetExpr hp cref p23.fst)
             (Expr.jump J21.fst ()))
          (Expr.jump J21.fst ()))
       (Expr.jump J21.fst ()))
    (Expr.jump J21.fst ())

public theorem fin_tail_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hReest : Γ.Has "kissat_vivify_reestablish" vivReestablishSpec)
    (hInst : Γ.Has "kissat_vivify_instantiate" vivInstSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp level_after : BitVec 64} {h0 h1 : FullHdr}
    {vs0 vs1 : ArrVals} {e0 e1 : List (BitVec 64)} {R : Mem 64 → Prop}
    {cref sz implied : Val i32} {confl : Val .bool} {m1 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hQ : FinQ F0 F_cur hp h0 vs0 e0 R Q)
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (r1 : VivRel F0 F_cur hp h0 vs0 e0 h1 vs1 e1) (hcl1 : h1.cur_level.toNat ≤ h0.cur_level.toNat)
    (hoom1 : h1.oom = 0#64)
    (hcr0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hng1 : arenaClauseGarb vs1.arena cref.toNat = false)
    (hsize1 : sz.toNat ≤ arenaClauseSize vs1.arena cref.toNat)
    (hsz1 : sz.toNat ≤ h1.max_vars.toNat)
    (hnd_tmp : ((vs1.tmp_lits.take sz.toNat).map fun x => x.toNat / 2).Nodup)
    (htmp_sub : ∀ l ∈ (vs1.tmp_lits.take sz.toNat).map BitVec.toNat,
      l ∈ arenaClauseLits vs1.arena cref.toNat)
    (har_sub : ∀ l ∈ arenaClauseLits vs1.arena cref.toNat,
      l ∈ (vs1.tmp_lits.take sz.toNat).map BitVec.toNat ∨
      (vs1.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs1.level[l / 2]?.getD 0#32).toNat = 0))
    (hdec : implied = 0xFFFFFFFF#32 → h1.cur_level.toNat = sz.toNat →
      ∀ i < h1.trail_end.toNat,
        let p := (vs1.trail[i]?.getD 0#32).toNat
        0 < (vs1.level[p / 2]?.getD 0#32).toNat →
        (vs1.level[p / 2]?.getD 0#32).toNat < h1.cur_level.toNat →
        vs1.reason[p / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
        p ^^^ 1 ∈ arenaClauseLits vs1.arena cref.toNat)
    (hm1 : finMem hp h1 vs1 e1 R m1) :
    wp Γ Q X (finNonsubTailExpr hp level_after cref sz implied confl) m1 := by
  refine wp_join0 (fun m2 => ∃ e2, FinInv F0 F_cur hp h0 vs0 e0 e2 R m2)
    (fun _ m2 ⟨e2, h2, vs2, r2, hcl2, hm2⟩ => by
      rw [Blocks.get_here]
      refine wp_join0 (FinInv F0 F_cur hp h0 vs0 e0 e2 R)
        (fun _ m3 ⟨h3, vs3, r3, hcl3, hm3⟩ => by
          rw [Blocks.get_here]
          refine viv_rel_reest_call hReest (Arg.var cref) r3 (r3.refs_mem hcr0) hm3 _
            fun h4 vs4 m4 r4 hcl4 hm4 => ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hQ 1#64 e2 h4 vs4 m4 r4 (Nat.le_trans hcl4 hcl3) (Or.inl rfl)
                (fun h => absurd h (by decide)) hm4)
        (fun _ hJ22 => by
          dsimp only [dfv]
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine viv_rel_bt_call hBt _ r2 hm2 _ fun h3 vs3 m3 r3 hmin _ _ hm3 => ?_
                sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨h3, vs3, r3, by omega, hm3⟩
            all_goals ftactic => exact ⟨h2, vs2, r2, hcl2, hm2⟩))
    (fun _ hJ21 => ?_)
  dsimp only [dfv]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have himp : implied = 0xFFFFFFFF#32 := by assumption
        refine viv_rel_inst_call hInst hdw0 (Arg.var cref) (Arg.var sz) r1 hoom1 (r1.refs_mem hcr0)
          hng1 hsize1 hsz1 hnd_tmp htmp_sub har_sub (hdec himp) hm1 _
          fun ir e2 h2 vs2 m2 r2 hcl2 hir h20 hm2 => ?_
        have hcl2' : h2.cur_level.toNat ≤ h0.cur_level.toNat := Nat.le_trans hcl2 hcl1
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hne : ¬ir = 0#64 := by assumption
              have hir' : ir = 1#64 ∨ ir = 2#64 ∨ ir = 20#64 := by
                rcases hir with h | h
                · exact absurd h hne
                · exact h
              exact fin_reest_ret_wp hReest hQ r2 hcl2' hcr0 hir' h20 hm2
          · ftactic => exact ⟨e2, h2, vs2, r2, hcl2', hm2⟩
    all_goals ftactic => exact ⟨e1, h1, vs1, r1, hcl1, hm1⟩

public abbrev finNonsubBranchExpr (hp level_after : Val i64) (cref sz olen implied : Val i32)
    (has_ded used_red is_red confl : Val .bool) : Expr Val Cont [i64] :=
  Expr.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun p15 =>
    Expr.jnz (Arg.var p15.fst)
      (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p16 =>
         Expr.call (as := [i64, i32, i32, i32]) (bs := [i64]) "kissat_vivify_commit"
           (Arg.var hp, Arg.var cref, Arg.var olen, Arg.var p16.fst, ()) fun p17 =>
         finReestRetExpr hp cref p17.fst) Blocks.nil) fun J21 =>
       Expr.jnz (Arg.var confl)
         (Expr.jump J21.fst (Arg.imm 4294967295, ()))
         (Expr.jump J21.fst (Arg.var implied, ())))
      (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
         finNonsubTailExpr hp level_after cref sz implied confl) Blocks.nil) fun J20 =>
       Expr.jnz (Arg.var has_ded)
         (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
            finMarkBtRet1Expr hp cref confl) Blocks.nil) fun J21 =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
            Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
              Expr.jnz (Arg.var is_red)
                (Expr.jump J20.fst ())
                (Expr.jnz (Arg.var used_red) (Expr.jump J20.fst ()) (Expr.jump J21.fst ())))
              Blocks.nil) fun J23 =>
            Expr.jnz (Arg.var confl)
              (Expr.jump J23.fst ())
              (dfv (OpCode.cmp .ne i32 .bool (by decide))
                 (Arg.var implied, Arg.imm 4294967295, ()) fun p =>
               Expr.jnz (Arg.var p.fst) (Expr.jump J23.fst ()) (Expr.jump J20.fst ())))
            Blocks.nil) fun J22 =>
          dfv (OpCode.cmp .ne i32 .bool (by decide))
            (Arg.var implied, Arg.imm 4294967295, ()) fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.jnz (Arg.var is_red) (Expr.jump J21.fst ()) (Expr.jump J22.fst ()))
            (Expr.jump J22.fst ()))
         (Expr.jump J20.fst ()))) Blocks.nil) fun Jshr =>
  finShrinkableExpr hp sz olen has_ded confl Jshr.fst

public theorem fin_nonsub_branch_wp {Γ : Env}
    (hMark : Γ.Has "kissat_vivify_mark_garbage" vivMarkGarbSpec)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hCommit : Γ.Has "kissat_vivify_commit" vivCommitSpec)
    (hReest : Γ.Has "kissat_vivify_reestablish" vivReestablishSpec)
    (hInst : Γ.Has "kissat_vivify_instantiate" vivInstSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp level_after : BitVec 64} {h0 h1 : FullHdr}
    {vs0 vs1 : ArrVals} {e0 e1 : List (BitVec 64)} {R : Mem 64 → Prop}
    {cref sz olen implied : Val i32} {has_ded used_red is_red confl : Val .bool}
    {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hQ : FinQ F0 F_cur hp h0 vs0 e0 R Q)
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (r1 : VivRel F0 F_cur hp h0 vs0 e0 h1 vs1 e1) (hcl1 : h1.cur_level.toNat ≤ h0.cur_level.toNat)
    (hoom1 : h1.oom = 0#64)
    (hcr0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hng1 : arenaClauseGarb vs1.arena cref.toNat = false)
    (hsize1 : sz.toNat ≤ arenaClauseSize vs1.arena cref.toNat)
    (hsz1 : sz.toNat ≤ h1.max_vars.toNat)
    (htmp_lt : ∀ k < sz.toNat, (vs1.tmp_lits[k]?.getD 0#32).toNat < 2 * h1.cur_vars.toNat)
    (hnd_tmp : ((vs1.tmp_lits.take sz.toNat).map fun x => x.toNat / 2).Nodup)
    (htmp_sub : ∀ l ∈ (vs1.tmp_lits.take sz.toNat).map BitVec.toNat,
      l ∈ arenaClauseLits vs1.arena cref.toNat)
    (har_sub : ∀ l ∈ arenaClauseLits vs1.arena cref.toNat,
      l ∈ (vs1.tmp_lits.take sz.toNat).map BitVec.toNat ∨
      (vs1.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs1.level[l / 2]?.getD 0#32).toNat = 0))
    (hdec : implied = 0xFFFFFFFF#32 → h1.cur_level.toNat = sz.toNat →
      ∀ i < h1.trail_end.toNat,
        let p := (vs1.trail[i]?.getD 0#32).toNat
        0 < (vs1.level[p / 2]?.getD 0#32).toNat →
        (vs1.level[p / 2]?.getD 0#32).toNat < h1.cur_level.toNat →
        vs1.reason[p / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
        p ^^^ 1 ∈ arenaClauseLits vs1.arena cref.toNat)
    (hded : has_ded = true →
      olen.toNat ≤ h1.cur_vars.toNat ∧
      (∀ k < olen.toNat, (vs1.work_stk2[k]?.getD 0#32).toNat < 2 * h1.cur_vars.toNat) ∧
      ((vs1.work_stk2.take olen.toNat).map fun x => x.toNat / 2).Nodup ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((vs1.work_stk2.take olen.toNat).map BitVec.toNat)))
    (hm1 : finMem hp h1 vs1 e1 R m1) :
    wp Γ Q X (finNonsubBranchExpr hp level_after cref sz olen implied has_ded used_red is_red confl)
      m1 := by
  refine wp_join_group (ts := [.bool])
    (fun (shr, ()) m' => (shr = true → has_ded = true ∧ olen.toNat < sz.toNat) ∧ m' = m1)
    (fun _ (shr, ()) m' ⟨hshr, hm'⟩ => ?_)
    (fun _ hJshr => fin_shrinkable_wp r1 hsz1 htmp_lt hm1 fun shr hs =>
      hJshr (shr, ()) m1 ⟨hs, rfl⟩)
  subst m'
  rw [Blocks.get_here]; dsimp only
  sym =>
    fsteps_nogrp
    · ftactic =>
        obtain ⟨hhd, holen⟩ := hshr (by assumption)
        obtain ⟨hol, hws_lt, hws_nd, hws_ent⟩ := hded hhd
        have hcv1 := r1.bounds.cur_vars_le
        refine wp_join_group (ts := [i32]) (fun (_, ()) m' => m' = m1)
          (fun _ (imp_c, ()) m' hm' => ?_) (fun _ hJ21 => ?_)
        · subst m'; rw [Blocks.get_here]; dsimp only
          refine viv_rel_commit_call hCommit (Arg.var cref) (Arg.var olen) (Arg.var imp_c) r1
            hdw0 hoom1 (r1.refs_mem hcr0) hng1 (by show olen.toNat ≤ h1.max_vars.toNat; omega)
            (fun _ => ⟨hws_lt, hws_nd, hws_ent⟩) hm1 _
            fun cr e2 h2 vs2 m2 r2 hcl2 hcr h20 hm2 => ?_
          exact fin_reest_ret_wp hReest hQ r2 (Nat.le_trans hcl2 hcl1) hcr0 hcr h20 hm2
        · sym =>
            fsteps_nogrp
            all_goals ftactic => rfl
    · ftactic =>
        refine wp_join0 (fun m' => m' = m1)
          (fun _ m' hm' => by
            subst m'; rw [Blocks.get_here]
            exact fin_tail_wp hBt hReest hInst hQ hdw0 r1 hcl1 hoom1 hcr0 hng1 hsize1 hsz1
              hnd_tmp htmp_sub har_sub hdec hm1)
          (fun _ hJ20 => ?_)
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join0 (fun m' => m' = m1)
                (fun _ m' hm' => by
                  subst m'; rw [Blocks.get_here]
                  exact fin_mark_bt_ret1_wp hMark hBt hQ r1 hcl1 hcr0 hm1)
                (fun _ hJ21 => ?_)
              refine wp_join0 (fun m' => m' = m1)
                (fun _ m' hm' => by
                  subst m'; rw [Blocks.get_here]
                  refine wp_join0 (fun m' => m' = m1)
                    (fun _ m' hm' => by
                      subst m'; rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        all_goals ftactic => rfl)
                    (fun _ hJ23 => by
                      sym =>
                        fsteps_nogrp
                        all_goals ftactic => rfl))
                (fun _ hJ22 => by
                  sym =>
                    fsteps_nogrp
                    all_goals ftactic => rfl)
          · ftactic => rfl

/-! ## 7. Top-Level Proof -/

public theorem kissat_vivify_finish_wp (Γ : Env)
    (hDed : Γ.Has "kissat_vivify_deduce" vivDeduceSpec)
    (hMark : Γ.Has "kissat_vivify_mark_garbage" vivMarkGarbSpec)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hCommit : Γ.Has "kissat_vivify_commit" vivCommitSpec)
    (hReest : Γ.Has "kissat_vivify_reestablish" vivReestablishSpec)
    (hInst : Γ.Has "kissat_vivify_instantiate" vivInstSpec)
    (hMarkAdded : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec) :
    ∀ a m Q X, vivFinishSpec a m Q X → Func.wp Γ kissat_vivify_finish_body a m Q X := by
  rintro ⟨hp, cref, sz, confl, implied, all_done, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, ext, h, vs, R, hm6, hbd, hcap, hlen, hw, hfd, hnd, hdw, hlm, hmrk, hdm, hoom0,
      hsz, href, hng, hsize, hnd_tmp, htmp_sub, har_sub, hdec, hconfl, himp, hall, hm, hQ⟩
  have r0 : VivRel F0 F_cur hp h vs ext h vs ext :=
    VivRel.refl hm6 hbd hcap hlen hw hfd hnd hlm hmrk hdm
  have hQ' : FinQ F0 F_cur hp h vs ext R Q := fun rr e' h' vs' m' rel hcl' hr h20 hm' =>
    hQ rr e' h' vs' m' rel.cfg rel.m6 rel.m6_rel rel.bounds rel.lens rel.core rel.fdec rel.nodup
      rel.lm rel.mrk rel.dm rel.cv rel.prob rel.fuel hcl' rel.alen rel.tl rel.mcl rel.extl
      rel.dw rel.refs rel.rr rel.unowned rel.gu23 hr h20 hm'
  clear hQ
  have htmp_lt : ∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat := by
    intro k hk
    have htl : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
    have hmem : (vs.tmp_lits[k]?.getD 0#32).toNat ∈
        (vs.tmp_lits.take sz.toNat).map BitVec.toNat := by
      rw [List.mem_map]
      refine ⟨vs.tmp_lits[k]'(by omega), ?_, ?_⟩
      · rw [List.mem_iff_getElem]
        exact ⟨k, by rw [List.length_take]; omega, by simp⟩
      · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hw.arena.lits_lt cref.toNat href hng _ (htmp_sub _ hmem)
  unfold Func.wp kissat_vivify_finish_body
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i mm hmpre
      let hpre := (h.set_ant_sz 18446744073709551615#64).set_res_sz 0#64
      have hcpre : h.CfgEq hpre := by cases h; rfl
      have rpre := r0.hdr hcpre (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
        (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
        (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
        (by cases h; rfl)
      have hmp : finMem hp hpre vs ext R mm := by
        dsimp only [finMem]; rw [← ArrSet.congr_hdr hcpre]; framecalc using hmpre
      clear hmpre hm
      refine wp_join_group (ts := [i32, .bool])
        (fun (olen, has_ded, ()) m1 => ∃ (h1 : FullHdr) (vs1 : ArrVals),
          VivRel F0 F_cur hp h vs ext h1 vs1 ext ∧
          h1.cur_level = h.cur_level ∧ h1.trail_end = h.trail_end ∧ h1.oom = 0#64 ∧
          vs1.tmp_lits = vs.tmp_lits ∧ vs1.values = vs.values ∧ vs1.level = vs.level ∧
          vs1.reason = vs.reason ∧ vs1.trail = vs.trail ∧
          arenaClauseGarb vs1.arena cref.toNat = false ∧
          arenaClauseSize vs1.arena cref.toNat = arenaClauseSize vs.arena cref.toNat ∧
          arenaClauseLits vs1.arena cref.toNat = arenaClauseLits vs.arena cref.toNat ∧
          (h1.ant_sz ≠ 0xFFFFFFFFFFFFFFFF#64 → h1.ant_sz ≠ 0xFFFFFFFFFFFFFFFE#64 →
            h1.ant_sz.toNat ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat ∧
            arenaClauseGarb vs1.arena h1.ant_sz.toNat = false) ∧
          (has_ded = true → h1.ant_sz = 0xFFFFFFFFFFFFFFFF#64 →
            olen.toNat ≤ h1.cur_vars.toNat ∧
            (∀ k < olen.toNat, (vs1.work_stk2[k]?.getD 0#32).toNat < 2 * h1.cur_vars.toNat) ∧
            ((vs1.work_stk2.take olen.toNat).map fun x => x.toNat / 2).Nodup ∧
            (cnfOfClauses F_cur).EntailsClause
              (cnfClause ((vs1.work_stk2.take olen.toNat).map BitVec.toNat))) ∧
          finMem hp h1 vs1 ext R m1)
        (fun _ (olen, has_ded, ()) m1 hinv => ?_) (fun _ hJ4 => ?_)
      · obtain ⟨h1, vs1, r1, hcl1_eq, hte1_eq, hoom1, htmp1, hvl1, hll1, hrs1, htr1, hng1,
          hsize1_eq, hlits1, hasz1, hded1, hm1⟩ := hinv
        rw [Blocks.get_here]; dsimp only
        have hdb1 : DenseHdrBounds h1 := r1.bounds
        have hcr1 : cref.toNat ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat := r1.refs_mem href
        have hal1 : vs1.arena.length = h1.arena_cap.toNat := r1.lens .arena (by decide)
        have hcr_ar : cref.toNat < vs1.arena.length := by
          have := (r1.core.arena.refs_wf _ hcr1).1; have := hdb1.arena_len_le; omega
        have hmv1 : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars r1.cfg
        have hsz1 : sz.toNat ≤ h1.max_vars.toNat := by rw [hmv1]; exact hsz
        have hcl1 : h1.cur_level.toNat ≤ h.cur_level.toNat := by rw [hcl1_eq]; exact Nat.le_refl _
        have hmc := fin_view r1 hm1
        clear hm1
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hne1 : ¬h1.ant_sz = 18446744073709551615#64 := by assumption
              exact fin_sub_branch_wp hMark hBt hMarkAdded hQ' r1 hcl1 href (hasz1 hne1)
                (fin_unview r1 hmc)
          · ftactic =>
              have heq1 : h1.ant_sz = 18446744073709551615#64 := by assumption
              refine fin_nonsub_branch_wp hMark hBt hCommit hReest hInst hQ' hdw r1 hcl1 hoom1
                href hng1 (by rw [hsize1_eq]; exact hsize) hsz1
                (by rw [htmp1, r1.cv]; exact htmp_lt)
                (by rw [htmp1]; exact hnd_tmp)
                (by rw [htmp1, hlits1]; exact htmp_sub)
                (by rw [htmp1, hlits1, hvl1, hll1]; exact har_sub)
                (by rw [hcl1_eq, hte1_eq, htr1, hll1, hrs1, hlits1]; exact hdec)
                (fun hd => hded1 hd heq1) (fin_unview r1 hmc)
      · refine wp_join0 (fun mj => (confl = true ∨ implied ≠ 0xFFFFFFFF#32 ∨ all_done = true) ∧
            mj = mm) (fun _ mj ⟨hdisj, hmj⟩ => ?_) (fun _ hJ5 => ?_)
        · subst mj; rw [Blocks.get_here]; dsimp only
          refine wp_join_group (ts := [i32])
            (fun (imp, ()) mk =>
              (imp = 0xFFFFFFFF#32 →
                VivConflictOk F_cur hpre vs ∨
                hpre.confl_type = 0#64 ∧
                  ∀ l ∈ arenaClauseLits vs.arena cref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8) ∧
              (imp ≠ 0xFFFFFFFF#32 → imp.toNat < 2 * h.cur_vars.toNat ∧
                vs.values[imp.toNat]?.getD 0#8 = 1#8) ∧ mk = mm)
            (fun _ (imp, ()) mk ⟨hcf, himp', hmk⟩ => ?_) (fun _ hJ6 => ?_)
          · subst mk; rw [Blocks.get_here]; dsimp only
            refine viv_rel_ded_call hDed (Arg.var cref) (Arg.var sz) (Arg.var imp) rpre
              (rpre.refs_mem href) hng hsz htmp_lt hcf himp' hmp _
              fun olen asz' rsz' ar' mclr' ws1' ws2' mrk' lm' m1 r1 hasz hpres hent hwit hm1 => ?_
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ⟨_, _, r1, (by cases h; rfl), (by cases h; rfl), (by cases h; exact hoom0),
                  rfl, rfl, rfl, rfl, rfl, (hpres.2 _ href).1.trans hng,
                  (hpres.2 _ href).2.1, (hpres.2 _ href).2.2.1, hasz,
                  fun hd ha => hent ha (by simpa using hd), hm1⟩
          · sym =>
              fsteps_nogrp
              · ftactic =>
                  have hc : confl = true := by assumption
                  exact ⟨fun _ => Or.inl (hconfl hc), fun hne => absurd rfl hne, rfl⟩
              · ftactic =>
                  have hc : confl = false := by assumption
                  refine ⟨fun hi => ?_, himp hc, rfl⟩
                  rcases hdisj with h1 | h1 | h1
                  · rw [hc] at h1; cases h1
                  · exact absurd hi h1
                  · exact Or.inr (hall hc hi h1)
        · sym =>
            fsteps_nogrp
            · ftactic =>
                have hc : confl = true := by assumption
                exact ⟨Or.inl hc, rfl⟩
            · ftactic =>
                have hc : ¬implied = 4294967295#32 := by assumption
                exact ⟨Or.inr (Or.inl hc), rfl⟩
            · ftactic =>
                have hc : all_done = true := by assumption
                exact ⟨Or.inr (Or.inr hc), rfl⟩
            · ftactic =>
                exact ⟨_, _, rpre, (by cases h; rfl), (by cases h; rfl),
                  (by cases h; exact hoom0), rfl, rfl, rfl, rfl, rfl, hng, rfl, rfl,
                  fun hne => absurd rfl hne, fun hf => absurd hf (by decide), hmp⟩

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
