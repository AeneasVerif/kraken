/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_variable
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_add_cone
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_simulate
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_apply_core
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_backbone_units
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_equivalence_classes
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_save_core_to_top
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.DriverHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-! # FrameCalc WP Proof for `kissat_sweep_variable` -/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat LeanQbe.T LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

/-! ## 1. Pure C0 AST Shorthands -/

private noncomputable def swVarTmkClearAst (nv : Val i32) (ws1 tmk : Val i64)
    (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p =>
    swC32 .ult (Arg.var p.1) (Arg.var nv) fun p1 => Expr.jnz (Arg.var p1.1)
      (swOff4 (Arg.var ws1) (Arg.var p.1) fun p2 => Expr.load i32 (Arg.var p2.1) fun ld =>
        swOff4 (Arg.var tmk) (Arg.var ld) fun p3 => Expr.store (t := i32) (Arg.imm 0)
          (Arg.var p3.1) (swA32 (Arg.var p.1) (Arg.imm 1) fun p4 =>
            Expr.jump Js.1 (Arg.var p4.1, ()))) cont) Blocks.nil)
    (fun Js => Expr.jump Js.1 (Arg.imm 0, ()))

private noncomputable def swVarInconsRet20Ast (hp : Val i64) : Expr Val Cont [i64] :=
  swA64 (Arg.var hp) (Arg.imm 1024) fun p =>
    Expr.store (t := i64) (Arg.imm 1) (Arg.var p.1) (Expr.ret (Arg.imm 20, ()))

private noncomputable def swVarAfterClassesShell (hp cr : Val i64)
    (kRet20 : Expr Val Cont [i64])
    (kCheckProp : Cont [] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  swC64 .eq (Arg.var cr) (Arg.imm 20) fun p1 => Expr.jnz (Arg.var p1.1)
    kRet20
    (swA64 (Arg.var hp) (Arg.imm 1024) fun p2 => Expr.load i64 (Arg.var p2.1) fun ld =>
      swC64 .ne (Arg.var ld) (Arg.imm 0) fun p3 => Expr.jnz (Arg.var p3.1)
        kRet20
        (Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _ =>
          Expr.group (sig := [[i64]]) (fun _Je => Blocks.cons (fun pr =>
            Expr.ret (Arg.var pr.1, ())) Blocks.nil) fun Je =>
          swA64 (Arg.var hp) (Arg.imm 1024) fun p => Expr.load i64 (Arg.var p.1) fun ld =>
          swC64 .ne (Arg.var ld) (Arg.imm 0) fun p => Expr.jnz (Arg.var p.1)
            (Expr.jump Je.1 (Arg.imm 20, ())) (Expr.jump Je.1 (Arg.imm 1, ()))) Blocks.nil)
          fun Js =>
            swA64 (Arg.var hp) (Arg.imm 152) fun p4 => Expr.load i64 (Arg.var p4.1) fun lpr =>
            swA64 (Arg.var hp) (Arg.imm 144) fun p5 => Expr.load i64 (Arg.var p5.1) fun lte =>
            swC64 .ult (Arg.var lpr) (Arg.var lte) fun p6 => Expr.jnz (Arg.var p6.1)
              (kCheckProp Js.1)
              (Expr.jump Js.1 ())))

private noncomputable def swVarAfterClassesAst (hp ws1 tmk cr : Val i64) (nv : Val i32) :
    Expr Val Cont [i64] :=
  swVarTmkClearAst nv ws1 tmk
    (swVarAfterClassesShell hp cr (Expr.ret (Arg.imm 20, ())) fun Js =>
        Expr.call (as := [i64]) (bs := [.bool]) "kissat_dense_propagate"
          (Arg.var hp, ()) fun ok => Expr.jnz (Arg.var ok.1)
            (Expr.jump Js ()) (Expr.ret (Arg.imm 20, ())))

private noncomputable def swVarAfterUnitsAst (hp tick_lim ws1 tmk : Val i64) (rbit nv : Val i32) :
    Expr Val Cont [i64] :=
  Expr.call (as := [i64, i32, i32, i64]) (bs := [i64]) "kissat_sweep_backbone_units"
    (Arg.var hp, Arg.var nv, Arg.var rbit, Arg.var tick_lim, ()) fun ur =>
  swC64 .eq (Arg.var ur.1) (Arg.imm 0xFFFFFFFFFFFFFFFF#64) fun p26 => Expr.jnz (Arg.var p26.1)
    (swVarTmkClearAst nv ws1 tmk (Expr.ret (Arg.imm 20, ())))
    (swL (OpCode.trunc 64 32) (Arg.var ur.1, ()) fun p27 =>
      Expr.call (as := [i64, i32, i32, i64]) (bs := [i64]) "kissat_sweep_equivalence_classes"
        (Arg.var hp, Arg.var nv, Arg.var p27.1, Arg.var tick_lim, ()) fun cr =>
      swVarAfterClassesAst hp ws1 tmk cr.1 nv)

private noncomputable def swVarSimUnsatLoadShell (k_ptr : Val i64)
    (kSave : Val i32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  swLoad32 (Arg.var k_ptr) (Arg.imm 14) fun acap => kSave acap

private noncomputable def swVarSimUnsatAst (hp ws1 tmk k_ptr : Val i64) (nv : Val i32) :
    Expr Val Cont [i64] :=
  swVarSimUnsatLoadShell k_ptr fun acap =>
  Expr.call (as := [i64, i32]) (bs := [i32]) "kitten_save_core_to_top"
    (Arg.var hp, Arg.var acap, ()) fun ccnt =>
  swS32 (Arg.var acap) (Arg.var ccnt.1) fun start_off =>
  Expr.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_sweep_apply_core"
    (Arg.var hp, Arg.var start_off.1, Arg.var ccnt.1, ()) fun _ok =>
  swVarTmkClearAst nv ws1 tmk (swVarInconsRet20Ast hp)

private noncomputable def swVarAfterConeShell (k_ptr : Val i64) (nv nc : Val i32)
    (kIncons kEmpty kCallSim : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  swLoad32 (Arg.var k_ptr) (Arg.imm 6) fun ld3 =>
  swC32 .ne (Arg.var ld3) (Arg.imm 0) fun p19 => Expr.jnz (Arg.var p19.1)
    kIncons
    (Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _ => kEmpty) Blocks.nil) fun Js =>
      swC32 .eq (Arg.var nv) (Arg.imm 0) fun p20 => Expr.jnz (Arg.var p20.1) (Expr.jump Js.1 ())
        (swC32 .eq (Arg.var nc) (Arg.imm 0) fun p21 => Expr.jnz (Arg.var p21.1) (Expr.jump Js.1 ())
          kCallSim))

private noncomputable def swVarAfterSimShell (rbit : Val i32)
    (kUnsat kZero kUnits : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  swC32 .eq (Arg.var rbit) (Arg.imm 0xFFFFFFFF#32) fun p23 =>
    Expr.jnz (Arg.var p23.1) kUnsat
      (swC32 .eq (Arg.var rbit) (Arg.imm 0) fun p24 =>
        Expr.jnz (Arg.var p24.1) kZero kUnits)

private noncomputable def swVarAfterConeAst (hp tick_lim ws1 tmk k_ptr : Val i64)
    (nv nc : Val i32) : Expr Val Cont [i64] :=
  swVarAfterConeShell k_ptr nv nc
    (swVarTmkClearAst nv ws1 tmk (swVarInconsRet20Ast hp))
    (swVarTmkClearAst nv ws1 tmk (Expr.ret (Arg.imm 1, ())))
    (Expr.call (as := [i64, i32, i64]) (bs := [i32]) "kissat_sweep_simulate"
      (Arg.var hp, Arg.var nv, Arg.var tick_lim, ()) fun rbit =>
      swVarAfterSimShell rbit.1
        (swVarSimUnsatAst hp ws1 tmk k_ptr nv)
        (swVarTmkClearAst nv ws1 tmk (Expr.ret (Arg.imm 1, ())))
        (swVarAfterUnitsAst hp tick_lim ws1 tmk rbit.1 nv))

private noncomputable def swVarProlShell (hp : Val i64) (_root_v : Val i32)
    (kAfterMaxV : Val i32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  swA64 (Arg.var hp) (Arg.imm 928) fun p => Expr.load i64 (Arg.var p.1) fun ld =>
  Expr.call (as := [i64]) (bs := [i64]) "kitten_max_vars" (Arg.var ld, ()) fun pmv =>
  swL (OpCode.trunc 64 32) (Arg.var pmv.1, ()) fun mv =>
  swC32 .eq (Arg.var mv.1) (Arg.imm 0) fun p1 => Expr.jnz (Arg.var p1.1)
    (Expr.ret (Arg.imm 1, ())) (kAfterMaxV mv.1)

private noncomputable def swVarTicksShell (hp : Val i64) (root_v mv : Val i32)
    (kCallFind : Val i64 → Val i64 → Val i32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  swA64 (Arg.var hp) (Arg.imm 920) fun p5 => Expr.load i64 (Arg.var p5.1) fun lsb =>
  swShl32 (Arg.var mv) (Arg.imm 1) fun p6 =>
  swA32 (Arg.imm 1280) (Arg.var p6.1) fun p7 =>
  swOff4 (Arg.var lsb) (Arg.var p7.1) fun pkptr =>
  swOff4 (Arg.var pkptr.1) (Arg.imm 11) fun pticks =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var pticks.1)
    (swA64 (Arg.var hp) (Arg.imm 816) fun p2 => Expr.load i64 (Arg.var p2.1) fun lrp =>
      swShl32 (Arg.var root_v) (Arg.imm 1) fun p3 =>
      kCallFind pkptr.1 lrp p3.1)

private noncomputable def swVarCheckFindShell (root_v r0 : Val i32)
    (kCallCone : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  swShl32 (Arg.var root_v) (Arg.imm 1) fun p5 =>
  swC32 .ne (Arg.var r0) (Arg.var p5.1) fun p6 => Expr.jnz (Arg.var p6.1)
    (Expr.ret (Arg.imm 1, ())) kCallCone

private noncomputable def swVarUnpackShell (hp pk : Val i64)
    (kAfterCone : Val i64 → Val i64 → Val i32 → Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  swN64 (Arg.var pk) (Arg.imm 0xFFFF#64) fun p8 =>
  swL (OpCode.trunc 64 32) (Arg.var p8.1, ()) fun p9 =>
  swSext32 (Arg.imm 16) fun p10 =>
  swL (OpCode.lshr i64) (Arg.var pk, Arg.var p10.1, ()) fun p11 =>
  swL (OpCode.trunc 64 32) (Arg.var p11.1, ()) fun p12 =>
  swA64 (Arg.var hp) (Arg.imm 848) fun p13 => Expr.load i64 (Arg.var p13.1) fun ld =>
  swA64 (Arg.var hp) (Arg.imm 864) fun p14 => Expr.load i64 (Arg.var p14.1) fun ld1 =>
  kAfterCone ld ld1 p9.1 p12.1

private noncomputable def swVarTopAst (hp : Val i64) (root_v : Val i32)
    (tick_lim : Val i64) : Expr Val Cont [i64] :=
  swVarProlShell hp root_v fun mv =>
    swVarTicksShell hp root_v mv fun pkptr lrp rl =>
      Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_congruence_find"
        (Arg.var lrp, Arg.var rl, ()) fun p4 =>
      swVarCheckFindShell root_v p4.1
        (Expr.call (as := [i64, i32]) (bs := [i64]) "kissat_sweep_add_cone"
          (Arg.var hp, Arg.var root_v, ()) fun pk =>
          swVarUnpackShell hp pk.1 fun ld ld1 nv nc =>
            swVarAfterConeAst hp tick_lim ld ld1 pkptr nv nc)

set_option maxRecDepth 8192 in
private theorem swVarTopAst_eq (hp : Val i64) (root_v : Val i32) (tick_lim : Val i64) :
    swVarTopAst hp root_v tick_lim =
      kissat_sweep_variable_body Val Cont (hp, root_v, tick_lim, ()) :=
  rfl

attribute [irreducible] swVarTmkClearAst swVarInconsRet20Ast swVarAfterClassesShell
  swVarAfterClassesAst swVarAfterUnitsAst swVarSimUnsatLoadShell swVarSimUnsatAst
  swVarAfterConeShell swVarAfterSimShell swVarAfterConeAst swVarProlShell
  swVarTicksShell swVarCheckFindShell swVarUnpackShell swVarTopAst

private theorem wp_expr_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {e₁ e₂ : Expr Val Cont rs} (he : e₁ = e₂) (h : wp Γ Q X e₁ m) : wp Γ Q X e₂ m :=
  he ▸ h

/-! ## 2. Pure State & Postcondition Helpers -/

private theorem sweepApplyCoreArrs_sub_sweepVar : sweepApplyCoreArrs ⊆ sweepVarArrs := by decide
private theorem densePropArrs_sub_sweepVar : densePropArrs ⊆ sweepVarArrs := by decide

private abbrev VarGuPres (gu₀ gu : List (BitVec 32)) : Prop :=
  ∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 →
    i ≠ 24 → i ≠ 25 → i ≠ swpGuHwm → i ≠ swpGuImported → gu[i]? = gu₀[i]?

private abbrev VarPost (F0 : CNF Nat) (F_cur : List (List Nat)) (h₀ : FullHdr) (hp : BitVec 64)
    (vs₀ : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    SweepDenseFrame h₀ h' → h'.cur_vars = h₀.cur_vars → h'.fuel.toNat ≤ h₀.fuel.toNat →
    SweepKittenHdr h' hp → SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepVarArrs vs' →
    (∀ a : ArrayFieldTag, a ∉ sweepVarArrs → vs' a = vs₀ a) →
    arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs₀.arena h₀.arena_len.toNat →
    SweepTmkZero h'.cur_vars.toNat vs'.tarjan_mark →
    CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
    VarGuPres vs₀.glue_used vs'.glue_used →
    KittenHwmClean (kittenLayoutOfCap h'.scratch_cap.toNat) (vs'.glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf) →
    (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
    (Eq (h'.At hp) ⋆ ArrSet h' sweepVarArrs vs' ⋆ R) m' → Q (r, ()) m'

private theorem kittenHwmClean_of_slab_eq21_drop25 {L : KittenLayout} {hw : BitVec 32}
    {E : KittenSub} {s1 s2 : List (BitVec 32)}
    (h21 : s1[21]? = s2[21]?) (hd : ∀ k, 25 ≤ k → s1.drop k = s2.drop k)
    (hhwm : KittenHwmClean L hw (KittenState.ofSlabAt E s2)) :
    KittenHwmClean L hw (KittenState.ofSlabAt E s1) := by
  have hge25 : 25 ≤ E.oLvl ∧ 25 ≤ E.oRsn ∧ 25 ≤ E.oFlags ∧ 25 ≤ E.oVals ∧ 25 ≤ E.oWHead ∧
      25 ≤ E.oWTail := by
    dsimp only [KittenSub.oWTail, KittenSub.oClSz, KittenSub.oClOff, KittenSub.oWLink,
      KittenSub.oWHead, KittenSub.oVals, KittenSub.oFlags, KittenSub.oRsn, KittenSub.oLvl]
    omega
  dsimp only [KittenHwmClean, KittenState.ofSlabAt] at hhwm ⊢
  rw [h21, hd _ hge25.1, hd _ hge25.2.1, hd _ hge25.2.2.1, hd _ hge25.2.2.2.1,
    hd _ hge25.2.2.2.2.1, hd _ hge25.2.2.2.2.2]
  exact hhwm

private theorem kittenHwmClean_set_ticks {L : KittenLayout} {hw : BitVec 32}
    {scr : List (BitVec 32)} (hL : L.Valid) (hlen : scr.length = L.scrLen)
    (hhwm : KittenHwmClean L hw (kittenStateOfScratch L scr)) (v : BitVec 32) :
    KittenHwmClean L hw (kittenStateOfScratch L (scr.set (L.k6Base + 11) v)) := by
  have hkb := hL.2.2.1
  have hdrop : (scr.set (L.k6Base + 11) v).drop L.k6Base = (scr.drop L.k6Base).set 11 v := by
    apply List.ext_getElem?; intro j; rw [List.getElem?_drop]
    by_cases hj : j = 11
    · subst hj
      have h1 : L.k6Base + 11 < scr.length := by
        rw [hlen]; unfold KittenLayout.scrLen KittenLayout.k6Fixed; omega
      have h2 : 11 < (scr.drop L.k6Base).length := by
        rw [List.length_drop, hlen]; unfold KittenLayout.scrLen KittenLayout.k6Fixed; omega
      rw [List.getElem?_set_self h1, List.getElem?_set_self h2]
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (Ne.symm hj), List.getElem?_drop]
  let E := kittenSubOfSlab L (scr.drop L.k6Base)
  have hsub : kittenSubOfSlab L ((scr.set (L.k6Base + 11) v).drop L.k6Base) = E := by
    unfold kittenSubOfSlab; rw [hdrop, List.getElem?_set_ne (by decide)]; rfl
  have hdrop_k : ∀ k, 25 ≤ k → ((scr.drop L.k6Base).set 11 v).drop k = (scr.drop L.k6Base).drop k :=
    fun k hk => List.ext_getElem? fun j => by
      rw [List.getElem?_drop, List.getElem?_drop]
      exact List.getElem?_set_ne (by omega : 11 ≠ k + j)
  unfold kittenStateOfScratch KittenState.ofSlab at hhwm ⊢
  rw [hsub, hdrop]
  exact kittenHwmClean_of_slab_eq21_drop25 (List.getElem?_set_ne (by decide)) hdrop_k hhwm

private theorem sweepVar_carve_scr (h : FullHdr) (vs : ArrVals) : ArrSet h sweepVarArrs vs =
    (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h (sweepVarArrs.erase .scratch_buf) vs) := by
  simpa only [arrset_simp] using ArrSet.extract (h := h) (as := sweepVarArrs) (vs := vs)
    (a := .scratch_buf) (by decide)

private theorem sweepVar_set_scr_mem {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
      ArrSet h (sweepVarArrs.erase .scratch_buf) vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs (vs.set .scratch_buf scr') ⋆ R) m := by
  have hnot : ArrayFieldTag.scratch_buf ∉ sweepVarArrs.erase .scratch_buf := by decide
  have hrest : ArrSet h (sweepVarArrs.erase .scratch_buf) vs =
      ArrSet h (sweepVarArrs.erase .scratch_buf) (vs.set .scratch_buf scr') :=
    ArrSet.congr_vals fun a ha =>
      (@ArrVals.get_set_ne vs .scratch_buf a (fun he => hnot (he ▸ ha)) scr').symm
  rw [hrest] at hm
  rw [sweepVar_carve_scr h (vs.set .scratch_buf scr'),
    show (vs.set .scratch_buf scr').scratch_buf = scr' from rfl]
  framecalc

private theorem sweepVar_carve_repr (h : FullHdr) (vs : ArrVals) : ArrSet h sweepVarArrs vs =
    (array (t := i32) h.repr vs.repr ⋆ ArrSet h (sweepVarArrs.erase .repr) vs) := by
  simpa only [arrset_simp] using ArrSet.extract (h := h) (as := sweepVarArrs) (vs := vs)
    (a := .repr) (by decide)

private theorem sweepVar_set_repr_mem {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {rp' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.repr rp' ⋆
      ArrSet h (sweepVarArrs.erase .repr) vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs (vs.set .repr rp') ⋆ R) m := by
  have hnot : ArrayFieldTag.repr ∉ sweepVarArrs.erase .repr := by decide
  have hrest : ArrSet h (sweepVarArrs.erase .repr) vs =
      ArrSet h (sweepVarArrs.erase .repr) (vs.set .repr rp') :=
    ArrSet.congr_vals fun a ha =>
      (@ArrVals.get_set_ne vs .repr a (fun he => hnot (he ▸ ha)) rp').symm
  rw [hrest] at hm
  rw [sweepVar_carve_repr h (vs.set .repr rp'), show (vs.set .repr rp').repr = rp' from rfl]
  framecalc

private theorem sweepVar_carve2 (h : FullHdr) (vs : ArrVals) : ArrSet h sweepVarArrs vs =
    (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
      ArrSet h ((sweepVarArrs.erase .work_stk1).erase .tarjan_mark) vs) := by
  rw [ArrSet.extract (a := .work_stk1) (by decide),
    ArrSet.extract (a := .tarjan_mark) (by decide)]
  dsimp only [arrAtom]
  refine funext fun m => propext
    ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem sweepVar_set_tmk_mem {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {tmk' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h.tarjan_mark tmk' ⋆
      ArrSet h ((sweepVarArrs.erase .work_stk1).erase .tarjan_mark) vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs (vs.set .tarjan_mark tmk') ⋆ R) m := by
  have hnot : ArrayFieldTag.tarjan_mark ∉ (sweepVarArrs.erase .work_stk1).erase .tarjan_mark := by
    decide
  have hrest : ArrSet h ((sweepVarArrs.erase .work_stk1).erase .tarjan_mark) vs =
      ArrSet h ((sweepVarArrs.erase .work_stk1).erase .tarjan_mark) (vs.set .tarjan_mark tmk') :=
    ArrSet.congr_vals fun a ha =>
      (@ArrVals.get_set_ne vs .tarjan_mark a (fun he => hnot (he ▸ ha)) tmk').symm
  rw [hrest] at hm
  rw [sweepVar_carve2 h (vs.set .tarjan_mark tmk'),
    show (vs.set .tarjan_mark tmk').work_stk1 = vs.work_stk1 from rfl,
    show (vs.set .tarjan_mark tmk').tarjan_mark = tmk' from rfl]
  framecalc

private theorem var_merge_eq {h h' : FullHdr} {hp : BitVec 64} {sub : List ArrayFieldTag}
    {vs vs_sub : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ sweepVarArrs) (hnd : sub.Nodup) (hcfg : h.CfgEq h')
    (hout : ∀ a, a ∉ sub → vs_sub a = vs a)
    (hm : (Eq (h'.At hp) ⋆ ArrSet h' sub vs_sub ⋆
      ArrSet h (sweepVarArrs.filter (· ∉ sub)) vs ⋆ R) m) :
    (Eq (h'.At hp) ⋆ ArrSet h' sweepVarArrs vs_sub ⋆ R) m := by
  obtain ⟨hm', _, _⟩ := arrSet_merge_call hsub sweepVarArrs_nodup hnd hcfg hm
  have hvs : (ArrVals.ofFn fun a => if a ∈ sub then vs_sub a else vs a) = vs_sub :=
    ArrVals.ext fun a => by
      rw [ArrVals.get_ofFn]; by_cases hmem : a ∈ sub
      · simp [hmem]
      · simp [hmem, hout a hmem]
  rwa [hvs] at hm'

private theorem var_tmk_clear_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {h : FullHdr}
    {nv : BitVec 32} {ws1 tmk : List (BitVec 32)} {R' : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont [i64]} (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound) (hws_len : ws1.length = 2 * h.max_vars.toNat)
    (htmk_len : tmk.length = 2 * h.max_vars.toNat) (hnv_mx : nv.toNat ≤ h.cur_vars.toNat)
    (hcone : ∀ i < nv.toNat, (ws1[i]?.getD 0#32).toNat < h.cur_vars.toNat)
    (htmk_sub : ∀ u < h.cur_vars.toNat, tmk[u]?.getD 0#32 ≠ 0#32 →
      ∃ k < nv.toNat, (ws1[k]?.getD 0#32).toNat = u)
    (hm : (array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.tarjan_mark tmk ⋆ R') m)
    (hcont : ∀ tmk' m', tmk'.length = 2 * h.max_vars.toNat → SweepTmkZero h.cur_vars.toNat tmk' →
      (array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.tarjan_mark tmk' ⋆ R') m' →
      wp Γ Q X cont m') :
    wp Γ Q X (swVarTmkClearAst nv h.work_stk1 h.tarjan_mark cont) m := by
  unfold swVarTmkClearAst
  let St := BitVec 32 × List (BitVec 32)
  refine wp_while_record_mem (ts := [i32]) (fun st : St => (st.1, ()))
    (fun st => nv.toNat - st.1.toNat) (fun (i, tc) mi => i.toNat ≤ nv.toNat ∧
      tc.length = 2 * h.max_vars.toNat ∧ (∀ u < h.cur_vars.toNat, tc[u]?.getD 0#32 ≠ 0#32 →
        ∃ k, i.toNat ≤ k ∧ k < nv.toNat ∧ (ws1[k]?.getD 0#32).toNat = u) ∧
      (array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.tarjan_mark tc ⋆ R') mi) ?_ ?_
  · intro _ hJl
    sym => (fstep; ftactic => exact hJl (0#32, tmk) m ⟨Nat.zero_le _, htmk_len,
      fun u hu hne => let ⟨k, hk, hwk⟩ := htmk_sub u hu hne; ⟨k, Nat.zero_le _, hk, hwk⟩, hm⟩)
  · rintro Jl ⟨i, tc⟩ mi ⟨hi_le, ht_len, ht_inv, hmi⟩ hJl
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i.toNat < nv.toNat := by assumption
          have hmx := hmv_lt; unfold dimacsBound at hmx
          have hi_bd : i.toNat < ws1.length := by rw [hws_len]; omega
          have hv_cv : ws1[i.toNat].toNat < h.cur_vars.toNat := by
            have h1 := hcone i.toNat hi_lt
            rwa [List.getElem?_eq_getElem hi_bd, Option.getD_some] at h1
          have hv_bd : ws1[i.toNat].toNat < tc.length := by rw [ht_len]; omega
          have hi1 : (i + 1 : BitVec 32).toNat = i.toNat + 1 := by
            change (i + 1#32).toNat = _; rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1
              from rfl, Nat.mod_eq_of_lt (by omega)]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hJl (i + 1, tc.set ws1[i.toNat].toNat 0#32) _
                (by dsimp only; rw [hi1]; omega)
                ⟨by omega, List.length_set.trans ht_len, fun u hu hne => ?_, ?_⟩
              · by_cases huv : u = ws1[i.toNat].toNat
                · subst huv
                  rw [List.getElem?_set_self hv_bd, Option.getD_some] at hne; contradiction
                · rw [List.getElem?_set_ne (Ne.symm huv)] at hne
                  obtain ⟨k, hk1, hk2, hwk⟩ := ht_inv u hu hne
                  have hkne : k ≠ i.toNat := by
                    rintro rfl; rw [List.getElem?_eq_getElem hi_bd, Option.getD_some] at hwk
                    exact huv hwk.symm
                  exact ⟨k, by rw [hi1]; omega, hk2, hwk⟩
              · framecalc
      · ftactic =>
          refine hcont tc mi ht_len (fun u hu => Classical.byContradiction fun hne => ?_) hmi
          obtain ⟨k, hk1, hk2, _⟩ := ht_inv u hu hne; omega

private theorem var_arr_tmk_clear_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv : BitVec 32} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont [i64]} (hb : SweepHdrBounds h) (hlens : ArrLensOk h sweepVarArrs vs)
    (hcv : h.cur_vars = h₀.cur_vars) (hnv_mx : nv.toNat ≤ h.cur_vars.toNat)
    (hcone : ∀ i < nv.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat)
    (htmk_sub : ∀ u < h₀.cur_vars.toNat, vs.tarjan_mark[u]?.getD 0#32 ≠ 0#32 →
      ∃ k < nv.toNat, (vs.work_stk1[k]?.getD 0#32).toNat = u)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs vs ⋆ R) m)
    (hcont : ∀ tmk' m', tmk'.length = 2 * h.max_vars.toNat →
      SweepTmkZero h.cur_vars.toNat tmk' →
      (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs (vs.set .tarjan_mark tmk') ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (swVarTmkClearAst nv h.work_stk1 h.tarjan_mark cont) m := by
  rw [sweepVar_carve2 h vs] at hm
  have hws_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlens .work_stk1 (by decide)
  have htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat := hlens .tarjan_mark (by decide)
  have hm_c : (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆ (Eq (h.At hp) ⋆
        ArrSet h ((sweepVarArrs.erase .work_stk1).erase .tarjan_mark) vs ⋆ R)) m := by framecalc
  exact var_tmk_clear_wp hb.dense.cur_vars_le hb.dense.max_vars_lt hws_len htmk_len hnv_mx hcone
    (hcv ▸ htmk_sub) hm_c fun tmk' m' ht_len ht_z hm' =>
    hcont tmk' m' ht_len ht_z (sweepVar_set_tmk_mem (sep_cast hm' (by ac_rfl)))

private theorem var_set_tmk_q {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    {tmk' : List (BitVec 32)} {r : BitVec 64} (hQ : VarPost F0 F_cur h₀ hp vs₀ R Q)
    (hfr : SweepDenseFrame h₀ h) (hcv : h.cur_vars = h₀.cur_vars)
    (hfuel : h.fuel.toNat ≤ h₀.fuel.toNat) (hkh : SweepKittenHdr h hp)
    (hd : SweepDenseInvW F0 F_cur h vs) (hlens : ArrLensOk h sweepVarArrs vs)
    (hout : ∀ a, a ∉ sweepVarArrs → vs a = vs₀ a)
    (hrefs : arenaClauseRefs vs.arena h.arena_len.toNat =
      arenaClauseRefs vs₀.arena h₀.arena_len.toNat)
    (hrep : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hgu : VarGuPres vs₀.glue_used vs.glue_used)
    (hhwm : KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat)
      (vs.glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf))
    (ht_len : tmk'.length = 2 * h.max_vars.toNat) (ht_z : SweepTmkZero h.cur_vars.toNat tmk')
    (hr : r = 1#64 ∨ r = 20#64) (huns : r = 20#64 → F0.Unsat)
    (hm' : (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs (vs.set .tarjan_mark tmk') ⋆ R) m') :
    Q (r, ()) m' := by
  have hd' : SweepDenseInvW F0 F_cur h (vs.set .tarjan_mark tmk') := sweepDenseInvW_congr hd rfl
    rfl rfl rfl hd.cur_level_zero rfl hd.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl
    rfl rfl fun l hl => by
      rw [show (vs.set .tarjan_mark tmk').lit_mark = vs.lit_mark from
        @ArrVals.get_set_ne vs .tarjan_mark .lit_mark (by decide) tmk']
      exact hd.lit_marks_clear l hl
  exact hQ r h (vs.set .tarjan_mark tmk') m' hfr hcv hfuel hkh hd'
    (arrLensOk_set hlens .tarjan_mark tmk' ht_len)
    (fun a ha => by
      rw [show (vs.set .tarjan_mark tmk').get a = vs a from
        @ArrVals.get_set_ne vs .tarjan_mark a (fun he => ha (by subst he; decide)) tmk']
      exact hout a ha)
    (by rw [show (vs.set .tarjan_mark tmk').arena = vs.arena from
          @ArrVals.get_set_ne vs .tarjan_mark .arena (by decide) tmk']; exact hrefs)
    ht_z
    (by rw [show (vs.set .tarjan_mark tmk').repr = vs.repr from
          @ArrVals.get_set_ne vs .tarjan_mark .repr (by decide) tmk']; exact hrep)
    (fun i hi h0 h1 h2 h3 h4 h5 h24 h25 hhw him => by
      rw [show (vs.set .tarjan_mark tmk').glue_used = vs.glue_used from
        @ArrVals.get_set_ne vs .tarjan_mark .glue_used (by decide) tmk']
      exact hgu i hi h0 h1 h2 h3 h4 h5 h24 h25 hhw him)
    (by rw [show (vs.set .tarjan_mark tmk').glue_used = vs.glue_used from
          @ArrVals.get_set_ne vs .tarjan_mark .glue_used (by decide) tmk',
        show (vs.set .tarjan_mark tmk').scratch_buf = vs.scratch_buf from
          @ArrVals.get_set_ne vs .tarjan_mark .scratch_buf (by decide) tmk']
        exact hhwm)
    hr huns hm'

private theorem var_incons_ret20_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h₀ hE : FullHdr} {hp : BitVec 64} {nv : BitVec 32}
    {vs₀ vsE : ArrVals} {R : Mem 64 → Prop} {mE : Mem 64}
    (hQ : VarPost F0 F_cur h₀ hp vs₀ R Q) (hdE : SweepDenseInvW F0 F_cur hE vsE)
    (hfrE : SweepDenseFrame h₀ hE) (hcvE : hE.cur_vars = h₀.cur_vars)
    (hfuelE : hE.fuel.toNat ≤ h₀.fuel.toNat) (hkhE : SweepKittenHdr hE hp)
    (hlensE : ArrLensOk hE sweepVarArrs vsE)
    (houtE : ∀ a, a ∉ sweepVarArrs → vsE a = vs₀ a)
    (hrefsE : arenaClauseRefs vsE.arena hE.arena_len.toNat =
      arenaClauseRefs vs₀.arena h₀.arena_len.toNat)
    (hrepE : CongReprInv F_cur (2 * hE.cur_vars.toNat) vsE.repr)
    (hguE : VarGuPres vs₀.glue_used vsE.glue_used)
    (hhwmE : KittenHwmClean (kittenLayoutOfCap hE.scratch_cap.toNat)
      (vsE.glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap hE.scratch_cap.toNat) vsE.scratch_buf))
    (htmkE : ∀ u < h₀.cur_vars.toNat, vsE.tarjan_mark[u]?.getD 0#32 ≠ 0#32 →
      ∃ k < nv.toNat, (vsE.work_stk1[k]?.getD 0#32).toNat = u)
    (hconeE : ∀ i < nv.toNat, (vsE.work_stk1[i]?.getD 0#32).toNat < hE.cur_vars.toNat)
    (hnvE : nv.toNat ≤ hE.cur_vars.toNat) (hcur : (cnfOfClauses F_cur).Unsat)
    (hmE : (Eq (hE.At hp) ⋆ ArrSet hE sweepVarArrs vsE ⋆ R) mE) :
    wp Γ Q X (swVarTmkClearAst nv hE.work_stk1 hE.tarjan_mark (swVarInconsRet20Ast hp)) mE :=
  var_arr_tmk_clear_wp hkhE.toBounds hlensE hcvE hnvE hconeE htmkE hmE
    fun tmk' m' ht_len ht_z hm' => by
      unfold swVarInconsRet20Ast
      sym =>
        fsteps_nogrp
        ftactic =>
          refine var_set_tmk_q hQ
            (hfrE.trans (sweepDenseFrame_set_inconsistent hdE.cur_level_zero 1#64))
            hcvE hfuelE (sweepKittenHdr_set_inconsistent hkhE 1#64)
            (sweepDenseInvW_congr hdE rfl rfl rfl rfl hdE.cur_level_zero rfl (fun _ => hcur)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl fun l hl => hdE.lit_marks_clear l hl)
            (arrLensOk_congr_hdr rfl hlensE) houtE hrefsE hrepE hguE hhwmE ht_len ht_z
            (Or.inr rfl) (fun _ => hdE.witness.ext_sound.2 hcur) ?_
          rw [show ArrSet (hE.set_inconsistent 1#64) sweepVarArrs (vsE.set .tarjan_mark tmk') =
              ArrSet hE sweepVarArrs (vsE.set .tarjan_mark tmk') from ArrSet.congr_hdr rfl]
          framecalc

/-! ## 3. Continuation Helper Proofs (`AfterClasses`, `AfterUnits`, `SimUnsat`, `AfterCone`) -/

private theorem var_after_classes_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64} {nv : BitVec 32}
    {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (cr : BitVec 64)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hQ : VarPost F0 F_cur h₀ hp vs₀ R Q) (hb : SweepHdrBounds h) (hkh : SweepKittenHdr h hp)
    (hd : SweepDenseInvW F0 F_cur h vs) (hlens : ArrLensOk h sweepVarArrs vs)
    (hfr : SweepDenseFrame h₀ h) (hcv : h.cur_vars = h₀.cur_vars)
    (hfuel : h.fuel.toNat ≤ h₀.fuel.toNat)
    (hout : ∀ a : ArrayFieldTag, a ∉ sweepVarArrs → vs a = vs₀ a)
    (hrefs : arenaClauseRefs vs.arena h.arena_len.toNat =
      arenaClauseRefs vs₀.arena h₀.arena_len.toNat)
    (hrep : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hgu : VarGuPres vs₀.glue_used vs.glue_used)
    (hhwm : KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat)
      (vs.glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf))
    (hcr_disj : cr = 1#64 ∨ cr = 20#64)
    (hcr1 : cr = 1#64 → h.inconsistent = 0#64)
    (hcr20 : cr = 20#64 → F0.Unsat ∧ h.inconsistent ≠ 0#64)
    (hnv_mx : nv.toNat ≤ h.cur_vars.toNat)
    (hcone : ∀ i < nv.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat)
    (htmk_sub : ∀ u < h₀.cur_vars.toNat, vs.tarjan_mark[u]?.getD 0#32 ≠ 0#32 →
      ∃ k < nv.toNat, (vs.work_stk1[k]?.getD 0#32).toNat = u)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs vs ⋆ R) m) :
    wp Γ Q X (swVarAfterClassesAst hp h.work_stk1 h.tarjan_mark cr nv) m := by
  unfold swVarAfterClassesAst
  refine var_arr_tmk_clear_wp hb hlens hcv hnv_mx hcone htmk_sub hm
    fun tmk' m1 ht_len ht_z hm1 => ?_
  unfold swVarAfterClassesShell
  let vs1 := vs.set .tarjan_mark tmk'
  have hlens1 : ArrLensOk h sweepVarArrs vs1 := arrLensOk_set hlens .tarjan_mark tmk' ht_len
  have hd1 : SweepDenseInvW F0 F_cur h vs1 := sweepDenseInvW_congr hd rfl rfl rfl rfl
    hd.cur_level_zero rfl hd.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
    fun l hl => by
      rw [show vs1.lit_mark = vs.lit_mark from
        @ArrVals.get_set_ne vs .tarjan_mark .lit_mark (by decide) tmk']
      exact hd.lit_marks_clear l hl
  have hout1 : ∀ a, a ∉ sweepVarArrs → vs1 a = vs₀ a := fun a ha => by
    rw [show vs1.get a = vs a from
      @ArrVals.get_set_ne vs .tarjan_mark a (fun he => ha (by subst he; decide)) tmk']
    exact hout a ha
  have hrefs1 : arenaClauseRefs vs1.arena h.arena_len.toNat =
      arenaClauseRefs vs₀.arena h₀.arena_len.toNat := by
    rw [show vs1.arena = vs.arena from
      @ArrVals.get_set_ne vs .tarjan_mark .arena (by decide) tmk']
    exact hrefs
  rcases hcr_disj with rfl | rfl
  · have hinc0 := hcr1 rfl
    sym =>
      fsteps_nogrp; ftactic =>
        refine wp_join0 (fun mE => ∃ hE vsE, SweepDenseFrame h₀ hE ∧
            hE.cur_vars = h₀.cur_vars ∧ hE.fuel.toNat ≤ h₀.fuel.toNat ∧ SweepKittenHdr hE hp ∧
            SweepDenseInvW F0 F_cur hE vsE ∧ ArrLensOk hE sweepVarArrs vsE ∧
            (∀ a, a ∉ sweepVarArrs → vsE a = vs₀ a) ∧
            arenaClauseRefs vsE.arena hE.arena_len.toNat =
              arenaClauseRefs vs₀.arena h₀.arena_len.toNat ∧
            SweepTmkZero hE.cur_vars.toNat vsE.tarjan_mark ∧
            CongReprInv F_cur (2 * hE.cur_vars.toNat) vsE.repr ∧
            VarGuPres vs₀.glue_used vsE.glue_used ∧
            KittenHwmClean (kittenLayoutOfCap hE.scratch_cap.toNat)
              (vsE.glue_used[swpGuHwm]?.getD 0#32) (kittenStateOfScratch
                (kittenLayoutOfCap hE.scratch_cap.toNat) vsE.scratch_buf) ∧
            (Eq (hE.At hp) ⋆ ArrSet hE sweepVarArrs vsE ⋆ R) mE) ?_ ?_
        · intro _Js mE ⟨hE, vsE, hfrE, hcvE, hfuelE, hkhE, hdE, hlensE, houtE, hrefsE, htmkE,
              hrepE, hguE, hhwmE, hmE⟩
          rw [Blocks.get_here]
          refine wp_join_state1 (t := i64) (fun x => x) (fun r' m' =>
            (r' = 1#64 ∨ r' = 20#64) ∧ (r' = 20#64 → hE.inconsistent ≠ 0#64) ∧ m' = mE) ?_ ?_
          · intro _Je r' m' ⟨hr', hinc', rfl⟩; rw [Blocks.get_here]
            sym =>
              fstep
              ftactic =>
                rcases hr' with rfl | rfl
                · exact hQ 1#64 hE vsE _ hfrE hcvE hfuelE hkhE hdE hlensE houtE hrefsE htmkE
                    hrepE hguE hhwmE (Or.inl rfl) (fun h => by cases h) hmE
                · exact hQ 20#64 hE vsE _ hfrE hcvE hfuelE hkhE hdE hlensE houtE hrefsE htmkE
                    hrepE hguE hhwmE (Or.inr rfl)
                    (fun _ => sweepDenseInvW_unsat_of_inconsistent hdE (hinc' rfl)) hmE
          · intro _Je _hJe
            sym =>
              fsteps_nogrp
              · ftactic => exact ⟨Or.inr rfl, fun _ => by assumption, rfl⟩
              · ftactic => exact ⟨Or.inl rfl, fun h => absurd h (by decide), rfl⟩
        · intro _Js hJs
          sym =>
            fsteps_nogrp
            · ftactic =>
                rw [ArrSet.carve densePropArrs densePropArrs_sub_sweepVar sweepVarArrs_nodup
                  densePropArrs_nodup] at hm1
                apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDenseProp
                refine ⟨h, F0, F_cur, vs1, _, hb.dense,
                  arrLensOk_subset densePropArrs_sub_sweepVar hlens1,
                  hd1.witness.toLevel0 hd1.cur_level_zero, hd1.arena_nodup, hd1.dense_nz,
                  by framecalc, fun ok h' vs_s m' hfr' hb' hlen' hl0' hnd' _ _ hok0 hm' => ?_⟩
                let vs' := ArrVals.ofFn fun a => if a ∈ densePropArrs then vs_s a else vs1 a
                obtain ⟨hm'', h_in, h_out⟩ := arrSet_merge_call densePropArrs_sub_sweepVar
                  sweepVarArrs_nodup densePropArrs_nodup hfr'.hdr.cfg (vs_sub := vs_s) (R := R)
                  (m := m') (by framecalc)
                have hcfg : h.CfgEq h' := hfr'.hdr.cfg
                have hcv' : h'.cur_vars = h.cur_vars := hfr'.hdr.cur_vars
                have hmv' : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
                have hsc' : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
                have hva : vs'.values = vs_s.values := h_in .values (by decide)
                have har : vs'.arena = vs_s.arena := h_in .arena (by decide)
                have hwv : vs'.watch_vec = vs_s.watch_vec := h_in .watch_vec (by decide)
                have hws : vs'.watch_stk = vs_s.watch_stk := h_in .watch_stk (by decide)
                have htr : vs'.trail = vs_s.trail := h_in .trail (by decide)
                have hlv : vs'.level = vs_s.level := h_in .level (by decide)
                have htp : vs'.trail_pos = vs_s.trail_pos := h_in .trail_pos (by decide)
                have hrs : vs'.reason = vs_s.reason := h_in .reason (by decide)
                have hd' : SweepDenseInvW F0 F_cur h' vs' := sweepDenseInvW_of_denseProp
                  { hl0' with
                    arena := har ▸ hl0'.arena, watches := har ▸ hwv ▸ hws ▸ hl0'.watches
                    trail_lits_lt := htr ▸ hl0'.trail_lits_lt
                    trail_vars_nodup := htr ▸ hl0'.trail_vars_nodup
                    vals_domain := hva ▸ hl0'.vals_domain
                    vals_neg_iff := hva ▸ hl0'.vals_neg_iff
                    trail_vals_true := hva ▸ htr ▸ hl0'.trail_vals_true
                    vals_lvl_zero := hva ▸ hlv ▸ hl0'.vals_lvl_zero
                    vals_level0_sound := hva ▸ hl0'.vals_level0_sound
                    trail_pos_inv := htp ▸ htr ▸ hl0'.trail_pos_inv
                    vals_level0_rsn_none := hva ▸ hrs ▸ hl0'.vals_level0_rsn_none
                    srch_ok := har ▸ hl0'.srch_ok }
                  (har ▸ hnd')
                  (fun l hl => by
                    rw [show vs'.lit_mark = vs1.lit_mark from h_out .lit_mark (by decide)]
                    exact hd1.lit_marks_clear l (hmv' ▸ hl))
                  (hfr'.dense_mode ▸ hd1.dense_nz)
                have hkh' := sweepKittenHdr_of_frame hkh
                  (sweepHdrBounds_of_denseProp hb hfr' hb') hcfg
                have hlens' := arrLensOk_merge hcfg hlens1 (fun a ha => by
                  rw [show vs' a = vs_s a from h_in a ha]; exact hlen' a ha) h_out
                have hout' : ∀ a, a ∉ sweepVarArrs → vs' a = vs₀ a := fun a ha =>
                  (h_out a fun hmem => ha (densePropArrs_sub_sweepVar hmem)).trans (hout1 a ha)
                have hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
                    arenaClauseRefs vs₀.arena h₀.arena_len.toNat := by
                  rw [har]; exact hfr'.arena_refs.trans hrefs1
                have ht_z' : SweepTmkZero h'.cur_vars.toNat vs'.tarjan_mark := fun v hv => by
                  rw [show vs'.tarjan_mark = vs1.tarjan_mark from h_out .tarjan_mark (by decide)]
                  exact ht_z v (hcv' ▸ hv)
                have hrep' : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr := by
                  rw [hcv', show vs'.repr = vs1.repr from h_out .repr (by decide)]; exact hrep
                have hgu' : VarGuPres vs₀.glue_used vs'.glue_used := by
                  rw [show vs'.glue_used = vs1.glue_used from h_out .glue_used (by decide)]
                  exact hgu
                have hhwm' : KittenHwmClean (kittenLayoutOfCap h'.scratch_cap.toNat)
                    (vs'.glue_used[swpGuHwm]?.getD 0#32)
                    (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat)
                      vs'.scratch_buf) := by
                  rw [hsc', show vs'.glue_used = vs1.glue_used from h_out .glue_used (by decide),
                    show vs'.scratch_buf = vs1.scratch_buf from h_out .scratch_buf (by decide)]
                  exact hhwm
                have hfr_0 := hfr.trans (sweepDenseFrame_of_denseProp hfr' hl0'.cur_level_zero)
                have hcv_0 := hcv'.trans hcv
                have hfuel_0 : h'.fuel.toNat ≤ h₀.fuel.toNat := by rw [hfr'.fuel]; exact hfuel
                cases ok
                · sym =>
                    fstep; ftactic =>
                      exact hQ 20#64 h' vs' m' hfr_0 hcv_0 hfuel_0 hkh' hd' hlens' hout' hrefs'
                        ht_z' hrep' hgu' hhwm' (Or.inr rfl) (fun _ => (hok0 rfl).1) hm''
                · sym =>
                    fstep; ftactic =>
                      exact hJs _ ⟨h', vs', hfr_0, hcv_0, hfuel_0, hkh', hd', hlens', hout',
                        hrefs', ht_z', hrep', hgu', hhwm', hm''⟩
            · ftactic =>
                exact ⟨h, vs1, hfr, hcv, hfuel, hkh, hd1, hlens1, hout1, hrefs1, ht_z,
                  hrep, hgu, hhwm, hm1⟩
  · sym =>
      fsteps_nogrp; ftactic =>
        exact var_set_tmk_q hQ hfr hcv hfuel hkh hd hlens hout hrefs hrep hgu hhwm ht_len ht_z
          (Or.inr rfl) (fun _ => (hcr20 rfl).1) hm1

private theorem var_after_units_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tick_lim : BitVec 64} {rbit nv : BitVec 32}
    {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hUnits : Γ.Has "kissat_sweep_backbone_units" sweepUnitsSpec)
    (hClasses : Γ.Has "kissat_sweep_equivalence_classes" sweepClassesSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hQ : VarPost F0 F_cur h₀ hp vs₀ R Q) (hkh : SweepKittenHdr h hp)
    (hd : SweepDenseInvW F0 F_cur h vs) (hlens : ArrLensOk h sweepVarArrs vs)
    (hfr : SweepDenseFrame h₀ h) (hcv : h.cur_vars = h₀.cur_vars)
    (hfuel : h.fuel.toNat ≤ h₀.fuel.toNat)
    (hout : ∀ a : ArrayFieldTag, a ∉ sweepVarArrs → vs a = vs₀ a)
    (hrefs : arenaClauseRefs vs.arena h.arena_len.toNat =
      arenaClauseRefs vs₀.arena h₀.arena_len.toNat)
    (hrep : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hgu : VarGuPres vs₀.glue_used vs.glue_used)
    (hcone : SweepConeOk F_cur h vs nv.toNat)
    (hhwm : SweepHwmOk h vs.glue_used vs.scratch_buf)
    (htmk_sub : ∀ u < h₀.cur_vars.toNat, vs.tarjan_mark[u]?.getD 0#32 ≠ 0#32 →
      ∃ k < nv.toNat, (vs.work_stk1[k]?.getD 0#32).toNat = u)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs vs ⋆ R) m) :
    wp Γ Q X (swVarAfterUnitsAst hp tick_lim h.work_stk1 h.tarjan_mark rbit nv) m := by
  unfold swVarAfterUnitsAst
  rw [ArrSet.carve sweepUnitsArrs sweepUnitsArrs_sub_sweepVar sweepVarArrs_nodup
    sweepUnitsArrs_nodup] at hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hUnits
  refine ⟨h, F0, F_cur, vs, _, hkh, hd.toCoreInvW,
    arrLensOk_subset sweepUnitsArrs_sub_sweepVar hlens, hcone, hhwm, by framecalc,
    fun ur h1 vs1 m1 hfr1 hcv1 hfuel1 hb1 hcore1 hlen1 hout1 har1 hws1 hgu_u _ hcone1 hhwm1
      huns1 hur1 hm1 => ?_⟩
  have hrefs1 : arenaClauseRefs vs1.arena h1.arena_len.toNat =
      arenaClauseRefs vs₀.arena h₀.arena_len.toNat := by
    rw [show h1.arena_len = h.arena_len from hfr1.arena_len, har1]; exact hrefs
  have hm1' : (Eq (h1.At hp) ⋆ ArrSet h1 sweepVarArrs vs1 ⋆ R) m1 :=
    var_merge_eq sweepUnitsArrs_sub_sweepVar sweepUnitsArrs_nodup hfr1.hdr.cfg hout1 (by framecalc)
  have hmv_eq : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr1.hdr.cfg
  have hd1 : SweepDenseInvW F0 F_cur h1 vs1 := hcore1.toDenseInvW fun l hl => by
    rw [show vs1.lit_mark = vs.lit_mark from hout1 .lit_mark (by decide)]
    exact hd.lit_marks_clear l (hmv_eq ▸ hl)
  have hkh1 := sweepKittenHdr_of_frame hkh hb1 hfr1.hdr.cfg
  have hlens1 := arrLensOk_merge hfr1.hdr.cfg hlens hlen1 hout1
  have hout1_0 : ∀ a, a ∉ sweepVarArrs → vs1 a = vs₀ a := fun a ha =>
    (hout1 a fun hmem => ha (sweepUnitsArrs_sub_sweepVar hmem)).trans (hout a ha)
  have hcv1_0 := hcv1.trans hcv; have hfuel1_0 := Nat.le_trans hfuel1 hfuel
  have hrep1 : CongReprInv F_cur (2 * h1.cur_vars.toNat) vs1.repr := by
    rw [hcv1, show vs1.repr = vs.repr from hout1 .repr (by decide)]; exact hrep
  have hgu1 : VarGuPres vs₀.glue_used vs1.glue_used :=
    fun i hi h0 h1' h2 h3 h4 h5 h24 h25 hhw him =>
      (hgu_u i hi h2 h3).trans (hgu i hi h0 h1' h2 h3 h4 h5 h24 h25 hhw him)
  have htmk_sub1 : ∀ u < h₀.cur_vars.toNat, vs1.tarjan_mark[u]?.getD 0#32 ≠ 0#32 →
      ∃ k < nv.toNat, (vs1.work_stk1[k]?.getD 0#32).toNat = u := by
    rw [show vs1.tarjan_mark = vs.tarjan_mark from hout1 .tarjan_mark (by decide), hws1]
    exact htmk_sub
  have hnv_cv1 : nv.toNat ≤ h1.cur_vars.toNat := hcv1 ▸ hcone.nv_le_cv
  have hws_lt1 : ∀ i < nv.toNat, (vs1.work_stk1[i]?.getD 0#32).toNat < h1.cur_vars.toNat :=
    fun i hi => by rw [hws1, hcv1]; exact hcone.cone_lt i hi
  have hws1_eq1 : h1.work_stk1 = h.work_stk1 := congrArg FullHdrCfg.work_stk1 hfr1.hdr.cfg
  have htmk_eq1 : h1.tarjan_mark = h.tarjan_mark := congrArg FullHdrCfg.tarjan_mark hfr1.hdr.cfg
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_expr_eq (by rw [hws1_eq1, htmk_eq1])
          (var_arr_tmk_clear_wp hb1 hlens1 hcv1_0 hnv_cv1 hws_lt1 htmk_sub1 hm1'
            fun tmk' m_end ht_len ht_z hm_end => by
              sym =>
                fstep
                ftactic =>
                  exact var_set_tmk_q hQ (hfr.trans hfr1) hcv1_0 hfuel1_0 hkh1 hd1 hlens1 hout1_0
                    hrefs1 hrep1 hgu1 hhwm1.1 ht_len ht_z (Or.inr rfl)
                    (fun _ => huns1 (by assumption)) hm_end)
    · ftactic =>
        obtain ⟨hur_le, hpart1⟩ := hur1 (by assumption)
        have hmx1 := hb1.dense.max_vars_lt; unfold dimacsBound at hmx1
        have hur_tr : (ur.setWidth 32).toNat = ur.toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        rw [ArrSet.carve sweepClassesArrs sweepClassesArrs_sub_sweepVar sweepVarArrs_nodup
          sweepClassesArrs_nodup] at hm1'
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hClasses
        refine ⟨h1, F0, F_cur, vs1, _, hkh1, hd1,
          arrLensOk_subset sweepClassesArrs_sub_sweepVar hlens1, hcone1,
          hur_tr ▸ hpart1, hrep1, hhwm1, by framecalc,
          fun cr h2 vs2 m2 hfr2 hcv2 hfuel2 hb2 hd2 hlen2 hout2 hws1_2 hrefs2 hrep2 hgu_c hhwm2
            hcr_disj hcr1 hcr20 hm2 => ?_⟩
        have hm2' : (Eq (h2.At hp) ⋆ ArrSet h2 sweepVarArrs vs2 ⋆ R) m2 :=
          var_merge_eq sweepClassesArrs_sub_sweepVar sweepClassesArrs_nodup hfr2.hdr.cfg
            hout2 (by framecalc)
        have hkh2 := sweepKittenHdr_of_frame hkh1 hb2 hfr2.hdr.cfg
        have hlens2 := arrLensOk_merge hfr2.hdr.cfg hlens1 hlen2 hout2
        have hgu2 : VarGuPres vs₀.glue_used vs2.glue_used :=
          fun i hi h0 h1' h2' h3 h4 h5 h24 h25 hhw him =>
            (hgu_c i hi h2' h3 h24 h25 hhw).trans (hgu1 i hi h0 h1' h2' h3 h4 h5 h24 h25 hhw him)
        have hcfg2 : h.CfgEq h2 := hfr1.hdr.cfg.trans hfr2.hdr.cfg
        have hws1_eq2 : h2.work_stk1 = h.work_stk1 := congrArg FullHdrCfg.work_stk1 hcfg2
        have htmk_eq2 : h2.tarjan_mark = h.tarjan_mark := congrArg FullHdrCfg.tarjan_mark hcfg2
        refine wp_expr_eq (by rw [hws1_eq2, htmk_eq2])
          (var_after_classes_wp cr hDenseProp hQ hb2 hkh2 hd2 hlens2
            (hfr.trans (hfr1.trans hfr2)) (hcv2.trans hcv1_0) (Nat.le_trans hfuel2 hfuel1_0)
            (fun a ha => (hout2 a fun hmem => ha (sweepClassesArrs_sub_sweepVar hmem)).trans
              (hout1_0 a ha))
            (hrefs2.trans hrefs1) hrep2 hgu2 hhwm2 hcr_disj (fun h1e => (hcr1 h1e).1) hcr20
            (hcv2 ▸ hnv_cv1) (fun i hi => by rw [hws1_2, hcv2]; exact hws_lt1 i hi)
            (by rw [show vs2.tarjan_mark = vs1.tarjan_mark from hout2 .tarjan_mark (by decide),
              hws1_2]; exact htmk_sub1) hm2')

private theorem var_sim_unsat_load_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pScr : BitVec 64} {mv : BitVec 32} {scr : List (BitVec 32)}
    (R1 : Mem 64 → Prop) {m : Mem 64} {kSave : Val i32 → Expr Val Cont [i64]}
    (hmv_le : mv.toNat ≤ 8192)
    (hk14_bd : 1280 + 2 * mv.toNat + 14 < scr.length)
    (hm : (array (t := i32) pScr scr ⋆ R1) m)
    (hk : wp Γ Q X (kSave (scr[1280 + 2 * mv.toNat + 14]'hk14_bd)) m) :
    wp Γ Q X
      (swVarSimUnsatLoadShell (pScr + BitVec.setWidth 64 (1280#32 + mv <<< 1) * 4#64) kSave) m := by
  unfold swVarSimUnsatLoadShell
  have hsh : (mv <<< 1 : BitVec 32).toNat = 2 * mv.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have h1280 : (1280#32 + (mv <<< 1) : BitVec 32).toNat = 1280 + 2 * mv.toNat := by
    rw [BitVec.toNat_add, hsh]; change (1280 + 2 * mv.toNat) % 2 ^ 32 = _
    exact Nat.mod_eq_of_lt (by omega)
  have hbd : (1280#32 + (mv <<< 1) : BitVec 32).toNat + 14 < scr.length := by
    rw [h1280]; exact hk14_bd
  sym =>
    fsteps_nogrp
    ftactic => exact hk

private theorem var_sub32_shell_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {a b : BitVec 32} {m : Mem 64} {k : Tup Val [i32] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (swS32 (Arg.var a) (Arg.var b) k) m := by
  dsimp only [swS32]
  sym =>
    fsteps_nogrp
    ftactic => exact hk

private theorem var_after_cone_shell_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pScr : BitVec 64} {mv nv nc : BitVec 32} {scr : List (BitVec 32)}
    (R1 : Mem 64 → Prop) {m : Mem 64}
    {kIncons kEmpty kCallSim : Expr Val Cont [i64]}
    (hmv_le : mv.toNat ≤ 8192)
    (hk6_bd : 1280 + 2 * mv.toNat + 6 < scr.length)
    (hm : (array (t := i32) pScr scr ⋆ R1) m)
    (hInc : scr[1280 + 2 * mv.toNat + 6]'hk6_bd ≠ 0#32 → wp Γ Q X kIncons m)
    (hEmp : wp Γ Q X kEmpty m)
    (hSim : nv ≠ 0#32 → nc ≠ 0#32 → wp Γ Q X kCallSim m) :
    wp Γ Q X
      (swVarAfterConeShell (pScr + BitVec.setWidth 64 (1280#32 + mv <<< 1) * 4#64) nv nc
        kIncons kEmpty kCallSim) m := by
  unfold swVarAfterConeShell
  have hsh : (mv <<< 1 : BitVec 32).toNat = 2 * mv.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have h1280 : (1280#32 + (mv <<< 1) : BitVec 32).toNat = 1280 + 2 * mv.toNat := by
    rw [BitVec.toNat_add, hsh]; change (1280 + 2 * mv.toNat) % 2 ^ 32 = _
    exact Nat.mod_eq_of_lt (by omega)
  have hbd : (1280#32 + (mv <<< 1) : BitVec 32).toNat + 6 < scr.length := by
    rw [h1280]; exact hk6_bd
  sym =>
    fsteps_nogrp
    · ftactic => exact hInc (by assumption)
    · ftactic =>
        refine wp_join0 (fun mJ => mJ = m)
          (fun _ m' hm' => by subst hm'; rw [Blocks.get_here]; exact hEmp) ?_
        intro _ _
        sym =>
          fsteps_nogrp
          · ftactic => exact rfl
          · ftactic => exact rfl
          · ftactic => exact hSim (by assumption) (by assumption)

private theorem var_after_sim_shell_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {rbit : BitVec 32} {m : Mem 64} {kUnsat kZero kUnits : Expr Val Cont [i64]}
    (hU : rbit = 0xFFFFFFFF#32 → wp Γ Q X kUnsat m)
    (hZ : rbit = 0#32 → wp Γ Q X kZero m)
    (hN : rbit ≠ 0xFFFFFFFF#32 → rbit ≠ 0#32 → wp Γ Q X kUnits m) :
    wp Γ Q X (swVarAfterSimShell rbit kUnsat kZero kUnits) m := by
  unfold swVarAfterSimShell
  sym =>
    fsteps_nogrp
    · ftactic => exact hU (by assumption)
    · ftactic => exact hZ (by assumption)
    · ftactic => exact hN (by assumption) (by assumption)

private theorem var_sim_unsat_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h₀ h2 : FullHdr} {hp : BitVec 64} {nv : BitVec 32}
    {vs₀ vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hSaveCore : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hApplyCore : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hQ : VarPost F0 F_cur h₀ hp vs₀ R Q) (hkh2 : SweepKittenHdr h2 hp)
    (hd2 : SweepDenseInvW F0 F_cur h2 vs2) (hlens2 : ArrLensOk h2 sweepVarArrs vs2)
    (hfr2 : SweepDenseFrame h₀ h2) (hcv2 : h2.cur_vars = h₀.cur_vars)
    (hfuel2 : h2.fuel.toNat ≤ h₀.fuel.toNat)
    (hout2 : ∀ a, a ∉ sweepVarArrs → vs2 a = vs₀ a)
    (hrefs2 : arenaClauseRefs vs2.arena h2.arena_len.toNat =
      arenaClauseRefs vs₀.arena h₀.arena_len.toNat)
    (hrep2 : CongReprInv F_cur (2 * h2.cur_vars.toNat) vs2.repr)
    (hgu2 : VarGuPres vs₀.glue_used vs2.glue_used)
    (hcone2 : SweepConeOk F_cur h2 vs2 nv.toNat)
    (hhwm2 : SweepHwmOk h2 vs2.glue_used vs2.scratch_buf)
    (htmk2 : ∀ u < h₀.cur_vars.toNat, vs2.tarjan_mark[u]?.getD 0#32 ≠ 0#32 →
      ∃ k < nv.toNat, (vs2.work_stk1[k]?.getD 0#32).toNat = u)
    (huns : (cnfOfClauses F_cur).Unsat)
    (hm2 : (Eq (h2.At hp) ⋆ ArrSet h2 sweepVarArrs vs2 ⋆ R) m2) :
    let L := kittenLayoutOfCap h2.scratch_cap.toNat
    wp Γ Q X (swVarSimUnsatAst hp h2.work_stk1 h2.tarjan_mark
      (h2.scratch_buf + BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1) * 4#64) nv) m2 := by
  intro L
  unfold swVarSimUnsatAst
  have hb2 := hkh2.toBounds
  have hL := sweep_layout_valid hkh2.scr_ge hb2.scratch_cap_lt
  have hmv_bds := sweep_maxV_bounds hkh2.scr_ge
  have ⟨_, hk32⟩ := classes_k6_base_toNat L hL hmv_bds.2.1
  have hscr_len : vs2.scratch_buf.length = h2.scratch_cap.toNat := hlens2 .scratch_buf (by decide)
  have hk_rd :=
    sweep_scr_k6_read hL (hscr_len.trans (sweep_layout_scrLen hkh2.scr_ge).symm) hcone2.inv
  have hk14_bd : L.k6Base + 14 < vs2.scratch_buf.length := hk_rd.1 14 (by decide)
  have hmv_n : L.mv32.toNat = L.maxV := Proofs.Kitten.kittenLayout_mv32_toNat hL
  have hmv_le : L.maxV ≤ 8192 := hmv_bds.2.1
  have hk32' :
      1280 + 2 * (kittenLayoutOfCap h2.scratch_cap.toNat).mv32.toNat + 14 = L.k6Base + 14 := by
    change 1280 + 2 * L.mv32.toNat + 14 = L.k6Base + 14
    rw [hmv_n]; unfold KittenLayout.k6Base; omega
  have hk14_bd' :
      1280 + 2 * (kittenLayoutOfCap h2.scratch_cap.toNat).mv32.toNat + 14 <
        vs2.scratch_buf.length := by
    rw [hk32']; exact hk14_bd
  have hacap_eq :
      vs2.scratch_buf[1280 + 2 * (kittenLayoutOfCap h2.scratch_cap.toNat).mv32.toNat + 14] =
        (kittenStateOfScratch L vs2.scratch_buf).acap := by
    have h1 := hk_rd.2.2.2.2.1
    rw [List.getElem?_eq_getElem hk14_bd, Option.getD_some] at h1
    exact (Option.some.inj (by
      rw [← List.getElem?_eq_getElem hk14_bd', hk32', List.getElem?_eq_getElem hk14_bd])).trans h1
  rw [sweepVar_carve_scr h2 vs2] at hm2
  refine var_sim_unsat_load_wp (Eq (h2.At hp) ⋆ ArrSet h2 (sweepVarArrs.erase .scratch_buf) vs2 ⋆ R)
    (by rw [hmv_n]; exact hmv_le) hk14_bd' (sep_cast hm2 (by ac_rfl)) ?_
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSaveCore
  refine ⟨ConeModelSet F_cur (sweepKExt L vs2.scratch_buf)
      (kittenStateOfScratch L vs2.scratch_buf).nv.toNat,
    h2, vs2.scratch_buf, _,
    ⟨hkh2.scr_ge, hb2.scratch_cap_lt, hscr_len, hcone2.inv,
      by rw [hacap_eq]; exact Nat.le_refl _⟩,
    by framecalc, fun ccnt scr3 m3 hpost3 hm3 => ?_⟩
  let vs3 := vs2.set .scratch_buf scr3
  have hvs3_ne : ∀ a : ArrayFieldTag, a ≠ .scratch_buf → vs3.get a = vs2.get a :=
    fun a ha => @ArrVals.get_set_ne vs2 .scratch_buf a ha scr3
  have hm3' : (Eq (h2.At hp) ⋆ ArrSet h2 sweepVarArrs vs3 ⋆ R) m3 :=
    sweepVar_set_scr_mem (sep_cast hm3 (by ac_rfl))
  have hlens3 : ArrLensOk h2 sweepVarArrs vs3 :=
    arrLensOk_set hlens2 .scratch_buf scr3 hpost3.scr_len
  have hd3 : SweepDenseInvW F0 F_cur h2 vs3 := sweepDenseInvW_congr hd2 rfl rfl rfl rfl
    hd2.cur_level_zero rfl hd2.witness.inconsistent_sound
    (hvs3_ne .values (by decide)) (hvs3_ne .level (by decide))
    (hvs3_ne .reason (by decide)) (hvs3_ne .trail (by decide))
    (hvs3_ne .trail_pos (by decide)) (hvs3_ne .frame_trail (by decide))
    (hvs3_ne .arena (by decide)) (hvs3_ne .watch_vec (by decide))
    (hvs3_ne .watch_stk (by decide)) fun l hl => by
      rw [show vs3.lit_mark = vs2.lit_mark from hvs3_ne .lit_mark (by decide)]
      exact hd2.lit_marks_clear l hl
  have hkext3 : sweepKExt L scr3 = sweepKExt L vs2.scratch_buf :=
    sweepKExt_congr_prefix hpost3.prefix_eq
  have hinv3 : KittenInv L (ConeModelSet F_cur (sweepKExt L scr3)
      (kittenStateOfScratch L scr3).nv.toNat) (kittenStateOfScratch L scr3) := by
    rw [hkext3, hpost3.nv_eq]; exact hpost3.inv
  have hkext_lt3 : ∀ ki < (kittenStateOfScratch L scr3).nv.toNat,
      (scr3[1280 + L.maxV + ki]?.getD 0#32).toNat < h2.cur_vars.toNat := fun ki hki => by
    rw [hpost3.nv_eq] at hki
    have hlt_k6 : 1280 + L.maxV + ki < L.k6Base := by
      have h1 := hcone2.inv.clauses.nv_le
      have h2' := hcone2.inv.heff.2.1
      rw [Proofs.Kitten.kittenSubOf_effV hcone2.inv.heff] at h1
      dsimp only [L] at hki ⊢; unfold KittenLayout.k6Base; omega
    rw [hpost3.prefix_eq _ hlt_k6]; exact hcone2.kext_lt ki hki
  have hhwm3 : SweepHwmOk h2 vs3.glue_used vs3.scratch_buf := by
    rw [show vs3.glue_used = vs2.glue_used from hvs3_ne .glue_used (by decide),
      show vs3.scratch_buf = scr3 from @ArrVals.get_set_self vs2 .scratch_buf scr3]
    exact sweepHwmOk_of_tailEq hhwm2 rfl hpost3.tail_eq hpost3.nv_eq
  have hsub_le : ((vs2.scratch_buf[1280 + 2 *
      (kittenLayoutOfCap h2.scratch_cap.toNat).mv32.toNat + 14] - ccnt :
      BitVec 32).toNat) + ccnt.toNat ≤ (kittenStateOfScratch L scr3).acap.toNat := by
    have hle := hpost3.core_le
    have hac := hpost3.acap_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), hacap_eq]
    rw [hacap_eq] at hle; dsimp only [L] at hle ⊢; rw [hac]; omega
  refine var_sub32_shell_wp ?_
  rw [ArrSet.carve sweepApplyCoreArrs sweepApplyCoreArrs_sub_sweepVar sweepVarArrs_nodup
    sweepApplyCoreArrs_nodup] at hm3'
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hApplyCore
  refine ⟨h2, F0, F_cur, vs3, _, hkh2, hd3.toCoreInvW,
    arrLensOk_subset sweepApplyCoreArrs_sub_sweepVar hlens3, hinv3, hkext_lt3, hsub_le,
    by framecalc, fun _ok h4 vs4 m4 hfr4 hcv4 hfuel4 hb4 hcore4 hlen4 hout4 hscr4 _ _ hm4 => ?_⟩
  have hm4' : (Eq (h4.At hp) ⋆ ArrSet h4 sweepVarArrs vs4 ⋆ R) m4 :=
    var_merge_eq sweepApplyCoreArrs_sub_sweepVar sweepApplyCoreArrs_nodup hfr4.hdr.cfg
      hout4 (by framecalc)
  have hmv4 : h4.max_vars = h2.max_vars := congrArg FullHdrCfg.max_vars hfr4.hdr.cfg
  have hsc4 : h4.scratch_cap = h2.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr4.hdr.cfg
  have hd4 : SweepDenseInvW F0 F_cur h4 vs4 := hcore4.toDenseInvW fun l hl => by
    rw [show vs4.lit_mark = vs3.lit_mark from hout4 .lit_mark (by decide)]
    exact hd3.lit_marks_clear l (hmv4 ▸ hl)
  have hkh4 := sweepKittenHdr_of_frame hkh2 hb4 hfr4.hdr.cfg
  have hlens4 := arrLensOk_merge hfr4.hdr.cfg hlens3 hlen4 hout4
  have hout4_0 : ∀ a, a ∉ sweepVarArrs → vs4 a = vs₀ a := fun a ha => by
    rw [hout4 a fun hmem => ha (sweepApplyCoreArrs_sub_sweepVar hmem)]
    rw [show vs3.get a = vs2 a from
      @ArrVals.get_set_ne vs2 .scratch_buf a (fun he => ha (by subst he; decide)) scr3]
    exact hout2 a ha
  have hrefs4 : arenaClauseRefs vs4.arena h4.arena_len.toNat =
      arenaClauseRefs vs₀.arena h₀.arena_len.toNat := by
    rw [show h4.arena_len = h2.arena_len from hfr4.arena_len,
      show vs4.arena = vs3.arena from hout4 .arena (by decide)]
    exact hrefs2
  have hrep4 : CongReprInv F_cur (2 * h4.cur_vars.toNat) vs4.repr := by
    rw [hcv4, show vs4.repr = vs3.repr from hout4 .repr (by decide),
      show vs3.repr = vs2.repr from hvs3_ne .repr (by decide)]; exact hrep2
  have hgu4 : VarGuPres vs₀.glue_used vs4.glue_used := by
    rw [show vs4.glue_used = vs3.glue_used from hout4 .glue_used (by decide),
      show vs3.glue_used = vs2.glue_used from hvs3_ne .glue_used (by decide)]; exact hgu2
  have hhwm4 : KittenHwmClean (kittenLayoutOfCap h4.scratch_cap.toNat)
      (vs4.glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h4.scratch_cap.toNat) vs4.scratch_buf) := by
    rw [hsc4, show vs4.glue_used = vs3.glue_used from hout4 .glue_used (by decide), hscr4]
    exact hhwm3.1
  have htmk4 : ∀ u < h₀.cur_vars.toNat, vs4.tarjan_mark[u]?.getD 0#32 ≠ 0#32 →
      ∃ k < nv.toNat, (vs4.work_stk1[k]?.getD 0#32).toNat = u := by
    rw [show vs4.tarjan_mark = vs3.tarjan_mark from hout4 .tarjan_mark (by decide),
      show vs4.work_stk1 = vs3.work_stk1 from hout4 .work_stk1 (by decide),
      show vs3.tarjan_mark = vs2.tarjan_mark from hvs3_ne .tarjan_mark (by decide),
      show vs3.work_stk1 = vs2.work_stk1 from hvs3_ne .work_stk1 (by decide)]
    exact htmk2
  have hws_lt4 : ∀ i < nv.toNat, (vs4.work_stk1[i]?.getD 0#32).toNat < h4.cur_vars.toNat :=
    fun i hi => by
      rw [show vs4.work_stk1 = vs3.work_stk1 from hout4 .work_stk1 (by decide),
        show vs3.work_stk1 = vs2.work_stk1 from hvs3_ne .work_stk1 (by decide), hcv4]
      exact hcone2.cone_lt i hi
  have hws1_eq4 : h4.work_stk1 = h2.work_stk1 := congrArg FullHdrCfg.work_stk1 hfr4.hdr.cfg
  have htmk_eq4 : h4.tarjan_mark = h2.tarjan_mark :=
    congrArg FullHdrCfg.tarjan_mark hfr4.hdr.cfg
  refine wp_expr_eq (by rw [hws1_eq4, htmk_eq4])
    (var_incons_ret20_wp hQ hd4 (hfr2.trans hfr4) (hcv4.trans hcv2)
      (by rw [hfuel4]; exact hfuel2) hkh4 hlens4 hout4_0 hrefs4 hrep4 hgu4 hhwm4
      htmk4 hws_lt4 (hcv4 ▸ hcone2.nv_le_cv) huns hm4')

private theorem var_after_cone_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tick_lim : BitVec 64} {nv nc : BitVec 32}
    {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hSim : Γ.Has "kissat_sweep_simulate" sweepSimSpec)
    (hSaveCore : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hApplyCore : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hUnits : Γ.Has "kissat_sweep_backbone_units" sweepUnitsSpec)
    (hClasses : Γ.Has "kissat_sweep_equivalence_classes" sweepClassesSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hQ : VarPost F0 F_cur h₀ hp vs₀ R Q) (hb : SweepHdrBounds h) (hkh : SweepKittenHdr h hp)
    (hd : SweepDenseInvW F0 F_cur h vs) (hlens : ArrLensOk h sweepVarArrs vs)
    (hfr : SweepDenseFrame h₀ h) (hcv : h.cur_vars = h₀.cur_vars)
    (hfuel : h.fuel.toNat ≤ h₀.fuel.toNat)
    (hout : ∀ a : ArrayFieldTag, a ∉ sweepVarArrs → vs a = vs₀ a)
    (hrefs : arenaClauseRefs vs.arena h.arena_len.toNat =
      arenaClauseRefs vs₀.arena h₀.arena_len.toNat)
    (hrep : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hgu : VarGuPres vs₀.glue_used vs.glue_used)
    (hcone : SweepConeOk F_cur h vs nv.toNat)
    (hhwm : SweepHwmOk h vs.glue_used vs.scratch_buf)
    (htmk_sub : ∀ u < h₀.cur_vars.toNat, vs.tarjan_mark[u]?.getD 0#32 ≠ 0#32 →
      ∃ k < nv.toNat, (vs.work_stk1[k]?.getD 0#32).toNat = u)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs vs ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swVarAfterConeAst hp tick_lim h.work_stk1 h.tarjan_mark
      (h.scratch_buf + BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1) * 4#64) nv nc) m := by
  intro L
  have hL := sweep_layout_valid hkh.scr_ge hb.scratch_cap_lt
  have hmv_bds := sweep_maxV_bounds hkh.scr_ge
  have hmv_n : L.mv32.toNat = L.maxV := Proofs.Kitten.kittenLayout_mv32_toNat hL
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlens .scratch_buf (by decide)
  have hk_rd :=
    sweep_scr_k6_read hL (hscr_len.trans (sweep_layout_scrLen hkh.scr_ge).symm) hcone.inv
  have hbd6 : L.k6Base + 6 < vs.scratch_buf.length := hk_rd.1 6 (by decide)
  have hk32' : 1280 + 2 * L.mv32.toNat + 6 = L.k6Base + 6 := by
    dsimp only [L] at hmv_n ⊢; rw [hmv_n]; unfold KittenLayout.k6Base; omega
  have hk6_bd' : 1280 + 2 * L.mv32.toNat + 6 < vs.scratch_buf.length := by
    rw [hk32']; exact hbd6
  have hnv_cv : nv.toNat ≤ h.cur_vars.toNat := hcone.nv_le_cv
  have hcone_lt : ∀ i < nv.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat :=
    hcone.cone_lt
  unfold swVarAfterConeAst
  have hm_scr : (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (Eq (h.At hp) ⋆ ArrSet h (sweepVarArrs.erase .scratch_buf) vs ⋆ R)) m := by
    have hm1 := hm
    rw [sweepVar_carve_scr h vs] at hm1
    exact sep_cast hm1 (by ac_rfl)
  refine var_after_cone_shell_wp _ (by rw [hmv_n]; exact hmv_bds.2.1) hk6_bd' hm_scr ?_ ?_ ?_
  · intro hne6
    have hinc_eq : vs.scratch_buf[1280 + 2 * L.mv32.toNat + 6]'hk6_bd' =
        (kittenStateOfScratch L vs.scratch_buf).incons := by
      have h1 := hk_rd.2.2.1; rw [List.getElem?_eq_getElem hbd6, Option.getD_some] at h1
      exact (Option.some.inj (by
        rw [← List.getElem?_eq_getElem hk6_bd', hk32', List.getElem?_eq_getElem hbd6])).trans h1
    exact var_incons_ret20_wp hQ hd hfr hcv hfuel hkh hlens hout hrefs hrep hgu hhwm.1
      htmk_sub hcone_lt hnv_cv
      (coneModelSet_unsat_of_empty (hcone.inv.clauses.incons_ok (hinc_eq ▸ hne6))) hm
  · exact var_arr_tmk_clear_wp hb hlens hcv hnv_cv hcone_lt htmk_sub hm
      fun tmk' m' ht_len ht_z hm1 => by
        sym =>
          fstep
          ftactic =>
            exact var_set_tmk_q hQ hfr hcv hfuel hkh hd hlens hout hrefs hrep hgu hhwm.1
              ht_len ht_z (Or.inl rfl) (fun he => by cases he) hm1
  · intro _hnv0 _hnc0
    clear hm_scr
    rw [ArrSet.carve sweepSimArrs sweepSimArrs_sub_sweepVar sweepVarArrs_nodup
      sweepSimArrs_nodup] at hm
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSim
    refine ⟨h, F_cur, vs, _, hkh, arrLensOk_subset sweepSimArrs_sub_sweepVar hlens,
      hcone, hhwm, by framecalc, fun rbit fuel2 sig2 gu2 scr2 m2 hlen_sig hlen_gu
        hlen_scr hfuel2 hgu_s _ _ hcone2 hhwm2 huns2 _ hm2 => ?_⟩
    clear hm
    let h2 := h.set_fuel fuel2
    let vs2 := ((vs.set .sim_sig sig2).set .glue_used gu2).set .scratch_buf scr2
    have hout2 : ∀ a, a ∉ sweepSimArrs → vs2 a = vs a := fun a ha => by
      have h1 : a ≠ .scratch_buf := fun he => ha (he ▸ by decide)
      have h2' : a ≠ .glue_used := fun he => ha (he ▸ by decide)
      have h3 : a ≠ .sim_sig := fun he => ha (he ▸ by decide)
      exact (@ArrVals.get_set_ne _ .scratch_buf a h1 scr2).trans
        ((@ArrVals.get_set_ne _ .glue_used a h2' gu2).trans
          (@ArrVals.get_set_ne vs .sim_sig a h3 sig2))
    have hm2' : (Eq (h2.At hp) ⋆ ArrSet h2 sweepVarArrs vs2 ⋆ R) m2 :=
      var_merge_eq (h := h) (h' := h2) sweepSimArrs_sub_sweepVar sweepSimArrs_nodup
        (rfl : h.CfgEq h2) hout2 (by framecalc)
    clear hm2
    have hfr2 : SweepDenseFrame h₀ h2 := hfr.trans (sweepDenseFrame_set_fuel
      hd.cur_level_zero fuel2)
    have hb2 := sweepHdrBounds_set_fuel hb fuel2
    have hkh2 := sweepKittenHdr_set_fuel hkh fuel2
    have hd2 : SweepDenseInvW F0 F_cur h2 vs2 := sweepDenseInvW_congr hd rfl rfl rfl rfl
      hd.cur_level_zero rfl hd.witness.inconsistent_sound
      (hout2 .values (by decide)) (hout2 .level (by decide))
      (hout2 .reason (by decide)) (hout2 .trail (by decide))
      (hout2 .trail_pos (by decide)) (hout2 .frame_trail (by decide))
      (hout2 .arena (by decide)) (hout2 .watch_vec (by decide))
      (hout2 .watch_stk (by decide)) fun l hl => by
        rw [show vs2.lit_mark = vs.lit_mark from hout2 .lit_mark (by decide)]
        exact hd.lit_marks_clear l hl
    have hlens2 : ArrLensOk h2 sweepVarArrs vs2 :=
      arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_congr_hdr rfl hlens)
        .sim_sig sig2 hlen_sig) .glue_used gu2 hlen_gu) .scratch_buf scr2 hlen_scr
    have hout2_0 : ∀ a, a ∉ sweepVarArrs → vs2 a = vs₀ a := fun a ha =>
      (hout2 a fun hmem => ha (sweepSimArrs_sub_sweepVar hmem)).trans (hout a ha)
    have hrefs2 : arenaClauseRefs vs2.arena h2.arena_len.toNat =
        arenaClauseRefs vs₀.arena h₀.arena_len.toNat := by
      rw [show vs2.arena = vs.arena from hout2 .arena (by decide)]; exact hrefs
    have hrep2 : CongReprInv F_cur (2 * h2.cur_vars.toNat) vs2.repr := by
      rw [show vs2.repr = vs.repr from hout2 .repr (by decide)]; exact hrep
    have hgu2 : VarGuPres vs₀.glue_used vs2.glue_used :=
      fun i hi h0 h1' h2' h3 h4 h5 h24 h25 hhw him => by
        rw [show vs2.glue_used = gu2 from
          (@ArrVals.get_set_ne _ .scratch_buf .glue_used (by decide) scr2).trans
            (@ArrVals.get_set_self _ .glue_used gu2)]
        exact (hgu_s i hi h2' h3).trans (hgu i hi h0 h1' h2' h3 h4 h5 h24 h25 hhw him)
    have htmk_sub2 : ∀ u < h₀.cur_vars.toNat, vs2.tarjan_mark[u]?.getD 0#32 ≠ 0#32 →
        ∃ k < nv.toNat, (vs2.work_stk1[k]?.getD 0#32).toNat = u := by
      have hws2 : vs2.work_stk1 = vs.work_stk1 :=
        (@ArrVals.get_set_ne _ .scratch_buf .work_stk1 (by decide) scr2).trans
          ((@ArrVals.get_set_ne _ .glue_used .work_stk1 (by decide) gu2).trans
            (@ArrVals.get_set_ne vs .sim_sig .work_stk1 (by decide) sig2))
      rw [show vs2.tarjan_mark = vs.tarjan_mark from hout2 .tarjan_mark (by decide), hws2]
      exact htmk_sub
    have hfuel2_0 : h2.fuel.toNat ≤ h₀.fuel.toNat := Nat.le_trans hfuel2 hfuel
    have hws_h2 : h2.work_stk1 = h.work_stk1 := rfl
    have htmk_h2 : h2.tarjan_mark = h.tarjan_mark := rfl
    have hsb_h2 : h2.scratch_buf = h.scratch_buf := rfl
    have hsc_h2 : (kittenLayoutOfCap h2.scratch_cap.toNat).mv32 = L.mv32 := rfl
    refine var_after_sim_shell_wp
      (fun hff => wp_expr_eq (by rw [hws_h2, htmk_h2, hsb_h2, hsc_h2])
        (var_sim_unsat_wp hSaveCore hApplyCore hQ hkh2 hd2 hlens2 hfr2 hcv hfuel2_0
          hout2_0 hrefs2 hrep2 hgu2 hcone2 hhwm2 htmk_sub2 (huns2 hff) hm2'))
      (fun _ => wp_expr_eq (by rw [hws_h2, htmk_h2])
        (var_arr_tmk_clear_wp hb2 hlens2 hcv hcone2.nv_le_cv hcone2.cone_lt htmk_sub2 hm2'
          fun tmk' m' ht_len ht_z hm_end => by
            sym =>
              fstep
              ftactic =>
                exact var_set_tmk_q hQ hfr2 hcv hfuel2_0 hkh2 hd2 hlens2 hout2_0 hrefs2 hrep2 hgu2
                  hhwm2.1 ht_len ht_z (Or.inl rfl) (fun he => by cases he) hm_end))
      (fun _ _ => wp_expr_eq (by rw [hws_h2, htmk_h2])
        (var_after_units_wp hUnits hClasses hDenseProp hQ hkh2 hd2 hlens2 hfr2 hcv
          hfuel2_0 hout2_0 hrefs2 hrep2 hgu2 hcone2 hhwm2 htmk_sub2 hm2'))

/-! ## 4. Main `kissat_sweep_variable_wp` Theorem -/

private theorem var_prol_shell_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {root_v : BitVec 32} {h : FullHdr} {R0 R1 : Mem 64 → Prop} {m : Mem 64}
    {kAfterMaxV : Val i32 → Expr Val Cont [i64]}
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hmv_ne0 : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 ≠ 0#32)
    (hm : (Eq (h.At hp) ⋆ R0 ⋆ R1) m)
    (hk : wp Γ Q X
      (kAfterMaxV ((BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32)) m) :
    wp Γ Q X (swVarProlShell hp root_v kAfterMaxV) m := by
  unfold swVarProlShell
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMaxV
      dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        ftactic => exact hk

private theorem var_ticks_shell_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {root_v mv : BitVec 32} {h : FullHdr} {scr : List (BitVec 32)}
    (R1 : Mem 64 → Prop) {m : Mem 64}
    {kCallFind : Val i64 → Val i64 → Val i32 → Expr Val Cont [i64]}
    (hmv_bds : mv.toNat ≤ 8192)
    (hk11_bd : 1280 + 2 * mv.toNat + 11 < scr.length)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R1) m)
    (hk : ∀ m_t scr_t,
      scr_t = scr.set (1280 + 2 * mv.toNat + 11) 0#32 →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_t ⋆ R1) m_t →
      wp Γ Q X
        (kCallFind (h.scratch_buf + BitVec.setWidth 64 (1280#32 + mv <<< 1) * 4#64)
          h.repr (root_v <<< 1)) m_t) :
    wp Γ Q X (swVarTicksShell hp root_v mv kCallFind) m := by
  unfold swVarTicksShell
  have hsh : (mv <<< 1 : BitVec 32).toNat = 2 * mv.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have h1280 : (1280#32 + (mv <<< 1) : BitVec 32).toNat = 1280 + 2 * mv.toNat := by
    rw [BitVec.toNat_add, hsh]; change (1280 + 2 * mv.toNat) % 2 ^ 32 = _
    exact Nat.mod_eq_of_lt (by omega)
  have hbd : (1280#32 + (mv <<< 1) : BitVec 32).toNat + 11 < scr.length := by
    rw [h1280]; exact hk11_bd
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_t scr_t hscr_t _ hm_t
      refine hk m_t scr_t ?_ (sep_cast hm_t (by ac_rfl))
      rw [hscr_t]

private theorem var_check_find_shell_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {root_v r0 : BitVec 32} {m0 : Mem 64} {kCallCone : Expr Val Cont [i64]}
    (hRet1 : Q (1#64, ()) m0)
    (hk : wp Γ Q X kCallCone m0) :
    wp Γ Q X (swVarCheckFindShell root_v r0 kCallCone) m0 := by
  unfold swVarCheckFindShell
  sym =>
    fsteps_nogrp
    ftactic => exact hk

private theorem var_unpack_shell_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp pk : BitVec 64} {h1 : FullHdr} (R1 : Mem 64 → Prop) {m1 : Mem 64}
    {kAfterCone : Val i64 → Val i64 → Val i32 → Val i32 → Expr Val Cont [i64]}
    (hm1 : (Eq (h1.At hp) ⋆ R1) m1)
    (hk : wp Γ Q X
      (kAfterCone h1.work_stk1 h1.tarjan_mark
        ((pk &&& 0xFFFF#64).setWidth 32) ((pk >>> 16).setWidth 32)) m1) :
    wp Γ Q X (swVarUnpackShell hp pk kAfterCone) m1 := by
  unfold swVarUnpackShell
  sym =>
    fsteps_nogrp
    ftactic => exact hk

public theorem kissat_sweep_variable_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hCone : Γ.Has "kissat_sweep_add_cone" sweepConeSpec)
    (hSim : Γ.Has "kissat_sweep_simulate" sweepSimSpec)
    (hSaveCore : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hApplyCore : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hUnits : Γ.Has "kissat_sweep_backbone_units" sweepUnitsSpec)
    (hClasses : Γ.Has "kissat_sweep_equivalence_classes" sweepClassesSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec) :
    ∀ args m Q X, sweepVarSpec args m Q X → Func.wp Γ kissat_sweep_variable_body args m Q X := by
  rintro ⟨hp, root_v, tick_lim, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hkh, hd, hlens, hroot, htmk_z, hrep, hhwm, hm, hQ⟩
  refine wp_expr_eq (swVarTopAst_eq hp root_v tick_lim) (e₁ := swVarTopAst hp root_v tick_lim) ?_
  unfold swVarTopAst
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hb := hkh.toBounds; have hL := sweep_layout_valid hkh.scr_ge hb.scratch_cap_lt
  have hmv_bds := sweep_maxV_bounds hkh.scr_ge
  have hmv_eq : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Proofs.Kitten.kittenLayout_mv32_toNat hL,
        hmv_bds.2.2, Nat.mod_eq_of_lt (by have := hmv_bds.2.1; omega),
        Nat.mod_eq_of_lt (by have := hmv_bds.2.1; omega)])
  have hmv_ne0 : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 ≠ 0#32 := by
    rw [hmv_eq]; intro h0
    have h1 := congrArg BitVec.toNat h0
    rw [Proofs.Kitten.kittenLayout_mv32_toNat hL, hmv_bds.2.2] at h1
    have h0n : (0#32 : BitVec 32).toNat = 0 := rfl
    rw [h0n] at h1; have := hmv_bds.1; omega
  have hrl_lt : (root_v <<< 1 : BitVec 32).toNat < 2 * h.cur_vars.toNat := by
    have hcv_le := hb.dense.cur_vars_le; have hmx := hb.dense.max_vars_lt; unfold dimacsBound at hmx
    rw [bv32_shl1_0 (by omega)]; omega
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlens .scratch_buf (by decide)
  have hk11_bd : L.k6Base + 11 < vs.scratch_buf.length := by
    have h1 := (classes_k6_scr_le h vs.scratch_buf.length 0 hkh.scr_ge hb.scratch_cap_lt
      hscr_len).1
    dsimp only [L]; unfold KittenLayout.k6Base; omega
  have hk32' : 1280 + 2 * L.mv32.toNat + 11 = L.k6Base + 11 := by
    have hmv_n := Proofs.Kitten.kittenLayout_mv32_toNat hL
    dsimp only [L] at hmv_n ⊢; unfold KittenLayout.k6Base; omega
  refine var_prol_shell_wp hMaxV hmv_ne0 hm ?_
  rw [hmv_eq]
  rw [sweepVar_carve_scr h vs] at hm
  refine var_ticks_shell_wp (ArrSet h (sweepVarArrs.erase .scratch_buf) vs ⋆ R)
    (by rw [Proofs.Kitten.kittenLayout_mv32_toNat hL]; exact hmv_bds.2.1)
    (by rw [hk32']; exact hk11_bd) (sep_cast hm (by ac_rfl)) ?_
  intro m_t p_t hp_t hm_t
  clear hm
  let scr_t := vs.scratch_buf.set (L.k6Base + 11) 0#32
  have hp_t' : p_t = scr_t := by rw [hp_t, hk32']
  rw [hp_t'] at hm_t
  let vs_t := vs.set .scratch_buf scr_t
  have hm_t' : (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs vs_t ⋆ R) m_t :=
    sweepVar_set_scr_mem (sep_cast hm_t (by ac_rfl))
  clear hm_t
  have hlens_t : ArrLensOk h sweepVarArrs vs_t :=
    arrLensOk_set hlens .scratch_buf scr_t (List.length_set.trans hscr_len)
  have hd_t : SweepDenseInvW F0 F_cur h vs_t := sweepDenseInvW_congr hd rfl rfl rfl rfl
    hd.cur_level_zero rfl hd.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl
    rfl fun l hl => by
      rw [show vs_t.lit_mark = vs.lit_mark from
        @ArrVals.get_set_ne vs .scratch_buf .lit_mark (by decide) scr_t]
      exact hd.lit_marks_clear l hl
  have hout_t : ∀ a, a ∉ sweepVarArrs → vs_t a = vs a := fun a ha =>
    @ArrVals.get_set_ne vs .scratch_buf a (fun he => ha (by subst he; decide)) scr_t
  have hhwm_t : KittenHwmClean L (vs_t.glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch L vs_t.scratch_buf) :=
    kittenHwmClean_set_ticks hL (hscr_len.trans (sweep_layout_scrLen hkh.scr_ge).symm) hhwm 0#32
  rw [sweepVar_carve_repr h vs_t] at hm_t'
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFind
  refine ⟨F_cur, 2 * h.cur_vars.toNat, vs_t.repr, _, hrep, hrl_lt, by framecalc,
    fun r0 repr0 m0 hrep0_len hrep0 _ _ _ hm0 => ?_⟩
  clear hm_t'
  let vs0 := vs_t.set .repr repr0
  have hm0' : (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs vs0 ⋆ R) m0 :=
    sweepVar_set_repr_mem (sep_cast hm0 (by ac_rfl))
  clear hm0
  have hd0 : SweepDenseInvW F0 F_cur h vs0 := sweepDenseInvW_congr hd_t rfl rfl rfl rfl
    hd_t.cur_level_zero rfl hd_t.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl
    rfl rfl fun l hl => by
      rw [show vs0.lit_mark = vs_t.lit_mark from
        @ArrVals.get_set_ne vs_t .repr .lit_mark (by decide) repr0]
      exact hd_t.lit_marks_clear l hl
  have hlens0 : ArrLensOk h sweepVarArrs vs0 :=
    arrLensOk_set hlens_t .repr repr0 (hrep0_len.trans (hlens_t .repr (by decide)))
  have hout0 : ∀ a, a ∉ sweepVarArrs → vs0 a = vs a := fun a ha =>
    (@ArrVals.get_set_ne vs_t .repr a (fun he => ha (by subst he; decide)) repr0).trans
      (hout_t a ha)
  have htmk0 : SweepTmkZero h.cur_vars.toNat vs0.tarjan_mark := fun v hv => by
    rw [show vs0.tarjan_mark = vs_t.tarjan_mark from
      @ArrVals.get_set_ne vs_t .repr .tarjan_mark (by decide) repr0]
    exact htmk_z v hv
  have hhwm0 : KittenHwmClean L (vs0.glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch L vs0.scratch_buf) := hhwm_t
  refine var_check_find_shell_wp
    (hQ 1#64 h vs0 m0 (SweepDenseFrame.refl hd.cur_level_zero) rfl (Nat.le_refl _) hkh hd0 hlens0
      hout0 rfl htmk0 hrep0 (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) hhwm0 (Or.inl rfl)
      (fun he => by cases he) hm0') ?_
  rw [ArrSet.carve sweepConeArrs sweepConeArrs_sub_sweepVar sweepVarArrs_nodup sweepConeArrs_nodup]
    at hm0'
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCone
  refine ⟨h, F0, F_cur, vs0, _, hb, hkh.scr_ge, hd0,
    arrLensOk_subset sweepConeArrs_sub_sweepVar hlens0, hroot, htmk0, hhwm0, by framecalc,
    fun pk h1 vs1 m1 hfr1 hcv1 _ hfuel1 _ _ _ _ hb1 hout1 _ _ _ hrep_eq1
      hrefs1 hd1 hlen1 hcone1 _ hgu_c1 hhwm1 htmk1 hm1 => ?_⟩
  clear hm0'
  have hm1' : (Eq (h1.At hp) ⋆ ArrSet h1 sweepVarArrs vs1 ⋆ R) m1 :=
    var_merge_eq sweepConeArrs_sub_sweepVar sweepConeArrs_nodup hfr1.hdr.cfg hout1 (by framecalc)
  clear hm1
  have hkh1 := sweepKittenHdr_of_frame hkh hb1 hfr1.hdr.cfg
  have hlens1 := arrLensOk_merge hfr1.hdr.cfg hlens0 hlen1 hout1
  have hout1_0 : ∀ a, a ∉ sweepVarArrs → vs1 a = vs a := fun a ha =>
    (hout1 a fun hmem => ha (sweepConeArrs_sub_sweepVar hmem)).trans (hout0 a ha)
  have hrep1 : CongReprInv F_cur (2 * h1.cur_vars.toNat) vs1.repr := by
    rw [hcv1, hrep_eq1]; exact hrep0
  have hgu1 : VarGuPres vs.glue_used vs1.glue_used :=
    fun i hi h0 h1' h2 h3 h4 h5 _ _ hhw him => hgu_c1 i hi h0 h1' h2 h3 h4 h5 hhw him
  let nv : BitVec 32 := (pk &&& 0xFFFF#64).setWidth 32
  have hnv_eq : nv.toNat = (pk &&& 0xFFFF#64).toNat := by
    dsimp only [nv]; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
      have h1' := hcone1.nv_le_maxV
      have h2' := sweep_maxV_bounds hkh1.scr_ge
      change _ < 2 ^ 32; omega)]
  have hcone1' : SweepConeOk F_cur h1 vs1 nv.toNat := by rw [hnv_eq]; exact hcone1
  have htmk1' : ∀ u < h.cur_vars.toNat,
      vs1.tarjan_mark[u]?.getD 0#32 ≠ 0#32 →
      ∃ k < nv.toNat, (vs1.work_stk1[k]?.getD 0#32).toNat = u := by
    rw [hnv_eq]; exact htmk1
  have hsb1 : h1.scratch_buf = h.scratch_buf := congrArg FullHdrCfg.scratch_buf hfr1.hdr.cfg
  have hsc1 : h1.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr1.hdr.cfg
  have hL1_mv : (kittenLayoutOfCap h1.scratch_cap.toNat).mv32 = L.mv32 := by rw [hsc1]
  refine var_unpack_shell_wp (ArrSet h1 sweepVarArrs vs1 ⋆ R)
    (sep_cast hm1' (by ac_rfl)) ?_
  refine wp_expr_eq (by rw [hsb1, hL1_mv])
    (var_after_cone_wp hSim hSaveCore hApplyCore hUnits hClasses hDenseProp hQ hb1 hkh1 hd1 hlens1
      hfr1 hcv1 (by rw [hfuel1]; exact Nat.le_refl _) hout1_0 hrefs1 hrep1 hgu1 hcone1' hhwm1 htmk1'
      hm1')

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
