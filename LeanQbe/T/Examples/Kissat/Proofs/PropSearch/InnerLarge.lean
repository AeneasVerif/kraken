/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WatchFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WitnessHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.ArenaSplitHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerBin
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerLargeHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Large-Clause Replacement, Overflow, and Propagation Steps (`Proofs.PropSearch.InnerLarge`)

Structured QBE expressions and verified FrameCalc WP theorems for:
1. `maxLvlExactExpr` / `maxLvlExactExpr_wp`: exact `Src.PropSearch` max-level loop
   without extra `cr64`/`cbase`/`csz64` inside `THEN`.
2. `innerReplDelOvfExpr` / `innerReplDelOvfExpr_wp`: delayed-watch overflow check,
   swapping `[0]/[1]/[ri]` in `arena`, appending `[repl, other, cref]` to `delayed`, or
   exiting with `PropOvfExit`.
3. `innerReplDelExpr` / `innerReplDelExpr_wp`: optional self-replacement `J160` join wrapper
   (`modeIgnore`/`modeBeyond`) around `innerReplDelOvfExpr`.
4. `innerNoReplBodyExpr` / `innerNoReplBodyExpr_wp`: large conflict vs level-computation +
   unit assignment branch.
5. `innerNoReplExpr` / `innerNoReplExpr_wp`: keeping `(w0, cref)` on `watch_stk` plus optional
   `cref == ignoreArg` check and dispatching to `innerNoReplBodyExpr`.

Zero `Proof.*` imports (`R3`), zero `Src.*` imports, zero hub imports (`R9`), zero
`public section` (`R2`), `framecalc.check = true` (`R7`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open Std.ExtHashMap
open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

private theorem framecalc_max_u64 (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt h]

/-! ## 1. `maxLvlExactExpr` & WP Proof -/

/-- Exact `Src.PropSearch` max-level calculation when `cbase = cref64 + 3` and
`csz64 = zext csz32` are already in SSA registers before entering `if (nl_lvl < cur_lvl)`. -/
@[expose] public def maxLvlExactExpr (arenaPtr lvlPtr : BitVec 64)
    (nl_lvl cur_lvl other : BitVec 32) (cbase csz64 : BitVec 64)
    (kAlvl : BitVec 32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]])
    (fun _ => Blocks.cons (fun b => kAlvl b.1) Blocks.nil) fun Js =>
    cLet (OpCode.cmp CmpOp.ult i32 Ty.bool (by decide))
      (Arg.var nl_lvl, Arg.var cur_lvl, ()) fun c =>
      Expr.jnz (Arg.var c.1)
        (Expr.group (sig := [[i32, i64]])
          (fun Jlp =>
            Blocks.cons
              (fun b =>
                cLet (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
                  (Arg.var b.2.1, Arg.var csz64, ()) fun cond =>
                  Expr.jnz (Arg.var cond.1)
                    (cLet (OpCode.add i64) (Arg.var cbase, Arg.var b.2.1, ()) fun idx =>
                      cLet (OpCode.mul i64) (Arg.var idx.1, Arg.imm 4, ()) fun off =>
                        cLet (OpCode.add i64) (Arg.var arenaPtr, Arg.var off.1, ()) fun addr =>
                          cLd i32 (Arg.var addr.1) fun litk =>
                            Expr.group (sig := [[i32]])
                              (fun _ =>
                                Blocks.cons
                                  (fun bmax =>
                                    cLet (OpCode.add i64) (Arg.var b.2.1, Arg.imm 1, ()) fun bi1 =>
                                      Expr.jump Jlp.1 (Arg.var bmax.1, Arg.var bi1.1, ()))
                                  Blocks.nil)
                              fun Jmax =>
                              cLet (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide))
                                (Arg.var litk, Arg.var other, ()) fun cne =>
                                Expr.jnz (Arg.var cne.1)
                                  (cLet (OpCode.lshr i32) (Arg.var litk, Arg.imm 1, ()) fun v =>
                                    cLet (OpCode.zext 32 64) (Arg.var v.1, ()) fun v64 =>
                                      cLet (OpCode.mul i64) (Arg.var v64.1, Arg.imm 4, ())
                                        fun loff =>
                                        cLet (OpCode.add i64)
                                          (Arg.var lvlPtr, Arg.var loff.1, ()) fun laddr =>
                                          cLd i32 (Arg.var laddr.1) fun klvl =>
                                            Expr.group (sig := [[i32]])
                                              (fun _ =>
                                                Blocks.cons
                                                  (fun bres =>
                                                    Expr.jump Jmax.1 (Arg.var bres.1, ()))
                                                  Blocks.nil)
                                              fun Jugt =>
                                              cLet (OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide))
                                                (Arg.var klvl, Arg.var b.1, ()) fun cgt =>
                                                Expr.jnz (Arg.var cgt.1)
                                                  (Expr.jump Jugt.1 (Arg.var klvl, ()))
                                                  (Expr.jump Jugt.1 (Arg.var b.1, ())))
                                  (Expr.jump Jmax.1 (Arg.var b.1, ())))
                    (Expr.jump Js.1 (Arg.var b.1, ())))
              Blocks.nil)
          fun Jlp => Expr.jump Jlp.1 (Arg.imm 0, Arg.imm 0, ()))
        (Expr.jump Js.1 (Arg.var nl_lvl, ()))

public theorem maxLvlExactExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {arenaPtr lvlPtr cbase csz64 : BitVec 64} {nl_lvl cur_lvl other cr32 csz32 : BitVec 32}
    {ar level : List (Val i32)} {R : Mem 64 → Prop}
    {kAlvl : BitVec 32 → Expr Val Cont [i64]}
    (hcbase : cbase.toNat = cr32.toNat + 3) (hcsz64 : csz64.toNat = csz32.toNat)
    (hnl_le : nl_lvl.toNat ≤ cur_lvl.toNat)
    (hcsz_bd : cr32.toNat + 3 + csz32.toNat ≤ ar.length)
    (har_max : ar.length < 2 ^ 62)
    (hlits_bd : ∀ k < csz32.toNat,
      (ar[cr32.toNat + 3 + k]?.getD 0#32).toNat / 2 < level.length)
    (hlvl_max : level.length < 2 ^ 62)
    (hlits_le : ∀ k < csz32.toNat,
      let lk := ar[cr32.toNat + 3 + k]?.getD 0#32
      lk ≠ other → (level[lk.toNat / 2]?.getD 0#32).toNat ≤ cur_lvl.toNat)
    (hnl_large : ¬nl_lvl.toNat < cur_lvl.toNat → ∀ k < csz32.toNat,
      let lk := ar[cr32.toNat + 3 + k]?.getD 0#32
      lk ≠ other → (level[lk.toNat / 2]?.getD 0#32).toNat ≤ nl_lvl.toNat)
    (hm : (array arenaPtr ar ⋆ array lvlPtr level ⋆ R) m)
    (hk : ∀ (alvl : BitVec 32), alvl.toNat ≤ cur_lvl.toNat →
      (∀ k < csz32.toNat,
        let lk := ar[cr32.toNat + 3 + k]?.getD 0#32
        lk ≠ other → (level[lk.toNat / 2]?.getD 0#32).toNat ≤ alvl.toNat) →
      wp Γ Q X (kAlvl alvl) m) :
    wp Γ Q X
      (maxLvlExactExpr arenaPtr lvlPtr nl_lvl cur_lvl other cbase csz64 kAlvl) m := by
  unfold maxLvlExactExpr
  dsimp only [cLet, cLd]
  refine wp_join_state (fun (v : BitVec 32) => (v, ()))
    (fun v m' => m' = m ∧ v.toNat ≤ cur_lvl.toNat ∧
      ∀ k < csz32.toNat,
        let lk := ar[cr32.toNat + 3 + k]?.getD 0#32
        lk ≠ other → (level[lk.toNat / 2]?.getD 0#32).toNat ≤ v.toNat)
    (fun Js v m' ⟨hm', hle, hall⟩ => hm' ▸ hk v hle hall) (fun Js hJs => ?_)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hnl_lt : nl_lvl.toNat < cur_lvl.toNat := by assumption
        refine wp_while_state
          (proj := fun (st : BitVec 32 × BitVec 64) => (st.1, st.2, ()))
          (μ := fun st => csz32.toNat - st.2.toNat)
          (Inv := fun st m' => m' = m ∧ st.2.toNat ≤ csz32.toNat ∧
            st.1.toNat ≤ cur_lvl.toNat ∧
            ∀ k < st.2.toNat,
              let lk := ar[cr32.toNat + 3 + k]?.getD 0#32
              lk ≠ other → (level[lk.toNat / 2]?.getD 0#32).toNat ≤ st.1.toNat)
          (fun Jlp hJlp => hJlp (0#32, 0#64) m (by simp))
          (fun Jlp ⟨acc, idx⟩ m' ⟨hm', hidx_le, hacc_le, hall⟩ hJlp => ?_)
        subst m'
        have hidx_le' : idx.toNat ≤ csz32.toNat := hidx_le
        have hacc_le' : acc.toNat ≤ cur_lvl.toNat := hacc_le
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlt : idx.toNat < csz32.toNat := by rw [← hcsz64]; assumption
              have hc_idx_nat : cbase.toNat + idx.toNat = cr32.toNat + 3 + idx.toNat := by
                rw [hcbase]
              have hidx_sum : (cbase + idx).toNat = cr32.toNat + 3 + idx.toNat := by
                have := har_max
                have : cbase.toNat + idx.toNat < 2 ^ 64 := by omega
                rw [framecalc_max_u64 cbase idx this, hcbase]
              have hidx_bd : (cbase + idx).toNat < ar.length := by omega
              have hoff_eq : 4 * (cr32.toNat + 3 + idx.toNat) =
                  (cr32.toNat + 3 + idx.toNat) * 4 := Nat.mul_comm _ _
              have hl_some : ar[(cbase + idx).toNat]? =
                  some (ar[cr32.toNat + 3 + idx.toNat]?.getD 0#32) := by
                rw [hidx_sum, List.getElem?_eq_getElem (by omega), Option.getD_some]
              have hstep_dec : csz32.toNat - (idx + 1#64).toNat <
                  csz32.toNat - idx.toNat := by
                have : (idx + 1#64).toNat = idx.toNat + 1 := bv64_add1_toNat (by omega)
                omega
              let litk := ar[cr32.toNat + 3 + idx.toNat]?.getD 0#32
              have hbi1 : (idx + 1#64).toNat = idx.toNat + 1 := bv64_add1_toNat (by omega)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_join_state (fun (v : BitVec 32) => (v, ()))
                      (fun bmax m'' => m'' = m ∧ bmax.toNat ≤ cur_lvl.toNat ∧
                        (∀ k < idx.toNat,
                          let lk := ar[cr32.toNat + 3 + k]?.getD 0#32
                          lk ≠ other →
                          (level[lk.toNat / 2]?.getD 0#32).toNat ≤ bmax.toNat) ∧
                        (litk ≠ other →
                          (level[litk.toNat / 2]?.getD 0#32).toNat ≤ bmax.toNat))
                      (fun _ bmax m'' ⟨hm'', hbm_le, hbm_prev, hbm_cur⟩ => by
                        subst m''
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine hJlp (bmax, idx + 1#64) m hstep_dec
                                ⟨rfl, by rw [hbi1]; omega, hbm_le, fun k hk => ?_⟩
                              rw [hbi1] at hk
                              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkp | rfl
                              · exact hbm_prev k hkp
                              · exact hbm_cur)
                      (fun Jmax hJmax => ?_)
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hc_ne : ¬ar[cbase.toNat + idx.toNat] = other := by assumption
                          have hne : litk ≠ other := by
                            simpa [litk, hc_idx_nat,
                              List.getElem?_eq_getElem
                                (by omega : cr32.toNat + 3 + idx.toNat < ar.length)]
                              using hc_ne
                          have hbd_lvl := hlits_bd idx.toNat hlt
                          have hv64_eq : (BitVec.setWidth 64 (litk >>> 1#32)).toNat =
                              litk.toNat / 2 := bv32_lshr1_zext64_toNat litk
                          have hbd_64 :
                              4 * (BitVec.setWidth 64 (litk >>> 1#32)).toNat < 2 ^ 64 := by
                            rw [hv64_eq]; have := Nat.lt_trans hbd_lvl hlvl_max; omega
                          have hloff_eq : (BitVec.setWidth 64 (litk >>> 1#32) * 4#64).toNat =
                              (litk.toNat / 2) * 4 := by
                            rw [BitVec.toNat_mul, hv64_eq]
                            simp [Nat.mod_eq_of_lt (show (litk.toNat / 2) * 4 < 2 ^ 64 by
                              have := Nat.lt_trans hbd_lvl hlvl_max; omega)]
                          have hk_some : level[(BitVec.setWidth 64 (litk >>> 1#32)).toNat]? =
                              some (level[litk.toNat / 2]?.getD 0#32) := by
                            rw [hv64_eq, List.getElem?_eq_getElem hbd_lvl, Option.getD_some]
                          have hk_some2 : level[(BitVec.setWidth 64
                              (ar[cbase.toNat + idx.toNat] >>> 1#32)).toNat]? =
                              some (level[litk.toNat / 2]?.getD 0#32) := by
                            simpa [litk, hc_idx_nat,
                              List.getElem?_eq_getElem
                                (by omega : cr32.toNat + 3 + idx.toNat < ar.length)]
                              using hk_some
                          have hloff_eq2 : (BitVec.setWidth 64
                              (ar[cbase.toNat + idx.toNat] >>> 1#32) * 4#64).toNat =
                              (litk.toNat / 2) * 4 := by
                            simpa [litk, hc_idx_nat,
                              List.getElem?_eq_getElem
                                (by omega : cr32.toNat + 3 + idx.toNat < ar.length)]
                              using hloff_eq
                          let klvl := level[litk.toNat / 2]?.getD 0#32
                          have hklvl_le : klvl.toNat ≤ cur_lvl.toNat :=
                            hlits_le idx.toNat hlt hne
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine wp_join_state (fun (v : BitVec 32) => (v, ()))
                                  (fun bres m'' => m'' = m ∧ bres.toNat ≤ cur_lvl.toNat ∧
                                    acc.toNat ≤ bres.toNat ∧ klvl.toNat ≤ bres.toNat)
                                  (fun _ bres m'' ⟨hm'', hbr_le, ha_le, hk_le⟩ => by
                                    subst m''
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact ⟨rfl, hbr_le,
                                            fun k hk hne' =>
                                              Nat.le_trans (hall k hk hne') ha_le,
                                            fun _ => hk_le⟩)
                                  (fun Jugt hJugt => ?_)
                                have hc_ar_lt : cbase.toNat + idx.toNat < ar.length := by omega
                                have hlit_at : ar[cbase.toNat + idx.toNat]'hc_ar_lt = litk := by
                                  simp [litk, hc_idx_nat,
                                    List.getElem?_eq_getElem
                                      (by omega : cr32.toNat + 3 + idx.toNat < ar.length)]
                                have hc_lvl_lt :
                                    (ar[cbase.toNat + idx.toNat]'hc_ar_lt).toNat / 2 <
                                      level.length := by
                                  rw [hlit_at]; exact hbd_lvl
                                have hklvl_eq :
                                    level[(ar[cbase.toNat + idx.toNat]'hc_ar_lt).toNat / 2]'
                                      hc_lvl_lt = klvl := by
                                  have hstep :
                                      level[(ar[cbase.toNat + idx.toNat]'hc_ar_lt).toNat / 2]'
                                        hc_lvl_lt = level[litk.toNat / 2]'hbd_lvl := by
                                    congr 1; simp [hlit_at]
                                  rw [hstep]
                                  dsimp only [klvl]
                                  rw [List.getElem?_eq_getElem hbd_lvl, Option.getD_some]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hgt : acc.toNat <
                                          (level[(ar[cbase.toNat + idx.toNat]'hc_ar_lt).toNat /
                                            2]'hc_lvl_lt).toNat := by assumption
                                      rw [hklvl_eq] at hgt ⊢
                                      exact ⟨rfl, hklvl_le, Nat.le_of_lt hgt, Nat.le_refl _⟩
                                  · ftactic =>
                                      have hngt :
                                          (level[(ar[cbase.toNat + idx.toNat]'hc_ar_lt).toNat /
                                            2]'hc_lvl_lt).toNat ≤ acc.toNat := by assumption
                                      rw [hklvl_eq] at hngt
                                      exact ⟨rfl, hacc_le', Nat.le_refl _, hngt⟩
                      · ftactic =>
                          have hc_eq : ar[cbase.toNat + idx.toNat] = other := by assumption
                          have hle_eq : litk = other := by
                            simpa [litk, hc_idx_nat,
                              List.getElem?_eq_getElem
                                (by omega : cr32.toNat + 3 + idx.toNat < ar.length)]
                              using hc_eq
                          exact ⟨rfl, hacc_le', hall, fun hc => absurd hle_eq hc⟩
          · ftactic =>
              have hlt : ¬ idx.toNat < csz32.toNat := by rw [← hcsz64]; assumption
              have hidx_eq : idx.toNat = csz32.toNat := by omega
              exact ⟨rfl, hacc_le', fun k hk => hall k (hidx_eq ▸ hk)⟩
    · ftactic =>
        have hnl_lt : ¬ nl_lvl.toNat < cur_lvl.toNat := by assumption
        exact ⟨rfl, hnl_le, hnl_large hnl_lt⟩

/-! ## 2. `innerReplDelOvfExpr` & WP Proof -/

/-- Inner large-clause watch-replacement delayed-push branch with overflow exit: checks
`di < dlim`; if in bounds, swaps `[0]/[1]/[ri]` in `arena` (`other, repl, notLit32`),
pushes `(repl, other, cref)` to `delayed[di..di+2]`, and passes `di + 3` to `kAfterDi`;
otherwise branches to `kOvf`. -/
@[expose] public def innerReplDelOvfExpr (arenaPtr delPtr dlim : BitVec 64)
    (other repl notLit32 cref : BitVec 32) (cbase3 ri di : BitVec 64)
    (kAfterDi : BitVec 64 → Expr Val Cont [i64]) (kOvf : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  cLet (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide)) (Arg.var di, Arg.var dlim, ()) fun colt =>
    Expr.jnz (Arg.var colt.1)
      (cLet (OpCode.mul i64) (Arg.var cbase3, Arg.imm 4, ()) fun aoff0 =>
        cLet (OpCode.add i64) (Arg.var arenaPtr, Arg.var aoff0.1, ()) fun ap0 =>
          cSt i32 (Arg.var other) (Arg.var ap0.1)
            (cLet (OpCode.add i64) (Arg.var cbase3, Arg.imm 1, ()) fun cb1 =>
              cLet (OpCode.mul i64) (Arg.var cb1.1, Arg.imm 4, ()) fun aoff1 =>
                cLet (OpCode.add i64) (Arg.var arenaPtr, Arg.var aoff1.1, ()) fun ap1 =>
                  cSt i32 (Arg.var repl) (Arg.var ap1.1)
                    (cLet (OpCode.add i64) (Arg.var cbase3, Arg.var ri, ()) fun cbr =>
                      cLet (OpCode.mul i64) (Arg.var cbr.1, Arg.imm 4, ()) fun aoffr =>
                        cLet (OpCode.add i64) (Arg.var arenaPtr, Arg.var aoffr.1, ()) fun apr =>
                          cSt i32 (Arg.var notLit32) (Arg.var apr.1)
                            (cLet (OpCode.mul i64) (Arg.var di, Arg.imm 4, ()) fun doff0 =>
                              cLet (OpCode.add i64) (Arg.var delPtr, Arg.var doff0.1, ()) fun dp0 =>
                                cSt i32 (Arg.var repl) (Arg.var dp0.1)
                                  (cLet (OpCode.add i64) (Arg.var di, Arg.imm 1, ()) fun di1 =>
                                    cLet (OpCode.mul i64) (Arg.var di1.1, Arg.imm 4, ())
                                      fun doff1 =>
                                      cLet (OpCode.add i64) (Arg.var delPtr, Arg.var doff1.1, ())
                                        fun dp1 =>
                                        cSt i32 (Arg.var other) (Arg.var dp1.1)
                                          (cLet (OpCode.add i64) (Arg.var di, Arg.imm 2, ())
                                            fun di2 =>
                                            cLet (OpCode.mul i64) (Arg.var di2.1, Arg.imm 4, ())
                                              fun doff2 =>
                                              cLet (OpCode.add i64)
                                                (Arg.var delPtr, Arg.var doff2.1, ()) fun dp2 =>
                                                cSt i32 (Arg.var cref) (Arg.var dp2.1)
                                                  (cLet (OpCode.add i64) (Arg.var di, Arg.imm 3, ())
                                                    fun di3 => kAfterDi di3.1)))))))
      kOvf

public theorem innerReplDelOvfExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {ctx : PropStaticCtx}
    {hSlice : FullHdr} {vs0 : ArrVals} {hMem h : FullHdr} {vs : ArrVals}
    {notLit32 w0 cref other repl : BitVec 32} {off end_v : Nat}
    {cbase3 ri : BitVec 64} {st : PropInnerState} {R : Mem 64 → Prop}
    {kAfterDi : BitVec 64 → Expr Val Cont [i64]} {kOvf : Expr Val Cont [i64]}
    (inv : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs st)
    (hq_add2_le : st.q.toNat + 2 ≤ st.p.toNat)
    (hcbase3 : cbase3.toNat = cref.toNat + 3)
    (hcref_31 : cref.toNat < 0x80000000)
    (hcref_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcref_ng : arenaClauseGarb vs.arena cref.toNat = false)
    (hri : 2 ≤ ri.toNat ∧ ri.toNat < arenaClauseSize vs.arena cref.toNat)
    (hrep : vs.arena[cref.toNat + 3 + ri.toNat]? = some repl)
    (hl01 : (vs.arena[cref.toNat + 3]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 4]?.getD 0#32 = other) ∨
      (vs.arena[cref.toNat + 4]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 3]?.getD 0#32 = other))
    (hw0_lt : w0.toNat < 2 * h.cur_vars.toNat) (hw0_f : (w0 &&& pwBinFlag) = 0#32)
    (hrep_lt : repl.toNat < 2 * h.cur_vars.toNat) (hrep_ne : repl.toNat ≠ notLit32.toNat)
    (hoth_lt : other.toNat < 2 * h.cur_vars.toNat) (hoth_f : (other &&& pwBinFlag) = 0#32)
    (hcr_not_pref : cref.toNat ∉
      (arenaWatchLargePairs vs.watch_stk off (st.q.toNat - off)).map (·.2.toNat))
    (hcr_not_rem : cref.toNat ∉
      (arenaWatchLargePairs vs.watch_stk st.p.toNat (end_v - st.p.toNat)).map (·.2.toNat))
    (hcr_not_del : ∀ j < st.di.toNat / 3,
      (vs.delayed[3 * j + 2]?.getD 0#32).toNat ≠ cref.toNat)
    (hnol_abs : PropNoLarge hSlice vs0 → False)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m)
    (hk_ok : ∀ (vs' : ArrVals) (di' : BitVec 64) (m' : Mem 64),
      vs'.watch_stk = vs.watch_stk →
      let st' := { st with di := di' }
      PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs' st' →
      (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs' ⋆ R) m' →
      wp Γ Q X (kAfterDi di') m')
    (hk_ovf : PropOvfExit mode F0 F_cur ctx hSlice vs0 hMem h vs notLit32 w0 cref other repl
        off end_v ri st R m →
      wp Γ Q X kOvf m) :
    wp Γ Q X
      (innerReplDelOvfExpr ctx.arenaPtr ctx.delPtr ctx.dlim other repl notLit32 cref
        cbase3 ri st.di kAfterDi kOvf) m := by
  unfold innerReplDelOvfExpr
  dsimp only [cLet, cSt]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hdi_lt : st.di.toNat < ctx.dlim.toNat := by assumption
        have ⟨inv', hdi_bnd2, hdi3⟩ := propInnerInv_repl_del inv hdi_lt hcref_31 hcref_ref
          hcref_ng hri hrep hl01 hrep_lt hrep_ne hoth_lt hoth_f hcr_not_pref hcr_not_rem
          hcr_not_del hnol_abs
        have har := inv.ctx_valid.2.2.2.2.2.2.2.1
        have hdel := inv.ctx_valid.2.2.2.2.2.2.2.2.2.1
        have har_len : vs.arena.length = h.arena_cap.toNat := inv.lens .arena (by decide)
        have har_cap_lt := inv.bounds.dense.arena_cap_lt
        unfold dimacsBound at har_cap_lt
        have har_len_lt : vs.arena.length < 2 * 2 ^ 30 := by omega
        have hal_len : h.arena_len.toNat ≤ vs.arena.length := by
          rw [har_len]; exact inv.bounds.dense.arena_len_le
        have hwf := inv.nw.arena.refs_wf cref.toNat hcref_ref
        have hwf_bd : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤
            h.arena_len.toNat := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
        have hc1_to : (cbase3 + 1#64).toNat = cref.toNat + 4 := by
          rw [bv64_add1_toNat (by omega), hcbase3]
        have hcr_to : (cbase3 + ri).toNat = cref.toNat + 3 + ri.toNat := by
          have : cbase3.toNat + ri.toNat < 2 ^ 64 := by omega
          rw [framecalc_max_u64 cbase3 ri this, hcbase3]
        have har_0_bd : cbase3.toNat < vs.arena.length := by omega
        have har_1_bd : (cbase3 + 1#64).toNat < vs.arena.length := by omega
        have har_r_bd : (cbase3 + ri).toNat < vs.arena.length := by omega
        have hdi1_to : (st.di + 1#64).toNat = st.di.toNat + 1 := bv64_add1_toNat (by omega)
        have hdi2_to : (st.di + 2#64).toNat = st.di.toNat + 2 := bv64_add2_toNat (by omega)
        have hdel_len : vs.delayed.length = 3 * h.delayed_cap.toNat :=
          inv.lens .delayed (by decide)
        have hdcap_lt := inv.bounds.delayed_cap_lt
        unfold dimacsBound at hdcap_lt
        have hdel_len_lt : vs.delayed.length < 6 * 2 ^ 30 := by omega
        have hdel_0_bd : st.di.toNat < vs.delayed.length := by omega
        have hdel_1_bd : (st.di + 1#64).toNat < vs.delayed.length := by omega
        have hdel_2_bd : (st.di + 2#64).toNat < vs.delayed.length := by omega
        have hma := arrSet_carve_ar_del har hdel hm
        clear hm
        sym =>
          fsteps_nogrp
          · ftactic =>
              let ar' := ((vs.arena.set (cref.toNat + 3) other).set (cref.toNat + 4) repl).set
                (cref.toNat + 3 + ri.toNat) notLit32
              let del' := ((vs.delayed.set st.di.toNat repl).set (st.di.toNat + 1) other).set
                (st.di.toNat + 2) cref
              let vs' := (vs.set .arena ar').set .delayed del'
              have hpres : ∀ a, ¬a ∈ [ArrayFieldTag.arena, ArrayFieldTag.delayed] →
                  vs'.get a = vs.get a := fun a ha => by
                cases a <;> first | exact False.elim (ha (by decide)) | rfl
              refine hk_ok vs' (st.di + 3#64) _ rfl inv' ?_
              refine @pack_ar3_del3 ctx hMem h vs vs' R _ ?pa3 ?pa2 ?pa1 ?pd3 ?pd2 ?pd1
                har hdel hpres cbase3.toNat (cbase3.toNat + 1) (cbase3.toNat + ri.toNat)
                st.di.toNat (st.di.toNat + 1) (st.di.toNat + 2) other repl notLit32
                repl other cref ?ha3 ?ha2 ?ha1 ?hd3 ?hd2 ?hd1 ?ha_eq ?hd_eq ?hm
              case ha1 => assumption
              case ha2 => assumption
              case ha3 => assumption
              case hd1 => assumption
              case hd2 => assumption
              case hd3 => assumption
              case ha_eq =>
                dsimp only [vs', ar', ArrVals.set, ArrVals.get]
                rw [hcbase3, Nat.add_assoc]
              case hd_eq => rfl
              case hm => framecalc
    · ftactic =>
        have hdi_lt : ¬ st.di.toNat < ctx.dlim.toNat := by assumption
        have har_len : vs.arena.length = h.arena_cap.toNat := inv.lens .arena (by decide)
        have hal_len : h.arena_len.toNat ≤ vs.arena.length := by
          rw [har_len]; exact inv.bounds.dense.arena_len_le
        have hwf := inv.nw.arena.refs_wf cref.toNat hcref_ref
        have hwf_bd : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤
            h.arena_len.toNat := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
        have hfit : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length := by
          omega
        have hl0_some : vs.arena[cref.toNat + 3]? =
            some (vs.arena[cref.toNat + 3]?.getD 0#32) := by
          simp [List.getElem?_eq_getElem (by omega : cref.toNat + 3 < vs.arena.length)]
        have hl1_some : vs.arena[cref.toNat + 4]? =
            some (vs.arena[cref.toNat + 4]?.getD 0#32) := by
          simp [List.getElem?_eq_getElem (by omega : cref.toNat + 4 < vs.arena.length)]
        have hrep_ne_oth : repl.toNat ≠ other.toNat := by
          have hp := List.pairwise_iff_getElem.mp (inv.nd cref.toNat hcref_ref hcref_ng)
          have hlits_len : (arenaClauseLits vs.arena cref.toNat).length =
              arenaClauseSize vs.arena cref.toNat := by
            simp [arenaClauseLits]; omega
          have hget : ∀ k (hk : k < (arenaClauseLits vs.arena cref.toNat).length),
              (arenaClauseLits vs.arena cref.toNat)[k] =
                (vs.arena[cref.toNat + 3 + k]?.getD 0#32).toNat := fun k hk => by
            simp [arenaClauseLits,
              List.getElem?_eq_getElem (by omega : cref.toNat + 3 + k < vs.arena.length)]
          have hri_lt_l : ri.toNat < (arenaClauseLits vs.arena cref.toNat).length := by omega
          have hrep_at : (arenaClauseLits vs.arena cref.toNat)[ri.toNat] = repl.toNat := by
            rw [hget _ hri_lt_l, hrep, Option.getD_some]
          rcases hl01 with ⟨_, h4⟩ | ⟨_, h3⟩
          · have h1_lt : 1 < (arenaClauseLits vs.arena cref.toNat).length := by omega
            have hne := hp 1 ri.toNat (by simpa) (by simpa) (by omega)
            simp only [List.getElem_map] at hne
            have h1_at : (arenaClauseLits vs.arena cref.toNat)[1] = other.toNat := by
              rw [hget 1 h1_lt, Nat.add_assoc, h4]
            rw [← hrep_at, ← h1_at]; intro heq; exact hne (heq ▸ rfl)
          · have h0_lt : 0 < (arenaClauseLits vs.arena cref.toNat).length := by omega
            have hne := hp 0 ri.toNat (by simpa) (by simpa) (by omega)
            simp only [List.getElem_map] at hne
            have h0_at : (arenaClauseLits vs.arena cref.toNat)[0] = other.toNat := by
              rw [hget 0 h0_lt, Nat.add_zero, h3]
            rw [← hrep_at, ← h0_at]; intro heq; exact hne (heq ▸ rfl)
        have hcr_not_wlp : cref.toNat ∉ (arenaWatchLargePairs vs.watch_stk
            (watchOff vs.watch_vec repl.toNat)
            (watchSize vs.watch_vec repl.toNat)).map (·.2.toNat) :=
          otherWlp_skip_cref_not_mem (inv.other_wlp repl.toNat hrep_lt hrep_ne) hcref_ng
            hl0_some hl1_some (Or.imp (fun h => h.1) (fun h => h.1) hl01)
            (by
              rcases hl01 with ⟨h3, h4⟩ | ⟨h4, h3⟩
              · rw [← h3, ← h4]; apply BitVec.eq_of_getLsbD_eq; intro i
                simp [BitVec.getLsbD_xor, Bool.xor_comm]
              · rw [← h3, ← h4]; apply BitVec.eq_of_getLsbD_eq; intro i
                simp [BitVec.getLsbD_xor])
            hrep_ne hrep_ne_oth
        exact hk_ovf
          { inv_ovf := inv
            q_add2_le_p := hq_add2_le
            dlim_le := Nat.le_of_not_lt hdi_lt
            cref_lt31 := hcref_31
            cref_ref := hcref_ref
            cref_ng := hcref_ng
            csz_ge3 := hwf.2.1
            ri_ge2 := hri.1
            ri_lt := hri.2
            w0_lt := hw0_lt
            w0_flag := hw0_f
            repl_lt := hrep_lt
            repl_ne_not := hrep_ne
            other_lt := hoth_lt
            other_flag := hoth_f
            ar_lits := ⟨hl01, hrep⟩
            cref_not_pref := hcr_not_pref
            cref_not_rem := hcr_not_rem
            cref_not_del := hcr_not_del
            cref_not_other_wlp := hcr_not_wlp
            no_large_absurd := hnol_abs
            mem := hm }

/-! ## 3. `innerReplDelExpr` & WP Proof -/

/-- Full watch-replacement dispatch (`hasReplSelf = true` wraps `innerReplDelOvfExpr` in
the `repl == notLit32` check + `J160` 7-arg join; `hasReplSelf = false` calls
`innerReplDelOvfExpr` directly). -/
@[expose] public def innerReplDelExpr (hasReplSelf : Bool) (ctx : PropStaticCtx)
    (wstkPtr : BitVec 64) (other repl notLit32 cref : BitVec 32)
    (cbase3 ri : BitVec 64) (st : PropInnerState) (tk2 p2 : BitVec 64)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64])
    (kOvf : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  if hasReplSelf then
    Expr.group (sig := [[i64, i64, Ty.bool, i32, i32, i32, i64]])
      (fun _ =>
        Blocks.cons
          (fun b =>
            Expr.jump jLp (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl, Arg.var tk2,
              Arg.var p2, Arg.var b.1, Arg.var b.2.1, ()))
          Blocks.nil)
      fun J160 =>
      cLet (OpCode.cmp CmpOp.eq i32 Ty.bool (by decide)) (Arg.var repl, Arg.var notLit32, ())
        fun ceq =>
        Expr.jnz (Arg.var ceq.1)
          (cLet (OpCode.mul i64) (Arg.var cbase3, Arg.imm 4, ()) fun aoff0 =>
            cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var aoff0.1, ()) fun ap0 =>
              cSt i32 (Arg.var other) (Arg.var ap0.1)
                (cLet (OpCode.add i64) (Arg.var cbase3, Arg.imm 1, ()) fun cb1 =>
                  cLet (OpCode.mul i64) (Arg.var cb1.1, Arg.imm 4, ()) fun aoff1 =>
                    cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var aoff1.1, ()) fun ap1 =>
                      cSt i32 (Arg.var repl) (Arg.var ap1.1)
                        (cLet (OpCode.add i64) (Arg.var cbase3, Arg.var ri, ()) fun cbr =>
                          cLet (OpCode.mul i64) (Arg.var cbr.1, Arg.imm 4, ()) fun aoffr =>
                            cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var aoffr.1, ())
                              fun apr =>
                              cSt i32 (Arg.var notLit32) (Arg.var apr.1)
                                (cLet (OpCode.mul i64) (Arg.var st.q, Arg.imm 4, ()) fun qoff =>
                                  cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var qoff.1, ())
                                    fun qp0 =>
                                    cSt i32 (Arg.var other) (Arg.var qp0.1)
                                      (cLet (OpCode.add i64) (Arg.var st.q, Arg.imm 1, ()) fun q1 =>
                                        cLet (OpCode.mul i64) (Arg.var q1.1, Arg.imm 4, ())
                                          fun qoff1 =>
                                          cLet (OpCode.add i64)
                                            (Arg.var wstkPtr, Arg.var qoff1.1, ()) fun qp1 =>
                                            cSt i32 (Arg.var cref) (Arg.var qp1.1)
                                              (cLet (OpCode.add i64) (Arg.var st.q, Arg.imm 2, ())
                                                fun q2 =>
                                                Expr.jump J160.1 (Arg.var q2.1, Arg.var st.di,
                                                  Arg.imm false, Arg.imm 0, Arg.imm 0, Arg.imm 0,
                                                  Arg.imm 0, ())))))))
          (innerReplDelOvfExpr ctx.arenaPtr ctx.delPtr ctx.dlim other repl notLit32 cref cbase3 ri
            st.di (fun di' => Expr.jump J160.1 (Arg.var st.q, Arg.var di', Arg.imm false,
              Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ())) kOvf)
  else
    innerReplDelOvfExpr ctx.arenaPtr ctx.delPtr ctx.dlim other repl notLit32 cref cbase3 ri st.di
      (fun di' => Expr.jump jLp (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
        Arg.var tk2, Arg.var p2, Arg.var st.q, Arg.var di', ())) kOvf

/-- WP proof for `innerReplDelExpr` (`J160` join when `hasReplSelf = true`, direct tail when
`hasReplSelf = false`). Here `inv`, `hcr_not_rem`, and `hk_ovf` are at the post-advance loop
state `{ st with ticks := tk2, p := p2 }` produced by `propInnerInv_set_srch`. -/
public theorem innerReplDelExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hasReplSelf : Bool} {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ctx : PropStaticCtx} {hSlice : FullHdr} {vs0 : ArrVals} {hMem h : FullHdr} {vs : ArrVals}
    {wstkPtr cbase3 ri tk2 p2 : BitVec 64} {notLit32 w0 cref other repl : BitVec 32}
    {off end_v : Nat} {st : PropInnerState} {R : Mem 64 → Prop}
    {jLp : Cont [i64, i64, i64, i64, i64, i64, i64]}
    {kOvf : Expr Val Cont [i64]}
    (inv : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs
      { st with ticks := tk2, p := p2 })
    (hcbase3 : cbase3.toNat = cref.toNat + 3)
    (hcref_31 : cref.toNat < 0x80000000)
    (hcref_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcref_ng : arenaClauseGarb vs.arena cref.toNat = false)
    (hri : 2 ≤ ri.toNat ∧ ri.toNat < arenaClauseSize vs.arena cref.toNat)
    (hrep : vs.arena[cref.toNat + 3 + ri.toNat]? = some repl)
    (hl01 : (vs.arena[cref.toNat + 3]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 4]?.getD 0#32 = other) ∨
      (vs.arena[cref.toNat + 4]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 3]?.getD 0#32 = other))
    (hw0_lt : w0.toNat < 2 * h.cur_vars.toNat) (hw0_f : (w0 &&& pwBinFlag) = 0#32)
    (hrep_lt : repl.toNat < 2 * h.cur_vars.toNat) (hrep_ne : repl.toNat ≠ notLit32.toNat)
    (hoth_lt : other.toNat < 2 * h.cur_vars.toNat) (hoth_f : (other &&& pwBinFlag) = 0#32)
    (hcr_not_pref : cref.toNat ∉
      (arenaWatchLargePairs vs.watch_stk off (st.q.toNat - off)).map (·.2.toNat))
    (hcr_not_rem : cref.toNat ∉
      (arenaWatchLargePairs vs.watch_stk p2.toNat (end_v - p2.toNat)).map (·.2.toNat))
    (hcr_not_del : ∀ j < st.di.toNat / 3,
      (vs.delayed[3 * j + 2]?.getD 0#32).toNat ≠ cref.toNat)
    (hnol_abs : PropNoLarge hSlice vs0 → False)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m)
    (hk_loop : ∀ (vs' : ArrVals) (di' : BitVec 64) (m' : Mem 64),
      let st' := { st with ticks := tk2, p := p2, di := di' }
      PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs' st' →
      (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs' ⋆ R) m' →
      jLp (st'.tend, st'.unass, st'.unfl, st'.ticks, st'.p, st'.q, st'.di, ()) m')
    (hk_ovf : PropOvfExit mode F0 F_cur ctx hSlice vs0 hMem h vs notLit32 w0 cref other repl
        off end_v ri { st with ticks := tk2, p := p2 } R m →
      wp Γ Q X kOvf m)
    (hq_add2_le : st.q.toNat + 2 ≤ p2.toNat) :
    wp Γ Q X
      (innerReplDelExpr hasReplSelf ctx wstkPtr other repl notLit32 cref cbase3 ri st tk2 p2
        jLp kOvf) m := by
  unfold innerReplDelExpr
  dsimp only [cLet, cSt]
  let st1 : PropInnerState := { st with ticks := tk2, p := p2 }
  cases hasReplSelf
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine innerReplDelOvfExpr_wp (st := st1) inv hq_add2_le hcbase3 hcref_31 hcref_ref hcref_ng
      hri hrep hl01
      hw0_lt hw0_f hrep_lt hrep_ne hoth_lt hoth_f hcr_not_pref hcr_not_rem hcr_not_del hnol_abs hm
      (fun vs' di' m' _ inv' hm' => ?_) hk_ovf
    sym =>
      fsteps_nogrp
      · ftactic => exact hk_loop vs' di' m' inv' hm'
  · simp only [↓reduceIte]
    refine wp_join_state
      (fun (p : BitVec 64 × BitVec 64) => (p.1, p.2, false, 0#32, 0#32, 0#32, 0#64, ()))
      (fun p m' => p.1 = st.q ∧ ∃ vs', vs'.watch_stk = vs.watch_stk ∧
        let st' := { st1 with di := p.2 }
        PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs' st' ∧
        (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs' ⋆ R) m')
      (fun J160 p m' ⟨hq, vs', _, inv', hm'⟩ => by
        rcases p with ⟨q', di'⟩
        dsimp only at hq
        subst hq
        sym =>
          fsteps_nogrp
          · ftactic => exact hk_loop vs' di' m' inv' hm')
      (fun J160 hJ160 => ?_)
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine innerReplDelOvfExpr_wp (st := st1) inv hq_add2_le hcbase3 hcref_31 hcref_ref
            hcref_ng hri hrep
            hl01 hw0_lt hw0_f hrep_lt hrep_ne hoth_lt hoth_f hcr_not_pref hcr_not_rem hcr_not_del
            hnol_abs hm (fun vs' di' m' hwstk' inv' hm' => ?_) hk_ovf
          exact hJ160 (st.q, di') m' ⟨rfl, vs', hwstk', inv', hm'⟩

/-! ## 4. `innerNoReplBodyExpr` & WP Proof -/

private theorem propInnerInv_assignCore_large {mode : PropSearchMode} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {hSlice : FullHdr} {vs0 : ArrVals}
    {hMem h h' : FullHdr}
    {vs vs' : ArrVals} {notLit32 alvl : BitVec 32} {off end_v : Nat}
    {st : PropInnerState} {unfl' tk2 p2 q2 : BitVec 64}
    (inv : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs st)
    (hh' : h' = h.set_trail_end (h.trail_end + 1#64))
    (hb' : PropSearchHdrBounds h')
    (hl' : ArrLensOk h' propSearchArrs vs')
    (hw' : CoreWitnessInv F0 F_cur (emptyWatchHdr h') (emptyWatchArrs h' vs'))
    (hte' : PropTrailExt h h' vs vs')
    (hrsn' : PropTrailRsnsPres h vs vs')
    (hvlp' : PropValsLvlPres h vs vs')
    (hun_arr : ∀ a, ¬a ∈ [ArrayFieldTag.values, ArrayFieldTag.flags, ArrayFieldTag.level,
      ArrayFieldTag.reason, ArrayFieldTag.trail, ArrayFieldTag.trail_pos,
      ArrayFieldTag.phases, ArrayFieldTag.q_prev, ArrayFieldTag.q_next,
      ArrayFieldTag.heap, ArrayFieldTag.pos] → vs'.get a = vs.get a)
    (hale : alvl.toNat ≤ ctx.cur_lvl32.toNat)
    (hufl' : unfl' = if alvl = 0#32 then st.unfl + 1#64 else st.unfl)
    (hp2_eq : p2.toNat = st.p.toNat) (hq2_eq : q2.toNat = st.q.toNat) :
    let st' : PropInnerState :=
      ⟨st.tend + 1#64, st.unass - 1#64, unfl', tk2, p2, q2, st.di⟩
    PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h' vs' st' := by
  intro st'
  have har_eq : vs'.arena = vs.arena := hun_arr .arena (by decide)
  have hwv_eq : vs'.watch_vec = vs.watch_vec := hun_arr .watch_vec (by decide)
  have hws_eq : vs'.watch_stk = vs.watch_stk := hun_arr .watch_stk (by decide)
  have hdl_eq : vs'.delayed = vs.delayed := hun_arr .delayed (by decide)
  have hcfg' : hSlice.CfgEq h' := by rw [hh']; exact inv.cfg_eq
  have hctx' : PropStaticCtx.Valid mode ctx h' := by
    rw [hh']; exact PropStaticCtx.valid_congr inv.ctx_valid rfl rfl rfl
  have hsync' : h'.trail_end = st'.tend ∧ h'.cur_vars = hSlice.cur_vars ∧
      h'.max_vars = hSlice.max_vars ∧ h'.arena_len = hSlice.arena_len ∧
      h'.wlen = hSlice.wlen ∧ h'.wusable = hSlice.wusable ∧
      h'.cur_level = hSlice.cur_level ∧ h'.dense_mode = 0#64 ∧
      h'.inconsistent = hSlice.inconsistent ∧ h'.oom = 0#64 ∧ h'.probing = hSlice.probing ∧
      h'.confl_type = hSlice.confl_type ∧ h'.confl_ref = hSlice.confl_ref ∧
      h'.confl_lit0 = hSlice.confl_lit0 ∧ h'.confl_lit1 = hSlice.confl_lit1 ∧
      h'.search_ticks = hSlice.search_ticks := by
    have hs := inv.hdr_sync
    rw [hh']
    dsimp only [FullHdr.set_trail_end]
    exact ⟨by simp [st', hs.1], hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hn_vals : vs'.values[notLit32.toNat]?.getD 0#8 = 255#8 := by
    rw [hte'.values_pres notLit32.toNat inv.not_lt (by rw [inv.not_false]; decide)]
    exact inv.not_false
  have hn_trail : ∃ k < st'.tend.toNat, (vs'.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1 := by
    obtain ⟨k, hk, htk⟩ := inv.not_on_trail
    refine ⟨k, ?_, ?_⟩
    · rw [← hsync'.1]
      exact Nat.lt_of_lt_of_le (by rw [inv.hdr_sync.1]; exact hk) hte'.trail_end_ge
    · rw [hte'.trail_pres k (by rw [inv.hdr_sync.1]; exact hk)]; exact htk
  have hn_lvl : (vs'.level[notLit32.toNat / 2]?.getD 0#32).toNat ≤ h'.cur_level.toNat := by
    obtain ⟨k, hk, htk⟩ := inv.not_on_trail
    have hk_h : k < h.trail_end.toNat := by rw [inv.hdr_sync.1]; exact hk
    have hdiv : (vs.trail[k]?.getD 0#32).toNat / 2 = notLit32.toNat / 2 := by
      rw [htk]; exact nat_xor1_div2 notLit32.toNat
    have hlp := hte'.level_pres k hk_h
    rw [hdiv] at hlp
    rw [hlp, show h'.cur_level = h.cur_level by rw [hh']; rfl]
    exact inv.not_lvl_ok
  exact
    { ctx_valid := hctx'
      cfg_mem := inv.cfg_mem
      mem_sync := inv.mem_sync
      cfg_eq := hcfg'
      hdr_sync := hsync'
      hdr_pres := by rw [hh']; exact inv.hdr_pres.trans (propSearchHdrPres_set_trail_end _ _)
      mem_pres := inv.mem_pres
      mem_tp := inv.mem_tp
      bounds := hb'
      lens := hl'
      unowned := fun a ha => by
        have hnot : a ∉ [.values, .flags, .level, .reason, .trail, .trail_pos, .phases,
            .q_prev, .q_next, .heap, .pos] := by
          intro hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ha (by decide)
        exact (hun_arr a hnot).trans (inv.unowned a ha)
      nw := hw'
      nd := by rw [har_eq, hsync'.2.2.2.1, ← inv.hdr_sync.2.2.2.1]; exact inv.nd
      srch_ok := by rw [har_eq, hsync'.2.2.2.1, ← inv.hdr_sync.2.2.2.1]; exact inv.srch_ok
      perm_eq := by rw [hsync'.2.2.2.1, ← inv.hdr_sync.2.2.2.1, har_eq]; exact inv.perm_eq
      trail_ext := propTrailExt_trans inv.hdr_sync.2.1 inv.trail_ext hte'
      rsns_pres := propTrailRsnsPres_trans inv.trail_ext inv.rsns_pres hrsn'
      vals_lvl_pres := propValsLvlPres_trans inv.hdr_sync.2.1 inv.vals_lvl_pres hvlp'
      no_large := fun hnol => by
        have h0 := inv.no_large hnol
        dsimp only [InnerNoLarge] at h0 ⊢
        dsimp only [st']
        rw [show h'.cur_vars = h.cur_vars from by rw [hh']; rfl,
          hwv_eq, hws_eq, hp2_eq, hq2_eq]
        exact h0
      split_w := by
        dsimp only [st']
        rw [har_eq, hwv_eq, hws_eq, hp2_eq, hq2_eq, hsync'.2.1, ← inv.hdr_sync.2.1,
          hsync'.2.2.2.1, ← inv.hdr_sync.2.2.2.1, hsync'.2.2.2.2.1, ← inv.hdr_sync.2.2.2.2.1]
        exact inv.split_w
      split_pairs := by
        dsimp only [st']
        rw [har_eq, hws_eq, hp2_eq, hq2_eq, hsync'.2.1, ← inv.hdr_sync.2.1,
          hsync'.2.2.2.1, ← inv.hdr_sync.2.2.2.1]
        exact inv.split_pairs
      other_wlp := by
        rw [har_eq, hwv_eq, hws_eq, hsync'.2.1, ← inv.hdr_sync.2.1,
          hsync'.2.2.2.1, ← inv.hdr_sync.2.2.2.1]
        exact inv.other_wlp
      del_ok := by
        rw [har_eq, hdl_eq, hsync'.2.1, ← inv.hdr_sync.2.1, hsync'.2.2.2.1, ← inv.hdr_sync.2.2.2.1]
        exact inv.del_ok
      del_pairs := by
        rw [har_eq, hwv_eq, hws_eq, hdl_eq, hsync'.2.1, ← inv.hdr_sync.2.1,
          hsync'.2.2.2.1, ← inv.hdr_sync.2.2.2.1]
        exact inv.del_pairs
      del_zero := fun hc0 => by rw [hdl_eq]; exact inv.del_zero hc0
      not_lt := by rw [hsync'.2.1, ← inv.hdr_sync.2.1]; exact inv.not_lt
      not_false := hn_vals
      not_lvl_ok := hn_lvl
      not_on_trail := hn_trail
      unfl_eq := fun hh0 => by
        dsimp only [st']
        have hhz : h.cur_level = 0#64 := by rw [hh'] at hh0; exact hh0
        have hcz : ctx.cur_lvl32 = 0#32 :=
          (bv32_cur_lvl_zero_iff inv.bounds inv.nw inv.ctx_valid).mpr hhz
        have hal0 : alvl = 0#32 := by
          rw [hcz] at hale; simp at hale; exact BitVec.eq_of_toNat_eq hale
        rw [hufl', ite_eq_left hal0, inv.unfl_eq hhz]
        exact bv64_add_sub_one _ _ _
      unass_eq := by dsimp only [st']; rw [inv.unass_eq]; exact bv64_sub_sub_one _ _ _
      del_mul3 := inv.del_mul3
      del_bound := by rw [hdl_eq]; exact inv.del_bound
      del_not_rem := fun j hj hmem => by
        dsimp only [st'] at hj hmem
        rw [hws_eq, hdl_eq, hp2_eq] at hmem
        exact inv.del_not_rem j hj hmem }

/-- Inner large-clause no-replacement body: if `ov < 0`, records type-2 conflict (or skips
to `jLp` when `stopOnConfl = false`); otherwise computes max level (`maxLvlExactExpr`)
and assigns `other` with reason `cref` via `assignCoreExpr`. -/
@[expose] public def innerNoReplBodyExpr (dynProb stopOnConfl : Bool) (ctx : PropStaticCtx)
    (ov : BitVec 8) (other notLit32 cref : BitVec 32) (cbase3 csz64 : BitVec 64)
    (nl_lvl : BitVec 32) (st : PropInnerState) (p2 q2 : BitVec 64)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64])
    (kConflLarge : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  cLet (OpCode.trunc 32 8) (Arg.imm 0, ()) fun z8 =>
    cLet (OpCode.sext 8 32) (Arg.var ov, ()) fun ov32 =>
      cLet (OpCode.sext 8 32) (Arg.var z8.1, ()) fun z32 =>
        cLet (OpCode.cmp CmpOp.slt i32 Ty.bool (by decide))
          (Arg.var ov32.1, Arg.var z32.1, ()) fun cslt =>
          Expr.jnz (Arg.var cslt.1)
            (if stopOnConfl then
              cLet (OpCode.add i64) (Arg.var ctx.hp, Arg.imm 528, ()) fun ctp =>
                cSt i64 (Arg.imm 2) (Arg.var ctp.1)
                  (cLet (OpCode.zext 32 64) (Arg.var cref, ()) fun cr64 =>
                    cLet (OpCode.add i64) (Arg.var ctx.hp, Arg.imm 176, ()) fun crp =>
                      cSt i64 (Arg.var cr64.1) (Arg.var crp.1)
                        (kConflLarge st.ticks p2 q2))
            else
              Expr.jump jLp (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl, Arg.var st.ticks,
                Arg.var p2, Arg.var q2, Arg.var st.di, ()))
            (cLet (OpCode.add i64) (Arg.var st.ticks, Arg.imm 1, ()) fun tk2 =>
              maxLvlExactExpr ctx.arenaPtr ctx.lvlPtr nl_lvl ctx.cur_lvl32 other cbase3 csz64
                fun alvl =>
                assignCoreExpr dynProb false ctx other notLit32 cref alvl st.tend st.unass
                  st.unfl fun unass1 tend1 unfl' =>
                  Expr.jump jLp (Arg.var tend1, Arg.var unass1, Arg.var unfl', Arg.var tk2.1,
                    Arg.var p2, Arg.var q2, Arg.var st.di, ()))

public theorem innerNoReplBodyExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {ctx : PropStaticCtx}
    {hSlice : FullHdr} {vs0 : ArrVals} {hMem h : FullHdr} {vs : ArrVals} {ov : BitVec 8}
    {other notLit32 cref nl_lvl : BitVec 32} {cbase3 csz64 : BitVec 64}
    {off end_v : Nat} {st : PropInnerState} {R : Mem 64 → Prop}
    {jLp : Cont [i64, i64, i64, i64, i64, i64, i64]}
    {kConflLarge : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (inv : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs st)
    (hcref_31 : cref.toNat < 0x80000000)
    (hcref_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcref_ng : arenaClauseGarb vs.arena cref.toNat = false)
    (hcbase3 : cbase3.toNat = cref.toNat + 3)
    (hcsz64 : csz64.toNat = arenaClauseSize vs.arena cref.toNat)
    (hl01 : (vs.arena[cref.toNat + 3]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 4]?.getD 0#32 = other) ∨
      (vs.arena[cref.toNat + 4]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 3]?.getD 0#32 = other))
    (hrest_f : ∀ r, 2 ≤ r → r < arenaClauseSize vs.arena cref.toNat →
      vs.values[(vs.arena[cref.toNat + 3 + r]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8)
    (hoth_lt : other.toNat < 2 * h.cur_vars.toNat)
    (hov_eq : ov = vs.values[other.toNat]?.getD 0#8)
    (hov_nf : ov = 0#8 ∨ ov = 0xFF#8)
    (hnl_lvl : nl_lvl = vs.level[notLit32.toNat / 2]?.getD 0#32)
    (hc_ign : mode.useIgnore = true → BitVec.setWidth 64 cref ≠ ctx.ignore_ref)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m)
    (hk_loop : ∀ (hMem' h' : FullHdr) (vs' : ArrVals) (st' : PropInnerState) (m' : Mem 64),
      PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem' notLit32 off end_v h' vs' st' →
      hMem'.confl_lit0 = hMem.confl_lit0 → hMem'.confl_lit1 = hMem.confl_lit1 →
      st'.p = st.p →
      (Eq (hMem'.At ctx.hp) ⋆ ArrSet h' propSearchArrs vs' ⋆ R) m' →
      jLp (st'.tend, st'.unass, st'.unfl, st'.ticks, st'.p, st'.q, st'.di, ()) m')
    (hk_confl : ∀ (hMem' h' : FullHdr) (m' : Mem 64),
      mode.stopOnConfl = true →
      PropConflictExit mode F0 F_cur ctx hSlice vs0 notLit32 off hMem' h' vs
        st.tend st.unass st.unfl st.ticks st.p st.q st.di R m' →
      end_v = off + watchSize vs.watch_vec notLit32.toNat →
      wp Γ Q X (kConflLarge st.ticks st.p st.q) m') :
    wp Γ Q X
      (innerNoReplBodyExpr mode.dynProb mode.stopOnConfl ctx ov other notLit32 cref
        cbase3 csz64 nl_lvl st st.p st.q jLp kConflLarge) m := by
  unfold innerNoReplBodyExpr
  dsimp only [cLet, cSt]
  have hov_dom : ov = 0#8 ∨ ov = 1#8 ∨ ov = 255#8 := by rcases hov_nf with rfl | rfl <;> simp
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hov255 : ov = 0xFF#8 := (bv8_slt0_iff hov_dom).mp (by assumption)
        subst hov255
        cases hstop : mode.stopOnConfl
        · simp only [Bool.false_eq_true, ↓reduceIte]
          sym =>
            fsteps_nogrp
            · ftactic => exact hk_loop hMem h vs st m inv rfl rfl rfl hm
        · simp only [↓reduceIte]
          have har_len : vs.arena.length = h.arena_cap.toNat := inv.lens .arena (by decide)
          have hal_len : h.arena_len.toNat ≤ vs.arena.length := by
            rw [har_len]; exact inv.bounds.dense.arena_len_le
          have hwf := inv.nw.arena.refs_wf cref.toNat hcref_ref
          have hsz_ge3 : 3 ≤ arenaClauseSize vs.arena cref.toNat := hwf.2.1
          have hwf_bd : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤
              h.arena_len.toNat := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
          have hfit : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤
              vs.arena.length := by omega
          have hl0_some : vs.arena[cref.toNat + 3]? =
              some (vs.arena[cref.toNat + 3]?.getD 0#32) := by
            simp [List.getElem?_eq_getElem (by omega : cref.toNat + 3 < vs.arena.length)]
          have hl1_some : vs.arena[cref.toNat + 4]? =
              some (vs.arena[cref.toNat + 4]?.getD 0#32) := by
            simp [List.getElem?_eq_getElem (by omega : cref.toNat + 4 < vs.arena.length)]
          have hoth_eq : other = (vs.arena[cref.toNat + 3]?.getD 0#32) ^^^
              (vs.arena[cref.toNat + 4]?.getD 0#32) ^^^ notLit32 := by
            rcases hl01 with ⟨h3, h4⟩ | ⟨h4, h3⟩
            · rw [h3, h4, BitVec.xor_comm notLit32 other, BitVec.xor_assoc, BitVec.xor_self,
                BitVec.xor_zero]
            · rw [h3, h4, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
          have hall_f := large_clause_falsified hfit (Or.imp (·.1) (·.1) hl01) hoth_eq
            hl0_some hl1_some inv.not_false (by rw [← hov_eq]) hrest_f
          have hconfl_ok := large_conflict_ok inv.nw hcref_31 hcref_ref hcref_ng hall_f
          sym =>
            fsteps_nogrp
            · ftactic =>
                let hMem' := (hMem.set_confl_type 2#64).set_confl_ref (BitVec.setWidth 64 cref)
                have hmem_sync' : hMem'.wlen = hSlice.wlen ∧ hMem'.wusable = hSlice.wusable ∧
                    hMem'.oom = 0#64 ∧ hMem'.confl_type ≠ 0#64 ∧
                    hMem'.probing = hSlice.probing ∧ hMem'.dense_mode = 0#64 ∧
                    hMem'.inconsistent = hSlice.inconsistent ∧ hMem'.cur_level = hSlice.cur_level ∧
                    hMem'.cur_vars = hSlice.cur_vars ∧ hMem'.max_vars = hSlice.max_vars ∧
                    hMem'.arena_len = hSlice.arena_len ∧
                    hMem'.search_ticks = hSlice.search_ticks := by
                  have ms := inv.mem_sync
                  exact ⟨ms.1, ms.2.1, ms.2.2.1,
                    by dsimp only [hMem']; simp [FullHdr.set_confl_ref, FullHdr.set_confl_type],
                    ms.2.2.2.2.1, ms.2.2.2.2.2.1,
                    ms.2.2.2.2.2.2.1, ms.2.2.2.2.2.2.2.1, ms.2.2.2.2.2.2.2.2.1,
                    ms.2.2.2.2.2.2.2.2.2.1, ms.2.2.2.2.2.2.2.2.2.2.1,
                    ms.2.2.2.2.2.2.2.2.2.2.2.1⟩
                let hC := (((h.set_confl_type 2#64).set_confl_ref
                  (BitVec.setWidth 64 cref)).set_confl_lit0 hMem.confl_lit0).set_confl_lit1
                  hMem.confl_lit1
                have hcfg_c : hSlice.CfgEq hC := inv.cfg_eq
                have hc_hdr : hC.trail_end = st.tend ∧ hC.cur_vars = hSlice.cur_vars ∧
                    hC.max_vars = hSlice.max_vars ∧ hC.arena_len = hSlice.arena_len ∧
                    hC.wlen = hSlice.wlen ∧ hC.wusable = hSlice.wusable ∧
                    hC.cur_level = hSlice.cur_level ∧ hC.dense_mode = 0#64 ∧
                    hC.inconsistent = hSlice.inconsistent ∧ hC.oom = 0#64 ∧
                    hC.probing = hSlice.probing ∧
                    hC.confl_type = hMem'.confl_type ∧ hC.confl_ref = hMem'.confl_ref ∧
                    hC.confl_lit0 = hMem'.confl_lit0 ∧ hC.confl_lit1 = hMem'.confl_lit1 ∧
                    hC.search_ticks = hSlice.search_ticks := by
                  have hs := inv.hdr_sync
                  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
                    hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
                    hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, rfl, rfl, rfl, rfl,
                    hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
                have hconfl_c : PropConflictOkW F_cur hC vs :=
                  ⟨hconfl_ok.type_ok, fun h1 => by
                    dsimp only [hC] at h1
                    simp [FullHdr.set_confl_lit1, FullHdr.set_confl_lit0,
                      FullHdr.set_confl_ref, FullHdr.set_confl_type] at h1,
                    fun _ => hconfl_ok.large rfl⟩
                have hend_eq : end_v = off + watchSize vs.watch_vec notLit32.toNat := by
                  have ho := inv.split_w.off_eq
                  have hs := inv.split_w.sz_eq
                  have hsp := inv.split_w.sz_pos
                  omega
                have hcr_ref_31 : hC.confl_ref.toNat < 2147483648 := by
                  rw [show hC.confl_ref = BitVec.setWidth 64 cref from rfl, BitVec.toNat_setWidth]
                  omega
                exact hk_confl hMem' hC _ hstop
                  { cfg_mem := inv.cfg_mem
                    mem_sync := hmem_sync'
                    cfg_eq := hcfg_c
                    hdr_sync := hc_hdr
                    hdr_pres := inv.hdr_pres.trans (propSearchHdrPres_set_confl_large _ _ _ _)
                    mem_pres := inv.mem_pres.trans (propSearchHdrPres_set_confl_large_mem _ _)
                    mem_tp := inv.mem_tp
                    bounds :=
                      { dense :=
                          { max_vars_lt := inv.bounds.dense.max_vars_lt
                            arena_cap_lt := inv.bounds.dense.arena_cap_lt
                            wcap_lt := inv.bounds.dense.wcap_lt
                            cur_vars_le := inv.bounds.dense.cur_vars_le
                            arena_len_le := inv.bounds.dense.arena_len_le
                            wlen_le := inv.bounds.dense.wlen_le
                            trail_end_le := inv.bounds.dense.trail_end_le
                            propagated_le := inv.bounds.dense.propagated_le }
                        delayed_cap_lt := inv.bounds.delayed_cap_lt }
                    lens := fun a ha => inv.lens a ha
                    unowned := inv.unowned
                    nw := by have hnw_old := inv.nw; cases hnw_old; constructor <;> assumption
                    nd := inv.nd
                    srch_ok := inv.srch_ok
                    perm_eq := inv.perm_eq
                    trail_ext := by
                      have hte_old := inv.trail_ext; cases hte_old; constructor <;> assumption
                    rsns_pres := inv.rsns_pres
                    vals_lvl_pres := inv.vals_lvl_pres
                    no_large := fun hnol => by
                      have h0 := inv.no_large hnol
                      dsimp only [InnerNoLarge] at h0 ⊢
                      rw [hend_eq] at h0
                      simpa only [show hC.cur_vars = h.cur_vars from rfl] using h0
                    other_wlp := inv.other_wlp
                    split_w := hend_eq ▸ inv.split_w
                    split_pairs := hend_eq ▸ inv.split_pairs
                    del_ok := inv.del_ok
                    del_pairs := inv.del_pairs
                    del_mul3 := inv.del_mul3
                    del_bound := inv.del_bound
                    del_zero := inv.del_zero
                    unfl_eq := inv.unfl_eq
                    unass_eq := inv.unass_eq
                    confl_ok := hconfl_c
                    not_ignored := fun _ => ⟨hcr_ref_31, fun hmu => by
                      rw [show hC.confl_ref = BitVec.setWidth 64 cref from rfl]
                      exact hc_ign hmu⟩
                    mem := by
                      rw [show ArrSet hC propSearchArrs vs = ArrSet h propSearchArrs vs by
                        simp only [ArrSet, propSearchArrs, List.map_cons, List.map_nil, arrAtom,
                          hC];
                        rfl]
                      framecalc } hend_eq
    · ftactic =>
        have hnslt : (BitVec.signExtend 32 ov).slt
            (BitVec.signExtend 32 (BitVec.truncate 8 0#32)) = false := by assumption
        have hov0 : ov = 0#8 := by
          rcases hov_nf with rfl | rfl
          · rfl
          · exact absurd hnslt (by decide)
        subst hov0
        sym =>
          fsteps_nogrp
          · ftactic =>
              have har_len : vs.arena.length = h.arena_cap.toNat := inv.lens .arena (by decide)
              have har_cap_lt := inv.bounds.dense.arena_cap_lt
              have hal_len : h.arena_len.toNat ≤ vs.arena.length := by
                rw [har_len]; exact inv.bounds.dense.arena_len_le
              have hwf := inv.nw.arena.refs_wf cref.toNat hcref_ref
              have hsz_ge3 : 3 ≤ arenaClauseSize vs.arena cref.toNat := hwf.2.1
              have hwf_bd : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤
                  h.arena_len.toNat := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
              have hfit : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤
                  vs.arena.length := by omega
              have hcsz_32 : arenaClauseSize vs.arena cref.toNat < 2 ^ 32 := by
                unfold dimacsBound at har_cap_lt; omega
              let csz32 : BitVec 32 := BitVec.ofNat 32 (arenaClauseSize vs.arena cref.toNat)
              have hcsz32_to : csz32.toNat = arenaClauseSize vs.arena cref.toNat := by
                simp [csz32, Nat.mod_eq_of_lt hcsz_32]
              have hl0_some : vs.arena[cref.toNat + 3]? =
                  some (vs.arena[cref.toNat + 3]?.getD 0#32) := by
                simp [List.getElem?_eq_getElem (by omega : cref.toNat + 3 < vs.arena.length)]
              have hl1_some : vs.arena[cref.toNat + 4]? =
                  some (vs.arena[cref.toNat + 4]?.getD 0#32) := by
                simp [List.getElem?_eq_getElem (by omega : cref.toNat + 4 < vs.arena.length)]
              have hlvl_len : vs.level.length = h.max_vars.toNat := inv.lens .level (by decide)
              have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := inv.bounds.dense.cur_vars_le
              have hmv_lt := inv.bounds.dense.max_vars_lt
              have hcur_lvl_eq : ctx.cur_lvl32.toNat = h.cur_level.toNat := by
                have hcl_le : h.cur_level.toNat ≤ h.trail_end.toNat := inv.nw.cur_level_le
                have hte_le := inv.bounds.dense.trail_end_le
                rw [inv.ctx_valid.2.2.2.2.2.2.2.2.2.2.2.2.1]
                simp only [BitVec.truncate, BitVec.toNat_setWidth]
                apply Nat.mod_eq_of_lt; unfold dimacsBound at hmv_lt; omega
              have hnl_le : nl_lvl.toNat ≤ ctx.cur_lvl32.toNat := by
                rw [hnl_lvl, hcur_lvl_eq]; exact inv.not_lvl_ok
              have hlits_bd : ∀ k < csz32.toNat,
                  (vs.arena[cref.toNat + 3 + k]?.getD 0#32).toNat / 2 < vs.level.length :=
                fun k hk => by
                  rw [hcsz32_to] at hk
                  have hm_lit := arena_lit_mem hk hfit
                  have hlt_cv : (vs.arena[cref.toNat + 3 + k]?.getD 0#32).toNat <
                      2 * h.cur_vars.toNat :=
                    inv.nw.arena.lits_lt cref.toNat hcref_ref hcref_ng _ hm_lit
                  rw [hlvl_len]
                  exact Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul (by omega)) hcv_le
              have hlits_le : ∀ k < csz32.toNat,
                  let lk := vs.arena[cref.toNat + 3 + k]?.getD 0#32
                  lk ≠ other → (vs.level[lk.toNat / 2]?.getD 0#32).toNat ≤
                    ctx.cur_lvl32.toNat := by
                intro k hk lk hne
                rw [hcsz32_to] at hk
                rcases Nat.lt_or_ge k 2 with hk2 | hk2
                · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk2) with hk0 | hk1
                  · have hk0' : k = 0 := by omega
                    subst hk0'
                    have hlk : lk = vs.arena[cref.toNat + 3]?.getD 0#32 := by simp [lk]
                    rcases hl01 with ⟨h3, _⟩ | ⟨_, h3⟩
                    · rw [hlk, h3, ← hnl_lvl]; exact hnl_le
                    · exact absurd (hlk.trans h3) hne
                  · subst hk1
                    have hlk : lk = vs.arena[cref.toNat + 4]?.getD 0#32 := by
                      simp only [lk, Nat.add_assoc]
                    rcases hl01 with ⟨_, h4⟩ | ⟨h4, _⟩
                    · exact absurd (hlk.trans h4) hne
                    · rw [hlk, h4, ← hnl_lvl]; exact hnl_le
                · have hf_lk : vs.values[lk.toNat]?.getD 0#8 = 0xFF#8 := hrest_f k hk2 hk
                  have hm_lit := arena_lit_mem hk hfit
                  have hlt_cv : lk.toNat < 2 * (emptyWatchHdr h).cur_vars.toNat :=
                    inv.nw.arena.lits_lt cref.toNat hcref_ref hcref_ng _ hm_lit
                  have hf_lk' : (emptyWatchArrs h vs).values[lk.toNat]?.getD 0#8 = 255#8 := hf_lk
                  rw [hcur_lvl_eq]
                  exact large_false_lvl_le (h := emptyWatchHdr h) (vs := emptyWatchArrs h vs)
                    inv.nw hlt_cv hf_lk'
              have hnl_large : ¬nl_lvl.toNat < ctx.cur_lvl32.toNat → ∀ k < csz32.toNat,
                  let lk := vs.arena[cref.toNat + 3 + k]?.getD 0#32
                  lk ≠ other → (vs.level[lk.toNat / 2]?.getD 0#32).toNat ≤
                    nl_lvl.toNat := by
                intro hnlt k hk lk hne
                have heq : nl_lvl.toNat = ctx.cur_lvl32.toNat := by omega
                rw [heq]; exact hlits_le k hk hne
              have hm_sw : (ArrSet h propSearchArrs vs ⋆ (Eq (hMem.At ctx.hp) ⋆ R)) m := by
                framecalc
              have hm_al := arrSet_carve_ar_lvl inv.ctx_valid.2.2.2.2.2.2.2.1
                inv.ctx_valid.2.2.1 hm_sw
              clear hm
              refine maxLvlExactExpr_wp hcbase3 (by rw [hcsz64, hcsz32_to]) hnl_le (by omega)
                (by unfold dimacsBound at har_cap_lt; omega) hlits_bd
                (by unfold dimacsBound at hmv_lt; omega) hlits_le hnl_large hm_al
                fun alvl hale hall_k => ?_
              have hm_back : (ArrSet h propSearchArrs vs ⋆ (Eq (hMem.At ctx.hp) ⋆ R)) m := by
                have hp_ar := arrSet_pack_ar_lvl inv.ctx_valid.2.2.2.2.2.2.2.1
                  inv.ctx_valid.2.2.1 hm_al
                framecalc using hp_ar
              have hoth_eq : other = (vs.arena[cref.toNat + 3]?.getD 0#32) ^^^
                  (vs.arena[cref.toNat + 4]?.getD 0#32) ^^^ notLit32 := by
                rcases hl01 with ⟨h3, h4⟩ | ⟨h4, h3⟩
                · rw [h3, h4, BitVec.xor_comm notLit32 other, BitVec.xor_assoc, BitVec.xor_self,
                    BitVec.xor_zero]
                · rw [h3, h4, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
              have hall_lits : ∀ q ∈ arenaClauseLits vs.arena cref.toNat, q ≠ other.toNat →
                  q < 2 * h.cur_vars.toNat ∧ vs.values[q]?.getD 0#8 = 0xFF#8 ∧
                  (vs.level[q / 2]?.getD 0#32).toNat ≤ alvl.toNat := fun q hq hne => by
                have hq_lt := inv.nw.arena.lits_lt cref.toNat hcref_ref hcref_ng q hq
                have hunit := large_unit_inv hfit (Or.imp (·.1) (·.1) hl01) hoth_eq
                  hl0_some hl1_some inv.not_false hrest_f q hq
                rcases hunit with hq_oth | hq_f
                · exact absurd hq_oth hne
                · have hlk_all : ∀ k < csz32.toNat,
                      let lk := vs.arena[cref.toNat + 3 + k]?.getD 0#32
                      lk ≠ other → (vs.level[lk.toNat / 2]?.getD 0#32).toNat ≤ alvl.toNat :=
                    hall_k
                  obtain ⟨k, hk_lt, hq_k⟩ : ∃ k < csz32.toNat,
                      (vs.arena[cref.toNat + 3 + k]?.getD 0#32).toNat = q := by
                    unfold arenaClauseLits at hq
                    rw [List.mem_map] at hq
                    rcases hq with ⟨w, hw, rfl⟩
                    rw [List.mem_iff_getElem] at hw
                    rcases hw with ⟨r, hr, hw_eq⟩
                    have hr_sz : r < arenaClauseSize vs.arena cref.toNat := by
                      rw [List.length_take, List.length_drop] at hr; omega
                    refine ⟨r, hcsz32_to ▸ hr_sz, ?_⟩
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, ← hw_eq]
                    simp [List.getElem_take, List.getElem_drop]
                  have hlk_ne : vs.arena[cref.toNat + 3 + k]?.getD 0#32 ≠ other := by
                    intro heq; exact hne (hq_k ▸ congrArg BitVec.toNat heq)
                  have hkl := hlk_all k hk_lt hlk_ne
                  rw [hq_k] at hkl
                  exact ⟨hq_lt, hq_f, hkl⟩
              have hoth_mem : other.toNat ∈ arenaClauseLits vs.arena cref.toNat := by
                rcases hl01 with ⟨_, h4⟩ | ⟨_, h3⟩
                · have hm1 := arena_lit_mem (r := 1) (by have := hwf.2.1; omega) hfit
                  rwa [Nat.add_assoc, h4] at hm1
                · have hm0 := arena_lit_mem (r := 0) (by have := hwf.2.1; omega) hfit
                  rwa [Nat.add_zero, h3] at hm0
              have hale_h : alvl.toNat ≤ (emptyWatchHdr h).cur_level.toNat := by
                rw [show (emptyWatchHdr h).cur_level = h.cur_level from rfl, ← hcur_lvl_eq]
                exact hale
              have hrsn_ok := large_assign_reason_ok inv.nw hcref_31 hcref_ref hcref_ng
                hoth_mem alvl hale_h hall_lits
              refine assignCoreExpr_wp (isBin := false) hDeact inv.ctx_valid
                (inv.cfg_mem.symm.trans inv.cfg_eq)
                (inv.mem_sync.2.2.2.2.2.2.2.2.1.trans inv.hdr_sync.2.1.symm)
                inv.bounds inv.lens inv.nw
                inv.ctx_valid.1 inv.ctx_valid.2.2.2.2.2.2.2.2.1 inv.ctx_valid.2.2.1
                inv.ctx_valid.2.2.2.1 inv.ctx_valid.2.2.2.2.2.1
                inv.ctx_valid.2.2.2.2.1
                inv.hdr_sync.1.symm hoth_lt (by rw [← hov_eq]) hale_h
                (fun hf => absurd hf (by decide))
                ⟨fun h0 => (hrsn_ok.2.1 h0).elim (fun h => h.2) id, fun ha => by
                  obtain ⟨h1, h2⟩ := hrsn_ok.2.2 ha
                  refine ⟨h1, ?_⟩
                  dsimp only
                  by_cases hbin : cref &&& pwBinFlag = 0#32 <;> simp [hbin] at h2 ⊢
                  exact h2⟩
                (by framecalc) ?_
              intro hMem' h' vs' unfl' hMemPres hh' hb' hl' hw' hte' hrsn' hvlp'
                hun_arr hufl' m' hm'
              have hinv'_pre := propInnerInv_assignCore_large (tk2 := st.ticks + 1#64)
                inv hh' hb' hl' hw' hte' hrsn' hvlp' hun_arr hale hufl' rfl rfl
              have hinv' := propInnerInv_hMem_pres hinv'_pre hMemPres
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rw [inv.hdr_sync.1]
                    exact hk_loop hMem' h' vs' _ m' hinv'
                      (by rw [hMemPres.exact_eq]; rfl) (by rw [hMemPres.exact_eq]; rfl) rfl
                      (by framecalc :
                        (Eq (hMem'.At ctx.hp) ⋆ ArrSet h' propSearchArrs vs' ⋆ R) m')

/-! ## 5. `innerNoReplExpr` & WP Proof -/

private theorem innerNoReplExpr_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m' : Mem 64}
    {hasIgnoreCheck : Bool} {ignoreVal : BitVec 64} {ignoreArg : Arg Val i64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {ctx : PropStaticCtx}
    {hSlice : FullHdr} {vs0 : ArrVals} {hMem h : FullHdr} {vs vs_w : ArrVals}
    {ov : BitVec 8} {other notLit32 cref nl_lvl : BitVec 32} {cbase3 csz64 : BitVec 64}
    {off end_v : Nat} {st st_w : PropInnerState} {p2 q2 : BitVec 64} {R : Mem 64 → Prop}
    {jLp : Cont [i64, i64, i64, i64, i64, i64, i64]}
    {kConflLarge : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (inv_w : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs_w st_w)
    (hst_w : st_w = { st with p := p2, q := q2 })
    (har_w : vs_w.arena = vs.arena) (hvals_w : vs_w.values = vs.values)
    (hlvl_w : vs_w.level = vs.level)
    (hcref_31 : cref.toNat < 2147483648)
    (hcref_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcref_ng : arenaClauseGarb vs.arena cref.toNat = false)
    (hcbase3 : cbase3.toNat = cref.toNat + 3)
    (hcsz64 : csz64.toNat = arenaClauseSize vs.arena cref.toNat)
    (hl01 : (vs.arena[cref.toNat + 3]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 4]?.getD 0#32 = other) ∨
      (vs.arena[cref.toNat + 4]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 3]?.getD 0#32 = other))
    (hrest_f : ∀ r, 2 ≤ r → r < arenaClauseSize vs.arena cref.toNat →
      vs.values[(vs.arena[cref.toNat + 3 + r]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8)
    (hoth_lt : other.toNat < 2 * h.cur_vars.toNat)
    (hov_eq : ov = vs.values[other.toNat]?.getD 0#8)
    (hov_nf : ov = 0#8 ∨ ov = 0xFF#8)
    (hnl_lvl : nl_lvl = vs.level[notLit32.toNat / 2]?.getD 0#32)
    (hign_arg : ignoreArg = Arg.var ignoreVal ∨ ignoreArg = Arg.imm ignoreVal)
    (hign_mode : hasIgnoreCheck = true →
      (mode.useIgnore = true → ignoreVal = ctx.ignore_ref) ∧
      (mode.useIgnore = false → ignoreVal = 0xFFFFFFFF#64))
    (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false)
    (hk_loop : ∀ hMem' h' vs' st' m'',
      PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem' notLit32 off end_v h' vs' st' →
      hMem'.confl_lit0 = hMem.confl_lit0 → hMem'.confl_lit1 = hMem.confl_lit1 →
      st'.p = p2 →
      (Eq (hMem'.At ctx.hp) ⋆ ArrSet h' propSearchArrs vs' ⋆ R) m'' →
      jLp (st'.tend, st'.unass, st'.unfl, st'.ticks, st'.p, st'.q, st'.di, ()) m'')
    (hk_confl : ∀ (hMem' h' : FullHdr) (vs' : ArrVals) (m'' : Mem 64), mode.stopOnConfl = true →
      PropConflictExit mode F0 F_cur ctx hSlice vs0 notLit32 off hMem' h' vs'
        st.tend st.unass st.unfl st.ticks p2 q2 st.di R m'' →
      end_v = off + watchSize vs'.watch_vec notLit32.toNat →
      wp Γ Q X (kConflLarge st.ticks p2 q2) m'')
    (hm_w : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs_w ⋆ R) m') :
    wp Γ Q X
      (if hasIgnoreCheck = true then
        cLet (OpCode.zext 32 64) (Arg.var cref, ()) fun cr64 =>
          cLet (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide)) (Arg.var cr64.1, ignoreArg, ())
            fun cign =>
            Expr.jnz (Arg.var cign.1)
              (Expr.jump jLp (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
                Arg.var st.ticks, Arg.var p2, Arg.var q2, Arg.var st.di, ()))
              (innerNoReplBodyExpr mode.dynProb mode.stopOnConfl ctx ov other notLit32 cref
                cbase3 csz64 nl_lvl st p2 q2 jLp kConflLarge)
      else
        innerNoReplBodyExpr mode.dynProb mode.stopOnConfl ctx ov other notLit32 cref
          cbase3 csz64 nl_lvl st p2 q2 jLp kConflLarge) m' := by
  dsimp only [cLet]
  have hk_confl_w : ∀ (hMem' h' : FullHdr) (m'' : Mem 64), mode.stopOnConfl = true →
      PropConflictExit mode F0 F_cur ctx hSlice vs0 notLit32 off hMem' h' vs_w
        st_w.tend st_w.unass st_w.unfl st_w.ticks st_w.p st_w.q st_w.di R m'' →
      end_v = off + watchSize vs_w.watch_vec notLit32.toNat →
      wp Γ Q X (kConflLarge st_w.ticks st_w.p st_w.q) m'' := by
    subst st_w; exact fun hMem' h' m'' => hk_confl hMem' h' vs_w m''
  have hbody_eq : innerNoReplBodyExpr mode.dynProb mode.stopOnConfl ctx ov other notLit32 cref
      cbase3 csz64 nl_lvl st p2 q2 jLp kConflLarge =
      innerNoReplBodyExpr mode.dynProb mode.stopOnConfl ctx ov other notLit32 cref
        cbase3 csz64 nl_lvl st_w st_w.p st_w.q jLp kConflLarge := by
    subst st_w; rfl
  have hticks_eq : st.ticks = st_w.ticks := by simp [hst_w]
  have hk_loop_w : ∀ (hMem' h' : FullHdr) (vs' : ArrVals) (st' : PropInnerState) (m'' : Mem 64),
      PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem' notLit32 off end_v h' vs' st' →
      hMem'.confl_lit0 = hMem.confl_lit0 → hMem'.confl_lit1 = hMem.confl_lit1 →
      st'.p = st_w.p →
      (Eq (hMem'.At ctx.hp) ⋆ ArrSet h' propSearchArrs vs' ⋆ R) m'' →
      jLp (st'.tend, st'.unass, st'.unfl, st'.ticks, st'.p, st'.q, st'.di, ()) m'' :=
    fun hMem' h' vs' st' m'' hinv' hc0 hc1 hp_eq hm'' =>
      hk_loop hMem' h' vs' st' m'' hinv' hc0 hc1 (by simp [hp_eq, hst_w]) hm''
  cases hhas : hasIgnoreCheck
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmu := hno_ign hhas
    rw [hbody_eq]
    exact innerNoReplBodyExpr_wp hDeact inv_w hcref_31 (har_w ▸ hcref_ref) (har_w ▸ hcref_ng)
      hcbase3 (har_w ▸ hcsz64) (har_w ▸ hl01) (har_w ▸ hvals_w ▸ hrest_f)
      hoth_lt (hvals_w ▸ hov_eq) hov_nf (hlvl_w ▸ hnl_lvl)
      (fun hm_t => absurd (hmu.symm.trans hm_t) (by decide)) hm_w hk_loop_w hk_confl_w
  · simp only [↓reduceIte]
    rcases hign_arg with rfl | rfl <;> (
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hcr_eq : BitVec.setWidth 64 cref = ignoreVal := by assumption
            subst st_w
            exact hk_loop hMem h vs_w _ m' inv_w rfl rfl rfl hm_w
        · ftactic =>
            have hcr_eq : BitVec.setWidth 64 cref ≠ ignoreVal := by assumption
            have hc_ign : mode.useIgnore = true → BitVec.setWidth 64 cref ≠ ctx.ignore_ref := by
              intro hmu; rw [← (hign_mode hhas).1 hmu]; exact hcr_eq
            rw [hbody_eq]
            exact innerNoReplBodyExpr_wp hDeact inv_w hcref_31 (har_w ▸ hcref_ref)
              (har_w ▸ hcref_ng) hcbase3 (har_w ▸ hcsz64) (har_w ▸ hl01)
              (har_w ▸ hvals_w ▸ hrest_f) hoth_lt (hvals_w ▸ hov_eq) hov_nf
              (hlvl_w ▸ hnl_lvl) hc_ign hm_w hk_loop_w hk_confl_w)

/-- Keeps `(w0, cref)` on `watch_stk[q..q+1]`, optionally checks `cref == ignoreArg`,
and otherwise dispatches to `innerNoReplBodyExpr`. -/
@[expose] public def innerNoReplExpr (dynProb hasIgnoreCheck stopOnConfl : Bool)
    (ignoreArg : Arg Val i64) (ctx : PropStaticCtx) (wstkPtr : BitVec 64)
    (ov : BitVec 8) (w0 other notLit32 cref : BitVec 32)
    (cbase3 csz64 : BitVec 64) (nl_lvl : BitVec 32)
    (st : PropInnerState) (p2 : BitVec 64)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64])
    (kConflLarge : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  cLet (OpCode.mul i64) (Arg.var st.q, Arg.imm 4, ()) fun qoff =>
    cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var qoff.1, ()) fun qaddr =>
      cSt i32 (Arg.var w0) (Arg.var qaddr.1)
        (cLet (OpCode.add i64) (Arg.var st.q, Arg.imm 1, ()) fun q1 =>
          cLet (OpCode.mul i64) (Arg.var q1.1, Arg.imm 4, ()) fun qoff1 =>
            cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var qoff1.1, ()) fun qaddr1 =>
              cSt i32 (Arg.var cref) (Arg.var qaddr1.1)
                (cLet (OpCode.add i64) (Arg.var st.q, Arg.imm 2, ()) fun q2 =>
                  if hasIgnoreCheck then
                    cLet (OpCode.zext 32 64) (Arg.var cref, ()) fun cr64 =>
                      cLet (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
                        (Arg.var cr64.1, ignoreArg, ()) fun cign =>
                        Expr.jnz (Arg.var cign.1)
                          (Expr.jump jLp (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl,
                            Arg.var st.ticks, Arg.var p2, Arg.var q2.1, Arg.var st.di, ()))
                          (innerNoReplBodyExpr dynProb stopOnConfl ctx ov other notLit32
                            cref cbase3 csz64 nl_lvl st p2 q2.1 jLp kConflLarge)
                  else
                    innerNoReplBodyExpr dynProb stopOnConfl ctx ov other notLit32
                      cref cbase3 csz64 nl_lvl st p2 q2.1 jLp kConflLarge))

public theorem innerNoReplExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hasIgnoreCheck : Bool} {ignoreVal : BitVec 64} {ignoreArg : Arg Val i64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {ctx : PropStaticCtx}
    {hSlice : FullHdr} {vs0 : ArrVals} {hMem h : FullHdr} {vs : ArrVals} {wstkPtr : BitVec 64}
    {ov : BitVec 8} {w0 other notLit32 cref nl_lvl : BitVec 32}
    {cbase3 csz64 : BitVec 64} {off end_v : Nat} {st : PropInnerState} {R : Mem 64 → Prop}
    {jLp : Cont [i64, i64, i64, i64, i64, i64, i64]}
    {kConflLarge : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (inv : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs st)
    (hwstk : wstkPtr = h.watch_stk)
    (hp_lt2 : st.p.toNat + 2 ≤ end_v)
    (hp0 : vs.watch_stk[st.p.toNat]? = some w0)
    (hp1 : vs.watch_stk[st.p.toNat + 1]? = some cref)
    (hfl : (w0 &&& pwBinFlag) = 0#32)
    (hcref_ng : arenaClauseGarb vs.arena cref.toNat = false)
    (hcbase3 : cbase3.toNat = cref.toNat + 3)
    (hcsz64 : csz64.toNat = arenaClauseSize vs.arena cref.toNat)
    (hl01 : (vs.arena[cref.toNat + 3]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 4]?.getD 0#32 = other) ∨
      (vs.arena[cref.toNat + 4]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 3]?.getD 0#32 = other))
    (hrest_f : ∀ r, 2 ≤ r → r < arenaClauseSize vs.arena cref.toNat →
      vs.values[(vs.arena[cref.toNat + 3 + r]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8)
    (hoth_lt : other.toNat < 2 * h.cur_vars.toNat)
    (hov_eq : ov = vs.values[other.toNat]?.getD 0#8)
    (hov_nf : ov = 0#8 ∨ ov = 0xFF#8)
    (hnl_lvl : nl_lvl = vs.level[notLit32.toNat / 2]?.getD 0#32)
    (hign_arg : ignoreArg = Arg.var ignoreVal ∨ ignoreArg = Arg.imm ignoreVal)
    (hign_mode : hasIgnoreCheck = true →
      (mode.useIgnore = true → ignoreVal = ctx.ignore_ref) ∧
      (mode.useIgnore = false → ignoreVal = 4294967295#64))
    (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m)
    (hk_loop : ∀ (hMem' h' : FullHdr) (vs' : ArrVals) (st' : PropInnerState) (m' : Mem 64),
      PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem' notLit32 off end_v h' vs' st' →
      hMem'.confl_lit0 = hMem.confl_lit0 → hMem'.confl_lit1 = hMem.confl_lit1 →
      st'.p = st.p + 2#64 →
      (Eq (hMem'.At ctx.hp) ⋆ ArrSet h' propSearchArrs vs' ⋆ R) m' →
      jLp (st'.tend, st'.unass, st'.unfl, st'.ticks, st'.p, st'.q, st'.di, ()) m')
    (hk_confl : ∀ (hMem' h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      mode.stopOnConfl = true →
      PropConflictExit mode F0 F_cur ctx hSlice vs0 notLit32 off hMem' h' vs'
        st.tend st.unass st.unfl st.ticks (st.p + 2#64) (st.q + 2#64) st.di R m' →
      end_v = off + watchSize vs'.watch_vec notLit32.toNat →
      wp Γ Q X (kConflLarge st.ticks (st.p + 2#64) (st.q + 2#64)) m') :
    wp Γ Q X
      (innerNoReplExpr mode.dynProb hasIgnoreCheck mode.stopOnConfl ignoreArg ctx wstkPtr
        ov w0 other notLit32 cref cbase3 csz64 nl_lvl st (st.p + 2#64) jLp kConflLarge) m := by
  unfold innerNoReplExpr
  dsimp only [cLet, cSt]
  have ⟨inv_w, hq_bnd, hp2_to, hq2_to, hcref_31, hcref_ref, _⟩ :=
    propInnerInv_write_large_skip inv hp_lt2 hp0 hp1 hfl (tk' := st.ticks)
  have hwcap_lt := inv.bounds.dense.wcap_lt
  unfold dimacsBound at hwcap_lt
  have hwlen_eq : vs.watch_stk.length = h.wcap.toNat := inv.lens .watch_stk (by decide)
  have hw_len_lt : vs.watch_stk.length < 2 * 2 ^ 30 := by omega
  have hq1_to : (st.q + 1#64).toNat = st.q.toNat + 1 := bv64_add1_toNat (by omega)
  have hq0_lt : st.q.toNat < vs.watch_stk.length := by omega
  have hq1_lt : (st.q + 1#64).toNat < vs.watch_stk.length := by omega
  have hmc := arrSet_carve_wstk hwstk hm
  clear hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        let ws' := (vs.watch_stk.set st.q.toNat w0).set (st.q.toNat + 1) cref
        let vs_w := vs.set .watch_stk ws'
        let st_w : PropInnerState := { st with p := st.p + 2#64, q := st.q + 2#64 }
        have hpres : ∀ a, a ≠ .watch_stk → vs_w.get a = vs.get a := fun a ha => by
          cases a <;> first | exact False.elim (ha rfl) | rfl
        have hws_eq : vs_w.watch_stk =
            (vs.watch_stk.set st.q.toNat w0).set (st.q.toNat + 1) cref := rfl
        have har_w : vs_w.arena = vs.arena := rfl
        have hvals_w : vs_w.values = vs.values := rfl
        have hlvl_w : vs_w.level = vs.level := rfl
        refine innerNoReplExpr_tail_wp hDeact inv_w rfl har_w hvals_w hlvl_w hcref_31 hcref_ref
          hcref_ng hcbase3 hcsz64 hl01 hrest_f hoth_lt hov_eq hov_nf hnl_lvl hign_arg hign_mode
          hno_ign hk_loop hk_confl ?_
        refine @pack_wstk2_only hMem h ctx vs vs_w wstkPtr R _ ?pk2 ?pk1 hwstk
          (fun a ha => hpres a (by simpa using ha)) st.q.toNat (st.q.toNat + 1) w0 cref
          ?hp2 ?hp1 hws_eq ?hm
        case hp1 => assumption
        case hp2 => assumption
        case hm => framecalc

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
