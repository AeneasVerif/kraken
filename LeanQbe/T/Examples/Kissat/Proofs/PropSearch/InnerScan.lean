/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerLargeHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Inner Clause Replacement Scan & Pair-Store Helpers (`Proofs.PropSearch.InnerScan`)

Extracted helper expressions, FrameCalc `ArrSet` separation pack/carve lemmas, and WP proofs
used by `Proofs.PropSearch.InnerLoop`:
1. `innerScanSubExpr` / `innerScanSubExpr_wp`: single scan range `[rInit, limit)`.
2. `innerScanWrapExpr` / `innerScanWrapExpr_wp`: two-pass `[pos, csz)` + `[2, pos)` wrap scan.
3. `innerStorePairContExpr` / `innerStorePairContExpr_wp`: store pair at `watch_stk[q..q+1]`
   and continue `jLp`.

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
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.PropSearch

/-! ## 1. Expressions -/

/-- Scans `arena[cbase3 + r]` for `r` in `[rInit, limit)` looking for a non-falsified
replacement literal (`sext values[lit] >=s 0`). -/
@[expose] public def innerScanSubExpr (rInit : Arg Val i64) (limit : BitVec 64)
    (defLit : Arg Val i32) (defOk : Arg Val Ty.bool) (ctx : PropStaticCtx) (cbase3 : BitVec 64)
    (kBreak : Arg Val i64 → Arg Val i32 → Arg Val Ty.bool → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Jlp =>
      Blocks.cons
        (fun b =>
          let r := b.1
          cLet (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide)) (Arg.var r, Arg.var limit, ())
            fun cond =>
            Expr.jnz (Arg.var cond.1)
              (cLet (OpCode.add i64) (Arg.var cbase3, Arg.var r, ()) fun lidx =>
                cLet (OpCode.mul i64) (Arg.var lidx.1, Arg.imm 4, ()) fun loff =>
                  cLet (OpCode.add i64) (Arg.var ctx.arenaPtr, Arg.var loff.1, ()) fun laddr =>
                    cLd i32 (Arg.var laddr.1) fun lit =>
                      cLet (OpCode.zext 32 64) (Arg.var lit, ()) fun lz =>
                        cLet (OpCode.add i64) (Arg.var ctx.valsPtr, Arg.var lz.1, ()) fun vaddr =>
                          cLd i8 (Arg.var vaddr.1) fun lv =>
                            cLet (OpCode.trunc 32 8) (Arg.imm 0, ()) fun z8 =>
                              cLet (OpCode.sext 8 32) (Arg.var lv, ()) fun slv =>
                                cLet (OpCode.sext 8 32) (Arg.var z8.1, ()) fun sz8 =>
                                  cLet (OpCode.cmp CmpOp.sge i32 Ty.bool (by decide))
                                    (Arg.var slv.1, Arg.var sz8.1, ()) fun nonneg =>
                                    Expr.jnz (Arg.var nonneg.1)
                                      (kBreak (Arg.var r) (Arg.var lit) (Arg.imm true))
                                      (cLet (OpCode.add i64) (Arg.var r, Arg.imm 1, ()) fun r1 =>
                                        Expr.jump Jlp.1 (Arg.var r1.1, ())))
              (kBreak (Arg.var r) defLit defOk))
        Blocks.nil)
    fun Jlp => Expr.jump Jlp.1 (rInit, ())

/-- Two-pass wraparound scan `[pos64, csz64)` then `[2, pos64)` matching `Src.PropSearch`. -/
@[expose] public def innerScanWrapExpr (ctx : PropStaticCtx) (cbase3 csz64 pos64 : BitVec 64)
    (kFound : BitVec 64 → BitVec 32 → Expr Val Cont [i64])
    (kNotFound : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i32, Ty.bool]])
    (fun _ =>
      Blocks.cons
        (fun b1 =>
          let ri1 := b1.1
          let repl1 := b1.2.1
          let found1 := b1.2.2.1
          Expr.group (sig := [[i64, i32, Ty.bool]])
            (fun _ =>
              Blocks.cons
                (fun b2 =>
                  let ri := b2.1
                  let repl := b2.2.1
                  let found := b2.2.2.1
                  Expr.jnz (Arg.var found) (kFound ri repl) kNotFound)
                Blocks.nil)
            fun J2 =>
            Expr.jnz (Arg.var found1)
              (Expr.jump J2.1 (Arg.var ri1, Arg.var repl1, Arg.var found1, ()))
              (Expr.group (sig := [[i64, i32, Ty.bool]])
                (fun _ =>
                  Blocks.cons
                    (fun b3 =>
                      Expr.jump J2.1 (Arg.var b3.1, Arg.var b3.2.1, Arg.var b3.2.2.1, ()))
                    Blocks.nil)
                fun J3 =>
                innerScanSubExpr (Arg.imm 2) pos64 (Arg.var repl1) (Arg.var found1) ctx cbase3
                  fun r l f => Expr.jump J3.1 (r, l, f, ())))
        Blocks.nil)
    fun J1 =>
    innerScanSubExpr (Arg.var pos64) csz64 (Arg.imm 0) (Arg.imm false) ctx cbase3 fun r l f =>
      Expr.jump J1.1 (r, l, f, ())

/-- Stores `(lit, cref)` at `watch_stk[q..q+1]` and continues `jLp` with `(tk', p2, q + 2)`. -/
@[expose] public def innerStorePairContExpr (wstkPtr : BitVec 64) (lit cref : BitVec 32)
    (st : PropInnerState) (tk' p2 : BitVec 64)
    (jLp : Cont [i64, i64, i64, i64, i64, i64, i64]) : Expr Val Cont [i64] :=
  cLet (OpCode.mul i64) (Arg.var st.q, Arg.imm 4, ()) fun qoff0 =>
    cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var qoff0.1, ()) fun qaddr0 =>
      cSt i32 (Arg.var lit) (Arg.var qaddr0.1)
        (cLet (OpCode.add i64) (Arg.var st.q, Arg.imm 1, ()) fun q1 =>
          cLet (OpCode.mul i64) (Arg.var q1.1, Arg.imm 4, ()) fun qoff1 =>
            cLet (OpCode.add i64) (Arg.var wstkPtr, Arg.var qoff1.1, ()) fun qaddr1 =>
              cSt i32 (Arg.var cref) (Arg.var qaddr1.1)
                (cLet (OpCode.add i64) (Arg.var st.q, Arg.imm 2, ()) fun q2 =>
                  Expr.jump jLp
                    (Arg.var st.tend, Arg.var st.unass, Arg.var st.unfl, Arg.var tk',
                      Arg.var p2, Arg.var q2.1, Arg.var st.di, ())))

/-! ## 2. `ArrSet` Separation Helpers -/

public theorem arrSet_carve_av {hMem h : FullHdr} {ctx : PropStaticCtx} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (har : ctx.arenaPtr = h.arena)
    (hvals : ctx.valsPtr = h.values)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m) :
    (array (t := i32) ctx.arenaPtr vs.arena ⋆
      array (t := i8) ctx.valsPtr vs.values ⋆
      (Eq (hMem.At ctx.hp) ⋆
        ArrSet h (propSearchArrs.filter (· ∉ [.arena, .values])) vs ⋆ R)) m := by
  rw [ArrSet.carve [.arena, .values] (by decide) propSearchArrs_nodup (by decide)] at hm
  rw [ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp] at hm
  simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get] at hm
  rw [← har, ← hvals] at hm
  framecalc

public theorem arrSet_pack_av {hMem h : FullHdr} {ctx : PropStaticCtx} {vs vs' : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (har : ctx.arenaPtr = h.arena)
    (hvals : ctx.valsPtr = h.values)
    (hpres : ∀ a, a ≠ .arena → vs'.get a = vs.get a)
    (hm : (array (t := i32) ctx.arenaPtr vs'.arena ⋆
      array (t := i8) ctx.valsPtr vs.values ⋆
      (Eq (hMem.At ctx.hp) ⋆
        ArrSet h (propSearchArrs.filter (· ∉ [.arena, .values])) vs ⋆ R)) m) :
    (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs' ⋆ R) m := by
  rw [ArrSet.carve [.arena, .values] (by decide) propSearchArrs_nodup (by decide)]
  have hrem := ArrSet.congr_vals (h := h) (as := propSearchArrs.filter (· ∉ [.arena, .values]))
    fun a ha => hpres a (fun heq => by
      have hm_f := of_decide_eq_true (List.mem_filter.mp ha).2
      subst heq; exact hm_f (by simp))
  have hval_eq : vs'.values = vs.values := hpres .values (by decide)
  rw [hrem, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp]
  simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get]
  rw [← har, ← hvals, hval_eq]
  framecalc

public theorem arrSet_carve_wav {hMem h : FullHdr} {ctx : PropStaticCtx} {vs : ArrVals}
    {wstkPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hwstk : wstkPtr = h.watch_stk) (har : ctx.arenaPtr = h.arena)
    (hvals : ctx.valsPtr = h.values)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m) :
    (array (t := i32) wstkPtr vs.watch_stk ⋆
      array (t := i32) ctx.arenaPtr vs.arena ⋆
      array (t := i8) ctx.valsPtr vs.values ⋆
      (Eq (hMem.At ctx.hp) ⋆
        ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk, .arena, .values])) vs ⋆ R)) m := by
  rw [ArrSet.carve [.watch_stk, .arena, .values] (by decide) propSearchArrs_nodup
    (by decide)] at hm
  rw [ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp] at hm
  simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get] at hm
  rw [← hwstk, ← har, ← hvals] at hm
  framecalc

public theorem arrSet_pack_wav {hMem h : FullHdr} {ctx : PropStaticCtx} {vs : ArrVals}
    {wstkPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hwstk : wstkPtr = h.watch_stk) (har : ctx.arenaPtr = h.arena)
    (hvals : ctx.valsPtr = h.values)
    (hm : (array (t := i32) wstkPtr vs.watch_stk ⋆
      array (t := i32) ctx.arenaPtr vs.arena ⋆
      array (t := i8) ctx.valsPtr vs.values ⋆
      (Eq (hMem.At ctx.hp) ⋆
        ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk, .arena, .values])) vs ⋆ R)) m) :
    (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m := by
  rw [ArrSet.carve [.watch_stk, .arena, .values] (by decide) propSearchArrs_nodup (by decide)]
  rw [ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp]
  simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get]
  rw [← hwstk, ← har, ← hvals]
  framecalc

public theorem arrSet_wav_to_av {hMem h : FullHdr} {ctx : PropStaticCtx} {vs : ArrVals}
    {wstkPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hwstk : wstkPtr = h.watch_stk) (har : ctx.arenaPtr = h.arena)
    (hvals : ctx.valsPtr = h.values)
    (hm : (array (t := i32) wstkPtr vs.watch_stk ⋆
      array (t := i32) ctx.arenaPtr vs.arena ⋆
      array (t := i8) ctx.valsPtr vs.values ⋆
      (Eq (hMem.At ctx.hp) ⋆
        ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk, .arena, .values])) vs ⋆ R)) m) :
    (array (t := i32) ctx.arenaPtr vs.arena ⋆
      array (t := i8) ctx.valsPtr vs.values ⋆
      (Eq (hMem.At ctx.hp) ⋆
        ArrSet h (propSearchArrs.filter (· ∉ [.arena, .values])) vs ⋆ R)) m := by
  have hm1 := arrSet_pack_wav hwstk har hvals hm
  exact arrSet_carve_av har hvals hm1

public theorem pack_wav_wstk2 {hMem h : FullHdr} {ctx : PropStaticCtx} (vs vs' : ArrVals)
    {wstkPtr : BitVec 64} {R : Mem 64 → Prop} {m' : Mem 64} {pk2 pk1 : List (BitVec 32)}
    (hwstk : wstkPtr = h.watch_stk) (har : ctx.arenaPtr = h.arena)
    (hvals : ctx.valsPtr = h.values)
    (hpres : ∀ a, a ≠ .watch_stk → vs'.get a = vs.get a)
    {q0 q1 : Nat} {lit cref : BitVec 32}
    (hp2 : pk2 = pk1.set q1 cref) (hp1 : pk1 = vs.watch_stk.set q0 lit)
    (hws_eq : vs'.watch_stk = (vs.watch_stk.set q0 lit).set q1 cref)
    (hm : (array (t := i32) wstkPtr pk2 ⋆
      array (t := i32) ctx.arenaPtr vs.arena ⋆
      array (t := i8) ctx.valsPtr vs.values ⋆
      (Eq (hMem.At ctx.hp) ⋆
        ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk, .arena, .values])) vs ⋆ R)) m') :
    (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs' ⋆ R) m' := by
  subst hp2; subst hp1
  rw [← hws_eq] at hm
  rw [ArrSet.carve [.watch_stk, .arena, .values] (by decide) propSearchArrs_nodup (by decide)]
  have hrem := ArrSet.congr_vals (h := h)
    (as := propSearchArrs.filter (· ∉ [.watch_stk, .arena, .values]))
    fun a ha => hpres a (fun heq => by
      have hm_f := of_decide_eq_true (List.mem_filter.mp ha).2
      subst heq; exact hm_f (by simp))
  have har_eq : vs'.arena = vs.arena := hpres .arena (by decide)
  have hval_eq : vs'.values = vs.values := hpres .values (by decide)
  rw [hrem, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp]
  simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get]
  rw [← hwstk, ← har, ← hvals, har_eq, hval_eq]
  framecalc

public theorem arena_set_srch_pack {hMem h : FullHdr} {ctx : PropStaticCtx} {vs vs' : ArrVals}
    {R : Mem 64 → Prop} {m' : Mem 64} {pk : List (BitVec 32)}
    (har : ctx.arenaPtr = h.arena) (hvals : ctx.valsPtr = h.values)
    (hpres : ∀ a, a ≠ .arena → vs'.get a = vs.get a)
    {idx : Nat} {v : BitVec 32} (hpk : pk = vs.arena.set idx v)
    (har_eq : vs'.arena = vs.arena.set idx v)
    (hm : (array (t := i32) ctx.arenaPtr pk ⋆
      array (t := i8) ctx.valsPtr vs.values ⋆
      (Eq (hMem.At ctx.hp) ⋆
        ArrSet h (propSearchArrs.filter (· ∉ [.arena, .values])) vs ⋆ R)) m') :
    (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs' ⋆ R) m' := by
  subst hpk; rw [← har_eq] at hm
  exact arrSet_pack_av har hvals hpres hm

/-! ## 3. WP Proofs -/

/-- WP correctness for `innerScanSubExpr` over `[r0, limit)`. -/
public theorem innerScanSubExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {rInit : Arg Val i64} {r0 limit cbase3 : BitVec 64}
    {defLit : Arg Val i32} {defOk : Arg Val Ty.bool} {ctx : PropStaticCtx}
    {cr32 csz32 : BitVec 32} {valsBound : Nat} {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {R : Mem 64 → Prop}
    {kBreak : Arg Val i64 → Arg Val i32 → Arg Val Ty.bool → Expr Val Cont [i64]}
    (hr_init : rInit = Arg.var r0 ∨ rInit = Arg.imm r0)
    (hcbase : cbase3.toNat = cr32.toNat + 3)
    (hr0_ge : 2 ≤ r0.toNat)
    (hr0_le : r0.toNat ≤ limit.toNat)
    (hlim_le : limit.toNat ≤ csz32.toNat)
    (hcsz_bd : cr32.toNat + 3 + csz32.toNat ≤ ar.length)
    (har_max : ar.length < 2 ^ 62)
    (hlits_lt : ∀ k < limit.toNat, (ar[cr32.toNat + 3 + k]?.getD 0#32).toNat < valsBound)
    (hvals_bd : valsBound ≤ vals.length)
    (hvals_dom : ∀ i < valsBound,
      vals[i]?.getD 0#8 = 0#8 ∨ vals[i]?.getD 0#8 = 1#8 ∨ vals[i]?.getD 0#8 = 0xFF#8)
    (hm : (array (t := i32) ctx.arenaPtr ar ⋆ array (t := i8) ctx.valsPtr vals ⋆ R) m)
    (hkFound : ∀ (r : BitVec 64) (cand : BitVec 32),
      2 ≤ r.toNat → r.toNat < limit.toNat →
      ar[cr32.toNat + 3 + r.toNat]? = some cand →
      (vals[cand.toNat]?.getD 0#8 = 0#8 ∨ vals[cand.toNat]?.getD 0#8 = 1#8) →
      wp Γ Q X (kBreak (Arg.var r) (Arg.var cand) (Arg.imm true)) m)
    (hkNotFound : (∀ k, r0.toNat ≤ k → k < limit.toNat →
      vals[(ar[cr32.toNat + 3 + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) →
      wp Γ Q X (kBreak (Arg.var limit) defLit defOk) m) :
    wp Γ Q X (innerScanSubExpr rInit limit defLit defOk ctx cbase3 kBreak) m := by
  unfold innerScanSubExpr
  dsimp only [cLet, cLd]
  rcases hr_init with rfl | rfl <;> (
    refine wp_while_state (ts := [i64]) (fun (r : BitVec 64) => (r, ()))
      (fun r => limit.toNat - r.toNat)
      (fun r m' => m' = m ∧ r0.toNat ≤ r.toNat ∧ r.toNat ≤ limit.toNat ∧
        ∀ k, r0.toNat ≤ k → k < r.toNat →
          vals[(ar[cr32.toNat + 3 + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8)
      (fun Jlp hJlp => by
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact ⟨rfl, Nat.le_refl _, hr0_le, fun k hk1 hk2 => absurd hk2 (by omega)⟩)
      (fun Jlp r m' ⟨hm', hr_ge, hr_le, hfalse⟩ hJlp => by
        subst m'
        rw [Blocks.get_here]; dsimp only [cLet, cLd]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlt : r.toNat < limit.toNat := by assumption
              have hlidx : (cbase3 + r).toNat = cbase3.toNat + r.toNat :=
                bv64_add_toNat (by omega)
              have har_bd : cbase3.toNat + r.toNat < ar.length := by omega
              have har_cr_bd : cr32.toNat + 3 + r.toNat < ar.length := by omega
              let lit := ar[cbase3.toNat + r.toNat]'har_bd
              have hlit_some : ar[cr32.toNat + 3 + r.toNat]? = some lit := by
                dsimp only [lit]
                rw [List.getElem?_eq_getElem har_cr_bd, Option.some_inj, ← Option.some_inj,
                  ← List.getElem?_eq_getElem har_cr_bd, ← List.getElem?_eq_getElem har_bd]
                congr 1; omega
              have hlit_eq : lit = ar[cr32.toNat + 3 + r.toNat]?.getD 0#32 := by
                rw [hlit_some, Option.getD_some]
              have hlit_lt_bd : lit.toNat < valsBound := by
                rw [hlit_eq]; exact hlits_lt r.toNat hlt
              have hlit_lt : lit.toNat < vals.length := Nat.lt_of_lt_of_le hlit_lt_bd hvals_bd
              have hbv64_lit : (BitVec.setWidth 64 lit).toNat = lit.toNat := by
                simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : lit.toNat < 2 ^ 64)]
              have hvr_lt : lit.toNat < vals.length := hlit_lt
              let vr := vals[lit.toNat]'hvr_lt
              have hvr_eq : vr = vals[lit.toNat]?.getD 0#8 := by
                dsimp only [vr]
                rw [List.getElem?_eq_getElem hvr_lt, Option.getD_some]
              have hdom := hvals_dom lit.toNat hlit_lt_bd
              rw [← hvr_eq] at hdom
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hc_raw : (0#32).sle (BitVec.signExtend 32 vr) = true := by assumption
                    have hok := (bv8_sge0_true_iff hdom).mp hc_raw
                    rw [hvr_eq] at hok
                    exact hkFound r lit (by omega) hlt hlit_some hok
                · ftactic =>
                    have hlim_lt := limit.isLt
                    have hr1_to : (r + 1).toNat = r.toNat + 1 := by
                      simpa using bv64_add1_toNat (a := r) (by omega)
                    rw [hr1_to]; omega
                · ftactic =>
                    have hc_raw : (0#32).sle (BitVec.signExtend 32 vr) = false := by assumption
                    have hff := (bv8_sge0_false_iff hdom).mp hc_raw
                    rw [hvr_eq, hlit_eq] at hff
                    have hlim_lt := limit.isLt
                    have hr1_to : (r + 1).toNat = r.toNat + 1 := by
                      simpa using bv64_add1_toNat (a := r) (by omega)
                    refine ⟨rfl, by omega, by omega, fun k hlk hkr => ?_⟩
                    rw [hr1_to] at hkr
                    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkr) with hk_lt | rfl
                    · exact hfalse k hlk hk_lt
                    · exact hff
          · ftactic =>
              have hnl : ¬ r.toNat < limit.toNat := by assumption
              have heq : r = limit := BitVec.eq_of_toNat_eq (by omega)
              subst heq
              exact hkNotFound hfalse))

/-- WP correctness for two-pass wraparound scan `innerScanWrapExpr`. -/
public theorem innerScanWrapExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {ctx : PropStaticCtx} {cbase3 csz64 pos64 : BitVec 64}
    {cr32 csz32 : BitVec 32} {valsBound : Nat} {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {R : Mem 64 → Prop}
    {kFound : BitVec 64 → BitVec 32 → Expr Val Cont [i64]}
    {kNotFound : Expr Val Cont [i64]}
    (hcbase : cbase3.toNat = cr32.toNat + 3)
    (hcsz64 : csz64.toNat = csz32.toNat)
    (hpos_ge : 2 ≤ pos64.toNat)
    (hpos_lt : pos64.toNat < csz32.toNat)
    (hcsz_bd : cr32.toNat + 3 + csz32.toNat ≤ ar.length)
    (har_max : ar.length < 2 ^ 62)
    (hlits_lt : ∀ k < csz32.toNat, (ar[cr32.toNat + 3 + k]?.getD 0#32).toNat < valsBound)
    (hvals_bd : valsBound ≤ vals.length)
    (hvals_dom : ∀ i < valsBound,
      vals[i]?.getD 0#8 = 0#8 ∨ vals[i]?.getD 0#8 = 1#8 ∨ vals[i]?.getD 0#8 = 0xFF#8)
    (hm : (array (t := i32) ctx.arenaPtr ar ⋆ array (t := i8) ctx.valsPtr vals ⋆ R) m)
    (hkFound : ∀ (ri : BitVec 64) (repl : BitVec 32),
      2 ≤ ri.toNat → ri.toNat < csz32.toNat →
      ar[cr32.toNat + 3 + ri.toNat]? = some repl →
      (vals[repl.toNat]?.getD 0#8 = 0#8 ∨ vals[repl.toNat]?.getD 0#8 = 1#8) →
      wp Γ Q X (kFound ri repl) m)
    (hkNotFound : (∀ r, 2 ≤ r → r < csz32.toNat →
      vals[(ar[cr32.toNat + 3 + r]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) →
      wp Γ Q X kNotFound m) :
    wp Γ Q X (innerScanWrapExpr ctx cbase3 csz64 pos64 kFound kNotFound) m := by
  unfold innerScanWrapExpr
  let InvJ (lo : Nat) (s : BitVec 64 × BitVec 32 × Bool) (m' : Mem 64) : Prop :=
    m' = m ∧
      ((s.2.2 = true ∧ 2 ≤ s.1.toNat ∧ s.1.toNat < csz32.toNat ∧
          ar[cr32.toNat + 3 + s.1.toNat]? = some s.2.1 ∧
          (vals[s.2.1.toNat]?.getD 0#8 = 0#8 ∨ vals[s.2.1.toNat]?.getD 0#8 = 1#8)) ∨
        (s.2.2 = false ∧ ∀ k, lo ≤ k → k < csz32.toNat →
          vals[(ar[cr32.toNat + 3 + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8))
  refine wp_join_state (ts := [i64, i32, Ty.bool]) (fun s => (s.1, s.2.1, s.2.2, ()))
    (InvJ pos64.toNat)
    (fun _ ⟨ri1, repl1, found1⟩ m' ⟨hm', hres1⟩ => by
      subst m'
      refine wp_join_state (ts := [i64, i32, Ty.bool]) (fun s => (s.1, s.2.1, s.2.2, ()))
        (InvJ 2)
        (fun _ ⟨ri, repl, found⟩ m' ⟨hm', hres2⟩ => by
          subst m'
          cases found
          · rcases hres2 with ⟨hf, -⟩ | ⟨_, hbad⟩
            · exact Bool.noConfusion hf
            · sym => fsteps_nogrp; · ftactic => exact hkNotFound hbad
          · rcases hres2 with ⟨_, hge, hlt, har, hok⟩ | ⟨hf, -⟩
            · sym => fsteps_nogrp; · ftactic => exact hkFound ri repl hge hlt har hok
            · exact Bool.noConfusion hf)
        (fun J2 hJ2 => by
          cases found1
          · sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_join_state (ts := [i64, i32, Ty.bool])
                    (fun s => (s.1, s.2.1, s.2.2, ())) (InvJ 2)
                    (fun _ s m' hs => by
                      rcases hs with ⟨hm'', hres2⟩
                      subst hm''
                      sym => fsteps_nogrp; · ftactic => exact ⟨rfl, hres2⟩)
                    (fun J3 hJ3 => by
                      have hfalse1 : ∀ k, pos64.toNat ≤ k → k < csz32.toNat →
                          vals[(ar[cr32.toNat + 3 + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 := by
                        rcases hres1 with ⟨hf, -⟩ | ⟨_, hb⟩
                        · exact Bool.noConfusion hf
                        · exact hb
                      refine innerScanSubExpr_wp (csz32 := csz32) (Or.inr rfl) hcbase
                        (by decide) (by simpa using hpos_ge) (Nat.le_of_lt hpos_lt) hcsz_bd
                        har_max (fun k hk => hlits_lt k (Nat.lt_trans hk hpos_lt))
                        hvals_bd hvals_dom hm
                        (fun r cand hge hlt har_r hok => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact hJ3 (r, cand, true) m
                                  ⟨rfl, Or.inl ⟨rfl, hge, Nat.lt_trans hlt hpos_lt, har_r, hok⟩⟩)
                        (fun hbad2 => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine hJ3 (pos64, repl1, false) m
                                  ⟨rfl, Or.inr ⟨rfl, fun k hk1 hk2 => ?_⟩⟩
                                by_cases hk_lt : k < pos64.toNat
                                · exact hbad2 k hk1 hk_lt
                                · exact hfalse1 k (Nat.le_of_not_lt hk_lt) hk2))
          · sym =>
              fsteps_nogrp
              · ftactic =>
                  rcases hres1 with ⟨_, hge, hlt, har_r, hok⟩ | ⟨hf, -⟩
                  · exact hJ2 (ri1, repl1, true) m ⟨rfl, Or.inl ⟨rfl, hge, hlt, har_r, hok⟩⟩
                  · exact Bool.noConfusion hf))
    (fun J1 hJ1 => by
      refine innerScanSubExpr_wp (csz32 := csz32) (Or.inl rfl) hcbase hpos_ge
        (by rw [hcsz64]; exact Nat.le_of_lt hpos_lt)
        (by rw [hcsz64]; exact Nat.le_refl _) hcsz_bd har_max
        (fun k hk => hlits_lt k (by rw [← hcsz64]; exact hk))
        hvals_bd hvals_dom hm
        (fun r cand hge hlt har_r hok => by
          rw [hcsz64] at hlt
          sym =>
            fsteps_nogrp
            · ftactic => exact hJ1 (r, cand, true) m ⟨rfl, Or.inl ⟨rfl, hge, hlt, har_r, hok⟩⟩)
        (fun hbad1 => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hJ1 (csz64, 0#32, false) m
                  ⟨rfl, Or.inr ⟨rfl, fun k hk1 hk2 => hbad1 k hk1 (by rw [hcsz64]; exact hk2)⟩⟩))

/-- WP proof for `innerStorePairContExpr`. -/
public theorem innerStorePairContExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hMem h : FullHdr} {ctx : PropStaticCtx} {vs vs' : ArrVals} {wstkPtr tk' p2 : BitVec 64}
    {lit cref : BitVec 32} {st : PropInnerState} {R : Mem 64 → Prop}
    {jLp : Cont [i64, i64, i64, i64, i64, i64, i64]}
    (hwstk : wstkPtr = h.watch_stk) (har : ctx.arenaPtr = h.arena)
    (hvals : ctx.valsPtr = h.values) (hcap_lt : h.wcap.toNat < 2 * dimacsBound)
    (hwlen : vs.watch_stk.length = h.wcap.toNat) (hq_bnd : st.q.toNat + 1 < vs.watch_stk.length)
    (hpres : ∀ a, a ≠ .watch_stk → vs'.get a = vs.get a)
    (hws_eq : vs'.watch_stk = (vs.watch_stk.set st.q.toNat lit).set (st.q.toNat + 1) cref)
    (hm : (array (t := i32) wstkPtr vs.watch_stk ⋆
      array (t := i32) ctx.arenaPtr vs.arena ⋆
      array (t := i8) ctx.valsPtr vs.values ⋆
      (Eq (hMem.At ctx.hp) ⋆
        ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk, .arena, .values])) vs ⋆ R)) m)
    (hk : ∀ m', (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs' ⋆ R) m' →
      jLp (st.tend, st.unass, st.unfl, tk', p2, st.q + 2#64, st.di, ()) m') :
    wp Γ Q X (innerStorePairContExpr wstkPtr lit cref st tk' p2 jLp) m := by
  unfold innerStorePairContExpr
  dsimp only [cLet, cSt]
  unfold dimacsBound at hcap_lt
  have hq0_lt : st.q.toNat < vs.watch_stk.length := by omega
  have hq1_to : (st.q + 1#64).toNat = st.q.toNat + 1 := bv64_add1_toNat (by omega)
  have hq1_lt : (st.q + 1#64).toNat < vs.watch_stk.length := by omega
  have hwlen_lt : vs.watch_stk.length < 2 ^ 61 := by omega
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact pack_wav_wstk2 vs vs' hwstk har hvals hpres rfl rfl hws_eq (by
          rw [← hq1_to]; framecalc)
