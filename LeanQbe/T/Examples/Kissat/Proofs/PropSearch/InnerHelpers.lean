/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WitnessHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared Inner-Step AST Blocks & WP Lemmas (`Proofs.PropSearch.InnerHelpers`)

Provides the modular sub-expressions and FrameCalc V2 WP proofs shared across all
four sparse-propagation functions (`ignore_hot`, `ignore`, `search_propagate`,
`beyond_conflicts`):
1. `PropSearchMode`, `PropStaticCtx`, `cLet`/`cLd`/`cSt` C0 combinators.
2. Signed byte comparison & BitVec arithmetic lemmas for values/phases/reason words.
3. `phaseStoreWrap` & `phaseStoreWrap_wp`.
4. `assignRsnGroup`, `assignCoreExpr`, & `assignCoreExpr_wp`.
5. `maxLvlExpr` & `maxLvlExpr_wp`.
6. `replScanPhaseExpr`, `replScanExpr`, & `replScanExpr_wp`.

Zero `Src.*` imports, zero `Proof.*` imports, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open Std.ExtHashMap
open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

/-! ## 1. C0 Combinators, Mode Configuration & Static Context -/

public noncomputable abbrev cLet {rs as bs : List Ty} (c : OpCode as bs)
    (args : Tup (Arg Val) as) (k : Tup Val bs → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := as, code := c, args := args } k

public noncomputable abbrev cLd {rs : List Ty} (t : Ty) (a : Arg Val i64)
    (k : Val t → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.load t a k

public noncomputable abbrev cSt {rs : List Ty} (t : Ty) (v : Arg Val t) (a : Arg Val i64)
    (k : Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.store (t := t) v a k

/-- Compile-time specialization mode matching all `4` `PropSearch` propagation bodies. -/
public structure PropSearchMode where
  dynProb : Bool
  hasReplSelf : Bool
  useIgnore : Bool
  stopOnConfl : Bool
  deriving DecidableEq, Repr

/-- `kissat_propagate_ignore_hot` / `kissat_propagate_ignore` specialization mode. -/
@[expose] public def modeIgnore : PropSearchMode :=
  { dynProb := true, hasReplSelf := true, useIgnore := true, stopOnConfl := true }

/-- `kissat_search_propagate` specialization mode (after `probing == 0` guard). -/
@[expose] public def modeSearch : PropSearchMode :=
  { dynProb := false, hasReplSelf := false, useIgnore := false, stopOnConfl := true }

/-- `kissat_propagate_beyond_conflicts` specialization mode. -/
@[expose] public def modeBeyond : PropSearchMode :=
  { dynProb := true, hasReplSelf := true, useIgnore := false, stopOnConfl := false }

/-- Immutable header pointers and runtime flags loaded before the outer loop. -/
public structure PropStaticCtx where
  hp : BitVec 64
  valsPtr : BitVec 64
  flagsPtr : BitVec 64
  lvlPtr : BitVec 64
  rsnPtr : BitVec 64
  trailPtr : BitVec 64
  tposPtr : BitVec 64
  wvecPtr : BitVec 64
  arenaPtr : BitVec 64
  phasesPtr : BitVec 64
  delPtr : BitVec 64
  dlim : BitVec 64
  cur_lvl64 : BitVec 64
  cur_lvl32 : BitVec 32
  rec_ph : Bool
  bigbig : Bool
  ignore_ref : BitVec 64

/-- Validity of `PropStaticCtx` relative to header `h`. -/
@[expose] public def PropStaticCtx.Valid (mode : PropSearchMode) (ctx : PropStaticCtx)
    (h : FullHdr) : Prop :=
  ctx.valsPtr = h.values ∧
  ctx.flagsPtr = h.flags ∧
  ctx.lvlPtr = h.level ∧
  ctx.rsnPtr = h.reason ∧
  ctx.trailPtr = h.trail ∧
  ctx.tposPtr = h.trail_pos ∧
  ctx.wvecPtr = h.watch_vec ∧
  ctx.arenaPtr = h.arena ∧
  ctx.phasesPtr = h.phases ∧
  ctx.delPtr = h.delayed ∧
  ctx.dlim = h.delayed_cap * 3#64 ∧
  ctx.cur_lvl64 = h.cur_level ∧
  ctx.cur_lvl32 = BitVec.truncate 32 h.cur_level ∧
  (mode.dynProb = true → ctx.rec_ph = decide (h.probing = 0#64)) ∧
  (mode.dynProb = false → ctx.rec_ph = true ∧ h.probing = 0#64)

public theorem PropStaticCtx.valid_congr {mode : PropSearchMode} {ctx : PropStaticCtx}
    {h h' : FullHdr} (hv : ctx.Valid mode h) (hc : h.CfgEq h')
    (hcl : h'.cur_level = h.cur_level) (hpr : h'.probing = h.probing) :
    ctx.Valid mode h' := by
  have hv1 := congrArg FullHdrCfg.values hc
  have hfl := congrArg FullHdrCfg.flags hc
  have hlv := congrArg FullHdrCfg.level hc
  have hrs := congrArg FullHdrCfg.reason hc
  have htr := congrArg FullHdrCfg.trail hc
  have htp := congrArg FullHdrCfg.trail_pos hc
  have hwv := congrArg FullHdrCfg.watch_vec hc
  have har := congrArg FullHdrCfg.arena hc
  have hph := congrArg FullHdrCfg.phases hc
  have hdl := congrArg FullHdrCfg.delayed hc
  have hdc := congrArg FullHdrCfg.delayed_cap hc
  change h'.values = h.values at hv1
  change h'.flags = h.flags at hfl
  change h'.level = h.level at hlv
  change h'.reason = h.reason at hrs
  change h'.trail = h.trail at htr
  change h'.trail_pos = h.trail_pos at htp
  change h'.watch_vec = h.watch_vec at hwv
  change h'.arena = h.arena at har
  change h'.phases = h.phases at hph
  change h'.delayed = h.delayed at hdl
  change h'.delayed_cap = h.delayed_cap at hdc
  refine ⟨hv.1.trans hv1.symm, hv.2.1.trans hfl.symm, hv.2.2.1.trans hlv.symm,
    hv.2.2.2.1.trans hrs.symm, hv.2.2.2.2.1.trans htr.symm, hv.2.2.2.2.2.1.trans htp.symm,
    hv.2.2.2.2.2.2.1.trans hwv.symm, hv.2.2.2.2.2.2.2.1.trans har.symm,
    hv.2.2.2.2.2.2.2.2.1.trans hph.symm, hv.2.2.2.2.2.2.2.2.2.1.trans hdl.symm, ?_,
    hv.2.2.2.2.2.2.2.2.2.2.2.1.trans hcl.symm, hv.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [hcl]),
    fun hm => by rw [hpr]; exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm,
    fun hm => ⟨(hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hm).1,
      hpr.trans (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hm).2⟩⟩
  rw [hdc]; exact hv.2.2.2.2.2.2.2.2.2.2.1

/-! ## 2. Signed Byte, BitVec & Array-Set Helpers -/

private theorem bv8_toInt_signExtend32 (v : BitVec 8) :
    (BitVec.signExtend 32 v).toInt = v.toInt := by
  rw [BitVec.toInt_signExtend]
  have h1 : -128 ≤ v.toInt := v.le_toInt
  have h2 : v.toInt < 128 := v.toInt_lt
  change v.toInt.bmod 256 = v.toInt
  unfold Int.bmod; dsimp only
  split <;> omega

public theorem bv8_sgt0_iff {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) :
    BitVec.slt (BitVec.signExtend 32 (BitVec.truncate 8 (0#32))) (BitVec.signExtend 32 v) = true ↔
      v = 1#8 := by
  have hz : BitVec.signExtend 32 (BitVec.truncate 8 0#32) = 0#32 := by decide
  rw [hz, BitVec.slt, decide_eq_true_eq, BitVec.toInt_zero, bv8_toInt_signExtend32]
  rcases hdom with rfl | rfl | rfl <;> decide

public theorem bv8_slt0_iff {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) :
    BitVec.slt (BitVec.signExtend 32 v) (BitVec.signExtend 32 (BitVec.truncate 8 (0#32))) = true ↔
      v = 0xFF#8 := by
  have hz : BitVec.signExtend 32 (BitVec.truncate 8 0#32) = 0#32 := by decide
  rw [hz, BitVec.slt, decide_eq_true_eq, BitVec.toInt_zero, bv8_toInt_signExtend32]
  rcases hdom with rfl | rfl | rfl <;> decide

public theorem bv8_sge0_false_iff {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) :
    BitVec.sle (BitVec.signExtend 32 (BitVec.truncate 8 (0#32))) (BitVec.signExtend 32 v) = false ↔
      v = 0xFF#8 := by
  have hz : BitVec.signExtend 32 (BitVec.truncate 8 0#32) = 0#32 := by decide
  rw [hz, BitVec.sle, decide_eq_false_iff_not, BitVec.toInt_zero, bv8_toInt_signExtend32]
  rcases hdom with rfl | rfl | rfl <;> decide

public theorem bv8_sge0_true_iff {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) :
    BitVec.sle (BitVec.signExtend 32 (BitVec.truncate 8 (0#32))) (BitVec.signExtend 32 v) = true ↔
      v = 0#8 ∨ v = 1#8 := by
  have hz : BitVec.signExtend 32 (BitVec.truncate 8 0#32) = 0#32 := by decide
  rw [hz, BitVec.sle, decide_eq_true_eq, BitVec.toInt_zero, bv8_toInt_signExtend32]
  rcases hdom with rfl | rfl | rfl <;> decide

public theorem bv8_domain_unassigned_of_ne {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) (hne1 : v ≠ 1#8) (hneF : v ≠ 0xFF#8) :
    v = 0#8 := by
  rcases hdom with rfl | rfl | rfl <;> simp_all

private theorem bv32_xor1_eq_xor1_toNat (x : BitVec 32) :
    (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by
  simp [BitVec.toNat_xor]

private theorem bv64_trunc32_of_lt {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    BitVec.truncate 32 x = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

public theorem bv64_add_u32_toNat {a : BitVec 64} {b : BitVec 32}
    (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b.setWidth 64).toNat = a.toNat + b.toNat := by
  rw [bv64_add_toNat (by rw [Common.bv32_setWidth64_toNat]; exact h), Common.bv32_setWidth64_toNat]

public theorem bv64_mul4_toNat {a : BitVec 64} (h : 4 * a.toNat < 2 ^ 64) :
    (a * 4#64).toNat = 4 * a.toNat := by
  rw [BitVec.toNat_mul, show (4#64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

/-! ## 3. Phase Store Sub-Expression & WP (`phaseStoreWrap`) -/

/-- Phase assignment block jumping to `jCont` after optionally storing `±1` into `phases[v]`. -/
@[expose] public noncomputable def phaseStoreBlock (phasesPtr v64 : BitVec 64) (lit : BitVec 32)
    (jCont : Cont []) : Expr Val Cont [i64] :=
  cLet (OpCode.and i32) (Arg.var lit, Arg.imm 1, ()) fun p =>
  cLet (OpCode.cmp CmpOp.ne i32 Ty.bool) (Arg.var p.fst, Arg.imm 0, ()) fun c =>
  Expr.jnz (Arg.var c.fst)
    (cLet (OpCode.add i64) (Arg.var phasesPtr, Arg.var v64, ()) fun a =>
     cLet (OpCode.neg i32) (Arg.imm 1, ()) fun nv =>
     cLet (OpCode.trunc 32 8) (Arg.var nv.fst, ()) fun b =>
     cSt i8 (Arg.var b.fst) (Arg.var a.fst) (Expr.jump jCont ()))
    (cLet (OpCode.add i64) (Arg.var phasesPtr, Arg.var v64, ()) fun a =>
     cLet (OpCode.trunc 32 8) (Arg.imm 1, ()) fun b =>
     cSt i8 (Arg.var b.fst) (Arg.var a.fst) (Expr.jump jCont ()))

/-- Exact `group` wrapper matching C0's `if (rec_ph) { phases[v] = ...; } kRest` (when
`dynProb = true`) or unconditional `phases[v] = ...; kRest` (when `dynProb = false`). -/
@[expose] public noncomputable def phaseStoreWrap (dynProb : Bool) (rec_ph : Bool) (phasesPtr v64
    : BitVec 64)
    (lit : BitVec 32) (kRest : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ => kRest) Blocks.nil)
    (fun Js =>
      if dynProb then
        Expr.jnz (Arg.var rec_ph)
          (Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ => Expr.jump Js.fst ()) Blocks.nil)
            (fun Js2 => phaseStoreBlock phasesPtr v64 lit Js2.fst))
          (Expr.jump Js.fst ())
      else
        phaseStoreBlock phasesPtr v64 lit Js.fst)

private theorem phaseStoreBlock_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {phasesPtr v64 : BitVec 64} {lit : BitVec 32} {jCont : Cont []}
    {phases : List (BitVec 8)} {R : Mem 64 → Prop}
    (hv_lt : v64.toNat < phases.length)
    (hm : (array (t := i8) phasesPtr phases ⋆ R) m)
    (hk : ∀ phases' : List (BitVec 8), phases'.length = phases.length →
      ∀ m', (array (t := i8) phasesPtr phases' ⋆ R) m' → jCont () m') :
    wp Γ Q X (phaseStoreBlock phasesPtr v64 lit jCont) m := by
  dsimp only [phaseStoreBlock, cLet, cSt]
  sym =>
    fsteps_nogrp
    · ftactic => exact hk _ (by assumption) _ (by assumption)
    · ftactic => exact hk _ (by assumption) _ (by assumption)

private theorem phaseStoreWrap_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {dynProb rec_ph : Bool} {phasesPtr v64 : BitVec 64} {lit : BitVec 32}
    {phases : List (BitVec 8)} {R : Mem 64 → Prop} {kRest : Expr Val Cont [i64]}
    (hv_lt : v64.toNat < phases.length)
    (hm : (array (t := i8) phasesPtr phases ⋆ R) m)
    (hk : ∀ phases' : List (BitVec 8), phases'.length = phases.length →
      ∀ m', (array (t := i8) phasesPtr phases' ⋆ R) m' → wp Γ Q X kRest m') :
    wp Γ Q X (phaseStoreWrap dynProb rec_ph phasesPtr v64 lit kRest) m := by
  dsimp only [phaseStoreWrap]
  apply wp_join_state0 (Inv := fun (_ : Unit) m' =>
    ∃ phases' : List (BitVec 8), phases'.length = phases.length ∧
      (array (t := i8) phasesPtr phases' ⋆ R) m')
  · rintro _ _ m' ⟨phases', hlen, hm'⟩
    rw [Blocks.get_here]
    exact hk phases' hlen m' hm'
  · intro Js hJ
    cases dynProb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact phaseStoreBlock_wp hv_lt hm fun phases' hlen m' hm' => hJ () m' ⟨phases', hlen, hm'⟩
    · simp only [↓reduceIte]
      sym =>
        fsteps_nogrp
        · ftactic =>
            apply wp_join_state0 (Inv := fun (_ : Unit) m' =>
              ∃ phases' : List (BitVec 8), phases'.length = phases.length ∧
                (array (t := i8) phasesPtr phases' ⋆ R) m')
            · rintro _ _ m' ⟨phases', hlen, hm'⟩
              rw [Blocks.get_here]
              exact hJ () m' ⟨phases', hlen, hm'⟩
            · intro Js2 hJ2
              exact phaseStoreBlock_wp hv_lt hm fun phases' hlen m' hm' =>
                hJ2 () m' ⟨phases', hlen, hm'⟩
        · ftactic =>
            exact hJ () m ⟨phases, rfl, hm⟩

/-! ## 4. Reason Assignment & Full Unit-Assign Core (`assignRsnGroup`, `assignCoreExpr`) -/

/-- Exact binary hyper-binary reason selection block matching `J_387` + `J_396`
(`lines 959-1005`). -/
@[expose] public noncomputable def binRsnInner (rsnPtr : BitVec 64) (bigbig : Bool)
    (notLit32 notRsnWord : BitVec 32) (v64 : BitVec 64)
    (kReason : BitVec 32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  cLet (OpCode.or i32) (Arg.imm 2147483648, Arg.var notLit32, ()) fun pFallback =>
  Expr.group (sig := [[i32]])
    (fun _ => Blocks.cons (fun b =>
      cLet (OpCode.mul i64) (Arg.var v64, Arg.imm 4, ()) fun off =>
      cLet (OpCode.add i64) (Arg.var rsnPtr, Arg.var off.fst, ()) fun addr =>
      cSt i32 (Arg.var b.fst) (Arg.var addr.fst) (kReason b.fst)) Blocks.nil)
    (fun Js =>
      Expr.jnz (Arg.var bigbig)
        (cLet (OpCode.lshr i32) (Arg.var notLit32, Arg.imm 1, ()) fun nv =>
         cLet (OpCode.zext 32 64) (Arg.var nv.fst, ()) fun nv64 =>
         cLet (OpCode.mul i64) (Arg.var nv64.fst, Arg.imm 4, ()) fun noff =>
         cLet (OpCode.add i64) (Arg.var rsnPtr, Arg.var noff.fst, ()) fun naddr =>
         cLd i32 (Arg.var naddr.fst) fun nr =>
         Expr.group (sig := [[i32]])
           (fun _ => Blocks.cons (fun br => Expr.jump Js.fst (Arg.var br.fst, ())) Blocks.nil)
           (fun Js2 =>
             cLet (OpCode.cmp CmpOp.ne i32 Ty.bool) (Arg.var nr, Arg.imm 4294967295, ()) fun c1 =>
             Expr.jnz (Arg.var c1.fst)
               (cLet (OpCode.and i32) (Arg.var nr, Arg.imm 2147483648, ()) fun band =>
                cLet (OpCode.cmp CmpOp.ne i32 Ty.bool)
                  (Arg.var band.fst, Arg.imm 0, ()) fun c2 =>
                Expr.jnz (Arg.var c2.fst)
                  (Expr.jump Js2.fst (Arg.var nr, ()))
                  (Expr.jump Js2.fst (Arg.var pFallback.fst, ())))
               (Expr.jump Js2.fst (Arg.var pFallback.fst, ()))))
        (Expr.jump Js.fst (Arg.var pFallback.fst, ())))
where
  -- `notRsnWord` parameter kept unused in AST so `binRsnInner` signature stays uniform.
  __unused := notRsnWord

/-- Computes `level0` vs non-zero `reason`/`deactivate_variable`/`unfl` update (`J_367`/`J_554`). -/
@[expose] public noncomputable def assignRsnGroup (isBin : Bool) (hp rsnPtr : BitVec 64)
    (bigbig : Bool) (notLit32 cr32 assignLvl : BitVec 32) (v64 unfl : BitVec 64)
    (kAfter : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun _ => Blocks.cons (fun b => kAfter b.fst) Blocks.nil)
    (fun Js =>
      cLet (OpCode.cmp CmpOp.eq i32 Ty.bool) (Arg.var assignLvl, Arg.imm 0, ()) fun c =>
      Expr.jnz (Arg.var c.fst)
        (cLet (OpCode.mul i64) (Arg.var v64, Arg.imm 4, ()) fun roff =>
         cLet (OpCode.add i64) (Arg.var rsnPtr, Arg.var roff.fst, ()) fun raddr =>
         cSt i32 (Arg.imm 4294967295) (Arg.var raddr.fst)
         (cLet (OpCode.trunc 64 32) (Arg.var v64, ()) fun v32 =>
          @Expr.call Val Cont [i64] "kissat_deactivate_variable" [i64, i32, i32] []
            (Arg.var hp, Arg.var v32.fst, Arg.imm 0, ()) (fun _ =>
          cLet (OpCode.add i64) (Arg.var unfl, Arg.imm 1, ()) fun unfl1 =>
          Expr.jump Js.fst (Arg.var unfl1.fst, ())) .auto))
        (if isBin then
          binRsnInner rsnPtr bigbig notLit32 cr32 v64 fun _ =>
            Expr.jump Js.fst (Arg.var unfl, ())
         else
          cLet (OpCode.mul i64) (Arg.var v64, Arg.imm 4, ()) fun roff =>
          cLet (OpCode.add i64) (Arg.var rsnPtr, Arg.var roff.fst, ()) fun raddr =>
          cSt i32 (Arg.var cr32) (Arg.var raddr.fst)
          (Expr.jump Js.fst (Arg.var unfl, ()))))

/-- Complete unit-literal assignment sequence matching `lines 889-930` (bin) and `1339-1379`
(large) verbatim! Takes `lit`, `assignLvl`, `(tend, unass, unfl)` and passes `(unass - 1,
tend + 1, unfl')` to `kJump`. -/
@[expose] public noncomputable def assignCoreExpr (dynProb isBin : Bool) (ctx : PropStaticCtx)
    (lit notLit32 cr32 assignLvl : BitVec 32) (tend unass unfl : BitVec 64)
    (kJump : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  cLet (OpCode.lshr i32) (Arg.var lit, Arg.imm 1, ()) fun v32 =>
  cLet (OpCode.zext 32 64) (Arg.var v32.fst, ()) fun v64 =>
  cLet (OpCode.zext 32 64) (Arg.var lit, ()) fun lit64 =>
  cLet (OpCode.add i64) (Arg.var ctx.valsPtr, Arg.var lit64.fst, ()) fun vp =>
  cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 1, ()) fun b1 =>
  cSt i8 (Arg.var b1.fst) (Arg.var vp.fst)
  (cLet (OpCode.xor i32) (Arg.var lit, Arg.imm 1, ()) fun nlit =>
   cLet (OpCode.zext 32 64) (Arg.var nlit.fst, ()) fun nlit64 =>
   cLet (OpCode.add i64) (Arg.var ctx.valsPtr, Arg.var nlit64.fst, ()) fun np =>
   cLet (OpCode.neg i32) (Arg.imm 1, ()) fun neg1 =>
   cLet (OpCode.trunc 32 8) (Arg.var neg1.fst, ()) fun bneg =>
   cSt i8 (Arg.var bneg.fst) (Arg.var np.fst)
   (cLet (OpCode.sub i64) (Arg.var unass, Arg.imm 1, ()) fun unass1 =>
    phaseStoreWrap dynProb ctx.rec_ph ctx.phasesPtr v64.fst lit
      (cLet (OpCode.mul i64) (Arg.var v64.fst, Arg.imm 4, ()) fun loff =>
       cLet (OpCode.add i64) (Arg.var ctx.lvlPtr, Arg.var loff.fst, ()) fun laddr =>
       cSt i32 (Arg.var assignLvl) (Arg.var laddr.fst)
       (assignRsnGroup isBin ctx.hp ctx.rsnPtr ctx.bigbig notLit32 cr32 assignLvl
          v64.fst unfl fun unfl' =>
        cLet (OpCode.mul i64) (Arg.var v64.fst, Arg.imm 4, ()) fun tpoff =>
        cLet (OpCode.add i64) (Arg.var ctx.tposPtr, Arg.var tpoff.fst, ()) fun tpaddr =>
        cLet (OpCode.trunc 64 32) (Arg.var tend, ()) fun tend32 =>
        cSt i32 (Arg.var tend32.fst) (Arg.var tpaddr.fst)
        (cLet (OpCode.mul i64) (Arg.var tend, Arg.imm 4, ()) fun toff =>
         cLet (OpCode.add i64) (Arg.var ctx.trailPtr, Arg.var toff.fst, ()) fun taddr =>
         cSt i32 (Arg.var lit) (Arg.var taddr.fst)
         (cLet (OpCode.add i64) (Arg.var tend, Arg.imm 1, ()) fun tend1 =>
          kJump unass1.fst tend1.fst unfl'))))))

private theorem binRsnInner_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {rsnPtr : BitVec 64} {bigbig : Bool} {notLit32 unusedCr : BitVec 32} {v64 : BitVec 64}
    {rsn : List (BitVec 32)} {R : Mem 64 → Prop}
    {kReason : BitVec 32 → Expr Val Cont [i64]}
    (hv_lt : v64.toNat < rsn.length)
    (hnot_lt : notLit32.toNat / 2 < rsn.length)
    (hm : (array (t := i32) rsnPtr rsn ⋆ R) m)
    (hk :
      let nr := rsn[notLit32.toNat / 2]?.getD 0xFFFFFFFF#32
      let jr := if bigbig ∧ nr ≠ 0xFFFFFFFF#32 ∧ (nr &&& pwBinFlag) ≠ 0#32 then nr
        else notLit32 ||| pwBinFlag
      ∀ m', (array (t := i32) rsnPtr (rsn.set v64.toNat jr) ⋆ R) m' →
        wp Γ Q X (kReason jr) m') :
    wp Γ Q X (binRsnInner rsnPtr bigbig notLit32 unusedCr v64 kReason) m := by
  dsimp only [binRsnInner, cLet, cLd, cSt]
  have hf_eq : 2147483648#32 ||| notLit32 = notLit32 ||| pwBinFlag := by
    rw [BitVec.or_comm]; rfl
  let jrExpected :=
    let nr := rsn[notLit32.toNat / 2]?.getD 0xFFFFFFFF#32
    if bigbig ∧ nr ≠ 0xFFFFFFFF#32 ∧ (nr &&& pwBinFlag) ≠ 0#32 then nr
    else notLit32 ||| pwBinFlag
  apply wp_join_state_pure (α := BitVec 32) (fun jr => (jr, ())) (fun jr => jr = jrExpected)
  · rintro _ jr rfl
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i hm_s; fold_pk at hm_s
          dsimp only [jrExpected] at *
          refine hk _ (fperm% hm_s)
  · intro Js hJ
    cases hbb : bigbig
    · sym =>
        fsteps_nogrp
        · ftactic =>
            change 2147483648#32 ||| notLit32 = jrExpected
            rw [hf_eq]; simp only [jrExpected, hbb, Bool.false_eq_true, false_and, ↓reduceIte]
    · sym =>
        fsteps_nogrp
        · ftactic =>
            have hnv : ((notLit32 >>> 1#32).setWidth 64).toNat = notLit32.toNat / 2 :=
              bv32_lshr1_zext64_toNat notLit32
            have hnv_lt : ((notLit32 >>> 1#32).setWidth 64).toNat < rsn.length := by
              rw [hnv]; exact hnot_lt
            apply wp_join_state_pure (α := BitVec 32) (fun jr => (jr, ()))
              (fun jr => jr = jrExpected)
            · rintro _ jr rfl
              rw [Blocks.get_here]; dsimp only
              exact hJ jrExpected rfl
            · intro Js2 hJ2
              have hnr_eq :
                  rsn[((notLit32 >>> 1#32).setWidth 64).toNat]'hnv_lt =
                    rsn[notLit32.toNat / 2]?.getD 0xFFFFFFFF#32 := by
                rw [List.getElem?_eq_getElem hnot_lt, Option.getD_some]
                congr 1
              have hnr_eq2 :
                  rsn[notLit32.toNat / 2]'hnot_lt =
                    rsn[notLit32.toNat / 2]?.getD 0xFFFFFFFF#32 := by
                rw [List.getElem?_eq_getElem hnot_lt, Option.getD_some]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have h1 : rsn[((notLit32 >>> 1#32).setWidth 64).toNat]'hnv_lt ≠
                        4294967295#32 := by assumption
                    have h2 : (rsn[((notLit32 >>> 1#32).setWidth 64).toNat]'hnv_lt &&&
                        2147483648#32) ≠ 0#32 := by assumption
                    rw [hnr_eq] at h1 h2
                    rw [hnr_eq2]
                    change _ = if bigbig = true ∧
                        rsn[notLit32.toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
                        (rsn[notLit32.toNat / 2]?.getD 0xFFFFFFFF#32 &&& pwBinFlag) ≠
                          0#32 then _ else _
                    simp only [show (2147483648#32 : BitVec 32) = pwBinFlag from rfl] at h1 h2
                    simp only [hbb, h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
                · ftactic =>
                    have h2 : (rsn[((notLit32 >>> 1#32).setWidth 64).toNat]'hnv_lt &&&
                        2147483648#32) = 0#32 := by assumption
                    rw [hnr_eq] at h2
                    change 2147483648#32 ||| notLit32 = jrExpected
                    rw [hf_eq]
                    change _ = if bigbig = true ∧ _ ∧
                        (rsn[notLit32.toNat / 2]?.getD 0xFFFFFFFF#32 &&& pwBinFlag) ≠
                          0#32 then _ else _
                    simp only [show (2147483648#32 : BitVec 32) = pwBinFlag from rfl] at h2
                    simp [h2]
                · ftactic =>
                    have h1 : rsn[((notLit32 >>> 1#32).setWidth 64).toNat]'hnv_lt =
                        4294967295#32 := by assumption
                    rw [hnr_eq] at h1
                    change 2147483648#32 ||| notLit32 = jrExpected
                    rw [hf_eq]
                    change _ = if bigbig = true ∧
                        rsn[notLit32.toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧ _
                      then _ else _
                    simp [h1]

@[expose] public noncomputable def deactHdr (h : FullHdr)
    (unass qsi qss qf ql hl : BitVec 64) : FullHdr :=
  (((((h.set_unassigned unass).set_q_search_idx qsi).set_q_search_stamp
    qss).set_q_first qf).set_q_last ql).set_heap_len hl

public structure PropDeactHdrPres (h h' : FullHdr) : Prop where
  exact_eq : h' = deactHdr h h'.unassigned h'.q_search_idx h'.q_search_stamp
    h'.q_first h'.q_last h'.heap_len

public theorem PropDeactHdrPres.refl (h : FullHdr) : PropDeactHdrPres h h :=
  ⟨by cases h; rfl⟩

public theorem PropDeactHdrPres.cfg {h h' : FullHdr} (hd : PropDeactHdrPres h h') :
    h.CfgEq h' := by
  rw [hd.exact_eq]; rfl

public theorem PropDeactHdrPres.toPropSearchHdrPres {h h' : FullHdr}
    (hd : PropDeactHdrPres h h') : PropSearchHdrPres h h' := by
  refine ⟨?_⟩; rw [hd.exact_eq]; cases h; rfl

private theorem assignRsnGroup_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {isBin : Bool} {hp rsnPtr : BitVec 64} {bigbig : Bool}
    {notLit32 cr32 assignLvl : BitVec 32} {v64 unfl : BitVec 64}
    {hMem : FullHdr} {vals : List (BitVec 8)}
    {rsn fl qp qn qs hpArr ps : List (BitVec 32)} {sc : List (BitVec 64)}
    {R : Mem 64 → Prop} {kAfter : BitVec 64 → Expr Val Cont [i64]}
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (hv_rsn : v64.toNat < rsn.length)
    (hnot_rsn : isBin = true → notLit32.toNat / 2 < rsn.length)
    (hcv32 : hMem.cur_vars.toNat < 2 ^ 32) (hv_cv : v64.toNat < hMem.cur_vars.toNat)
    (hvals_len : 2 * hMem.cur_vars.toNat ≤ vals.length)
    (hfl_len : hMem.cur_vars.toNat ≤ fl.length) (hqp_len : hMem.cur_vars.toNat ≤ qp.length)
    (hqn_len : hMem.cur_vars.toNat ≤ qn.length) (hqs_len : hMem.cur_vars.toNat ≤ qs.length)
    (hhp_len : hMem.cur_vars.toNat ≤ hpArr.length) (hps_len : hMem.cur_vars.toNat ≤ ps.length)
    (hsc_len : hMem.cur_vars.toNat ≤ sc.length)
    (hm : (array (t := i32) rsnPtr rsn ⋆
      deactivateMem hp hMem vals fl qp qn qs hpArr ps sc ⋆ R) m)
    (hk :
      let nr := rsn[notLit32.toNat / 2]?.getD 0xFFFFFFFF#32
      let binRsn := if bigbig ∧ nr ≠ 0xFFFFFFFF#32 ∧ (nr &&& pwBinFlag) ≠ 0#32 then nr
        else notLit32 ||| pwBinFlag
      let rsnWord := if assignLvl = 0#32 then 0xFFFFFFFF#32 else if isBin then binRsn else cr32
      let unfl' := if assignLvl = 0#32 then unfl + 1#64 else unfl
      ∀ hMem' fl' qp' qn' hpArr' ps',
        PropDeactHdrPres hMem hMem' →
        fl'.length = fl.length → qp'.length = qp.length → qn'.length = qn.length →
        hpArr'.length = hpArr.length → ps'.length = ps.length →
        ∀ m', (array (t := i32) rsnPtr (rsn.set v64.toNat rsnWord) ⋆
          deactivateMem hp hMem' vals fl' qp' qn' qs hpArr' ps' sc ⋆ R) m' →
        wp Γ Q X (kAfter unfl') m') :
    wp Γ Q X (assignRsnGroup isBin hp rsnPtr bigbig notLit32 cr32 assignLvl
      v64 unfl kAfter) m := by
  dsimp only [assignRsnGroup]
  let nr := rsn[notLit32.toNat / 2]?.getD 0xFFFFFFFF#32
  let binRsn := if bigbig ∧ nr ≠ 0xFFFFFFFF#32 ∧ (nr &&& pwBinFlag) ≠ 0#32 then nr
    else notLit32 ||| pwBinFlag
  let rsnWord := if assignLvl = 0#32 then 0xFFFFFFFF#32 else if isBin then binRsn else cr32
  let unfl' := if assignLvl = 0#32 then unfl + 1#64 else unfl
  apply wp_join_state1 (α := BitVec 64) id
    (fun u m' => u = unfl' ∧ ∃ hMem' fl' qp' qn' hpArr' ps',
      PropDeactHdrPres hMem hMem' ∧
      fl'.length = fl.length ∧ qp'.length = qp.length ∧ qn'.length = qn.length ∧
      hpArr'.length = hpArr.length ∧ ps'.length = ps.length ∧
      (array (t := i32) rsnPtr (rsn.set v64.toNat rsnWord) ⋆
        deactivateMem hp hMem' vals fl' qp' qn' qs hpArr' ps' sc ⋆ R) m')
  · rintro _ u m' ⟨rfl, hMem', fl', qp', qn', hpArr', ps', hmp, hfl', hqp', hqn', hhp', hps', hm'⟩
    rw [Blocks.get_here]; dsimp only
    exact hk hMem' fl' qp' qn' hpArr' ps' hmp hfl' hqp' hqn' hhp' hps' m' hm'
  · intro Js hJ
    dsimp only [cLet, cLd, cSt]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hal0 : assignLvl = 0#32 := by assumption
          have hrsn' : rsnWord = 4294967295#32 := by simp [rsnWord, hal0]
          have hun' : unfl' = unfl + 1#64 := by simp [unfl', hal0]
          c0_hcall hDeact
          refine ⟨hMem, vals, fl, qp, qn, qs, hpArr, ps, sc,
            array (t := i32) rsnPtr (rsn.set v64.toNat 4294967295#32) ⋆ R,
            hcv32, hvals_len, hfl_len, hqp_len, hqn_len, hqs_len, hhp_len, hps_len, hsc_len,
            by rename_i hm_s; fold_pk at hm_s; fperm hm_s, ?_⟩
          have hnot_le : ¬ hMem.cur_vars.toNat ≤ (BitVec.truncate 32 v64).toNat := by
            simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : v64.toNat < 2 ^ 32)]
            omega
          simp only [hnot_le, ↓reduceIte]
          intro unass' qsi' qss' qf' ql' hl' fl' qp' qn' hpArr' ps' m'
            hfl_eq' hqp_eq' hqn_eq' hhp_eq' hps_eq' hm'
          let hMem' := deactHdr hMem unass' qsi' qss' qf' ql' hl'
          have hmp : PropDeactHdrPres hMem hMem' := ⟨by cases hMem; rfl⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine ⟨hun'.symm, hMem', fl', qp', qn', hpArr', ps', hmp, hfl_eq', hqp_eq',
                  hqn_eq', hhp_eq', hps_eq', ?_⟩
                rw [hrsn']
                change (array (t := i32) rsnPtr (rsn.set v64.toNat 4294967295#32) ⋆
                  deactivateMem hp hMem' vals fl' qp' qn' qs hpArr' ps' sc ⋆ R) m'
                fperm
      · ftactic =>
          have halnz : assignLvl ≠ 0#32 := by assumption
          have hun' : unfl' = unfl := by simp [unfl', halnz]
          cases hb : isBin
          · simp only [Bool.false_eq_true, ↓reduceIte]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hrsn' : rsnWord = cr32 := by simp [rsnWord, halnz, hb]
                  refine ⟨hun'.symm, hMem, fl, qp, qn, hpArr, ps, PropDeactHdrPres.refl hMem,
                    rfl, rfl, rfl, rfl, rfl, ?_⟩
                  rename_i hm_s; fold_pk at hm_s; rw [hrsn']; fperm hm_s
          · simp only [↓reduceIte]
            have hnot_lt' := hnot_rsn hb
            have hm_rot : (array (t := i32) rsnPtr rsn ⋆
                (deactivateMem hp hMem vals fl qp qn qs hpArr ps sc ⋆ R)) m := by
              fperm
            refine binRsnInner_wp hv_rsn hnot_lt' hm_rot fun m' hm' => ?_
            have hrsn' : rsnWord = binRsn := by simp [rsnWord, halnz, hb]
            refine hJ unfl m' ⟨hun'.symm, hMem, fl, qp, qn, hpArr, ps,
              PropDeactHdrPres.refl hMem, rfl, rfl, rfl, rfl, rfl, ?_⟩
            rw [hrsn']; fperm

private theorem coreWitnessInv_congr_noncore {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hval : vs₂.values = vs₁.values) (hlvl : vs₂.level = vs₁.level)
    (hrsn : vs₂.reason = vs₁.reason) (htrl : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (hwv : vs₂.watch_vec = vs₁.watch_vec) (har : vs₂.arena = vs₁.arena)
    (hws : vs₂.watch_stk = vs₁.watch_stk) (hw : CoreWitnessInv F0 F_cur h vs₁) :
    CoreWitnessInv F0 F_cur h vs₂ :=
  { ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    arena := har ▸ hw.arena
    watches := har ▸ hwv ▸ hws ▸ hw.watches
    cur_level_le := hw.cur_level_le
    trail_lits_lt := htrl ▸ hw.trail_lits_lt
    trail_vars_nodup := htrl ▸ hw.trail_vars_nodup
    vals_domain := hval ▸ hw.vals_domain
    vals_neg_iff := hval ▸ hw.vals_neg_iff
    trail_vals_true := hval ▸ htrl ▸ hw.trail_vals_true
    vals_pos_on_trail := hval ▸ hlvl ▸ htrl ▸ hw.vals_pos_on_trail
    vals_lvl_le := hval ▸ hlvl ▸ hw.vals_lvl_le
    dec_earliest := htrl ▸ hlvl ▸ hrsn ▸ hw.dec_earliest
    levels_inhabited := htrl ▸ hlvl ▸ hw.levels_inhabited
    vals_level0_sound := hval ▸ hlvl ▸ hw.vals_level0_sound
    trail_pos_inv := htp ▸ htrl ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hval ▸ hlvl ▸ hrsn ▸ hw.vals_level0_rsn_none
    frame_trail_lt := hft ▸ hw.frame_trail_lt
    frame_trail_mono := hft ▸ hw.frame_trail_mono
    frame_trail_before_lt := hft ▸ hlvl ▸ htrl ▸ hw.frame_trail_before_lt
    reason_inv := htrl ▸ hrsn ▸ hlvl ▸ hval ▸ har ▸ hw.reason_inv
    reason_lit_mem := htrl ▸ hrsn ▸ har ▸ hw.reason_lit_mem
    srch_ok := har ▸ hw.srch_ok }

private def AssignPreTail (ctx : PropStaticCtx) (hMem h : FullHdr) (vs : ArrVals)
    (assignSub : List ArrayFieldTag) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hMem.At ctx.hp) ⋆ array (t := i32) hMem.flags vs.flags ⋆
    array (t := i32) ctx.rsnPtr vs.reason ⋆ array (t := i32) ctx.trailPtr vs.trail ⋆
    array (t := i32) ctx.tposPtr vs.trail_pos ⋆ array (t := i32) hMem.q_prev vs.q_prev ⋆
    array (t := i32) hMem.q_next vs.q_next ⋆ array (t := i32) hMem.q_stamp vs.q_stamp ⋆
    array (t := i32) hMem.heap vs.heap ⋆ array (t := i32) hMem.pos vs.pos ⋆
    array (t := i64) hMem.score vs.score ⋆
    ArrSet h (propSearchArrs.filter (· ∉ assignSub)) vs ⋆ R

private def AssignPostTail (ctx : PropStaticCtx) (hMem' h : FullHdr) (vs : ArrVals)
    (vals1 phases' : List (BitVec 8)) (assignLvl rsnWord : BitVec 32)
    (v64 : Nat) (fl' qp' qn' hpArr' ps' : List (BitVec 32))
    (assignSub : List ArrayFieldTag) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) ctx.rsnPtr (vs.reason.set v64 rsnWord) ⋆
    deactivateMem ctx.hp hMem' vals1 fl' qp' qn' vs.q_stamp hpArr' ps' vs.score ⋆
    array (t := i32) ctx.lvlPtr (vs.level.set v64 assignLvl) ⋆
    array (t := i8) ctx.phasesPtr phases' ⋆
    ArrSet h (propSearchArrs.filter (· ∉ assignSub)) vs ⋆ R

public theorem assignCoreExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {dynProb isBin : Bool} {mode : PropSearchMode} {ctx : PropStaticCtx}
    {lit notLit32 cr32 assignLvl : BitVec 32} {tend unass unfl : BitVec 64}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hMem h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {kJump : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (hmode : ctx.Valid mode h)
    (hcfg_mem : hMem.CfgEq h) (hmem_cv : hMem.cur_vars = h.cur_vars)
    (hb : PropSearchHdrBounds h) (hl : ArrLensOk h propSearchArrs vs)
    (hw : CoreWitnessInv F0 F_cur (emptyWatchHdr h) (emptyWatchArrs h vs))
    (hvals_ptr : ctx.valsPtr = h.values) (hph_ptr : ctx.phasesPtr = h.phases)
    (hlvl_ptr : ctx.lvlPtr = h.level) (hrsn_ptr : ctx.rsnPtr = h.reason)
    (htp_ptr : ctx.tposPtr = h.trail_pos) (htr_ptr : ctx.trailPtr = h.trail)
    (htend_eq : tend = h.trail_end)
    (hlit_lt : lit.toNat < 2 * h.cur_vars.toNat)
    (hun : vs.values[lit.toNat]?.getD 0#8 = 0#8)
    (hale : assignLvl.toNat ≤ h.cur_level.toNat)
    (hnot_lt : isBin = true → notLit32.toNat < 2 * h.cur_vars.toNat)
    (hrsn_ok :
      let nr := vs.reason[notLit32.toNat / 2]?.getD 0xFFFFFFFF#32
      let binRsn := if ctx.bigbig ∧ nr ≠ 0xFFFFFFFF#32 ∧ (nr &&& pwBinFlag) ≠ 0#32 then nr
        else notLit32 ||| pwBinFlag
      let rsnWord := if isBin then binRsn else cr32
      (assignLvl = 0#32 → (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat])) ∧
      (assignLvl ≠ 0#32 →
        rsnWord ≠ 0xFFFFFFFF#32 ∧
        if (rsnWord &&& pwBinFlag) ≠ 0#32 then
          let ot := (rsnWord &&& pwLitMask).toNat
          ot < 2 * h.cur_vars.toNat ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat, ot]) ∧
          (((vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs.values[ot]?.getD 0#8 = 0xFF#8) ∨
            ∃ k < h.trail_end.toNat,
              (vs.trail[k]?.getD 0#32).toNat = ot ^^^ 1 ∧
              (vs.level[ot / 2]?.getD 0#32).toNat ≤ assignLvl.toNat)
        else
          rsnWord.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
          arenaClauseGarb vs.arena rsnWord.toNat = false ∧
          lit.toNat ∈ arenaClauseLits vs.arena rsnWord.toNat ∧
          ∀ q ∈ arenaClauseLits vs.arena rsnWord.toNat,
            q = lit.toNat ∨
            ((vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8) ∨
            ∃ k < h.trail_end.toNat,
              (vs.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
              (vs.level[q / 2]?.getD 0#32).toNat ≤ assignLvl.toNat))
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m)
    (hk : ∀ hMem' h' vs', ∀ unfl' : BitVec 64,
      PropDeactHdrPres hMem hMem' →
      h' = h.set_trail_end (h.trail_end + 1#64) →
      PropSearchHdrBounds h' → ArrLensOk h' propSearchArrs vs' →
      CoreWitnessInv F0 F_cur (emptyWatchHdr h') (emptyWatchArrs h' vs') →
      PropTrailExt h h' vs vs' → PropTrailRsnsPres h vs vs' → PropValsLvlPres h vs vs' →
      (∀ a, a ∉ [.values, .flags, .level, .reason, .trail, .trail_pos, .phases,
          .q_prev, .q_next, .heap, .pos] →
        vs'.get a = vs.get a) →
      (unfl' = if assignLvl = 0#32 then unfl + 1#64 else unfl) →
      ∀ m', (Eq (hMem'.At ctx.hp) ⋆ ArrSet h' propSearchArrs vs' ⋆ R) m' →
        wp Γ Q X (kJump (unass - 1#64) (h.trail_end + 1#64) unfl') m') :
    wp Γ Q X (assignCoreExpr dynProb isBin ctx lit notLit32 cr32 assignLvl
      tend unass unfl kJump) m := by
  let _ := hmode
  have hcv_le := hb.dense.cur_vars_le
  have hmv_lt32 : 2 * h.max_vars.toNat < 2 ^ 32 := propSearchHdrBounds_max_vars_lt32 hb
  have hmem_cv32 : hMem.cur_vars.toNat < 2 ^ 32 := by rw [hmem_cv]; omega
  have hv_lt : lit.toNat / 2 < h.max_vars.toNat := by omega
  have hv_cv : lit.toNat / 2 < hMem.cur_vars.toNat := by rw [hmem_cv]; omega
  have hte_lt : h.trail_end.toNat < h.cur_vars.toNat :=
    @coreWitnessInv_trail_end_lt_of_unassigned F0 F_cur (emptyWatchHdr h) (emptyWatchArrs h vs)
      hw lit.toNat hlit_lt hun
  have hte_max : h.trail_end.toNat < h.max_vars.toNat := by omega
  have hte_32 : h.trail_end.toNat < 2 ^ 32 := by omega
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hl .values (by decide)
  have hph_len : vs.phases.length = h.max_vars.toNat := hl .phases (by decide)
  have hlvl_len : vs.level.length = h.max_vars.toNat := hl .level (by decide)
  have hrsn_len : vs.reason.length = h.max_vars.toNat := hl .reason (by decide)
  have hflg_len : vs.flags.length = h.max_vars.toNat := hl .flags (by decide)
  have htp_len : vs.trail_pos.length = h.max_vars.toNat := hl .trail_pos (by decide)
  have htr_len : vs.trail.length = h.max_vars.toNat := hl .trail (by decide)
  have hqp_len : vs.q_prev.length = h.max_vars.toNat := hl .q_prev (by decide)
  have hqn_len : vs.q_next.length = h.max_vars.toNat := hl .q_next (by decide)
  have hqs_len : vs.q_stamp.length = h.max_vars.toNat := hl .q_stamp (by decide)
  have hhp_len : vs.heap.length = h.max_vars.toNat := hl .heap (by decide)
  have hps_len : vs.pos.length = h.max_vars.toNat := hl .pos (by decide)
  have hsc_len : vs.score.length = h.max_vars.toNat := hl .score (by decide)
  have hv64_eq : ((lit >>> 1#32).setWidth 64).toNat = lit.toNat / 2 :=
    bv32_lshr1_zext64_toNat lit
  have hlit_neg_lt : (lit ^^^ 1#32).toNat < 2 * h.max_vars.toNat := by
    have := (bv32_xor1_props hlit_lt).1; omega
  have hm_ptrs : hMem.values = h.values ∧ hMem.flags = h.flags ∧
      hMem.q_prev = h.q_prev ∧ hMem.q_next = h.q_next ∧
      hMem.q_stamp = h.q_stamp ∧ hMem.heap = h.heap ∧
      hMem.pos = h.pos ∧ hMem.score = h.score :=
    ⟨(congrArg FullHdrCfg.values hcfg_mem).symm, (congrArg FullHdrCfg.flags hcfg_mem).symm,
     (congrArg FullHdrCfg.q_prev hcfg_mem).symm, (congrArg FullHdrCfg.q_next hcfg_mem).symm,
     (congrArg FullHdrCfg.q_stamp hcfg_mem).symm, (congrArg FullHdrCfg.heap hcfg_mem).symm,
     (congrArg FullHdrCfg.pos hcfg_mem).symm, (congrArg FullHdrCfg.score hcfg_mem).symm⟩
  let assignSub : List ArrayFieldTag :=
    [.values, .flags, .level, .reason, .trail, .trail_pos, .phases,
     .q_prev, .q_next, .q_stamp, .heap, .pos, .score]
  have hsub : assignSub ⊆ propSearchArrs := by decide
  have hnd_sub : assignSub.Nodup := by decide
  rw [ArrSet.carve assignSub hsub propSearchArrs_nodup hnd_sub] at hm
  dsimp only [assignSub] at hm
  rw [ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.cons,
    ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.cons,
    ArrSet.cons, ArrSet.nil, sep_emp] at hm
  simp only [arrset_simp, array64_eq_array] at hm
  rw [← hvals_ptr, ← hlvl_ptr, ← hrsn_ptr, ← htr_ptr, ← htp_ptr, ← hph_ptr,
    ← hm_ptrs.2.1, ← hm_ptrs.2.2.1, ← hm_ptrs.2.2.2.1, ← hm_ptrs.2.2.2.2.1,
    ← hm_ptrs.2.2.2.2.2.1, ← hm_ptrs.2.2.2.2.2.2.1, ← hm_ptrs.2.2.2.2.2.2.2] at hm
  have hm_pre : (array (t := i8) ctx.valsPtr vs.values ⋆
      array (t := i8) ctx.phasesPtr vs.phases ⋆
      array (t := i32) ctx.lvlPtr vs.level ⋆
      AssignPreTail ctx hMem h vs assignSub R) m := by
    unfold AssignPreTail; fperm hm
  clear hm
  dsimp only [assignCoreExpr, cLet, cSt]
  sym =>
    fsteps_nogrp
    · ftactic =>
        clear hm_pre
        refine phaseStoreWrap_wp (phases := vs.phases)
          (by change ((lit >>> 1#32).setWidth 64).toNat < vs.phases.length
              rw [hv64_eq, hph_len]; exact hv_lt)
          (by fperm) fun phases' hph_len' m1 hm1 => ?_
        sym =>
          fsteps_nogrp
          · ftactic =>
              clear hm1
              rename_i hm1_lvl
              unfold AssignPreTail at hm1_lvl
              let vals1 := (vs.values.set lit.toNat 1#8).set (lit ^^^ 1#32).toNat 0xFF#8
              have hvals1_len : 2 * hMem.cur_vars.toNat ≤ vals1.length := by
                dsimp only [vals1]
                rw [List.length_set, List.length_set, hvals_len, hmem_cv]
                exact Nat.mul_le_mul_left 2 hcv_le
              have hnot_rsn_bd : isBin = true → notLit32.toNat / 2 < vs.reason.length :=
                fun hb' => by
                  rw [hrsn_len]
                  exact Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul (hnot_lt hb')) hcv_le
              refine assignRsnGroup_wp (vals := vals1) hDeact
                (by change ((lit >>> 1#32).setWidth 64).toNat < vs.reason.length
                    rw [hv64_eq, hrsn_len]; exact hv_lt)
                hnot_rsn_bd
                hmem_cv32
                (by change ((lit >>> 1#32).setWidth 64).toNat < _; rw [hv64_eq]; exact hv_cv)
                hvals1_len (by rw [hflg_len, hmem_cv]; exact hcv_le)
                (by rw [hqp_len, hmem_cv]; exact hcv_le) (by rw [hqn_len, hmem_cv]; exact hcv_le)
                (by rw [hqs_len, hmem_cv]; exact hcv_le) (by rw [hhp_len, hmem_cv]; exact hcv_le)
                (by rw [hps_len, hmem_cv]; exact hcv_le) (by rw [hsc_len, hmem_cv]; exact hcv_le)
                (R := (array (t := i32) ctx.lvlPtr
                    (vs.level.set ((lit >>> 1#32).setWidth 64).toNat assignLvl) ⋆
                  array (t := i32) ctx.trailPtr vs.trail ⋆
                  array (t := i32) ctx.tposPtr vs.trail_pos ⋆
                  array (t := i8) ctx.phasesPtr phases' ⋆
                  ArrSet h (propSearchArrs.filter (· ∉ assignSub)) vs ⋆ R))
                (by unfold deactivateMem; simp only [array64_eq_array]
                    (iterate 3 fold_pk at hm1_lvl); dsimp only [vals1]
                    rw [hm_ptrs.1, ← hvals_ptr]; fperm hm1_lvl)
                fun hMem' fl' qp' qn' hpArr' ps' hMemPres hfl' hqp' hqn' hhp' hps' m2 hm2 => ?_
              clear hm1_lvl
              have hv64_tp_lt : ((lit >>> 1#32).setWidth 64).toNat < vs.trail_pos.length := by
                rw [hv64_eq, htp_len]; exact hv_lt
              have htend_tr_lt : tend.toNat < vs.trail.length := by
                rw [htend_eq, htr_len]; exact hte_max
              let nr := vs.reason[notLit32.toNat / 2]?.getD 0xFFFFFFFF#32
              let binRsn :=
                if ctx.bigbig ∧ nr ≠ 0xFFFFFFFF#32 ∧ (nr &&& pwBinFlag) ≠ 0#32
                then nr else notLit32 ||| pwBinFlag
              let rsnWord :=
                if assignLvl = 0#32 then 0xFFFFFFFF#32 else if isBin then binRsn else cr32
              have hm2_post : (array (t := i32) ctx.tposPtr vs.trail_pos ⋆
                  array (t := i32) ctx.trailPtr vs.trail ⋆
                  AssignPostTail ctx hMem' h vs vals1 phases' assignLvl rsnWord
                    ((lit >>> 1#32).setWidth 64).toNat fl' qp' qn' hpArr' ps' assignSub R) m2 := by
                unfold AssignPostTail; fperm hm2
              clear hm2
              sym =>
                fsteps_nogrp
                · ftactic =>
                      clear hm2_post
                      rename_i hm_end
                      unfold AssignPostTail deactivateMem at hm_end
                      simp only [array64_eq_array] at hm_end
                      let unfl' := if assignLvl = 0#32 then unfl + 1#64 else unfl
                      have hfl'_len : fl'.length = h.max_vars.toNat := hfl'.trans hflg_len
                      have hqp'_len : qp'.length = h.max_vars.toNat := hqp'.trans hqp_len
                      have hqn'_len : qn'.length = h.max_vars.toNat := hqn'.trans hqn_len
                      have hhp'_len : hpArr'.length = h.max_vars.toNat := hhp'.trans hhp_len
                      have hps'_len : ps'.length = h.max_vars.toNat := hps'.trans hps_len
                      have hph'_len : phases'.length = h.max_vars.toNat :=
                        hph_len'.trans hph_len
                      have hr_res := coreWitnessInv_assign (propSearchHdrBounds_emptyWatchHdr hb)
                        (arrLensOk_emptyWatchArrs hl) hw hlit_lt hun hale
                        (rsn := rsnWord)
                        (fun hl0 => by
                          simp only [rsnWord, hl0, ↓reduceIte]
                          exact ⟨trivial, hrsn_ok.1 hl0⟩)
                        (fun hlnz => by
                          simp only [rsnWord, hlnz, ↓reduceIte]
                          exact hrsn_ok.2 hlnz)
                        hfl'_len hph'_len
                      rcases hr_res with ⟨_, hb_nw', hl_nw', hw_nw', hte_ext, hrsn_ext⟩
                      let h' := h.set_trail_end (h.trail_end + 1#64)
                      let vs' : ArrVals :=
                        { vs with
                          values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
                          flags := fl'
                          level := vs.level.set (lit.toNat / 2) assignLvl
                          reason := vs.reason.set (lit.toNat / 2) rsnWord
                          trail := vs.trail.set h.trail_end.toNat lit
                          trail_pos :=
                            vs.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
                          phases := phases'
                          q_prev := qp'
                          q_next := qn'
                          heap := hpArr'
                          pos := ps' }
                      have hb' : PropSearchHdrBounds h' :=
                        ⟨{ hb_nw'.dense with wlen_le := hb.dense.wlen_le }, hb.delayed_cap_lt⟩
                      have hl' : ArrLensOk h' propSearchArrs vs' := fun a ha => by
                        cases a <;>
                          (simp only [arrset_simp, emptyWatchHdr, emptyWatchArrs,
                             FullHdr.set_wlen, h', vs'] at hl_nw' ⊢;
                           first
                             | exact hl_nw' _ ha
                             | exact hl _ ha
                             | exact hqp'_len
                             | exact hqn'_len
                             | exact hhp'_len
                             | exact hps'_len)
                      have hh_nw_eq : emptyWatchHdr h' =
                          (emptyWatchHdr h).set_trail_end ((emptyWatchHdr h).trail_end + 1#64) := by
                        cases h; rfl
                      have hw_nw'_h : CoreWitnessInv F0 F_cur (emptyWatchHdr h')
                          { emptyWatchArrs h vs with
                            values := ((emptyWatchArrs h vs).values.set lit.toNat 1#8).set
                              (lit.toNat ^^^ 1) 0xFF#8
                            flags := fl'
                            level := (emptyWatchArrs h vs).level.set (lit.toNat / 2) assignLvl
                            reason := (emptyWatchArrs h vs).reason.set (lit.toNat / 2) rsnWord
                            trail := (emptyWatchArrs h vs).trail.set
                              (emptyWatchHdr h).trail_end.toNat lit
                            trail_pos := (emptyWatchArrs h vs).trail_pos.set (lit.toNat / 2)
                              (BitVec.ofNat 32 (emptyWatchHdr h).trail_end.toNat)
                            phases := phases' } := by
                        rw [hh_nw_eq]; exact hw_nw'
                      have hw' : CoreWitnessInv F0 F_cur (emptyWatchHdr h')
                          (emptyWatchArrs h' vs') :=
                        coreWitnessInv_congr_noncore (vs₂ := emptyWatchArrs h' vs')
                          (by cases vs; rfl) (by cases vs; rfl) (by cases vs; rfl)
                          (by cases vs; rfl) (by cases vs; rfl) (by cases vs; rfl)
                          (by cases h; cases vs; rfl) (by cases vs; rfl)
                          (by cases h; cases vs; rfl) hw_nw'_h
                      have hte_live : PropTrailExt h h' vs vs' :=
                        ⟨hte_ext.trail_end_ge, hte_ext.trail_pres, hte_ext.values_pres,
                          hte_ext.level_pres, hte_ext.trail_pos_pres⟩
                      have hrsn_live : PropTrailRsnsPres h vs vs' := fun i hi => hrsn_ext i hi
                      have hvlp_live : PropValsLvlPres h vs vs' :=
                        ⟨hte_ext.values_pres, fun l hl hnz => by
                          change (vs.level.set (lit.toNat / 2) assignLvl)[l / 2]? = vs.level[l / 2]?
                          exact coreWitnessInv_assign_level_pres_vals (h := emptyWatchHdr h)
                            (vs := emptyWatchArrs h vs) hw hlit_lt hun l hl hnz,
                         rfl⟩
                      have hun_eq : ∀ a, a ∉ assignSub → vs'.get a = vs.get a := fun a ha => by
                        cases a <;> first | exact rfl | exact absurd ha (by decide)
                      have hun_out : ∀ a, a ∉ [.values, .flags, .level, .reason, .trail,
                          .trail_pos, .phases, .q_prev, .q_next, .heap, .pos] →
                          vs'.get a = vs.get a := fun a ha => by
                        cases a <;> first | exact rfl | exact absurd ha (by decide)
                      change wp Γ Q X (kJump (unass - 1#64) (tend + 1#64) unfl') _
                      rw [htend_eq]
                      refine hk hMem' h' vs' unfl' hMemPres rfl hb' hl' hw' hte_live hrsn_live
                        hvlp_live hun_out rfl _ ?_
                      rw [ArrSet.carve assignSub hsub propSearchArrs_nodup hnd_sub]
                      have hrem : ArrSet h (propSearchArrs.filter (· ∉ assignSub)) vs =
                          ArrSet h' (propSearchArrs.filter (· ∉ assignSub)) vs' := by
                        rw [ArrSet.congr_hdr (h' := h') (by rfl)]
                        exact ArrSet.congr_vals fun a ha => by
                          have ha' : a ∉ assignSub :=
                            (of_decide_eq_true (List.mem_filter.mp ha).2)
                          exact (hun_eq a ha').symm
                      rw [← hrem]
                      dsimp only [assignSub]
                      rw [ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.cons,
                        ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.cons,
                        ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp]
                      simp only [arrset_simp, array64_eq_array]
                      have hmp_ptrs : hMem'.values = hMem.values ∧ hMem'.flags = hMem.flags ∧
                          hMem'.q_prev = hMem.q_prev ∧ hMem'.q_next = hMem.q_next ∧
                          hMem'.q_stamp = hMem.q_stamp ∧ hMem'.heap = hMem.heap ∧
                          hMem'.pos = hMem.pos ∧ hMem'.score = hMem.score :=
                        ⟨congrArg FullHdrCfg.values hMemPres.cfg,
                         congrArg FullHdrCfg.flags hMemPres.cfg,
                         congrArg FullHdrCfg.q_prev hMemPres.cfg,
                         congrArg FullHdrCfg.q_next hMemPres.cfg,
                         congrArg FullHdrCfg.q_stamp hMemPres.cfg,
                         congrArg FullHdrCfg.heap hMemPres.cfg,
                         congrArg FullHdrCfg.pos hMemPres.cfg,
                         congrArg FullHdrCfg.score hMemPres.cfg⟩
                      have hptrs : h'.values = ctx.valsPtr ∧ h'.flags = hMem'.flags ∧
                          h'.level = ctx.lvlPtr ∧ h'.reason = ctx.rsnPtr ∧
                          h'.trail = ctx.trailPtr ∧ h'.trail_pos = ctx.tposPtr ∧
                          h'.phases = ctx.phasesPtr ∧ h'.q_prev = hMem'.q_prev ∧
                          h'.q_next = hMem'.q_next ∧ h'.q_stamp = hMem'.q_stamp ∧
                          h'.heap = hMem'.heap ∧ h'.pos = hMem'.pos ∧
                          h'.score = hMem'.score := by
                        dsimp only [h', FullHdr.set_trail_end]
                        exact ⟨hvals_ptr.symm, (hmp_ptrs.2.1.trans hm_ptrs.2.1).symm,
                          hlvl_ptr.symm, hrsn_ptr.symm, htr_ptr.symm, htp_ptr.symm, hph_ptr.symm,
                          (hmp_ptrs.2.2.1.trans hm_ptrs.2.2.1).symm,
                          (hmp_ptrs.2.2.2.1.trans hm_ptrs.2.2.2.1).symm,
                          (hmp_ptrs.2.2.2.2.1.trans hm_ptrs.2.2.2.2.1).symm,
                          (hmp_ptrs.2.2.2.2.2.1.trans hm_ptrs.2.2.2.2.2.1).symm,
                          (hmp_ptrs.2.2.2.2.2.2.1.trans hm_ptrs.2.2.2.2.2.2.1).symm,
                          (hmp_ptrs.2.2.2.2.2.2.2.trans hm_ptrs.2.2.2.2.2.2.2).symm⟩
                      rw [hptrs.1, hptrs.2.1, hptrs.2.2.1, hptrs.2.2.2.1, hptrs.2.2.2.2.1,
                        hptrs.2.2.2.2.2.1, hptrs.2.2.2.2.2.2.1, hptrs.2.2.2.2.2.2.2.1,
                        hptrs.2.2.2.2.2.2.2.2.1, hptrs.2.2.2.2.2.2.2.2.2.1,
                        hptrs.2.2.2.2.2.2.2.2.2.2.1, hptrs.2.2.2.2.2.2.2.2.2.2.2.1,
                        hptrs.2.2.2.2.2.2.2.2.2.2.2.2]
                      have ht_trunc : BitVec.truncate 32 tend =
                          BitVec.ofNat 32 h.trail_end.toNat := by
                        rw [htend_eq]; exact bv64_trunc32_of_lt hte_32
                      have hlt_eq : vs'.values = (vs.values.set lit.toNat 1#8).set
                          (lit ^^^ 1#32).toNat 0xFF#8 := by
                        dsimp only [vs']; rw [bv32_xor1_eq_xor1_toNat]
                      have hrsn_eq : vs'.reason =
                          vs.reason.set ((lit >>> 1#32).setWidth 64).toNat rsnWord := by
                        dsimp only [vs']; rw [hv64_eq]
                      have htp_eq : vs'.trail_pos =
                          vs.trail_pos.set ((lit >>> 1#32).setWidth 64).toNat
                            (BitVec.truncate 32 tend) := by
                        dsimp only [vs']; rw [hv64_eq, ht_trunc]
                      have hlvl_eq : vs'.level =
                          vs.level.set ((lit >>> 1#32).setWidth 64).toNat assignLvl := by
                        dsimp only [vs']; rw [hv64_eq]
                      have htr_eq : vs'.trail = vs.trail.set tend.toNat lit := by
                        dsimp only [vs']; rw [htend_eq]
                      have hmv_eq : hMem'.values = ctx.valsPtr :=
                        (hmp_ptrs.1.trans hm_ptrs.1).trans hvals_ptr.symm
                      rw [hmv_eq] at hm_end
                      (iterate 2 fold_pk at hm_end)
                      rw [hlt_eq, hlvl_eq, hrsn_eq, htr_eq, htp_eq]; fperm hm_end

/-- Register state of the `7`-argument inner watch scan loop (`J_322`). -/
public structure PropInnerState where
  tend : BitVec 64
  unass : BitVec 64
  unfl : BitVec 64
  ticks : BitVec 64
  p : BitVec 64
  q : BitVec 64
  di : BitVec 64
  deriving DecidableEq, Repr

/-- Tuple projection of `PropInnerState` matching `J_322`'s C0 block signature. -/
@[expose] public def PropInnerState.proj (st : PropInnerState) :
    Tup Val [i64, i64, i64, i64, i64, i64, i64] :=
  (st.tend, st.unass, st.unfl, st.ticks, st.p, st.q, st.di, ())

/-- Termination measure for `J_322` (`end_v - p`). -/
@[expose] public def PropInnerState.measure (end_v : Nat) (st : PropInnerState) : Nat :=
  end_v - st.p.toNat

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
