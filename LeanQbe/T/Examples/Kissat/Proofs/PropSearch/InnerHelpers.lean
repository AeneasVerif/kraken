/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WitnessHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.ArenaSplitHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic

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
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open Std.ExtHashMap
open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

/-! ## 1. C0 Combinators, Mode Configuration & Static Context -/

public abbrev cLet {rs as bs : List Ty} (c : OpCode as bs)
    (args : Tup (Arg Val) as) (k : Tup Val bs → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := as, code := c, args := args } k

public abbrev cLd {rs : List Ty} (t : Ty) (a : Arg Val i64)
    (k : Val t → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.load t a k

public abbrev cSt {rs : List Ty} (t : Ty) (v : Arg Val t) (a : Arg Val i64)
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

public theorem bv8_toInt_signExtend32 (v : BitVec 8) :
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

public theorem bv8_trunc_one : BitVec.truncate 8 1#32 = 1#8 := rfl
public theorem bv8_trunc_neg_one : BitVec.truncate 8 (-1#32) = 0xFF#8 := rfl

public theorem bv32_xor1_eq_xor1_toNat (x : BitVec 32) :
    (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by
  simp [BitVec.toNat_xor]

public theorem bv32_not_one_eq : ~~~1#32 = 0xFFFFFFFE#32 := by decide

public theorem bv64_trunc32_of_lt {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    BitVec.truncate 32 x = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

public theorem bv64_add_mul4_eq {base idx : BitVec 64} :
    base + idx * 4#64 = base + BitVec.ofNat 64 (idx.toNat * 4) := rfl

public theorem bv64_idx_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := bv64_add_toNat h

public theorem bv64_add_u32_toNat {a : BitVec 64} {b : BitVec 32}
    (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b.setWidth 64).toNat = a.toNat + b.toNat := by
  rw [bv64_add_toNat (by rw [Dense.bv32_setWidth64_toNat]; exact h), Dense.bv32_setWidth64_toNat]

public theorem bv64_mul4_toNat {a : BitVec 64} (h : 4 * a.toNat < 2 ^ 64) :
    (a * 4#64).toNat = 4 * a.toNat := by
  rw [BitVec.toNat_mul, show (4#64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

public theorem list_set_length_eq {α : Type _} (xs : List α) (i : Nat) (v : α) :
    (xs.set i v).length = xs.length := List.length_set

/-! ## 3. Phase Store Sub-Expression & WP (`phaseStoreWrap`) -/

/-- Phase assignment block jumping to `jCont` after optionally storing `±1` into `phases[v]`. -/
@[expose] public def phaseStoreBlock (phasesPtr v64 : BitVec 64) (lit : BitVec 32)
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
@[expose] public def phaseStoreWrap (dynProb : Bool) (rec_ph : Bool) (phasesPtr v64 : BitVec 64)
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

public theorem phaseStoreBlock_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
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

public theorem phaseStoreWrap_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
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
@[expose] public def binRsnInner (rsnPtr : BitVec 64) (bigbig : Bool)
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

/-- Computes `level0` vs non-zero `reason`/`flags`/`unfl` update (`J_367` / `J_554`). -/
@[expose] public def assignRsnGroup (isBin : Bool) (rsnPtr flagsPtr : BitVec 64)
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
         (cLet (OpCode.mul i64) (Arg.var v64, Arg.imm 4, ()) fun foff1 =>
          cLet (OpCode.add i64) (Arg.var flagsPtr, Arg.var foff1.fst, ()) fun faddr1 =>
          cLet (OpCode.mul i64) (Arg.var v64, Arg.imm 4, ()) fun foff2 =>
          cLet (OpCode.add i64) (Arg.var flagsPtr, Arg.var foff2.fst, ()) fun faddr2 =>
          cLd i32 (Arg.var faddr2.fst) fun fval =>
          cLet (OpCode.not i32) (Arg.imm 1, ()) fun mask =>
          cLet (OpCode.and i32) (Arg.var fval, Arg.var mask.fst, ()) fun fnew =>
          cSt i32 (Arg.var fnew.fst) (Arg.var faddr1.fst)
          (cLet (OpCode.add i64) (Arg.var unfl, Arg.imm 1, ()) fun unfl1 =>
           Expr.jump Js.fst (Arg.var unfl1.fst, ()))))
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
@[expose] public def assignCoreExpr (dynProb isBin : Bool) (ctx : PropStaticCtx)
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
       (assignRsnGroup isBin ctx.rsnPtr ctx.flagsPtr ctx.bigbig notLit32 cr32 assignLvl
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

public theorem binRsnInner_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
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
          dsimp only [jrExpected] at *
          refine hk _ ?_
          framecalc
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

public theorem assignRsnGroup_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {isBin : Bool} {rsnPtr flagsPtr : BitVec 64} {bigbig : Bool}
    {notLit32 cr32 assignLvl : BitVec 32} {v64 unfl : BitVec 64}
    {rsn flags : List (BitVec 32)} {R : Mem 64 → Prop}
    {kAfter : BitVec 64 → Expr Val Cont [i64]}
    (hv_rsn : v64.toNat < rsn.length) (hv_flg : v64.toNat < flags.length)
    (hnot_rsn : isBin = true → notLit32.toNat / 2 < rsn.length)
    (hm : (array (t := i32) rsnPtr rsn ⋆ array (t := i32) flagsPtr flags ⋆ R) m)
    (hk :
      let nr := rsn[notLit32.toNat / 2]?.getD 0xFFFFFFFF#32
      let binRsn := if bigbig ∧ nr ≠ 0xFFFFFFFF#32 ∧ (nr &&& pwBinFlag) ≠ 0#32 then nr
        else notLit32 ||| pwBinFlag
      let rsnWord := if assignLvl = 0#32 then 0xFFFFFFFF#32 else if isBin then binRsn else cr32
      let flgWord := (flags[v64.toNat]'hv_flg) &&& ~~~1#32
      let flags' := if assignLvl = 0#32 then flags.set v64.toNat flgWord else flags
      let unfl' := if assignLvl = 0#32 then unfl + 1#64 else unfl
      ∀ m', (array (t := i32) rsnPtr (rsn.set v64.toNat rsnWord) ⋆
          array (t := i32) flagsPtr flags' ⋆ R) m' →
        wp Γ Q X (kAfter unfl') m') :
    wp Γ Q X (assignRsnGroup isBin rsnPtr flagsPtr bigbig notLit32 cr32 assignLvl
      v64 unfl kAfter) m := by
  dsimp only [assignRsnGroup]
  let nr := rsn[notLit32.toNat / 2]?.getD 0xFFFFFFFF#32
  let binRsn := if bigbig ∧ nr ≠ 0xFFFFFFFF#32 ∧ (nr &&& pwBinFlag) ≠ 0#32 then nr
    else notLit32 ||| pwBinFlag
  let rsnWord := if assignLvl = 0#32 then 0xFFFFFFFF#32 else if isBin then binRsn else cr32
  let flgWord := (flags[v64.toNat]'hv_flg) &&& ~~~1#32
  let flags' := if assignLvl = 0#32 then flags.set v64.toNat flgWord else flags
  let unfl' := if assignLvl = 0#32 then unfl + 1#64 else unfl
  apply wp_join_state1 (α := BitVec 64) id
    (fun u m' => u = unfl' ∧
      (array (t := i32) rsnPtr (rsn.set v64.toNat rsnWord) ⋆
        array (t := i32) flagsPtr flags' ⋆ R) m')
  · rintro _ u m' ⟨rfl, hm'⟩
    rw [Blocks.get_here]; dsimp only
    exact hk m' hm'
  · intro Js hJ
    dsimp only [cLet, cLd, cSt]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hal0 : assignLvl = 0#32 := by assumption
          have hfl' : flags' = flags.set v64.toNat flgWord := by simp [flags', hal0]
          have hrsn' : rsnWord = 4294967295#32 := by simp [rsnWord, hal0]
          have hun' : unfl' = unfl + 1#64 := by simp [unfl', hal0]
          refine ⟨hun'.symm, ?_⟩
          rw [hfl', hrsn']
          framecalc
      · ftactic =>
          have halnz : assignLvl ≠ 0#32 := by assumption
          have hfl' : flags' = flags := by simp [flags', halnz]
          have hun' : unfl' = unfl := by simp [unfl', halnz]
          cases hb : isBin
          · simp only [Bool.false_eq_true, ↓reduceIte]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hrsn' : rsnWord = cr32 := by simp [rsnWord, halnz, hb]
                  refine ⟨hun'.symm, ?_⟩
                  rw [hfl', hrsn']
                  framecalc
          · simp only [↓reduceIte]
            have hnot_lt' := hnot_rsn hb
            have hm_rot : (array (t := i32) rsnPtr rsn ⋆
                (array (t := i32) flagsPtr flags ⋆ R)) m := by
              framecalc
            refine binRsnInner_wp hv_rsn hnot_lt' hm_rot fun m' hm' => ?_
            have hrsn' : rsnWord = binRsn := by simp [rsnWord, halnz, hb]
            refine hJ unfl m' ⟨hun'.symm, ?_⟩
            rw [hfl', hrsn']
            framecalc

public theorem assignCoreExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {dynProb isBin : Bool} {mode : PropSearchMode} {ctx : PropStaticCtx}
    {lit notLit32 cr32 assignLvl : BitVec 32} {tend unass unfl : BitVec 64}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {kJump : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hmode : ctx.Valid mode h)
    (hb : PropSearchHdrBounds h) (hl : ArrLensOk h propSearchArrs vs)
    (hw : CoreWitnessInv F0 F_cur (emptyWatchHdr h) (emptyWatchArrs h vs))
    (hvals_ptr : ctx.valsPtr = h.values) (hph_ptr : ctx.phasesPtr = h.phases)
    (hlvl_ptr : ctx.lvlPtr = h.level) (hrsn_ptr : ctx.rsnPtr = h.reason)
    (hflg_ptr : ctx.flagsPtr = h.flags) (htp_ptr : ctx.tposPtr = h.trail_pos)
    (htr_ptr : ctx.trailPtr = h.trail) (htend_eq : tend = h.trail_end)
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
          ∃ k < h.trail_end.toNat,
            (vs.trail[k]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs.level[ot / 2]?.getD 0#32).toNat ≤ assignLvl.toNat
        else
          rsnWord.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
          arenaClauseGarb vs.arena rsnWord.toNat = false ∧
          lit.toNat ∈ arenaClauseLits vs.arena rsnWord.toNat ∧
          ∀ q ∈ arenaClauseLits vs.arena rsnWord.toNat,
            q = lit.toNat ∨
            ∃ k < h.trail_end.toNat,
              (vs.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
              (vs.level[q / 2]?.getD 0#32).toNat ≤ assignLvl.toNat))
    (hm : (ArrSet h propSearchArrs vs ⋆ R) m)
    (hk : ∀ h' vs', ∀ unfl' : BitVec 64,
      h' = h.set_trail_end (h.trail_end + 1#64) →
      PropSearchHdrBounds h' → ArrLensOk h' propSearchArrs vs' →
      CoreWitnessInv F0 F_cur (emptyWatchHdr h') (emptyWatchArrs h' vs') →
      PropTrailExt h h' vs vs' → PropTrailRsnsPres h vs vs' →
      (∀ a, a ∉ [.values, .flags, .level, .reason, .trail, .trail_pos, .phases] →
        vs'.get a = vs.get a) →
      (unfl' = if assignLvl = 0#32 then unfl + 1#64 else unfl) →
      ∀ m', (ArrSet h' propSearchArrs vs' ⋆ R) m' →
        wp Γ Q X (kJump (unass - 1#64) (h.trail_end + 1#64) unfl') m') :
    wp Γ Q X (assignCoreExpr dynProb isBin ctx lit notLit32 cr32 assignLvl
      tend unass unfl kJump) m := by
  let _ := hmode
  have hcv_le := hb.dense.cur_vars_le
  have hv_lt : lit.toNat / 2 < h.max_vars.toNat := by omega
  have hte_lt : h.trail_end.toNat < h.cur_vars.toNat :=
    @coreWitnessInv_trail_end_lt_of_unassigned F0 F_cur (emptyWatchHdr h) (emptyWatchArrs h vs)
      hw lit.toNat hlit_lt hun
  have hte_max : h.trail_end.toNat < h.max_vars.toNat := by omega
  have hte_32 : h.trail_end.toNat < 2 ^ 32 := by
    have := propSearchHdrBounds_max_vars_lt32 hb; omega
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hl .values (by decide)
  have hph_len : vs.phases.length = h.max_vars.toNat := hl .phases (by decide)
  have hlvl_len : vs.level.length = h.max_vars.toNat := hl .level (by decide)
  have hrsn_len : vs.reason.length = h.max_vars.toNat := hl .reason (by decide)
  have hflg_len : vs.flags.length = h.max_vars.toNat := hl .flags (by decide)
  have htp_len : vs.trail_pos.length = h.max_vars.toNat := hl .trail_pos (by decide)
  have htr_len : vs.trail.length = h.max_vars.toNat := hl .trail (by decide)
  have hv64_eq : ((lit >>> 1#32).setWidth 64).toNat = lit.toNat / 2 :=
    bv32_lshr1_zext64_toNat lit
  have hlit_neg_lt : (lit ^^^ 1#32).toNat < 2 * h.max_vars.toNat := by
    have := (bv32_xor1_props hlit_lt).1; omega
  let assignSub : List ArrayFieldTag :=
    [.values, .flags, .level, .reason, .trail, .trail_pos, .phases]
  have hsub : assignSub ⊆ propSearchArrs := by decide
  have hnd_sub : assignSub.Nodup := by decide
  rw [ArrSet.carve assignSub hsub propSearchArrs_nodup hnd_sub] at hm
  dsimp only [assignSub] at hm
  rw [ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.cons,
    ArrSet.cons, ArrSet.nil, sep_emp] at hm
  simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get] at hm
  rw [← hvals_ptr, ← hflg_ptr, ← hlvl_ptr, ← hrsn_ptr, ← htr_ptr, ← htp_ptr,
    ← hph_ptr] at hm
  dsimp only [assignCoreExpr, cLet, cSt]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine phaseStoreWrap_wp (phases := vs.phases)
          (by change ((lit >>> 1#32).setWidth 64).toNat < vs.phases.length
              rw [hv64_eq, hph_len]; exact hv_lt)
          (by framecalc) fun phases' hph_len' m1 hm1 => ?_
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine assignRsnGroup_wp
                (by change ((lit >>> 1#32).setWidth 64).toNat < vs.reason.length
                    rw [hv64_eq, hrsn_len]; exact hv_lt)
                (by change ((lit >>> 1#32).setWidth 64).toNat < vs.flags.length
                    rw [hv64_eq, hflg_len]; exact hv_lt)
                (fun hb' => by rw [hrsn_len]; have := hnot_lt hb'; omega)
                (R := (array (t := i8) ctx.valsPtr ((vs.values.set lit.toNat 1#8).set
                    (lit ^^^ 1#32).toNat 0xFF#8) ⋆
                  array (t := i32) ctx.lvlPtr
                    (vs.level.set ((lit >>> 1#32).setWidth 64).toNat assignLvl) ⋆
                  array (t := i32) ctx.trailPtr vs.trail ⋆
                  array (t := i32) ctx.tposPtr vs.trail_pos ⋆
                  array (t := i8) ctx.phasesPtr phases' ⋆
                  ArrSet h (propSearchArrs.filter (· ∉ assignSub)) vs ⋆ R))
                (by framecalc) fun m2 hm2 => ?_
              have hv64_tp_lt : ((lit >>> 1#32).setWidth 64).toNat < vs.trail_pos.length := by
                rw [hv64_eq, htp_len]; exact hv_lt
              have htend_tr_lt : tend.toNat < vs.trail.length := by
                rw [htend_eq, htr_len]; exact hte_max
              sym =>
                fsteps_nogrp
                · ftactic =>
                      let nr := vs.reason[notLit32.toNat / 2]?.getD 0xFFFFFFFF#32
                      let binRsn :=
                        if ctx.bigbig ∧ nr ≠ 0xFFFFFFFF#32 ∧ (nr &&& pwBinFlag) ≠ 0#32
                        then nr else notLit32 ||| pwBinFlag
                      let rsnWord :=
                        if assignLvl = 0#32 then 0xFFFFFFFF#32 else if isBin then binRsn else cr32
                      let flgWord := (vs.flags[lit.toNat / 2]'(by rw [hflg_len]; exact hv_lt)) &&&
                        ~~~1#32
                      let flags' :=
                        if assignLvl = 0#32 then vs.flags.set (lit.toNat / 2) flgWord else vs.flags
                      let unfl' := if assignLvl = 0#32 then unfl + 1#64 else unfl
                      have hfl'_len : flags'.length = h.max_vars.toNat := by
                        dsimp only [flags']; split <;> simp [hflg_len]
                      have hph'_len : phases'.length = h.max_vars.toNat := by
                        rw [hph_len', hph_len]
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
                          flags := flags'
                          level := vs.level.set (lit.toNat / 2) assignLvl
                          reason := vs.reason.set (lit.toNat / 2) rsnWord
                          trail := vs.trail.set h.trail_end.toNat lit
                          trail_pos :=
                            vs.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
                          phases := phases' }
                      have hb' : PropSearchHdrBounds h' :=
                        ⟨{ hb_nw'.dense with wlen_le := hb.dense.wlen_le }, hb.delayed_cap_lt⟩
                      have hl' : ArrLensOk h' propSearchArrs vs' := fun a ha => by
                        rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
                        all_goals
                          simp only [ArrVals.get, ArrVals.set, emptyWatchHdr, emptyWatchArrs,
                            FullHdr.set_wlen, expectedArrLen, h', vs'] at hl_nw' ⊢
                          first
                            | exact hl_nw' _ ha
                            | exact hl _ ha
                      have hh_nw_eq : emptyWatchHdr h' =
                          (emptyWatchHdr h).set_trail_end ((emptyWatchHdr h).trail_end + 1#64) := by
                        cases h; rfl
                      have hvs_nw_eq : emptyWatchArrs h' vs' =
                          { emptyWatchArrs h vs with
                            values := ((emptyWatchArrs h vs).values.set lit.toNat 1#8).set
                              (lit.toNat ^^^ 1) 0xFF#8
                            flags := flags'
                            level := (emptyWatchArrs h vs).level.set (lit.toNat / 2) assignLvl
                            reason := (emptyWatchArrs h vs).reason.set (lit.toNat / 2) rsnWord
                            trail := (emptyWatchArrs h vs).trail.set
                              (emptyWatchHdr h).trail_end.toNat lit
                            trail_pos := (emptyWatchArrs h vs).trail_pos.set (lit.toNat / 2)
                              (BitVec.ofNat 32 (emptyWatchHdr h).trail_end.toNat)
                            phases := phases' } := by
                        cases vs; rfl
                      have hw' : CoreWitnessInv F0 F_cur (emptyWatchHdr h')
                          (emptyWatchArrs h' vs') := by
                        rw [hh_nw_eq, hvs_nw_eq]; exact hw_nw'
                      have hte_live : PropTrailExt h h' vs vs' :=
                        ⟨hte_ext.trail_end_ge, hte_ext.trail_pres, hte_ext.values_pres,
                          hte_ext.level_pres, hte_ext.trail_pos_pres⟩
                      have hrsn_live : PropTrailRsnsPres h vs vs' := fun i hi => hrsn_ext i hi
                      have hun_eq : ∀ a, a ∉ assignSub → vs'.get a = vs.get a := fun a ha => by
                        cases a <;> first | exact rfl | exact absurd ha (by decide)
                      change wp Γ Q X (kJump (unass - 1#64) (tend + 1#64) unfl') _
                      rw [htend_eq]
                      refine hk h' vs' unfl' rfl hb' hl' hw' hte_live hrsn_live hun_eq rfl _ ?_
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
                        ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp]
                      simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy,
                        ArrVals.get]
                      have hptrs : h'.values = ctx.valsPtr ∧ h'.flags = ctx.flagsPtr ∧
                          h'.level = ctx.lvlPtr ∧ h'.reason = ctx.rsnPtr ∧
                          h'.trail = ctx.trailPtr ∧ h'.trail_pos = ctx.tposPtr ∧
                          h'.phases = ctx.phasesPtr := by
                        dsimp only [h', FullHdr.set_trail_end]
                        exact ⟨hvals_ptr.symm, hflg_ptr.symm, hlvl_ptr.symm, hrsn_ptr.symm,
                          htr_ptr.symm, htp_ptr.symm, hph_ptr.symm⟩
                      rw [hptrs.1, hptrs.2.1, hptrs.2.2.1, hptrs.2.2.2.1, hptrs.2.2.2.2.1,
                        hptrs.2.2.2.2.2.1, hptrs.2.2.2.2.2.2]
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
                      have hfl_eq : vs'.flags = flags' := rfl
                      have hph_eq : vs'.phases = phases' := rfl
                      have hflg_at : (vs.flags[((lit >>> 1#32).setWidth 64).toNat]'(by
                          rw [hv64_eq, hflg_len]; exact hv_lt) &&& ~~~1#32) = flgWord := by
                        dsimp only [flgWord]; congr 2
                      rw [hlt_eq, hfl_eq, hlvl_eq, hrsn_eq, htr_eq, htp_eq, hph_eq]
                      have hfl'_norm : (if assignLvl = 0#32 then
                          vs.flags.set ((lit >>> 1#32).setWidth 64).toNat
                            ((vs.flags[((lit >>> 1#32).setWidth 64).toNat]'(by
                              rw [hv64_eq, hflg_len]; exact hv_lt)) &&& ~~~1#32)
                          else vs.flags) = flags' := by
                        dsimp only [flags']
                        split
                        · rw [hflg_at, hv64_eq]
                        · rfl
                      rw [← hfl'_norm]
                      framecalc

/-! ## 5. Max-Level Scan Loop (`maxLvlExpr`) -/

/-- Exact `J_585` loop body computing max level among `ar[cbase..cbase+csz) \ {other}`
when `nl_lvl < cur_lvl`, passing `alvl` into `J_537` (`kAlvl`). -/
@[expose] public def maxLvlExpr (arenaPtr lvlPtr : BitVec 64)
    (nl_lvl cur_lvl other cr32 csz32 : BitVec 32)
    (kAlvl : BitVec 32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]])
    (fun _ => Blocks.cons (fun b => kAlvl b.fst) Blocks.nil)
    (fun Js =>
      cLet (OpCode.cmp CmpOp.ult i32 Ty.bool) (Arg.var nl_lvl, Arg.var cur_lvl, ()) fun c =>
      Expr.jnz (Arg.var c.fst)
        (cLet (OpCode.zext 32 64) (Arg.var cr32, ()) fun cr64 =>
         cLet (OpCode.add i64) (Arg.var cr64.fst, Arg.imm 3, ()) fun cbase =>
         cLet (OpCode.zext 32 64) (Arg.var csz32, ()) fun csz64 =>
         Expr.group (sig := [[i32, i64]])
           (fun Jlp => Blocks.cons (fun b =>
             cLet (OpCode.cmp CmpOp.ult i64 Ty.bool)
               (Arg.var b.snd.fst, Arg.var csz64.fst, ()) fun cond =>
             Expr.jnz (Arg.var cond.fst)
               (cLet (OpCode.add i64) (Arg.var cbase.fst, Arg.var b.snd.fst, ()) fun idx =>
                cLet (OpCode.mul i64) (Arg.var idx.fst, Arg.imm 4, ()) fun off =>
                cLet (OpCode.add i64) (Arg.var arenaPtr, Arg.var off.fst, ()) fun addr =>
                cLd i32 (Arg.var addr.fst) fun litk =>
                Expr.group (sig := [[i32]])
                  (fun _ => Blocks.cons (fun bmax =>
                    cLet (OpCode.add i64) (Arg.var b.snd.fst, Arg.imm 1, ()) fun bi1 =>
                    Expr.jump Jlp.fst (Arg.var bmax.fst, Arg.var bi1.fst, ())) Blocks.nil)
                  (fun Jmax =>
                    cLet (OpCode.cmp CmpOp.ne i32 Ty.bool)
                      (Arg.var litk, Arg.var other, ()) fun cne =>
                    Expr.jnz (Arg.var cne.fst)
                      (cLet (OpCode.lshr i32) (Arg.var litk, Arg.imm 1, ()) fun v =>
                       cLet (OpCode.zext 32 64) (Arg.var v.fst, ()) fun v64 =>
                       cLet (OpCode.mul i64) (Arg.var v64.fst, Arg.imm 4, ()) fun loff =>
                       cLet (OpCode.add i64) (Arg.var lvlPtr, Arg.var loff.fst, ()) fun laddr =>
                       cLd i32 (Arg.var laddr.fst) fun klvl =>
                       Expr.group (sig := [[i32]])
                         (fun _ => Blocks.cons (fun bres =>
                           Expr.jump Jmax.fst (Arg.var bres.fst, ())) Blocks.nil)
                         (fun Jugt =>
                           cLet (OpCode.cmp CmpOp.ugt i32 Ty.bool)
                             (Arg.var klvl, Arg.var b.fst, ()) fun cgt =>
                           Expr.jnz (Arg.var cgt.fst)
                             (Expr.jump Jugt.fst (Arg.var klvl, ()))
                             (Expr.jump Jugt.fst (Arg.var b.fst, ()))))
                      (Expr.jump Jmax.fst (Arg.var b.fst, ()))))
               (Expr.jump Js.fst (Arg.var b.fst, ()))) Blocks.nil)
           (fun Jlp => Expr.jump Jlp.fst (Arg.imm 0, Arg.imm 0, ())))
        (Expr.jump Js.fst (Arg.var nl_lvl, ())))

public theorem maxLvlExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {arenaPtr lvlPtr : BitVec 64} {nl_lvl cur_lvl other cr32 csz32 : BitVec 32}
    {ar level : List (BitVec 32)} {R : Mem 64 → Prop}
    {kAlvl : BitVec 32 → Expr Val Cont [i64]}
    (hnl_le : nl_lvl.toNat ≤ cur_lvl.toNat)
    (hcsz_bd : cr32.toNat + 3 + csz32.toNat ≤ ar.length)
    (hlits_bd : ∀ k < csz32.toNat,
      (ar[cr32.toNat + 3 + k]?.getD 0#32).toNat / 2 < level.length)
    (hlits_le : ∀ k < csz32.toNat,
      let lk := ar[cr32.toNat + 3 + k]?.getD 0#32
      lk ≠ other → (level[lk.toNat / 2]?.getD 0#32).toNat ≤ cur_lvl.toNat)
    (hnl_large : ¬ nl_lvl.toNat < cur_lvl.toNat →
      ∀ k < csz32.toNat,
        let lk := ar[cr32.toNat + 3 + k]?.getD 0#32
        lk ≠ other → (level[lk.toNat / 2]?.getD 0#32).toNat ≤ nl_lvl.toNat)
    (hm : (array (t := i32) arenaPtr ar ⋆ array (t := i32) lvlPtr level ⋆ R) m)
    (hk : ∀ alvl : BitVec 32,
      alvl.toNat ≤ cur_lvl.toNat →
      (∀ k < csz32.toNat,
        let lk := ar[cr32.toNat + 3 + k]?.getD 0#32
        lk ≠ other → (level[lk.toNat / 2]?.getD 0#32).toNat ≤ alvl.toNat) →
      wp Γ Q X (kAlvl alvl) m) :
    wp Γ Q X (maxLvlExpr arenaPtr lvlPtr nl_lvl cur_lvl other cr32 csz32 kAlvl) m := by
  dsimp only [maxLvlExpr]
  apply wp_join_state_pure (α := BitVec 32) (fun alvl => (alvl, ()))
    (fun alvl => alvl.toNat ≤ cur_lvl.toNat ∧
      ∀ k < csz32.toNat,
        let lk := ar[cr32.toNat + 3 + k]?.getD 0#32
        lk ≠ other → (level[lk.toNat / 2]?.getD 0#32).toNat ≤ alvl.toNat)
  · rintro _ alvl ⟨hale, hall⟩
    rw [Blocks.get_here]; dsimp only
    exact hk alvl hale hall
  · intro Js hJ
    dsimp only [cLet, cLd]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlt : nl_lvl.toNat < cur_lvl.toNat := by
            have hcmp : nl_lvl < cur_lvl := by assumption
            exact hcmp
          apply wp_while_state_pure (α := BitVec 32 × BitVec 64)
            (fun (mx, bi) => (mx, bi, ()))
            (fun (_, bi) => csz32.toNat - bi.toNat)
            (fun (mx, bi) => bi.toNat ≤ csz32.toNat ∧
              mx.toNat ≤ cur_lvl.toNat ∧
              ∀ k < bi.toNat,
                let lk := ar[cr32.toNat + 3 + k]?.getD 0#32
                lk ≠ other → (level[lk.toNat / 2]?.getD 0#32).toNat ≤ mx.toNat)
          · intro Jlp hJlp
            exact hJlp (0#32, 0#64) ⟨Nat.zero_le _, Nat.zero_le _,
              fun k hk _ => False.elim (Nat.not_lt_zero k hk)⟩
          · rintro Jlp ⟨mx, bi⟩ ⟨hbi_le, hmx_le, hpre⟩ ih
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hc_raw : bi.toNat < csz32.toNat % 2 ^ 64 := by assumption
                  have hbi_lt : bi.toNat < csz32.toNat := by have := csz32.isLt; omega
                  have hidx_eq : ((cr32.setWidth 64 + 3#64) + bi).toNat =
                      cr32.toNat + 3 + bi.toNat := by
                    have := cr32.isLt
                    have h3 := bv64_add3_toNat (a := cr32.setWidth 64)
                      (by rw [Dense.bv32_setWidth64_toNat]; omega)
                    rw [Dense.bv32_setWidth64_toNat] at h3
                    exact (bv64_add_toNat (a := cr32.setWidth 64 + 3#64) (b := bi)
                      (by rw [h3]; omega)).trans (by rw [h3])
                  have har_lt : ((cr32.setWidth 64 + 3#64) + bi).toNat < ar.length := by
                    rw [hidx_eq]; omega
                  let litk := ar[((cr32.setWidth 64 + 3#64) + bi).toNat]'har_lt
                  have hlitk_eq : litk = ar[cr32.toNat + 3 + bi.toNat]?.getD 0#32 := by
                    simp only [litk, hidx_eq]
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                  have hlitk_comm : litk = ar[bi.toNat + cr32.toNat + 3]'(by omega) := by
                    dsimp only [litk]; congr 1; rw [hidx_eq]; omega
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        apply wp_join_state_pure (α := BitVec 32) (fun mx' => (mx', ()))
                          (fun mx' => mx'.toNat ≤ cur_lvl.toNat ∧
                            mx.toNat ≤ mx'.toNat ∧
                            (litk ≠ other → (level[litk.toNat / 2]?.getD 0#32).toNat ≤ mx'.toNat))
                          (by
                            rintro _ mx' ⟨hmx'_le, hmono, hcur⟩
                            rw [Blocks.get_here]; dsimp only
                            have hbi1 : (bi + 1#64).toNat = bi.toNat + 1 :=
                              bv64_add1_toNat (by have := csz32.isLt; omega)
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine ih (mx', bi + 1#64)
                                    (by change csz32.toNat - (bi + 1#64).toNat <
                                          csz32.toNat - bi.toNat
                                        rw [hbi1]; omega)
                                    ⟨by rw [hbi1]; omega, hmx'_le, fun k hk hne => ?_⟩
                                  rw [hbi1] at hk
                                  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt' | rfl
                                  · exact Nat.le_trans (hpre k hlt' hne) hmono
                                  · rw [← hlitk_eq] at hne ⊢; exact hcur hne)
                          (by
                            intro Jmax hJmax
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hv_lt := hlits_bd bi.toNat hbi_lt
                                  rw [← hlitk_eq] at hv_lt
                                  have hkl_le := hlits_le bi.toNat hbi_lt
                                  rw [← hlitk_eq] at hkl_le
                                  have hc_raw : ¬ar[bi.toNat + cr32.toNat + 3] = other := by
                                    assumption
                                  have hne_o : litk ≠ other := by rwa [hlitk_comm]
                                  have hv64_eq : ((litk >>> 1#32).setWidth 64).toNat =
                                      litk.toNat / 2 := bv32_lshr1_zext64_toNat litk
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        apply wp_join_state_pure (α := BitVec 32)
                                          (fun mx' => (mx', ()))
                                          (fun mx' => mx'.toNat ≤ cur_lvl.toNat ∧
                                            mx.toNat ≤ mx'.toNat ∧
                                            (level[litk.toNat / 2]?.getD 0#32).toNat ≤ mx'.toNat)
                                          (by
                                            rintro _ mx' ⟨h1, h2, h3⟩
                                            rw [Blocks.get_here]; dsimp only
                                            exact hJmax mx' ⟨h1, h2, fun _ => h3⟩)
                                          (by
                                            intro Jugt hJugt
                                            let klvl :=
                                              level[((litk >>> 1#32).setWidth 64).toNat]'(by
                                                rw [hv64_eq]; exact hv_lt)
                                            have hkl_eq : klvl =
                                                level[litk.toNat / 2]?.getD 0#32 := by
                                              dsimp only [klvl]
                                              rw [List.getElem?_eq_getElem hv_lt, Option.getD_some]
                                              congr 1
                                            have hkl_comm :
                                                level[ar[bi.toNat + cr32.toNat + 3].toNat / 2]'(by
                                                  rw [← hlitk_comm]; exact hv_lt) = klvl := by
                                              dsimp only [klvl]
                                              congr 1
                                              rw [hv64_eq, ← hlitk_comm]
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hgt_raw :
                                                      mx.toNat <
                                                        (level[(ar[bi.toNat + cr32.toNat + 3]'(by
                                                          omega)).toNat / 2]'(by
                                                            rw [← hlitk_comm]
                                                            exact hv_lt)).toNat :=
                                                    by assumption
                                                  have hgt : mx.toNat < klvl.toNat := by
                                                    rwa [← hkl_comm]
                                                  rw [hkl_comm]
                                                  refine ⟨?_, by omega, ?_⟩
                                                  · rw [hkl_eq]; exact hkl_le hne_o
                                                  · simp only [hkl_eq, Nat.le_refl]
                                              · ftactic =>
                                                  have hle_raw :
                                                      (level[(ar[bi.toNat + cr32.toNat + 3]'(by
                                                        omega)).toNat / 2]'(by
                                                          rw [← hlitk_comm]; exact hv_lt)).toNat ≤
                                                        mx.toNat := by assumption
                                                  have hle_kl : klvl.toNat ≤ mx.toNat := by
                                                    rwa [← hkl_comm]
                                                  refine ⟨hmx_le, Nat.le_refl _, ?_⟩
                                                  rw [← hkl_eq]; exact hle_kl)
                              · ftactic =>
                                  have hc_raw : ar[bi.toNat + cr32.toNat + 3] = other := by
                                    assumption
                                  have he_o : litk = other := by rwa [hlitk_comm]
                                  exact ⟨hmx_le, Nat.le_refl _, fun hne => absurd he_o hne⟩)
              · ftactic =>
                  have hnc : ¬bi.toNat < csz32.toNat % 2 ^ 64 := by assumption
                  have := csz32.isLt
                  have hge : csz32.toNat ≤ bi.toNat := by omega
                  have hbeq : bi.toNat = csz32.toNat := Nat.le_antisymm hbi_le hge
                  exact ⟨hmx_le, fun k hk => hpre k (by omega)⟩
      · ftactic =>
          exact ⟨hnl_le, hnl_large (by assumption)⟩

/-! ## 6. Two-Phase Replacement Scan (`replScanPhaseExpr`, `replScanExpr`) -/

/-- Inner replacement-scan phase (`while ri < bound`) starting at `ri0`, returning
`(ri, repl, found)` to `jExit`. -/
@[expose] public def replScanPhaseExpr (valsPtr arenaPtr cbase : BitVec 64)
    (ri0 bound : BitVec 64) (repl0 : BitVec 32) (found0 : Bool)
    (jExit : Cont [i64, i32, Ty.bool]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Jlp => Blocks.cons (fun b =>
      cLet (OpCode.cmp CmpOp.ult i64 Ty.bool) (Arg.var b.fst, Arg.var bound, ()) fun cond =>
      Expr.jnz (Arg.var cond.fst)
        (cLet (OpCode.add i64) (Arg.var cbase, Arg.var b.fst, ()) fun idx =>
         cLet (OpCode.mul i64) (Arg.var idx.fst, Arg.imm 4, ()) fun off =>
         cLet (OpCode.add i64) (Arg.var arenaPtr, Arg.var off.fst, ()) fun addr =>
         cLd i32 (Arg.var addr.fst) fun repl =>
         cLet (OpCode.zext 32 64) (Arg.var repl, ()) fun repl64 =>
         cLet (OpCode.add i64) (Arg.var valsPtr, Arg.var repl64.fst, ()) fun vaddr =>
         cLd i8 (Arg.var vaddr.fst) fun vr =>
         cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ()) fun z8 =>
         cLet (OpCode.sext 8 32) (Arg.var vr, ()) fun vr32 =>
         cLet (OpCode.sext 8 32) (Arg.var z8.fst, ()) fun z32 =>
         cLet (OpCode.cmp CmpOp.sge i32 Ty.bool)
           (Arg.var vr32.fst, Arg.var z32.fst, ()) fun cge =>
         Expr.jnz (Arg.var cge.fst)
           (Expr.jump jExit (Arg.var b.fst, Arg.var repl, Arg.imm true, ()))
           (cLet (OpCode.add i64) (Arg.var b.fst, Arg.imm 1, ()) fun ri1 =>
            Expr.jump Jlp.fst (Arg.var ri1.fst, ())))
        (Expr.jump jExit (Arg.var b.fst, Arg.var repl0, Arg.imm found0, ()))) Blocks.nil)
    (fun Jlp => Expr.jump Jlp.fst (Arg.var ri0, ()))

/-- Full 2-phase replacement scan `[srch..csz)` then `[2..srch)` (`lines 1510-1592`). -/
@[expose] public def replScanExpr (valsPtr arenaPtr cbase csz64 srch64 : BitVec 64)
    (kRepl : BitVec 64 → BitVec 32 → Bool → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i32, Ty.bool]])
    (fun _ => Blocks.cons (fun b => kRepl b.fst b.snd.fst b.snd.snd.fst) Blocks.nil)
    (fun Js =>
      Expr.group (sig := [[i64, i32, Ty.bool]])
        (fun _ => Blocks.cons (fun b =>
          Expr.jnz (Arg.var b.snd.snd.fst)
            (Expr.jump Js.fst (Arg.var b.fst, Arg.var b.snd.fst, Arg.var b.snd.snd.fst, ()))
            (replScanPhaseExpr valsPtr arenaPtr cbase 2#64 srch64
              b.snd.fst b.snd.snd.fst Js.fst)) Blocks.nil)
        (fun Js2 =>
          replScanPhaseExpr valsPtr arenaPtr cbase srch64 csz64 0#32 false Js2.fst))

public theorem replScanPhaseExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {valsPtr arenaPtr cbase ri0 bound : BitVec 64} {repl0 : BitVec 32} {found0 : Bool}
    {jExit : Cont [i64, i32, Ty.bool]}
    {vals : List (BitVec 8)} {ar : List (BitVec 32)} {R : Mem 64 → Prop}
    {cv csz : Nat}
    (hf0 : found0 = false)
    (hri_le : ri0.toNat ≤ bound.toNat)
    (hbound_le : bound.toNat ≤ csz)
    (hcbase_max : cbase.toNat + csz < 2 ^ 64)
    (hcsz_bd : cbase.toNat + csz ≤ ar.length)
    (hlits_bd : ∀ k, ri0.toNat ≤ k → k < bound.toNat →
      (ar[cbase.toNat + k]?.getD 0#32).toNat < 2 * cv)
    (hvals_bd : 2 * cv ≤ vals.length)
    (hvals_dom : ∀ l < 2 * cv,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (hm : (array (t := i32) arenaPtr ar ⋆ array (t := i8) valsPtr vals ⋆ R) m)
    (hk : ∀ (ri : BitVec 64) (repl : BitVec 32) (found : Bool),
      (found = true → ri0.toNat ≤ ri.toNat ∧ ri.toNat < bound.toNat ∧
        ar[cbase.toNat + ri.toNat]? = some repl ∧
        repl.toNat < 2 * cv ∧
        (vals[repl.toNat]?.getD 0#8 = 0#8 ∨ vals[repl.toNat]?.getD 0#8 = 1#8)) →
      (found = false → repl = repl0 ∧
        ∀ k, ri0.toNat ≤ k → k < bound.toNat →
          vals[(ar[cbase.toNat + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) →
      jExit (ri, repl, found, ()) m) :
    wp Γ Q X (replScanPhaseExpr valsPtr arenaPtr cbase ri0 bound repl0 found0 jExit) m := by
  subst hf0
  dsimp only [replScanPhaseExpr]
  apply wp_while_state_pure (α := BitVec 64) (fun ri => (ri, ()))
    (fun ri => bound.toNat - ri.toNat)
    (fun ri => ri0.toNat ≤ ri.toNat ∧ ri.toNat ≤ bound.toNat ∧
      ∀ k, ri0.toNat ≤ k → k < ri.toNat →
        vals[(ar[cbase.toNat + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8)
  · intro Jlp hJlp
    exact hJlp ri0 ⟨Nat.le_refl _, hri_le, fun k hk1 hk2 => by omega⟩
  · rintro Jlp ri ⟨hlo, hhi, hfalse⟩ ih
    rw [Blocks.get_here]; dsimp only [cLet, cLd]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hri_lt : ri.toNat < bound.toNat := by assumption
          have hidx_eq : (cbase + ri).toNat = cbase.toNat + ri.toNat :=
            bv64_add_toNat (by omega)
          have har_lt : (cbase + ri).toNat < ar.length := by rw [hidx_eq]; omega
          let repl := ar[(cbase + ri).toNat]'har_lt
          have hrepl_raw : repl = ar[cbase.toNat + ri.toNat]'(by omega) := by
            dsimp only [repl]; congr 1
          have hrepl_eq : repl = ar[cbase.toNat + ri.toNat]?.getD 0#32 := by
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hrepl_raw
          have hrepl_lt : repl.toNat < 2 * cv := by
            rw [hrepl_eq]; exact hlits_bd ri.toNat hlo hri_lt
          have hvr_lt : (repl.setWidth 64).toNat < vals.length := by
            rw [Dense.bv32_setWidth64_toNat]; omega
          let vr := vals[(repl.setWidth 64).toNat]'hvr_lt
          have hvr_raw : vr = vals[(ar[cbase.toNat + ri.toNat]'(by omega)).toNat]'(by
              rw [← hrepl_raw, ← Dense.bv32_setWidth64_toNat repl]; exact hvr_lt) := by
            dsimp only [vr]; congr 1; rw [Dense.bv32_setWidth64_toNat, hrepl_raw]
          have hvr_eq : vr = vals[repl.toNat]?.getD 0#8 := by
            dsimp only [vr]
            rw [List.getElem?_eq_getElem
                (by rw [Dense.bv32_setWidth64_toNat] at hvr_lt; exact hvr_lt),
              Option.getD_some]
            have hw : (repl.setWidth 64).toNat = repl.toNat := Dense.bv32_setWidth64_toNat repl
            simp only [hw]
          have hdom := hvals_dom repl.toNat hrepl_lt
          rw [← hvr_eq] at hdom
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hc_raw : (0#32).sle (BitVec.signExtend 32
                    (vals[(ar[cbase.toNat + ri.toNat]'(by omega)).toNat]'(by
                      rw [← hrepl_raw, ← Dense.bv32_setWidth64_toNat repl]; exact hvr_lt))) =
                    true := by assumption
                rw [← hvr_raw] at hc_raw
                have hsge := (bv8_sge0_true_iff hdom).mp hc_raw
                refine fun _ => ⟨hlo, hri_lt, ?_, ?_, ?_⟩
                · exact List.getElem?_eq_getElem (by omega)
                · rwa [← hrepl_raw]
                · rw [← hrepl_raw]; rwa [← hvr_eq]
            · ftactic =>
                exact fun h => by cases h
            · ftactic =>
                have hri1 : (ri + 1#64).toNat = ri.toNat + 1 :=
                  bv64_add1_toNat (by have := bound.isLt; omega)
                change bound.toNat - (ri + 1#64).toNat < bound.toNat - ri.toNat
                rw [hri1]; omega
            · ftactic =>
                have hc_raw : (0#32).sle (BitVec.signExtend 32
                    (vals[(ar[cbase.toNat + ri.toNat]'(by omega)).toNat]'(by
                      rw [← hrepl_raw, ← Dense.bv32_setWidth64_toNat repl]; exact hvr_lt))) =
                    false := by assumption
                have hc_f : (0#32).sle (BitVec.signExtend 32 vr) = false := by
                  rwa [hvr_raw]
                have hsne := (bv8_sge0_false_iff hdom).mp hc_f
                have hri1 : (ri + 1).toNat = ri.toNat + 1 :=
                  bv64_add1_toNat (a := ri) (by have := bound.isLt; omega)
                refine ⟨by rw [hri1]; omega, by rw [hri1]; omega, fun k hk1 hk2 => ?_⟩
                rw [hri1] at hk2
                rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hlt' | rfl
                · exact hfalse k hk1 hlt'
                · rw [← hrepl_eq, ← hvr_eq]; exact hsne
      · ftactic =>
          exact fun hf => by cases hf
      · ftactic =>
          have hri_eq : ri.toNat = bound.toNat := Nat.le_antisymm hhi (by omega)
          exact fun _ => ⟨rfl, fun k hk1 hk2 => hfalse k hk1 (by omega)⟩

public theorem replScanExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {valsPtr arenaPtr cbase csz64 srch64 : BitVec 64}
    {vals : List (BitVec 8)} {ar : List (BitVec 32)} {R : Mem 64 → Prop}
    {cv : Nat} {kRepl : BitVec 64 → BitVec 32 → Bool → Expr Val Cont [i64]}
    (hsrch_ge : 2 ≤ srch64.toNat) (hsrch_lt : srch64.toNat < csz64.toNat)
    (hcbase_max : cbase.toNat + csz64.toNat < 2 ^ 64)
    (hcsz_bd : cbase.toNat + csz64.toNat ≤ ar.length)
    (hlits_bd : ∀ k < csz64.toNat, (ar[cbase.toNat + k]?.getD 0#32).toNat < 2 * cv)
    (hvals_bd : 2 * cv ≤ vals.length)
    (hvals_dom : ∀ l < 2 * cv,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (hm : (array (t := i32) arenaPtr ar ⋆ array (t := i8) valsPtr vals ⋆ R) m)
    (hk : ∀ (ri : BitVec 64) (repl : BitVec 32) (found : Bool),
      (found = true → 2 ≤ ri.toNat ∧ ri.toNat < csz64.toNat ∧
        ar[cbase.toNat + ri.toNat]? = some repl ∧
        repl.toNat < 2 * cv ∧
        (vals[repl.toNat]?.getD 0#8 = 0#8 ∨ vals[repl.toNat]?.getD 0#8 = 1#8)) →
      (found = false →
        ∀ k, 2 ≤ k → k < csz64.toNat →
          vals[(ar[cbase.toNat + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) →
      wp Γ Q X (kRepl ri repl found) m) :
    wp Γ Q X (replScanExpr valsPtr arenaPtr cbase csz64 srch64 kRepl) m := by
  dsimp only [replScanExpr]
  apply wp_join_state_pure (α := BitVec 64 × BitVec 32 × Bool)
    (fun (ri, repl, f) => (ri, repl, f, ()))
    (fun (ri, repl, found) =>
      (found = true → 2 ≤ ri.toNat ∧ ri.toNat < csz64.toNat ∧
        ar[cbase.toNat + ri.toNat]? = some repl ∧
        repl.toNat < 2 * cv ∧
        (vals[repl.toNat]?.getD 0#8 = 0#8 ∨ vals[repl.toNat]?.getD 0#8 = 1#8)) ∧
      (found = false →
        ∀ k, 2 ≤ k → k < csz64.toNat →
          vals[(ar[cbase.toNat + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8))
  · rintro _ ⟨ri, repl, found⟩ ⟨ht, hf⟩
    rw [Blocks.get_here]; dsimp only
    exact hk ri repl found ht hf
  · intro Js hJ
    apply wp_join_state_pure (α := BitVec 64 × BitVec 32 × Bool)
      (fun (ri, repl, f) => (ri, repl, f, ()))
      (fun (ri, repl, found) =>
        (found = true → srch64.toNat ≤ ri.toNat ∧ ri.toNat < csz64.toNat ∧
          ar[cbase.toNat + ri.toNat]? = some repl ∧
          repl.toNat < 2 * cv ∧
          (vals[repl.toNat]?.getD 0#8 = 0#8 ∨ vals[repl.toNat]?.getD 0#8 = 1#8)) ∧
        (found = false → repl = 0#32 ∧
          ∀ k, srch64.toNat ≤ k → k < csz64.toNat →
            vals[(ar[cbase.toNat + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8))
    · rintro Js2 ⟨ri, repl, found⟩ ⟨ht1, hf1⟩
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hf_t : found = true := by assumption
            obtain ⟨hlo, hhi, har, hlt, hdom⟩ := ht1 hf_t
            exact hJ (ri, repl, found) ⟨fun _ => ⟨by omega, hhi, har, hlt, hdom⟩,
              fun hc => by rw [hf_t] at hc; cases hc⟩
        · ftactic =>
            have hf_f : found = false := by assumption
            obtain ⟨rfl, htail⟩ := hf1 hf_f
            refine replScanPhaseExpr_wp (Γ := Γ) (Q := Q) (X := X) (csz := csz64.toNat)
              (cv := cv) hf_f (by show (2#64).toNat ≤ srch64.toNat; exact hsrch_ge)
              (Nat.le_of_lt hsrch_lt) hcbase_max hcsz_bd
              (fun k _ hk2 => hlits_bd k (by omega)) hvals_bd hvals_dom hm ?_
            intro ri2 repl2 found2 ht2 hf2
            exact hJ (ri2, repl2, found2)
              ⟨fun hf => by obtain ⟨h2, hlt2, har2, hcv2, hdm2⟩ := ht2 hf
                            exact ⟨h2, by omega, har2, hcv2, hdm2⟩,
               fun hf => fun k hklo hkhi => by
                 by_cases hks : k < srch64.toNat
                 · exact (hf2 hf).2 k hklo hks
                 · exact htail k (by omega) hkhi⟩
    · intro Js2 hJ2
      exact replScanPhaseExpr_wp (Γ := Γ) (Q := Q) (X := X) (csz := csz64.toNat) (cv := cv)
        rfl (Nat.le_of_lt hsrch_lt) (Nat.le_refl _)
        hcbase_max hcsz_bd (fun k _ hk2 => hlits_bd k hk2) hvals_bd hvals_dom hm
        fun ri repl found ht hf => hJ2 (ri, repl, found) ⟨ht, hf⟩

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
