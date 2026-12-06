/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_get_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WitnessHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.ArenaSplitHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerBin
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfFlush
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Outer Propagation Loop Expressions, Invariants & Exit Bridge (`Proofs.PropSearch.OuterHelpers`)

Provides:
1. Reducible C0 AST combinators (`outerLd`, `outerSt`, `outerBin`, `outerCmp64`),
   `ticksWrapExpr` (and `ticksWrapExpr_wp`), and `outerLoopBodyExpr` covering all four outer
   propagation variants (`search`, `ignore_hot`, `ignore`, `beyond_conflicts`).
2. `PropOuterState`, `PropOuterInv`, and pure header/witness transition helpers.
3. Shared exit packaging theorem `outerExitToPost_wp` collapsing all three exit paths of
   the outer propagation loop into `Spec.PropSearch.SearchPropPost`.

Zero `Src.*` imports, zero `Proof.*` imports, zero `Proofs.PropSearch` hub imports,
zero `public section`, `set_option framecalc.check true`.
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
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. C0 Outer Loop Combinators & Expressions -/

/-- Load field at constant byte offset `off` from struct pointer `p`. -/
@[expose, reducible] public def outerLd {rs : List Ty} (t : Ty) (p off : BitVec 64)
    (k : Val t → Expr Val Cont rs) : Expr Val Cont rs :=
  cLet (OpCode.add i64) (Arg.var p, Arg.imm off, ()) fun ptr =>
    cLd t (Arg.var ptr.1) k

/-- Store `v` to field at constant byte offset `off` from struct pointer `p`. -/
@[expose, reducible] public def outerSt {rs : List Ty} (t : Ty) (p off : BitVec 64)
    (v : Arg Val t) (k : Expr Val Cont rs) : Expr Val Cont rs :=
  cLet (OpCode.add i64) (Arg.var p, Arg.imm off, ()) fun ptr =>
    cSt t v (Arg.var ptr.1) k

/-- Binary arithmetic/bitwise C0 let-binding. -/
@[expose, reducible] public def outerBin {rs : List Ty} {t : Ty}
    (op : (u : Ty) → OpCode [u, u] [u]) (a b : Arg Val t)
    (k : Val t → Expr Val Cont rs) : Expr Val Cont rs :=
  cLet (op t) (a, b, ()) fun r => k r.1

/-- 64-bit integer comparison C0 let-binding. -/
@[expose, reducible] public def outerCmp64 {rs : List Ty} (op : CmpOp) (a b : Arg Val i64)
    (k : Val Ty.bool → Expr Val Cont rs) : Expr Val Cont rs :=
  cLet (OpCode.cmp op i64 Ty.bool rfl) (a, b, ()) fun r => k r.1

/-- Shared ticks flush tail: branches on `h->probing != 0` when `ticksBranch = true`, or
adds `ticks` directly to `h->search_ticks` when `ticksBranch = false`. -/
@[expose] public def ticksWrapExpr (ticksBranch : Bool) (hp ticks : BitVec 64)
    (kRet : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  if ticksBranch then
    Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => kRet) Blocks.nil)
      (fun j =>
        outerLd i64 hp 520 fun p0 =>
        outerCmp64 CmpOp.ne (Arg.var p0) (Arg.imm 0) fun c =>
        Expr.jnz (Arg.var c)
          (@Expr.call Val Cont [i64] "kissat_add_ticks" [i64, i64] []
            (Arg.var hp, Arg.var ticks, ()) fun _ => Expr.jump j.1 ())
          (outerLd i64 hp 600 fun st =>
           outerBin OpCode.add (Arg.var st) (Arg.var ticks) fun st' =>
           outerSt i64 hp 600 (Arg.var st') (Expr.jump j.1 ())))
  else
    outerLd i64 hp 600 fun st =>
    outerBin OpCode.add (Arg.var st) (Arg.var ticks) fun st' =>
    outerSt i64 hp 600 (Arg.var st') kRet

/-- Shared root-trail flush block at entry `prop >= tend` (`loadUf = true`) and loop exit
(`loadUf = false`, using `ufReg`) inside `kissat_search_propagate`. -/
@[expose] public def searchRootFlushExpr (loadUf : Bool) (ufReg hp : BitVec 64) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.imm 0#64, ())) Blocks.nil)
    fun j =>
    outerLd i64 hp 160 fun cl =>
    outerCmp64 CmpOp.eq (Arg.var cl) (Arg.imm 0#64) fun ccl =>
    Expr.jnz (Arg.var ccl)
      (let checkUf (ufVal : BitVec 64) :=
         outerCmp64 CmpOp.ugt (Arg.var ufVal) (Arg.imm 0#64) fun cuf =>
         Expr.jnz (Arg.var cuf)
           (outerLd i64 hp 520 fun pr =>
            outerCmp64 CmpOp.eq (Arg.var pr) (Arg.imm 0#64) fun cpr =>
            Expr.jnz (Arg.var cpr)
              (outerSt i64 hp 144 (Arg.imm 0#64) <|
               outerSt i64 hp 152 (Arg.imm 0#64) <|
               outerSt i64 hp 512 (Arg.imm 0#64) <|
               outerSt i64 hp 176 (Arg.imm 4294967295#64) <|
               outerSt i64 hp 528 (Arg.imm 0#64) (Expr.jump j.1 ()))
              (Expr.jump j.1 ()))
           (Expr.jump j.1 ())
       if loadUf then outerLd i64 hp 512 checkUf else checkUf ufReg)
      (Expr.jump j.1 ())

/-- Shared `if (brk == 1ULL && h->probing == 0ULL)` random-decision remaining counter
decrement before returning on conflict inside `kissat_search_propagate`. -/
@[expose] public def searchBreakExtDecrExpr (hp cf' : BitVec 64)
    (kAfter : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ => kAfter) Blocks.nil)
    fun jExt =>
    outerCmp64 CmpOp.eq (Arg.var cf') (Arg.imm 1#64) fun hcf1 =>
    Expr.jnz (Arg.var hcf1)
      (outerLd i64 hp 520 fun p0 =>
       outerCmp64 CmpOp.eq (Arg.var p0) (Arg.imm 0#64) fun hp0 =>
       Expr.jnz (Arg.var hp0)
         (@Expr.call Val Cont [i64] "kissat_ext_get64" [i64, i64] [i64]
           (Arg.var hp, Arg.imm 56#64, ()) fun rrem =>
           Expr.group (sig := [[]])
             (fun _ => Blocks.cons (fun _ => Expr.jump jExt.1 ()) Blocks.nil)
             fun jSet =>
             outerCmp64 CmpOp.ugt (Arg.var rrem.1) (Arg.imm 0#64) fun hpos =>
             Expr.jnz (Arg.var hpos)
               (outerBin OpCode.sub (Arg.var rrem.1) (Arg.imm 1#64) fun rrem1 =>
                @Expr.call Val Cont [i64] "kissat_ext_set64" [i64, i64, i64] []
                  (Arg.var hp, Arg.imm 56#64, Arg.var rrem1, ()) fun _ => Expr.jump jSet.1 ())
               (Expr.jump jSet.1 ()))
         (Expr.jump jExt.1 ()))
      (Expr.jump jExt.1 ())

/-- Shared `J0` loop body (starting at `kissat_get_watermark4`) extracted as a named helper so
`outerLoopBodyExpr_wp` dispatches without re-normalizing the inner `postOvfFlushExpr` body. -/
@[expose] public def outerAfterRecExpr (mode : PropSearchMode) (hasIgnoreCheck : Bool)
    (ignoreArg : Arg Val i64)
    (hp prop0 tend0 wstk vals wvec ar lvl rsns trl tpos fl ph del dlim clvl : BitVec 64)
    (clvl32 : BitVec 32) (recPh : Bool) : Expr Val Cont [i64] :=
  @Expr.call Val Cont [i64] "kissat_get_watermark4" [i64] [i64] (Arg.var hp, ()) fun wm =>
  outerBin OpCode.and (Arg.var wm.1) (Arg.imm 2) fun wm2 =>
  outerCmp64 CmpOp.ne (Arg.var wm2) (Arg.imm 0) fun bigbig =>
  outerLd i64 hp 168 fun fuel0 =>
  outerLd i64 hp 792 fun unass0 =>
  outerLd i64 hp 512 fun unfl0 =>
  let ig64 : BitVec 64 := ignoreArg.val
  let ctx : PropStaticCtx :=
    ⟨hp, vals, fl, lvl, rsns, trl, tpos, wvec, ar, ph, del, dlim, clvl, clvl32,
      recPh, bigbig, ig64⟩
  Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64]])
    (fun j0 =>
      Blocks.cons
        (fun b =>
          let prop := b.1; let te := b.2.1; let wstkP := b.2.2.1; let fuel := b.2.2.2.1
          let unass := b.2.2.2.2.1; let unfl := b.2.2.2.2.2.1
          let ticks := b.2.2.2.2.2.2.1
          outerCmp64 CmpOp.ult (Arg.var prop) (Arg.var te) fun hlt =>
          Expr.jnz (Arg.var hlt)
            (outerCmp64 CmpOp.eq (Arg.var fuel) (Arg.imm 0) fun hfeq =>
              Expr.jnz (Arg.var hfeq)
                (outerSt i64 hp 168 (Arg.imm 0) <|
                 outerSt i64 hp 152 (Arg.var prop) <|
                 outerSt i64 hp 144 (Arg.var te) <|
                 outerSt i64 hp 792 (Arg.var unass) <|
                 outerSt i64 hp 512 (Arg.var unfl) <|
                 ticksWrapExpr mode.dynProb hp ticks (Expr.ret (Arg.imm 2, ()))) <|
                outerBin OpCode.sub (Arg.var fuel) (Arg.imm 1) fun fuel1 =>
                outerBin OpCode.mul (Arg.var prop) (Arg.imm 4) fun poff =>
                outerBin OpCode.add (Arg.var trl) (Arg.var poff) fun tptr =>
                cLd i32 (Arg.var tptr) fun lit =>
                outerBin OpCode.xor (Arg.var lit) (Arg.imm 1) fun nlit =>
                cLet (OpCode.zext 32 64) (Arg.var nlit, ()) fun nl64u =>
                cLet (OpCode.sext 32 64) (Arg.imm 1, ()) fun sh1 =>
                outerBin OpCode.shl (Arg.var nl64u.1) (Arg.var sh1.1) fun nl64 =>
                outerBin OpCode.mul (Arg.var nl64) (Arg.imm 4) fun wvo =>
                outerBin OpCode.add (Arg.var wvec) (Arg.var wvo) fun wvp =>
                cLd i32 (Arg.var wvp) fun off32 =>
                cLet (OpCode.zext 32 64) (Arg.var off32, ()) fun off =>
                outerBin OpCode.add (Arg.var nl64) (Arg.imm 1) fun nl64p1 =>
                outerBin OpCode.mul (Arg.var nl64p1) (Arg.imm 4) fun wvo1 =>
                outerBin OpCode.add (Arg.var wvec) (Arg.var wvo1) fun wvp1 =>
                cLd i32 (Arg.var wvp1) fun sz32 =>
                cLet (OpCode.zext 32 64) (Arg.var sz32, ()) fun sz =>
                outerCmp64 CmpOp.eq (Arg.var sz.1) (Arg.imm 0) fun hsz0 =>
                Expr.jnz (Arg.var hsz0)
                  (outerBin OpCode.add (Arg.var ticks) (Arg.imm 1) fun tk1 =>
                   outerBin OpCode.add (Arg.var prop) (Arg.imm 1) fun p1 =>
                   Expr.jump j0.1 (Arg.var p1, Arg.var te, Arg.var wstkP, Arg.var fuel1,
                     Arg.var unass, Arg.var unfl, Arg.var tk1, ())) <|
                  outerBin OpCode.mul (Arg.var off.1) (Arg.imm 4) fun pfOff =>
                  outerBin OpCode.add (Arg.var wstkP) (Arg.var pfOff) fun pfPtr =>
                  cLet (OpCode.prefetch .t0) (Arg.var pfPtr, ()) fun _ =>
                  outerBin OpCode.add (Arg.var ticks) (Arg.imm 1) fun tk1 =>
                  outerBin OpCode.add (Arg.var sz.1) (Arg.imm 31) fun sz31 =>
                  outerBin OpCode.lshr (Arg.var sz31) (Arg.imm 5) fun szs =>
                  outerBin OpCode.add (Arg.var tk1) (Arg.var szs) fun tk' =>
                  outerBin OpCode.lshr (Arg.var nlit) (Arg.imm 1) fun nlvar =>
                  cLet (OpCode.zext 32 64) (Arg.var nlvar, ()) fun nlv64 =>
                  outerBin OpCode.mul (Arg.var nlv64.1) (Arg.imm 4) fun lvlo =>
                  outerBin OpCode.add (Arg.var lvl) (Arg.var lvlo) fun lvlp =>
                  cLd i32 (Arg.var lvlp) fun nl_lvl =>
                  outerBin OpCode.add (Arg.var off.1) (Arg.var sz.1) fun ed =>
                  postOvfFlushExpr mode.dynProb mode.hasReplSelf hasIgnoreCheck mode.stopOnConfl
                    ignoreArg ctx wstkP nl64 nlit nl_lvl te unass unfl tk' off.1 ed
                    (fun te1 ua1 uf1 tk1 wp' cf' =>
                      outerCmp64 CmpOp.ne (Arg.var cf') (Arg.imm 0) fun hcf =>
                      let onBrk :=
                        Expr.group (sig := [[]])
                          (fun _ =>
                            Blocks.cons
                              (fun _ =>
                                outerSt i64 hp 168 (Arg.var fuel1) <|
                                outerBin OpCode.add (Arg.var prop) (Arg.imm 1) fun p1 =>
                                outerSt i64 hp 152 (Arg.var p1) <|
                                outerSt i64 hp 144 (Arg.var te1) <|
                                outerSt i64 hp 792 (Arg.var ua1) <|
                                outerSt i64 hp 512 (Arg.var uf1) <|
                                ticksWrapExpr mode.dynProb hp tk1 (Expr.ret (Arg.var cf', ())))
                              Blocks.nil)
                          (fun j =>
                            outerCmp64 CmpOp.eq (Arg.var cf') (Arg.imm 2) fun hcf2 =>
                            Expr.jnz (Arg.var hcf2)
                              (outerSt i64 hp 760 (Arg.imm 1) (Expr.jump j.1 ()))
                              (Expr.jump j.1 ()))
                      Expr.jnz (Arg.var hcf)
                        (if !mode.dynProb then searchBreakExtDecrExpr hp cf' onBrk else onBrk)
                        (outerBin OpCode.add (Arg.var prop) (Arg.imm 1) fun p1 =>
                         Expr.jump j0.1 (Arg.var p1, Arg.var te1, Arg.var wp', Arg.var fuel1,
                           Arg.var ua1, Arg.var uf1, Arg.var tk1, ()))))
            (outerSt i64 hp 168 (Arg.var fuel) <|
             outerSt i64 hp 152 (Arg.var prop) <|
             outerSt i64 hp 144 (Arg.var te) <|
             outerSt i64 hp 792 (Arg.var unass) <|
             outerSt i64 hp 512 (Arg.var unfl) <|
             ticksWrapExpr mode.dynProb hp ticks
               (if !mode.dynProb then searchRootFlushExpr false unfl hp
                else Expr.ret (Arg.imm 0, ()))))
        Blocks.nil)
    (fun j0 => Expr.jump j0.1 (Arg.var prop0, Arg.var tend0, Arg.var wstk, Arg.var fuel0,
      Arg.var unass0, Arg.var unfl0, Arg.imm 0, ()))

/-- Parameterized C0 AST for the core outer propagation loop (from field loads through `J0`),
matching `kissat_search_propagate`, `kissat_propagate_ignore_hot`, `kissat_propagate_ignore`,
and `kissat_propagate_beyond_conflicts`. -/
@[expose] public def outerLoopBodyExpr (mode : PropSearchMode) (hasIgnoreCheck : Bool)
    (ignoreArg : Arg Val i64) (hp prop0 tend0 : BitVec 64) : Expr Val Cont [i64] :=
  outerLd i64 hp 64 fun vals =>
  outerLd i64 hp 104 fun wvec =>
  outerLd i64 hp 120 fun wstk =>
  outerLd i64 hp 112 fun ar =>
  outerLd i64 hp 80 fun lvl =>
  outerLd i64 hp 88 fun rsns =>
  outerLd i64 hp 96 fun trl =>
  outerLd i64 hp 360 fun tpos =>
  outerLd i64 hp 800 fun fl =>
  outerLd i64 hp 224 fun ph =>
  outerLd i64 hp 128 fun del =>
  outerLd i64 hp 448 fun dcap =>
  outerBin OpCode.mul (Arg.var dcap) (Arg.imm 3) fun dlim =>
  outerLd i64 hp 160 fun clvl =>
  cLet (OpCode.trunc 64 32) (Arg.var clvl, ()) fun clvl32 =>
  let afterRec := outerAfterRecExpr mode hasIgnoreCheck ignoreArg hp prop0 tend0 wstk vals wvec
    ar lvl rsns trl tpos fl ph del dlim clvl clvl32.1
  if mode.dynProb then
    outerLd i64 hp 520 fun prob =>
    outerCmp64 CmpOp.eq (Arg.var prob) (Arg.imm 0) fun recPh => afterRec recPh
  else afterRec true

/-! ## 2. Outer Loop State, Invariant & Pure Lemmas -/

/-- Register state of the `7`-argument outer propagation loop `J0`. -/
public structure PropOuterState where
  prop : BitVec 64
  tend : BitVec 64
  wstk : BitVec 64
  fuel : BitVec 64
  unass : BitVec 64
  unfl : BitVec 64
  ticks : BitVec 64
  deriving DecidableEq, Repr

/-- Tuple projection matching `J0`'s C0 block signature. -/
@[expose] public def PropOuterState.proj (st : PropOuterState) :
    Tup Val [i64, i64, i64, i64, i64, i64, i64] :=
  (st.prop, st.tend, st.wstk, st.fuel, st.unass, st.unfl, st.ticks, ())

/-- Termination measure for `J0` (`st.fuel.toNat`). -/
@[expose] public def PropOuterState.measure (st : PropOuterState) : Nat :=
  st.fuel.toNat

/-- Unified invariant maintained at every iteration of `J0` in `outerLoopBodyExpr`. -/
public structure PropOuterInv (mode : PropSearchMode) (F0 : CNF Nat) (F_cur : List (List Nat))
    (ctx : PropStaticCtx) (h0 : FullHdr) (ext : List (BitVec 64)) (vs0 : ArrVals)
    (hMem h : FullHdr) (vs : ArrVals) (st : PropOuterState) (R : Mem 64 → Prop)
    (m : Mem 64) : Prop where
  ctx_valid : PropStaticCtx.Valid mode ctx h
  cfg_mem : h0.CfgEq hMem
  cfg_eq : h0.CfgEq h
  mem_pres : PropSearchHdrPres h0 hMem
  mem_tp : hMem.trail_end.toNat ≤ hMem.cur_vars.toNat ∧ hMem.propagated.toNat ≤ hMem.trail_end.toNat
  mem_sync : hMem.wlen = h.wlen ∧ hMem.wusable = h.wusable ∧ hMem.oom = 0#64 ∧
    hMem.probing = h0.probing ∧ hMem.dense_mode = 0#64 ∧ hMem.inconsistent = h0.inconsistent ∧
    hMem.cur_level = h0.cur_level ∧ hMem.cur_vars = h0.cur_vars ∧ hMem.max_vars = h0.max_vars ∧
    hMem.arena_len = h0.arena_len ∧ hMem.search_ticks = h0.search_ticks ∧
    hMem.confl_type = h0.confl_type ∧ hMem.confl_ref = h0.confl_ref ∧
    hMem.confl_lit0 = h0.confl_lit0 ∧ hMem.confl_lit1 = h0.confl_lit1
  hdr_pres : PropSearchHdrPres h0 h
  hdr_sync : h.trail_end = st.tend ∧ h.unflushed = st.unfl ∧ h.unassigned = st.unass ∧
    h.cur_vars = h0.cur_vars ∧ h.max_vars = h0.max_vars ∧ h.arena_len = h0.arena_len ∧
    h.cur_level = h0.cur_level ∧ h.dense_mode = 0#64 ∧ h.inconsistent = h0.inconsistent ∧
    h.oom = 0#64 ∧
    h.probing = h0.probing ∧ h.confl_type = h0.confl_type ∧ h.confl_ref = h0.confl_ref ∧
    h.confl_lit0 = h0.confl_lit0 ∧ h.confl_lit1 = h0.confl_lit1 ∧
    h.search_ticks = h0.search_ticks ∧ h.delayed_cap = h0.delayed_cap ∧
    h.switched = h0.switched ∧ h.stable = h0.stable
  wstk_eq : st.wstk = h.watch_stk
  prop_ge : h0.propagated.toNat ≤ st.prop.toNat
  prop_le : st.prop.toNat ≤ st.tend.toNat
  tend_ge : h0.trail_end.toNat ≤ st.tend.toNat
  fuel_le : st.fuel.toNat ≤ h0.fuel.toNat
  fuel_lt : h0.propagated.toNat < st.prop.toNat → st.fuel.toNat < h0.fuel.toNat
  bounds : PropSearchHdrBounds h
  lens : ArrLensOk h propSearchArrs vs
  unowned : ∀ a, a ∉ propSearchArrs → vs.get a = vs0.get a
  core : CoreWitnessInv F0 F_cur h vs
  large_pairs : DenseWatchLargeOk h vs
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  arena_perm : ArenaPermEq h0.arena_len.toNat vs0.arena vs.arena
  trail_ext : PropTrailExt h0 h vs0 vs
  rsns_pres : PropTrailRsnsPres h0 vs0 vs
  vals_lvl_pres : PropValsLvlPres h0 vs0 vs
  no_large : PropNoLarge h0 vs0 → PropNoLarge h vs
  delayed_zero : h0.delayed_cap = 0#64 → vs.delayed = vs0.delayed
  mem : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆
    (array64 (ctx.hp - 2304#64) ext ⋆ R)) m

/-- `M6Geom` preservation across `addTicksExt`. -/
public theorem m6Geom_addTicksExt {hp sw probing stable ticks : BitVec 64}
    {ext : List (BitVec 64)} (hm6 : M6Geom hp ext) :
    M6Geom hp (addTicksExt sw probing stable ext ticks) := by
  refine ⟨hm6.cfg, ?_⟩
  dsimp only [addTicksExt, m6Ensure]
  rw [List.length_set]
  split
  · exact hm6.len
  · dsimp only [m6InitExt]
    simp only [List.length_set, List.length_replicate]
    rfl

/-- Update `search_ticks` in `FullHdr` while keeping all `propSearchHdrPres` invariants. -/
public theorem propSearchHdrPres_set_search_ticks (h : FullHdr) (st : BitVec 64) :
    PropSearchHdrPres h (h.set_search_ticks st) :=
  ⟨by cases h; rfl⟩

/-- Storing `fuel`, `prop`, `te`, `unass`, `unfl` (and optionally `oom := 1` / `search_ticks`)
from `hMem` yields an updated `FullHdr` satisfying `PropSearchHdrPres` matching `propSearchHdr`. -/
public theorem propSearchHdrPres_set_five (h : FullHdr) (fl pr te ua uf : BitVec 64) :
    PropSearchHdrPres h
      (((((h.set_fuel fl).set_propagated pr).set_trail_end te).set_unassigned
        ua).set_unflushed uf) :=
  ⟨by cases h; rfl⟩

/-- Updating `unflushed` and `unassigned` in `h` preserves `CoreWitnessInv`. -/
public theorem coreWitnessInv_set_unfl_unass {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hc : CoreWitnessInv F0 F_cur h vs) (uf ua : BitVec 64) :
    CoreWitnessInv F0 F_cur ((h.set_unflushed uf).set_unassigned ua) vs :=
  coreWitnessInv_hdr_congr hc rfl rfl rfl rfl rfl rfl fun h0 => h0

/-- Reconstruct `CoreWitnessInv F0 F_cur hFin vs` for any `hFin` built by `propSearchHdr`
when `nw : CoreWitnessInv F0 F_cur (emptyWatchHdr h) (emptyWatchArrs h vs)` and `watches` holds. -/
public theorem coreWitnessInv_of_nw_watches_propHdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h hFin : FullHdr} {vs : ArrVals}
    (nw : CoreWitnessInv F0 F_cur (emptyWatchHdr h) (emptyWatchArrs h vs))
    (hdm0 : h.dense_mode = 0#64) (hdm : hFin.dense_mode = 0#64) (hcv : hFin.cur_vars = h.cur_vars)
    (hmv : hFin.max_vars = h.max_vars) (hwcap : hFin.wcap = h.wcap)
    (hal : hFin.arena_len = h.arena_len) (hinc : hFin.inconsistent = h.inconsistent)
    (hcl : hFin.cur_level = h.cur_level) (hte : hFin.trail_end = h.trail_end)
    (hwat : WatchesInv F_cur hFin.cur_vars.toNat hFin.arena_len.toNat hFin.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk) :
    CoreWitnessInv F0 F_cur hFin vs := by
  have hewa : emptyWatchArrs hFin vs = emptyWatchArrs h vs := by
    dsimp only [emptyWatchArrs]
    rw [hmv, hwcap]
  have h1 : CoreWitnessInv F0 F_cur (emptyWatchHdr hFin) (emptyWatchArrs hFin vs) := by
    rw [hewa]
    refine coreWitnessInv_hdr_congr nw ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hcv
    · exact hal
    · rfl
    · change hFin.dense_mode = h.dense_mode
      rw [hdm0, hdm]
    · exact hte
    · exact hcl
    · intro hnz
      change hFin.inconsistent ≠ 0#64 at hnz
      change h.inconsistent ≠ 0#64
      rwa [← hinc]
  exact coreWitnessInv_restore_watches h1 hdm hwat

/-- `PropSearchHdrPres` equality when two `propSearchHdr` headers agree on all 14 fields. -/
public theorem hdr_eq_of_propSearchHdrPres {h0 h1 h2 : FullHdr}
    (p1 : PropSearchHdrPres h0 h1) (p2 : PropSearchHdrPres h0 h2)
    (hua : h1.unassigned = h2.unassigned) (huf : h1.unflushed = h2.unflushed)
    (hwl : h1.wlen = h2.wlen) (hwu : h1.wusable = h2.wusable)
    (hfl : h1.fuel = h2.fuel) (hct : h1.confl_type = h2.confl_type)
    (hcr : h1.confl_ref = h2.confl_ref) (hl0 : h1.confl_lit0 = h2.confl_lit0)
    (hl1 : h1.confl_lit1 = h2.confl_lit1) (ho : h1.oom = h2.oom)
    (hte : h1.trail_end = h2.trail_end) (hpr : h1.propagated = h2.propagated)
    (hst : h1.search_ticks = h2.search_ticks)
    (hqsi : h1.q_search_idx = h2.q_search_idx) (hqss : h1.q_search_stamp = h2.q_search_stamp)
    (hqf : h1.q_first = h2.q_first) (hql : h1.q_last = h2.q_last)
    (hhl : h1.heap_len = h2.heap_len) :
    h1 = h2 := by
  rw [p1.exact_eq, p2.exact_eq, hua, huf, hwl, hwu, hfl, hct, hcr, hl0, hl1, ho, hte, hpr, hst,
    hqsi, hqss, hqf, hql, hhl]

/-- `PropConflictOkW` invariance across `propSearchHdr` exit writes preserving `confl_*`. -/
public theorem propConflictOkW_congr_hdr {F_cur : List (List Nat)} {h1 h2 : FullHdr}
    {vs : ArrVals} (hc : PropConflictOkW F_cur h1 vs)
    (hcv : h2.cur_vars = h1.cur_vars) (hal : h2.arena_len = h1.arena_len)
    (hct : h2.confl_type = h1.confl_type) (hcr : h2.confl_ref = h1.confl_ref)
    (hl0 : h2.confl_lit0 = h1.confl_lit0) (hl1 : h2.confl_lit1 = h1.confl_lit1) :
    PropConflictOkW F_cur h2 vs :=
  { type_ok := by rw [hct]; exact hc.type_ok
    bin := fun h => by
      rw [hct] at h
      have hb := hc.bin h
      rw [hl0, hl1]
      exact ⟨by rw [hcv]; exact hb.1, by rw [hcv]; exact hb.2.1, hb.2.2⟩
    large := fun h => by
      rw [hct] at h
      have hl := hc.large h
      dsimp only at hl ⊢
      rw [hcr, hal]
      exact hl }

/-! ## 3. Shared Ticks Exit & `SearchPropPost` Packaging -/

/-- WP proof for `ticksWrapExpr`: dispatches `kissat_add_ticks` when `h->probing != 0` or stores
`search_ticks + ticks` when `h->probing == 0`. -/
public theorem ticksWrapExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {ticksBranch : Bool} {h0 hMem : FullHdr} {ext : List (BitVec 64)}
    {hp ticks : BitVec 64} {R : Mem 64 → Prop} {kRet : Expr Val Cont [i64]}
    (hAddTicks : ticksBranch = true → Γ.Has "kissat_add_ticks" addTicksSpec)
    (hm6 : M6Geom hp ext) (hpres : PropSearchHdrPres h0 hMem)
    (hdyn : ticksBranch = false → h0.probing = 0#64)
    (hpr : hMem.probing = h0.probing) (hst : hMem.search_ticks = h0.search_ticks)
    (hm : (Eq (hMem.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m)
    (hk : ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
      M6Geom hp ext' → M6ExtStep h0 ext ext' →
      (Eq ((hMem.set_search_ticks
        (if h0.probing = 0#64 then h0.search_ticks + ticks else h0.search_ticks)).At hp) ⋆
        array64 (hp - 2304#64) ext' ⋆ R) m' →
      wp Γ Q X kRet m') :
    wp Γ Q X (ticksWrapExpr ticksBranch hp ticks kRet) m := by
  cases ticksBranch with
  | true =>
    dsimp only [ticksWrapExpr, ↓reduceIte]
    refine wp_join0 (fun m' =>
      ∃ ext', M6Geom hp ext' ∧ M6ExtStep h0 ext ext' ∧
        (Eq ((hMem.set_search_ticks
          (if h0.probing = 0#64 then h0.search_ticks + ticks else h0.search_ticks)).At hp) ⋆
          array64 (hp - 2304#64) ext' ⋆ R) m') ?_ ?_
    · intro J m' ⟨ext', hm6', hext', hm'⟩
      rw [Blocks.get_here]
      exact hk ext' m' hm6' hext' hm'
    · intro J hJ
      dsimp only [outerLd, outerCmp64, outerBin, cLet, cLd, cSt]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hp_nz : hMem.probing ≠ 0#64 := by assumption
            have hp0_nz : h0.probing ≠ 0#64 := by rwa [← hpr]
            c0_hcall (hAddTicks rfl)
            refine ⟨hMem, ext, R, hm6, by framecalc, fun m'' hm'' => ?_⟩
            have hsw : hMem.switched = h0.switched := by rw [hpres.exact_eq]; cases h0; rfl
            have hstb : hMem.stable = h0.stable := by rw [hpres.exact_eq]; cases h0; rfl
            let ext' := addTicksExt h0.switched h0.probing h0.stable ext ticks
            have hext'_eq :
                addTicksExt hMem.switched hMem.probing hMem.stable ext ticks = ext' := by
              rw [hsw, hpr, hstb]
            have hdr_eq : addTicksHdr hMem ticks = hMem := by
              dsimp only [addTicksHdr]; simp [hp_nz]
            have hset_eq : hMem.set_search_ticks
                (if h0.probing = 0#64 then h0.search_ticks + ticks else h0.search_ticks) =
                hMem := by
              simp only [hp0_nz, ↓reduceIte, ← hst]
              cases hMem; rfl
            rw [hdr_eq, hext'_eq] at hm''
            rw [← hset_eq] at hm''
            dsimp only
            rw [wp_jump]
            exact hJ _ ⟨ext', m6Geom_addTicksExt hm6, Or.inr ⟨hp0_nz, ticks, rfl⟩, by framecalc⟩
        · ftactic =>
            have hp_z : hMem.probing = 0#64 := by assumption
            have hp0_z : h0.probing = 0#64 := by rwa [← hpr]
            have hst_eq : hMem.search_ticks + ticks =
                if h0.probing = 0#64 then h0.search_ticks + ticks else h0.search_ticks := by
              simp [hp0_z, hst]
            exact ⟨ext, hm6, Or.inl rfl, by rw [← hst_eq]; framecalc⟩
  | false =>
    have hp0_z : h0.probing = 0#64 := hdyn rfl
    simp only [ticksWrapExpr, Bool.false_eq_true, ↓reduceIte, outerLd, outerBin, outerSt,
      cLet, cLd, cSt]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hst_eq : hMem.search_ticks + ticks =
              if h0.probing = 0#64 then h0.search_ticks + ticks else h0.search_ticks := by
            simp [hp0_z, hst]
          exact hk ext _ hm6 (Or.inl rfl) (by rw [← hst_eq]; framecalc)

/-- WP proof for `searchRootFlushExpr`: flushes `trail_end`, `propagated`, `unflushed`,
`confl_ref`, and `confl_type` when `cur_level = 0 ∧ unflushed ≠ 0 ∧ probing = 0`, otherwise
leaves the header unchanged. -/
public theorem searchRootFlushExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {loadUf : Bool} {ufReg hp : BitVec 64} {hMem : FullHdr} {S : Mem 64 → Prop}
    (hufReg : loadUf = false → ufReg = hMem.unflushed)
    (hm : (Eq (hMem.At hp) ⋆ S) m)
    (hk : ∀ (flushed : Bool) (hMem' : FullHdr) (m' : Mem 64),
      (flushed = true →
        hMem.cur_level = 0#64 ∧ hMem.unflushed ≠ 0#64 ∧ hMem.probing = 0#64 ∧
        hMem' = ((((hMem.set_trail_end 0#64).set_propagated 0#64).set_unflushed 0#64).set_confl_ref
          0xFFFFFFFF#64).set_confl_type 0#64) →
      (flushed = false →
        (hMem.cur_level ≠ 0#64 ∨ hMem.unflushed = 0#64 ∨ hMem.probing ≠ 0#64) ∧ hMem' = hMem) →
      (Eq (hMem'.At hp) ⋆ S) m' →
      Q (0#64, ()) m') :
    wp Γ Q X (searchRootFlushExpr loadUf ufReg hp) m := by
  let postPred (m' : Mem 64) : Prop :=
    ∃ (flushed : Bool) (hMem' : FullHdr),
      (flushed = true →
        hMem.cur_level = 0#64 ∧ hMem.unflushed ≠ 0#64 ∧ hMem.probing = 0#64 ∧
        hMem' = ((((hMem.set_trail_end 0#64).set_propagated 0#64).set_unflushed 0#64).set_confl_ref
          0xFFFFFFFF#64).set_confl_type 0#64) ∧
      (flushed = false →
        (hMem.cur_level ≠ 0#64 ∨ hMem.unflushed = 0#64 ∨ hMem.probing ≠ 0#64) ∧ hMem' = hMem) ∧
      (Eq (hMem'.At hp) ⋆ S) m'
  cases loadUf with
  | true =>
    dsimp only [searchRootFlushExpr]
    simp only [↓reduceIte]
    refine wp_join0 postPred ?_ ?_
    · intro J m' ⟨flushed, hMem', ht, hf, hm'⟩
      rw [Blocks.get_here, wp_ret]
      exact hk flushed hMem' m' ht hf hm'
    · intro J hJ
      dsimp only [outerLd, outerCmp64, outerSt, cLet, cLd, cSt]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hcl : hMem.cur_level = 0#64 := by assumption
            have huf : hMem.unflushed ≠ 0#64 := by bv_omega
            have hpr : hMem.probing = 0#64 := by assumption
            exact ⟨true, _, fun _ => ⟨hcl, huf, hpr, rfl⟩,
              fun h => absurd h (by decide), by framecalc⟩
        · ftactic =>
            have hpr : hMem.probing ≠ 0#64 := by assumption
            exact ⟨false, hMem, fun h => absurd h (by decide),
              fun _ => ⟨Or.inr (Or.inr hpr), rfl⟩, by framecalc⟩
        · ftactic =>
            have huf : hMem.unflushed = 0#64 := by bv_omega
            exact ⟨false, hMem, fun h => absurd h (by decide),
              fun _ => ⟨Or.inr (Or.inl huf), rfl⟩, by framecalc⟩
        · ftactic =>
            have hcl : hMem.cur_level ≠ 0#64 := by assumption
            exact ⟨false, hMem, fun h => absurd h (by decide),
              fun _ => ⟨Or.inl hcl, rfl⟩, by framecalc⟩
  | false =>
    have huf_eq : ufReg = hMem.unflushed := hufReg rfl
    dsimp only [searchRootFlushExpr]
    simp only [Bool.false_eq_true, ↓reduceIte, huf_eq]
    refine wp_join0 postPred ?_ ?_
    · intro J m' ⟨flushed, hMem', ht, hf, hm'⟩
      rw [Blocks.get_here, wp_ret]
      exact hk flushed hMem' m' ht hf hm'
    · intro J hJ
      dsimp only [outerLd, outerCmp64, outerSt, cLet, cLd, cSt]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hcl : hMem.cur_level = 0#64 := by assumption
            have huf : hMem.unflushed ≠ 0#64 := by bv_omega
            have hpr : hMem.probing = 0#64 := by assumption
            exact ⟨true, _, fun _ => ⟨hcl, huf, hpr, rfl⟩,
              fun h => absurd h (by decide), by framecalc⟩
        · ftactic =>
            have hpr : hMem.probing ≠ 0#64 := by assumption
            exact ⟨false, hMem, fun h => absurd h (by decide),
              fun _ => ⟨Or.inr (Or.inr hpr), rfl⟩, by framecalc⟩
        · ftactic =>
            have huf : hMem.unflushed = 0#64 := by bv_omega
            exact ⟨false, hMem, fun h => absurd h (by decide),
              fun _ => ⟨Or.inr (Or.inl huf), rfl⟩, by framecalc⟩
        · ftactic =>
            have hcl : hMem.cur_level ≠ 0#64 := by assumption
            exact ⟨false, hMem, fun h => absurd h (by decide),
              fun _ => ⟨Or.inl hcl, rfl⟩, by framecalc⟩

/-- Updating `glue_used` in `ArrVals` preserves `CoreWitnessInv`. -/
public theorem coreWitnessInv_set_glue_used {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) (gu : List (BitVec 32)) :
    CoreWitnessInv F0 F_cur h (vs.set .glue_used gu) :=
  ⟨hw.ext_sound, hw.inconsistent_sound, hw.arena, hw.watches, hw.cur_level_le, hw.trail_lits_lt,
    hw.trail_vars_nodup, hw.vals_domain, hw.vals_neg_iff, hw.trail_vals_true,
    hw.vals_pos_on_trail, hw.vals_lvl_le, hw.dec_earliest, hw.levels_inhabited,
    hw.vals_level0_sound, hw.trail_pos_inv, hw.vals_level0_rsn_none, hw.frame_trail_lt,
    hw.frame_trail_mono, hw.frame_trail_before_lt, hw.reason_inv, hw.reason_lit_mem, hw.srch_ok⟩

/-- WP proof for `searchBreakExtDecrExpr`: decrements `glue_used[56..57]` when `cf' = 1` and
`h->probing = 0`, keeping `glue_used[23]` and all other arrays in `propSearchArrs` unchanged. -/
public theorem searchBreakExtDecrExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hp cf' : BitVec 64} {hMem hArr : FullHdr} {vs : ArrVals}
    {kAfter : Expr Val Cont [i64]} {R : Mem 64 → Prop}
    (hExtGet : Γ.Has "kissat_ext_get64" extGet64Spec)
    (hExtSet : Γ.Has "kissat_ext_set64" extSet64Spec)
    (hcfg : hArr.CfgEq hMem) (hgu_len : vs.glue_used.length = 64)
    (hm : (Eq (hMem.At hp) ⋆ ArrSet hArr propSearchArrs vs ⋆ R) m)
    (hk : ∀ (gu' : List (BitVec 32)) (m' : Mem 64),
      gu'.length = 64 → gu'[23]? = vs.glue_used[23]? →
      (Eq (hMem.At hp) ⋆ ArrSet hArr propSearchArrs (vs.set .glue_used gu') ⋆ R) m' →
      wp Γ Q X kAfter m') :
    wp Γ Q X (searchBreakExtDecrExpr hp cf' kAfter) m := by
  dsimp only [searchBreakExtDecrExpr]
  refine wp_join0 (fun m' =>
    ∃ (gu' : List (BitVec 32)),
      gu'.length = 64 ∧ gu'[23]? = vs.glue_used[23]? ∧
      (Eq (hMem.At hp) ⋆ ArrSet hArr propSearchArrs (vs.set .glue_used gu') ⋆ R) m') ?_ ?_
  · intro J m' ⟨gu', hlen', h23', hm'⟩
    rw [Blocks.get_here]
    exact hk gu' m' hlen' h23' hm'
  · intro J hJ
    dsimp only [outerLd, outerCmp64, cLet, cLd]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hcarve := ArrSet.congr_hdr hcfg (as := propSearchArrs) (vs := vs)
          have hsub : ([.glue_used] : List ArrayFieldTag) ⊆ propSearchArrs := by decide
          have hnd1 : ([.glue_used] : List ArrayFieldTag).Nodup := by decide
          have hm1 : (Eq (hMem.At hp) ⋆ ArrSet hMem propSearchArrs vs ⋆ R) m := by
            rw [← hcarve]; framecalc
          rw [ArrSet.carve [.glue_used] hsub propSearchArrs_nodup hnd1,
            ArrSet.cons, ArrSet.nil, sep_emp] at hm1
          simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy,
            ArrVals.get] at hm1
          c0_hcall hExtGet
          refine ⟨hMem, vs.glue_used, _, hgu_len, by framecalc using hm1, ?_⟩
          refine wp_join0 (fun m2 =>
            ∃ (gu' : List (BitVec 32)),
              gu'.length = 64 ∧ gu'[23]? = vs.glue_used[23]? ∧
              (Eq (hMem.At hp) ⋆ array (t := i32) hMem.glue_used gu' ⋆
                ArrSet hMem (propSearchArrs.filter (· ∉ [.glue_used])) vs ⋆ R) m2) ?_ ?_
          · intro J2 m2 ⟨gu', hlen', h23', hm2'⟩
            rw [Blocks.get_here, wp_jump]
            let vs' := vs.set .glue_used gu'
            have hrem := ArrSet.congr_vals (h := hMem)
              (as := propSearchArrs.filter (· ∉ [.glue_used])) fun a ha => by
                have hne : a ≠ .glue_used := fun heq => by
                  have hf := of_decide_eq_true (List.mem_filter.mp ha).2
                  subst heq; exact hf (by simp)
                exact ArrVals.get_set_ne vs hne gu'
            have hm2'' : (Eq (hMem.At hp) ⋆ ArrSet hArr propSearchArrs vs' ⋆ R) m2 := by
              have hcarve' := ArrSet.congr_hdr hcfg (as := propSearchArrs) (vs := vs')
              rw [hcarve', ArrSet.carve [.glue_used] hsub propSearchArrs_nodup hnd1,
                hrem, ArrSet.cons, ArrSet.nil, sep_emp]
              simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get]
              have hself : (vs.set .glue_used gu').glue_used = gu' :=
                ArrVals.get_set_self vs .glue_used gu'
              dsimp only [vs']
              rw [hself]
              framecalc using hm2'
            exact hJ _ ⟨gu', hlen', h23', hm2''⟩
          · intro J2 hJ2
            dsimp only [outerBin, cLet]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  c0_hcall hExtSet
                  refine ⟨hMem, vs.glue_used, _, hgu_len, by framecalc using hm1,
                    fun m2 hm2' => ?_⟩
                  dsimp only
                  rw [wp_jump]
                  have hlt56 : (56#64 : BitVec 64).toNat < 63 := by decide
                  simp only [hlt56, ↓reduceIte] at hm2'
                  let rrem1 := extGet64Val vs.glue_used (56#64).toNat - 1#64
                  let gu' := extSet64List vs.glue_used (56#64).toNat rrem1
                  have hlen' : gu'.length = 64 := by
                    dsimp only [gu', extSet64List]; simp [hgu_len]
                  have h23' : gu'[23]? = vs.glue_used[23]? := by
                    dsimp only [gu', extSet64List]
                    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
                  exact hJ2 _ ⟨gu', hlen', h23', by framecalc using hm2'⟩
              · ftactic =>
                  exact ⟨vs.glue_used, hgu_len, rfl, by framecalc using hm1⟩
      · ftactic =>
          have hself : vs.set .glue_used vs.glue_used = vs := by cases vs; rfl
          exact ⟨vs.glue_used, hgu_len, rfl, by rw [hself]; framecalc⟩
      · ftactic =>
          have hself : vs.set .glue_used vs.glue_used = vs := by cases vs; rfl
          exact ⟨vs.glue_used, hgu_len, rfl, by rw [hself]; framecalc⟩

/-- Finalize `ticksWrapExpr` + optional `searchRootFlushExpr` / `Expr.ret (retVal, ())` directly
into `SearchPropPost` for any of the three exit paths of `outerLoopBodyExpr`. -/
public theorem outerExitToPost_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ignoreVal : BitVec 64} {h0 hMemStored hPost : FullHdr} {ext : List (BitVec 64)}
    {vs0 vsPost : ArrVals} {hp ua uf wlen wu fuelOut teOut propOut oomOut retVal ticks :
      BitVec 64} {retArg : Arg Val i64} {doFlush : Bool} {R : Mem 64 → Prop}
    (hAddTicks : mode.dynProb = true → Γ.Has "kissat_add_ticks" addTicksSpec)
    (hm6 : M6Geom hp ext) (hdyn : mode.dynProb = false → h0.probing = 0#64)
    (hmode_cb : (!mode.dynProb) = true → (!mode.stopOnConfl) = false)
    (hdoFl : doFlush = (!mode.dynProb && decide (retVal = 0#64)))
    (hpres_mem : PropSearchHdrPres h0 hMemStored) (hpres_post : PropSearchHdrPres h0 hPost)
    (hMem_fields : hMemStored.unassigned = ua ∧ hMemStored.unflushed = uf ∧
      hMemStored.wlen = wlen ∧ hMemStored.wusable = wu ∧ hMemStored.fuel = fuelOut ∧
      hMemStored.confl_type = hPost.confl_type ∧ hMemStored.confl_ref = hPost.confl_ref ∧
      hMemStored.confl_lit0 = hPost.confl_lit0 ∧ hMemStored.confl_lit1 = hPost.confl_lit1 ∧
      hMemStored.oom = oomOut ∧ hMemStored.trail_end = teOut ∧
      hMemStored.propagated = propOut ∧ hMemStored.search_ticks = h0.search_ticks ∧
      hMemStored.probing = h0.probing)
    (hPost_fields : hPost.wlen = wlen ∧ hPost.wusable = wu ∧
      hPost.trail_end = teOut ∧ hPost.dense_mode = 0#64 ∧
      hPost.inconsistent = h0.inconsistent ∧ hPost.cur_level = h0.cur_level ∧
      hPost.cur_vars = h0.cur_vars ∧ hPost.max_vars = h0.max_vars ∧
      hPost.arena_len = h0.arena_len)
    (hbounds_post : PropSearchHdrBounds hPost) (hlens_post : ArrLensOk hPost propSearchArrs vsPost)
    (hunown : ∀ a, a ∉ propSearchArrs → vsPost.get a = vs0.get a)
    (hgu23 : vsPost.glue_used[23]? = vs0.glue_used[23]?)
    (hnw : CoreWitnessInv F0 F_cur (emptyWatchHdr hPost) (emptyWatchArrs hPost vsPost))
    (hwat : WatchesInv F_cur hPost.cur_vars.toNat hPost.arena_len.toNat hPost.wlen.toNat
      vsPost.arena vsPost.watch_vec vsPost.watch_stk)
    (hlar : ∀ l < 2 * hPost.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs vsPost.arena hPost.arena_len.toNat) vsPost.arena
        oomOut hPost.cur_vars.toNat l
        (arenaWatchLargePairs vsPost.watch_stk (watchOff vsPost.watch_vec l)
          (watchSize vsPost.watch_vec l)))
    (hnodup : ArenaVarsNodup hPost.arena_len.toNat vsPost.arena)
    (hperm : ArenaPermEq h0.arena_len.toNat vs0.arena vsPost.arena)
    (hvals_pres : ∀ l < 2 * h0.cur_vars.toNat,
      vs0.values[l]?.getD 0#8 ≠ 0#8 → vsPost.values[l]? = vs0.values[l]?)
    (hlvl_pres : ∀ l < 2 * h0.cur_vars.toNat,
      vs0.values[l]?.getD 0#8 ≠ 0#8 → vsPost.level[l / 2]? = vs0.level[l / 2]?)
    (htext : PropTrailExt h0 hPost vs0 vsPost) (hrpres : PropTrailRsnsPres h0 vs0 vsPost)
    (hnl : PropNoLarge h0 vs0 → PropNoLarge hPost vsPost)
    (hdel0 : h0.delayed_cap = 0#64 → vsPost.delayed = vs0.delayed)
    (hprop_le_te : propOut.toNat ≤ teOut.toNat)
    (hprop_lt_entry : h0.propagated.toNat < h0.trail_end.toNat)
    (hfuel_le : fuelOut.toNat ≤ h0.fuel.toNat)
    (hret_cases : if (!mode.stopOnConfl) = true then retVal = 0#64 ∨ retVal = 2#64
      else retVal = 0#64 ∨ retVal = 1#64 ∨ retVal = 2#64)
    (hconfl_beyond : (!mode.stopOnConfl) = true →
      hPost.confl_type = h0.confl_type ∧ hPost.confl_ref = h0.confl_ref ∧
      hPost.confl_lit0 = h0.confl_lit0 ∧ hPost.confl_lit1 = h0.confl_lit1)
    (hon_0 : retVal = 0#64 → propOut = teOut ∧
      ((!mode.stopOnConfl) = false → hPost.confl_type = h0.confl_type) ∧
      (h0.oom = 0#64 → oomOut = 0#64) ∧
      (h0.propagated.toNat < h0.trail_end.toNat → fuelOut.toNat < h0.fuel.toNat))
    (hon_1 : (!mode.stopOnConfl) = false → retVal = 1#64 →
      fuelOut.toNat < h0.fuel.toNat ∧ oomOut = 0#64 ∧
      PropConflictOkW F_cur hPost vsPost ∧
      (hPost.confl_type = 2#64 → hPost.confl_ref ≠ ignoreVal))
    (hon_2 : retVal = 2#64 → oomOut ≠ 0#64 ∨ fuelOut = 0#64)
    (hret_val : retArg.val = retVal)
    (hm : (Eq (hMemStored.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet hPost propSearchArrs vsPost ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      SearchPropPost (!mode.dynProb) (!mode.stopOnConfl) ignoreVal F0 F_cur hp h0 h' ext ext'
        vs0 vs' r →
      (PropSearchM6Mem hp h' ext' vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (ticksWrapExpr mode.dynProb hp ticks
      (if doFlush then searchRootFlushExpr false uf hp else Expr.ret (retArg, ()))) m := by
  refine ticksWrapExpr_wp hAddTicks hm6 hpres_mem hdyn hMem_fields.2.2.2.2.2.2.2.2.2.2.2.2.2
    hMem_fields.2.2.2.2.2.2.2.2.2.2.2.2.1 (by framecalc) ?_
  intro ext' m' hm6' hext' hm'
  let stFin := if h0.probing = 0#64 then h0.search_ticks + ticks else h0.search_ticks
  let hMemFin := hMemStored.set_search_ticks stFin
  let hFin := propSearchHdr hPost ua uf wlen wu fuelOut hPost.confl_type hPost.confl_ref
    hPost.confl_lit0 hPost.confl_lit1 oomOut teOut propOut stFin
    hMemStored.q_search_idx hMemStored.q_search_stamp hMemStored.q_first hMemStored.q_last
    hMemStored.heap_len
  have hpres_memFin : PropSearchHdrPres h0 hMemFin :=
    hpres_mem.trans (propSearchHdrPres_set_search_ticks hMemStored stFin)
  have hpres_fin : PropSearchHdrPres h0 hFin :=
    propSearchHdrPres_to_propSearchHdr hpres_post ua uf wlen wu fuelOut hPost.confl_type
      hPost.confl_ref hPost.confl_lit0 hPost.confl_lit1 oomOut teOut propOut stFin
      hMemStored.q_search_idx hMemStored.q_search_stamp hMemStored.q_first hMemStored.q_last
      hMemStored.heap_len
  have hEqFin : hMemFin = hFin := by
    apply hdr_eq_of_propSearchHdrPres hpres_memFin hpres_fin
    · exact hMem_fields.1
    · exact hMem_fields.2.1
    · exact hMem_fields.2.2.1
    · exact hMem_fields.2.2.2.1
    · exact hMem_fields.2.2.2.2.1
    · exact hMem_fields.2.2.2.2.2.1
    · exact hMem_fields.2.2.2.2.2.2.1
    · exact hMem_fields.2.2.2.2.2.2.2.1
    · exact hMem_fields.2.2.2.2.2.2.2.2.1
    · exact hMem_fields.2.2.2.2.2.2.2.2.2.1
    · exact hMem_fields.2.2.2.2.2.2.2.2.2.2.1
    · exact hMem_fields.2.2.2.2.2.2.2.2.2.2.2.1
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have hfin_eq_common : hFin.wlen = wlen ∧ hFin.wusable = wu ∧ hFin.fuel = fuelOut ∧
      hFin.confl_type = hPost.confl_type ∧ hFin.confl_ref = hPost.confl_ref ∧
      hFin.confl_lit0 = hPost.confl_lit0 ∧ hFin.confl_lit1 = hPost.confl_lit1 ∧
      hFin.oom = oomOut ∧ hFin.trail_end = teOut ∧ hFin.propagated = propOut ∧
      hFin.cur_vars = hPost.cur_vars ∧ hFin.max_vars = hPost.max_vars ∧
      hFin.arena_len = hPost.arena_len ∧ hFin.cur_level = hPost.cur_level ∧
      hFin.dense_mode = 0#64 ∧ hFin.inconsistent = h0.inconsistent := by
    dsimp only [hFin]
    refine ⟨by cases hPost; rfl, by cases hPost; rfl, by cases hPost; rfl, by cases hPost; rfl,
      by cases hPost; rfl, by cases hPost; rfl, by cases hPost; rfl, by cases hPost; rfl,
      by cases hPost; rfl, by cases hPost; rfl, by cases hPost; rfl, by cases hPost; rfl,
      by cases hPost; rfl, by cases hPost; rfl, ?_, ?_⟩
    · have hdm : hPost.dense_mode = 0#64 := hPost_fields.2.2.2.1
      rw [← hdm]; cases hPost; rfl
    · have hinc : hPost.inconsistent = h0.inconsistent := hPost_fields.2.2.2.2.1
      rw [← hinc]; cases hPost; rfl
  have hbFin : PropSearchHdrBounds hFin :=
    propSearchHdrBounds_propSearchHdr hbounds_post ua uf wlen wu fuelOut hPost.confl_type
      hPost.confl_ref hPost.confl_lit0 hPost.confl_lit1 oomOut teOut propOut stFin
      hMemStored.q_search_idx hMemStored.q_search_stamp hMemStored.q_first hMemStored.q_last
      hMemStored.heap_len
      (by rw [← hPost_fields.1]; exact hbounds_post.dense.wlen_le)
      (by rw [← hPost_fields.2.2.1]; exact hbounds_post.dense.trail_end_le)
      hprop_le_te
  have hlFin : ArrLensOk hFin propSearchArrs vsPost :=
    arrLensOk_of_propSearchHdr hlens_post ua uf wlen wu fuelOut hPost.confl_type
      hPost.confl_ref hPost.confl_lit0 hPost.confl_lit1 oomOut teOut propOut stFin
      hMemStored.q_search_idx hMemStored.q_search_stamp hMemStored.q_first hMemStored.q_last
      hMemStored.heap_len
  have hcoreFin : CoreWitnessInv F0 F_cur hFin vsPost := by
    refine coreWitnessInv_of_nw_watches_propHdr hnw hPost_fields.2.2.2.1
      hfin_eq_common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hfin_eq_common.2.2.2.2.2.2.2.2.2.2.1
      hfin_eq_common.2.2.2.2.2.2.2.2.2.2.2.1
      (by dsimp only [hFin]; cases hPost; rfl)
      hfin_eq_common.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by dsimp only [hFin]; cases hPost; rfl) hfin_eq_common.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (hfin_eq_common.2.2.2.2.2.2.2.2.1.trans hPost_fields.2.2.1.symm) ?_
    rw [hfin_eq_common.2.2.2.2.2.2.2.2.2.2.1, hfin_eq_common.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hfin_eq_common.1, ← hPost_fields.1]
    exact hwat
  have hdwFin : DenseWatchLargeOk hFin vsPost := fun _ l hl => by
    rw [hfin_eq_common.2.2.2.2.2.2.2.2.2.2.1] at hl
    rw [hfin_eq_common.2.2.2.2.2.2.2.2.2.2.1, hfin_eq_common.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hfin_eq_common.2.2.2.2.2.2.2.1]
    exact hlar l hl
  have hnodupFin : ArenaVarsNodup hFin.arena_len.toNat vsPost.arena := by
    rw [hfin_eq_common.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hnodup
  have htextFin : PropTrailExt h0 hFin vs0 vsPost := by
    refine ⟨Nat.le_trans htext.trail_end_ge
        (Nat.le_of_eq (by rw [hfin_eq_common.2.2.2.2.2.2.2.2.1, hPost_fields.2.2.1])),
      htext.trail_pres, htext.values_pres, htext.level_pres, htext.trail_pos_pres⟩
  have hnlFin : PropNoLarge h0 vs0 → PropNoLarge hFin vsPost := fun hnol l hl => by
    rw [hfin_eq_common.2.2.2.2.2.2.2.2.2.2.1] at hl
    exact hnl hnol l hl
  have hcarve := ArrSet.congr_hdr (h := hPost) (h' := hFin) (by cases hPost; rfl)
    (as := propSearchArrs) (vs := vsPost)
  have hmFin : (Eq (hFin.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
      ArrSet hFin propSearchArrs vsPost ⋆ R) m' := by
    rw [← hcarve, ← hEqFin]
    framecalc
  cases hfl_case : doFlush with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hm_pack : (PropSearchM6Mem hp hFin ext' vsPost ⋆ R) m' := by
      dsimp only [PropSearchM6Mem]; framecalc using hmFin
    rw [wp_ret]
    dsimp only [vals]
    rw [hret_val]
    exact hQ retVal hFin ext' vsPost m'
      { m6 := hm6'
        ext_step := hext'
        hdr := hpres_fin
        bounds := hbFin
        lens := hlFin
        unowned := hunown
        glue_used_23_eq := hgu23
        core := hcoreFin
        watch_ok := hdwFin
        nodup := hnodupFin
        arena_perm := hperm
        values_pres := hvals_pres
        level_pres_vals := hlvl_pres
        trail_ext := fun _ => htextFin
        rsns_pres := fun _ => hrpres
        delayed_zero := hdel0
        fuel_le := by rw [hfin_eq_common.2.2.1]; exact hfuel_le
        ret_cases := hret_cases
        confl_beyond := hconfl_beyond
        on_0 := fun hr => by
          have hnd_false : (!mode.dynProb) = false := by
            simp only [hr, decide_true, Bool.and_true] at hdoFl
            exact (hfl_case.symm.trans hdoFl).symm
          obtain ⟨hp_te, hc_f, ho_f, hf_lt⟩ := hon_0 hr
          rw [hfin_eq_common.2.2.2.2.2.2.2.2.2.1, hfin_eq_common.2.2.2.2.2.2.2.2.1, hp_te,
            hfin_eq_common.2.2.2.1, hfin_eq_common.2.2.2.2.2.2.2.1, hfin_eq_common.2.2.1]
          refine ⟨rfl, fun hnb => ⟨fun hcond => absurd hcond.1 (by simp [hnd_false]),
            fun _ => hc_f hnb⟩, ho_f, hf_lt⟩
        on_1 := fun hb hr => by
          obtain ⟨hf_lt, ho_z, hcok, hign⟩ := hon_1 hb hr
          refine ⟨by rw [hfin_eq_common.2.2.1]; exact hf_lt,
            by rw [hfin_eq_common.2.2.2.2.2.2.2.1]; exact ho_z, ?_, ?_, htextFin, hrpres⟩
          · exact propConflictOkW_congr_hdr hcok hfin_eq_common.2.2.2.2.2.2.2.2.2.2.1
              hfin_eq_common.2.2.2.2.2.2.2.2.2.2.2.2.1 hfin_eq_common.2.2.2.1
              hfin_eq_common.2.2.2.2.1 hfin_eq_common.2.2.2.2.2.1 hfin_eq_common.2.2.2.2.2.2.1
          · rw [hfin_eq_common.2.2.2.1, hfin_eq_common.2.2.2.2.1]; exact hign
        on_2 := fun hr => by
          rw [hfin_eq_common.2.2.2.2.2.2.2.1, hfin_eq_common.2.2.1]; exact hon_2 hr
        noop := fun heq _ =>
          absurd (congrArg BitVec.toNat heq) (Nat.ne_of_lt hprop_lt_entry)
        noop_flush := fun _ _ _ heq _ =>
          absurd (congrArg BitVec.toNat heq) (Nat.ne_of_lt hprop_lt_entry)
        no_large_pres := hnlFin
        on_2_trail := fun _ => ⟨htextFin, hrpres⟩ } hm_pack
  | true =>
    simp only [↓reduceIte]
    have hndp : (!mode.dynProb) = true := by
      have hh := hdoFl.symm.trans hfl_case
      exact (Bool.and_eq_true _ _ |>.mp hh).1
    have hret0 : retVal = 0#64 := by
      have hh := hdoFl.symm.trans hfl_case
      exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hh).2
    refine searchRootFlushExpr_wp (hMem := hFin)
      (hufReg := fun _ => by dsimp only [hFin]; cases hPost; rfl)
      (S := array64 (hp - 2304#64) ext' ⋆ ArrSet hFin propSearchArrs vsPost ⋆ R)
      (by framecalc using hmFin) ?_
    intro flushed hFin' m'' hflT hflF hm''
    cases flushed with
    | false =>
      obtain ⟨hneg, rfl⟩ := hflF rfl
      have hm_pack : (PropSearchM6Mem hp hFin ext' vsPost ⋆ R) m'' := by
        dsimp only [PropSearchM6Mem]; framecalc using hm''
      exact hQ 0#64 hFin ext' vsPost m''
        { m6 := hm6'
          ext_step := hext'
          hdr := hpres_fin
          bounds := hbFin
          lens := hlFin
          unowned := hunown
          glue_used_23_eq := hgu23
          core := hcoreFin
          watch_ok := hdwFin
          nodup := hnodupFin
          arena_perm := hperm
          values_pres := hvals_pres
          level_pres_vals := hlvl_pres
          trail_ext := fun _ => htextFin
          rsns_pres := fun _ => hrpres
          delayed_zero := hdel0
          fuel_le := by rw [hfin_eq_common.2.2.1]; exact hfuel_le
          ret_cases := by rw [hret0] at hret_cases; exact hret_cases
          confl_beyond := hconfl_beyond
          on_0 := fun _ => by
            obtain ⟨hp_te, hc_f, ho_f, hf_lt⟩ := hon_0 hret0
            rw [hfin_eq_common.2.2.2.2.2.2.2.2.2.1, hfin_eq_common.2.2.2.2.2.2.2.2.1, hp_te,
              hfin_eq_common.2.2.2.1, hfin_eq_common.2.2.2.2.2.2.2.1, hfin_eq_common.2.2.1]
            refine ⟨rfl, fun hnb => ⟨fun hcond => ?_, fun _ => hc_f hnb⟩, ho_f, hf_lt⟩
            have huf0 : hFin.unflushed = 0#64 := by
              rcases hneg with hc | hu | hp_ne
              · exact absurd (by rw [hfin_eq_common.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hPost_fields.2.2.2.2.2.1]; exact hcond.2.1) hc
              · exact hu
              · have hp_fin : hFin.probing = h0.probing := by
                  dsimp only [hFin]; rw [hpres_post.exact_eq]; cases h0; rfl
                exact absurd (hp_fin.trans hcond.2.2) hp_ne
            exact ⟨huf0, Or.inr ⟨hc_f hnb, htextFin, hrpres⟩⟩
          on_1 := fun _ hr => absurd hr (by decide)
          on_2 := fun hr => absurd hr (by decide)
          noop := fun heq _ =>
            absurd (congrArg BitVec.toNat heq) (Nat.ne_of_lt hprop_lt_entry)
          noop_flush := fun _ _ _ heq _ =>
            absurd (congrArg BitVec.toNat heq) (Nat.ne_of_lt hprop_lt_entry)
          no_large_pres := hnlFin
          on_2_trail := fun hr => absurd hr (by decide) } hm_pack
    | true =>
      obtain ⟨hcl_fin, huf_fin, hpr_fin, hFin'_eq⟩ := hflT rfl
      have hFin'_psh : hFin' = propSearchHdr hPost ua 0#64 wlen wu fuelOut 0#64 0xFFFFFFFF#64
          hPost.confl_lit0 hPost.confl_lit1 oomOut 0#64 0#64 stFin
          hMemStored.q_search_idx hMemStored.q_search_stamp hMemStored.q_first hMemStored.q_last
          hMemStored.heap_len := by
        rw [hFin'_eq]; cases hPost; rfl
      have hpres_fin' : PropSearchHdrPres h0 hFin' := by
        rw [hFin'_psh]
        exact propSearchHdrPres_to_propSearchHdr hpres_post ua 0#64 wlen wu fuelOut 0#64
          0xFFFFFFFF#64 hPost.confl_lit0 hPost.confl_lit1 oomOut 0#64 0#64 stFin
          hMemStored.q_search_idx hMemStored.q_search_stamp hMemStored.q_first hMemStored.q_last
          hMemStored.heap_len
      have hbFin' : PropSearchHdrBounds hFin' := by
        rw [hFin'_psh]
        exact propSearchHdrBounds_propSearchHdr hbounds_post ua 0#64 wlen wu fuelOut 0#64
          0xFFFFFFFF#64 hPost.confl_lit0 hPost.confl_lit1 oomOut 0#64 0#64 stFin
          hMemStored.q_search_idx hMemStored.q_search_stamp hMemStored.q_first hMemStored.q_last
          hMemStored.heap_len
          (by rw [← hPost_fields.1]; exact hbounds_post.dense.wlen_le)
          (Nat.zero_le _) (Nat.le_refl _)
      have hlFin' : ArrLensOk hFin' propSearchArrs vsPost := by
        rw [hFin'_psh]
        exact arrLensOk_of_propSearchHdr hlens_post ua 0#64 wlen wu fuelOut 0#64 0xFFFFFFFF#64
          hPost.confl_lit0 hPost.confl_lit1 oomOut 0#64 0#64 stFin
          hMemStored.q_search_idx hMemStored.q_search_stamp hMemStored.q_first hMemStored.q_last
          hMemStored.heap_len
      have hcoreFin' : CoreWitnessInv F0 F_cur hFin' vsPost := by
        rw [hFin'_eq]; exact coreWitnessInv_flush_trail_zero hcoreFin hcl_fin
      have hdwFin' : DenseWatchLargeOk hFin' vsPost := fun _ l hl => by
        rw [hFin'_eq] at hl ⊢
        have hcv_eq : (((((hFin.set_trail_end 0#64).set_propagated 0#64).set_unflushed
            0#64).set_confl_ref 0xFFFFFFFF#64).set_confl_type 0#64).cur_vars =
            hFin.cur_vars := by cases hFin; rfl
        have hal_eq : (((((hFin.set_trail_end 0#64).set_propagated 0#64).set_unflushed
            0#64).set_confl_ref 0xFFFFFFFF#64).set_confl_type 0#64).arena_len =
            hFin.arena_len := by cases hFin; rfl
        have hoom_eq : (((((hFin.set_trail_end 0#64).set_propagated 0#64).set_unflushed
            0#64).set_confl_ref 0xFFFFFFFF#64).set_confl_type 0#64).oom =
            hFin.oom := by cases hFin; rfl
        rw [hcv_eq] at hl
        rw [hcv_eq, hal_eq, hoom_eq]
        exact hdwFin hfin_eq_common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l hl
      have hnodupFin' : ArenaVarsNodup hFin'.arena_len.toNat vsPost.arena := by
        rw [hFin'_eq]
        exact hnodupFin
      have hcarve' := ArrSet.congr_hdr (h := hFin) (h' := hFin')
        (by rw [hFin'_eq]; cases hFin; rfl) (as := propSearchArrs) (vs := vsPost)
      have hm_pack : (PropSearchM6Mem hp hFin' ext' vsPost ⋆ R) m'' := by
        dsimp only [PropSearchM6Mem]; rw [← hcarve']; framecalc using hm''
      have hcl0 : h0.cur_level = 0#64 := by
        rw [← hPost_fields.2.2.2.2.2.1, ← hfin_eq_common.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hcl_fin
      have hpr0 : h0.probing = 0#64 := by
        have hp_fin : hFin.probing = h0.probing := by rw [hpres_fin.exact_eq]; cases h0; rfl
        rwa [← hp_fin]
      exact hQ 0#64 hFin' ext' vsPost m''
        { m6 := hm6'
          ext_step := hext'
          hdr := hpres_fin'
          bounds := hbFin'
          lens := hlFin'
          unowned := hunown
          glue_used_23_eq := hgu23
          core := hcoreFin'
          watch_ok := hdwFin'
          nodup := hnodupFin'
          arena_perm := hperm
          values_pres := hvals_pres
          level_pres_vals := hlvl_pres
          trail_ext := fun hcond => by
            rcases hcond with h1 | h2 | h3
            · exact absurd hndp (by simp [h1])
            · exact absurd hcl0 h2
            · exact absurd hpr0 h3
          rsns_pres := fun hcond => by
            rcases hcond with h1 | h2 | h3
            · exact absurd hndp (by simp [h1])
            · exact absurd hcl0 h2
            · exact absurd hpr0 h3
          delayed_zero := hdel0
          fuel_le := by rw [hFin'_psh]; exact hfuel_le
          ret_cases := by rw [hret0] at hret_cases; exact hret_cases
          confl_beyond := fun hbey => absurd hbey (by simp [hmode_cb hndp])
          on_0 := fun _ => by
            obtain ⟨_, _, ho_f, hf_lt⟩ := hon_0 hret0
            rw [hFin'_psh]
            refine ⟨rfl, fun _ => ⟨fun _ => ⟨rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩,
              fun hnot => absurd ⟨hndp, hcl0, hpr0⟩ hnot⟩, ho_f, hf_lt⟩
          on_1 := fun _ hr => absurd hr (by decide)
          on_2 := fun hr => absurd hr (by decide)
          noop := fun heq _ =>
            absurd (congrArg BitVec.toNat heq) (Nat.ne_of_lt hprop_lt_entry)
          noop_flush := fun _ _ _ heq _ =>
            absurd (congrArg BitVec.toNat heq) (Nat.ne_of_lt hprop_lt_entry)
          no_large_pres := fun hnol l hl => by
            rw [hFin'_eq] at hl
            exact hnlFin hnol l hl
          on_2_trail := fun hr => absurd hr (by decide) } hm_pack

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
