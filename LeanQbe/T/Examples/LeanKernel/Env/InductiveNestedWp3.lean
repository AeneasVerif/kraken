/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Wave 4e Phase 2 `Env/InductiveNested` 25/25 `ModuleOkRoInd` Closure (`Env/InductiveNestedWp3`)

Architecture-isolated (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0`
`sorry`) FrameCalc V2.10 WP proofs closing the remaining `8` uncertified `Env/InductiveNested`
`c0++1` functions (bringing coverage to `25/25` = `100%`) and composing the closed `25/25`
`ModuleOkRoInd` certificate over `lkIndNested_fns`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp3

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open scoped LeanQbe.T.FC

-- Architecture & Accel isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Env.InductiveNestedWp3 leaked forbidden imports: {bad.toList}"

local macro "pure_ops" : tactic =>
  `(tactic| repeat first
      | apply wp_add64 | apply wp_sub64 | apply wp_mul64
      | apply wp_shl64_1 | apply wp_shl64_4 | apply wp_shl64
      | apply wp_shl32 | apply wp_or32 | apply wp_trunc64_32)

local macro "cstep1" hsub:ident hs:ident v:ident : tactic =>
  `(tactic| (pure_ops; refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$v, ⟨⟩⟩ _ $hs))

local macro "cstep0" hsub:ident hs:ident : tactic =>
  `(tactic| ((repeat apply wp_add64); refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨⟩ _ $hs))

local macro "cdec" hsub:ident hs:ident : tactic =>
  `(tactic| (apply wp_cDec $hsub; exact $hs; clear $hs; rintro _ _ $hs))

local macro "cdec_many" hsub:ident hs:ident : tactic =>
  `(tactic| ((try dsimp +zetaDelta only [cDecMany] at $hs:ident); repeat cdec $hsub $hs))

local macro "cstepE" hsub:ident hs:ident ok:ident v:ident err:ident : tactic =>
  `(tactic| ((repeat apply wp_add64); refine wp_cCall $hsub $hs ?_
             clear $hs; rintro ⟨$ok, $v, $err, ⟨⟩⟩ _ $hs))

local macro "cstepOE" hsub:ident hs:ident ok:ident hv:ident v:ident err:ident : tactic =>
  `(tactic| ((repeat apply wp_add64); refine wp_cCall $hsub $hs ?_
             clear $hs; rintro ⟨$ok, $hv, $v, $err, ⟨⟩⟩ _ $hs))

local macro "cstepV" hsub:ident hs:ident ok:ident err:ident : tactic =>
  `(tactic| ((repeat apply wp_add64); refine wp_cCall $hsub $hs ?_
             clear $hs; rintro ⟨$ok, $err, ⟨⟩⟩ _ $hs))

local macro "cstepOpt" hsub:ident hs:ident hv:ident v:ident : tactic =>
  `(tactic| ((repeat apply wp_add64); refine wp_cCall $hsub $hs ?_
             clear $hs; rintro ⟨$hv, $v, ⟨⟩⟩ _ $hs))

local macro "mrd" hs:ident v:ident : tactic =>
  `(tactic| ((repeat first | apply wp_add64 | apply wp_mul64 | apply wp_shl64_4); first
      | (refine wp_mRd64 $hs (hk := ?_); clear $hs; intro $v $hs)
      | (refine wp_mRd32 $hs (hk := ?_); clear $hs; intro $v $hs)))

local macro "mwr" hs:ident : tactic =>
  `(tactic| ((repeat first | apply wp_add64 | apply wp_mul64 | apply wp_shl64_4); first
      | (refine wp_mWr64 $hs (hk := ?_); clear $hs; intro _ $hs)
      | (refine wp_mWr32 $hs (hk := ?_); clear $hs; intro _ $hs)))

local macro "err_dtor" : tactic =>
  `(tactic| (refine wp_jnz_f rfl ?_; apply wp_err_dtor; rotate_left; exact rfl; intro _))

local macro "ok_move" : tactic =>
  `(tactic| (refine wp_jnz_t rfl ?_; apply wp_move_ok; rotate_left; exact rfl; intro _))

/-! ## 1. Shared `replace_tpl_all(..., true)` CPS Combinator & Factored WP Lemmas -/

public section

/-- Optional `lk_rep_cache_insert` guarded by `sc ≠ 0#32`. -/
@[expose] def mRepCacheIns (Γc : Env) (rt cp node off res : BitVec 64) (sc : BitVec 32)
    (K : Mem 64 → Prop) (m : Mem 64) : Prop :=
  if sc ≠ 0#32 then
    cCall1 Γc "lk_rep_cache_insert" [i64, i64, i64, i32, i64] i64
      (rt, cp, node, off.setWidth 32, res, ()) (fun _ => K) m
  else K m

/-- `lk_is_likely_unshared(node)` guard returning `1#32` if shared else `0#32`. -/
@[expose] def mRepUnshared (Γc : Env) (node : BitVec 64)
    (K : BitVec 32 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall1 Γc "lk_is_likely_unshared" t1 i32 (node, ())
    (fun u => K (if u = 0#32 then 1#32 else 0#32)) m

/-- Error-unwind loop of `replace_tpl_all` releasing saved `c0`/`c1` children on the work stack. -/
@[expose] def mRepUnwind (Γc : Env) (rt stk : BitVec 64) (K : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, top, m => (0#64 : BitVec 64).ult top = false ∧ K m
  | n + 1, top, m =>
    (0#64 : BitVec 64).ult top = true ∧
    let top1 := top - 1#64
    let base := top1 * 5#64
    mRd64 (stk + (base + 2#64) * 8#64) (fun st m1 =>
      let k2 (m2 : Mem 64) : Prop :=
        if (2#64 : BitVec 64).ule st = true then
          mRd64 (stk + (base + 4#64) * 8#64) (fun c1 =>
            cDec Γc rt c1 (mRepUnwind Γc rt stk K n top1)) m2
        else mRepUnwind Γc rt stk K n top1 m2
      if (1#64 : BitVec 64).ule st = true then
        mRd64 (stk + (base + 3#64) * 8#64) (fun c0 => cDec Γc rt c0 k2) m1
      else k2 m1) m

/-- Post-update null check and optional cache insert in `replace_tpl_all` ascent. -/
@[expose] def mRepUpdTail (Γc : Env) (rt cp node noff val nn : BitVec 64) (sc err : BitVec 32)
    (K : BitVec 64 → BitVec 32 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  if nn = 0#64 then K val 1#32 m
  else mRepCacheIns Γc rt cp node noff nn sc (K nn err) m

/-- Iterative worklist loop of `replace_tpl_all(..., true)` parameterized by callback `mCb`. -/
@[expose] def mRepLoop (Γc : Env) (rt cp : BitVec 64)
    (mCb : BitVec 64 → (BitVec 64 → Mem 64 → Prop) → Mem 64 → Prop)
    (KOut : BitVec 64 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 →
      BitVec 64 → BitVec 32 → Mem 64 → Prop
  | 0, _, stk, top, _, _, up, val, err, m =>
    let kExit (m0 : Mem 64) : Prop :=
      let kFin (res : BitVec 64) (m1 : Mem 64) : Prop :=
        cFree Γc rt stk (cCall0 Γc "lk_rep_cache_destroy" t2 (rt, cp, ())
          (cFree Γc rt cp (KOut res))) m1
      if err ≠ 0#32 then ∃ fu : Nat, mRepUnwind Γc rt stk (kFin 0#64) fu top m0
      else kFin val m0
    if err = 0#32 then up ≠ 0#32 ∧ top = 0#64 ∧ kExit m else kExit m
  | n + 1, cap, stk, top, cur, off, up, val, err, m =>
    err = 0#32 ∧
    let kNext := mRepLoop Γc rt cp mCb KOut n
    if up = 0#32 then
      cCall1 Γc "lk_is_likely_unshared" t1 i32 (cur, ()) (fun u m1 =>
        let kLook (sc : BitVec 32) (hit : BitVec 64) (m2 : Mem 64) : Prop :=
          if hit ≠ 0#64 then cInc Γc hit (kNext cap stk top cur off 1#32 hit err) m2
          else
            mCb cur (fun r m3 =>
              if r = 2#64 then kNext cap stk top cur off up val 1#32 m3
              else if r ≠ 0#64 then
                mRepCacheIns Γc rt cp cur off r sc (kNext cap stk top cur off 1#32 r err) m3
              else
                cTag Γc cur (fun tag m4 =>
                  if tag.ule 4#32 = true ∨ tag = 9#32 then
                    cInc Γc cur (mRepCacheIns Γc rt cp cur off cur sc
                      (kNext cap stk top cur off 1#32 cur err)) m4
                  else
                    let kPush (cap' stk' : BitVec 64) (m5 : Mem 64) : Prop :=
                      let base := top * 5#64
                      mWr64 (stk' + base * 8#64) cur
                        (mWr64 (stk' + (base + 1#64) * 8#64) off
                        (mWr64 (stk' + (base + 2#64) * 8#64) 0#64
                        (mWr64 (stk' + (base + 3#64) * 8#64) 0#64
                        (mWr64 (stk' + (base + 4#64) * 8#64) 0#64 (fun m6 =>
                          let top' := top + 1#64
                          let idx : BitVec 32 :=
                            if tag = 5#32 then 0#32
                            else if tag = 6#32 ∨ tag = 7#32 ∨ tag = 8#32 ∨ tag = 10#32 then 1#32
                            else 2#32
                          cGet Γc cur idx (fun ch =>
                            kNext cap' stk' top' ch off up val err) m6))))) m5
                    if top = cap then
                      let ncap := cap <<< (1 : Nat)
                      if ncap.ule cap = true then kNext cap stk top cur off up val 1#32 m4
                      else if (0x1000000#64 : BitVec 64).ult ncap = true then
                        kNext cap stk top cur off up val 1#32 m4
                      else
                        cCall1 Γc "c0_mheap_realloc" t3 i64 (rt, stk, ncap * 40#64, ())
                          (fun ns m5 =>
                            if ns = 0#64 then kNext cap stk top cur off up val 1#32 m5
                            else kPush ncap ns m5) m4
                    else kPush cap stk m4) m3) m2
        if u = 0#32 then
          cCall1 Γc "lk_rep_cache_lookup" [i64, i64, i32] i64 (cp, cur, off.setWidth 32, ())
            (fun hit => kLook 1#32 hit) m1
        else kLook 0#32 0#64 m1) m
    else
      top ≠ 0#64 ∧
      let top1 := top - 1#64
      let base := top1 * 5#64
      mRd64 (stk + base * 8#64) (fun node =>
      mRd64 (stk + (base + 1#64) * 8#64) (fun noff =>
      mRd64 (stk + (base + 2#64) * 8#64) (fun st =>
      cTag Γc node (fun tag m1 =>
        if tag = 5#32 then
          if st = 0#64 then
            mWr64 (stk + (base + 2#64) * 8#64) 1#64 (mWr64 (stk + (base + 3#64) * 8#64) val
              (cGet Γc node 1#32 (fun c1 => kNext cap stk top c1 noff 0#32 0#64 err))) m1
          else
            mRd64 (stk + (base + 3#64) * 8#64) (fun c0 =>
            mRepUnshared Γc node (fun sc =>
            cCall1 Γc "lk_expr_update_app" t4 i64 (rt, node, c0, val, ()) (fun nn =>
            mRepUpdTail Γc rt cp node noff val nn sc err (fun v' e' =>
              kNext cap stk top1 cur off up v' e')))) m1
        else if tag = 6#32 ∨ tag = 7#32 then
          if st = 0#64 then
            mWr64 (stk + (base + 2#64) * 8#64) 1#64 (mWr64 (stk + (base + 3#64) * 8#64) val
              (cGet Γc node 2#32 (fun c2 =>
                kNext cap stk top c2 (noff + 1#64) 0#32 0#64 err))) m1
          else
            mRd64 (stk + (base + 3#64) * 8#64) (fun c0 =>
            mRepUnshared Γc node (fun sc =>
            let ufn := if tag = 6#32 then "lk_expr_update_lam" else "lk_expr_update_forall"
            cCall1 Γc ufn t4 i64 (rt, node, c0, val, ()) (fun nn =>
            mRepUpdTail Γc rt cp node noff val nn sc err (fun v' e' =>
              kNext cap stk top1 cur off up v' e')))) m1
        else if tag = 8#32 then
          if st = 0#64 then
            mWr64 (stk + (base + 2#64) * 8#64) 1#64 (mWr64 (stk + (base + 3#64) * 8#64) val
              (cGet Γc node 2#32 (fun c2 => kNext cap stk top c2 noff 0#32 0#64 err))) m1
          else if st = 1#64 then
            mWr64 (stk + (base + 2#64) * 8#64) 2#64 (mWr64 (stk + (base + 4#64) * 8#64) val
              (cGet Γc node 3#32 (fun c3 =>
                kNext cap stk top c3 (noff + 1#64) 0#32 0#64 err))) m1
          else
            mRd64 (stk + (base + 3#64) * 8#64) (fun c0 =>
            mRd64 (stk + (base + 4#64) * 8#64) (fun c1 =>
            mRepUnshared Γc node (fun sc =>
            cCall1 Γc "lk_expr_update_let" t5 i64 (rt, node, c0, c1, val, ()) (fun nn =>
            mRepUpdTail Γc rt cp node noff val nn sc err (fun v' e' =>
              kNext cap stk top1 cur off up v' e'))))) m1
        else
          mRepUnshared Γc node (fun sc =>
          let ufn := if tag = 10#32 then "lk_expr_update_mdata" else "lk_expr_update_proj"
          cCall1 Γc ufn t3 i64 (rt, node, val, ()) (fun nn =>
          mRepUpdTail Γc rt cp node noff val nn sc err (fun v' e' =>
            kNext cap stk top1 cur off up v' e'))) m1)))) m

/-- Full `replace_tpl_all(rt, e, ..., true)` CPS combinator. -/
@[expose] def mReplaceTplAll (Γc : Env) (rt e : BitVec 64)
    (mCb : BitVec 64 → (BitVec 64 → Mem 64 → Prop) → Mem 64 → Prop)
    (KOut : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cMalloc Γc rt 408#64 (fun cp m1 =>
    if cp = 0#64 then KOut 0#64 m1
    else
      cCall0 Γc "lk_rep_cache_init" t1 (cp, ()) (fun m2 =>
        cMalloc Γc rt (32#64 * 40#64) (fun stk m3 =>
          if stk = 0#64 then
            cCall0 Γc "lk_rep_cache_destroy" t2 (rt, cp, ()) (cFree Γc rt cp (KOut 0#64)) m3
          else ∃ fuel : Nat,
            mRepLoop Γc rt cp mCb KOut fuel 32#64 stk 0#64 e 0#64 0#32 0#64 0#32 m3) m2) m1) m

abbrev tRepSt : List Ty := [i64, i64, i64, i64, i64, i32, i64, i32]
abbrev tRepDn : List Ty := [i64, i64, i64, i64, i32, i64, i32]
abbrev tRepUp : List Ty := [i64, i64, i64, i32, i64, i32]

abbrev eRepCacheIns {rs : List Ty} (rt cp node off res : Arg Val i64) (sc : Arg Val i32)
    (blk : Tup Cont [[]] → Tup Val [] → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[]]) (fun J => .cons (blk J) .nil) fun J =>
    .let_ (Op.mk (.ne i32) (sc, .imm 0#32, ())) fun c0 =>
      .jnz (.var c0.1)
        (.let_ (Op.mk (.trunc 64 32) (off, ())) fun o32 =>
          .call "lk_rep_cache_insert" (as := [i64, i64, i64, i32, i64]) (bs := t1)
            (rt, cp, node, .var o32.1, res, ()) fun r =>
            .group (sig := [[]]) (fun _ => .cons (fun _ => .jump J.1 ()) .nil) fun J2 =>
              .let_ (Op.mk (.eq i64) (.var r.1, .imm 0#64, ())) fun c1 =>
                .jnz (.var c1.1) (.jump J2.1 ()) (.jump J2.1 ()))
        (.jump J.1 ())

abbrev eRepUnshared {rs : List Ty} (node : Arg Val i64)
    (blk : Tup Cont [[i32]] → Tup Val [i32] → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[i32]]) (fun J => .cons (blk J) .nil) fun J =>
    .jnz (.imm true)
      (.call "lk_is_likely_unshared" (as := t1) (bs := [i32]) (node, ()) fun u =>
        .let_ (Op.mk (.eq i32) (.var u.1, .imm 0#32, ())) fun c =>
          .jnz (.var c.1) (.jump J.1 (.imm 1#32, ())) (.jump J.1 (.imm 0#32, ())))
      (.jump J.1 (.imm 0#32, ()))

abbrev eRepUpdTail {rs : List Ty} (rt cp node noff val nn : Arg Val i64)
    (sc err : Arg Val i32)
    (blk : Tup Cont [[i64, i32]] → Tup Val [i64, i32] → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[i64, i32]]) (fun J => .cons (blk J) .nil) fun J =>
    .let_ (Op.mk (.eq i64) (nn, .imm 0#64, ())) fun c =>
      .jnz (.var c.1) (.jump J.1 (val, .imm 1#32, ()))
        (eRepCacheIns rt cp node noff nn sc fun _ _ => .jump J.1 (nn, err, ()))

abbrev eRepIgnDec {rs : List Ty} (rt obj : Arg Val i64)
    (blk : Tup Cont [[]] → Tup Val [] → Expr Val Cont rs) : Expr Val Cont rs :=
  .call "lk_dec" (as := t2) (bs := [i32]) (rt, obj, ()) fun rc =>
    .group (sig := [[]]) (fun J => .cons (blk J) .nil) fun J =>
      .let_ (Op.mk (.ne i32) (.var rc.1, .imm 0#32, ())) fun c =>
        .jnz (.var c.1) (.jump J.1 ()) (.jump J.1 ())

abbrev eRepUnwind {rs : List Ty} (rt stk top0 : Arg Val i64)
    (exitL : Cont [i64, i64]) : Expr Val Cont rs :=
  .group (sig := [t1])
    (fun L => .cons (fun p =>
      .let_ (Op.mk (.ugt i64) (.var p.1, .imm 0#64, ())) fun c =>
        .jnz (.var c.1)
          (.let_ (Op.mk (.sub i64) (.var p.1, .imm 1#64, ())) fun top1 =>
            .let_ (Op.mk (.mul i64) (.var top1.1, .imm 5#64, ())) fun bs =>
              .let_ (Op.mk (.add i64) (.var bs.1, .imm 2#64, ())) fun b2 =>
                .let_ (Op.mk (.mul i64) (.var b2.1, .imm 8#64, ())) fun o2 =>
                  .let_ (Op.mk (.add i64) (stk, .var o2.1, ())) fun p2 =>
                    .load i64 (.var p2.1) fun st =>
                      .group (sig := [[]])
                        (fun _ => .cons (fun _ =>
                          .group (sig := [[]])
                            (fun _ => .cons (fun _ => .jump L.1 (.var top1.1, ())) .nil)
                            fun J2 =>
                              .let_ (Op.mk (.uge i64) (.var st, .imm 2#64, ())) fun c2 =>
                                .jnz (.var c2.1)
                                  (.let_ (Op.mk (.add i64) (.var bs.1, .imm 4#64, ())) fun b4 =>
                                    .let_ (Op.mk (.mul i64) (.var b4.1, .imm 8#64, ())) fun o4 =>
                                      .let_ (Op.mk (.add i64) (stk, .var o4.1, ())) fun p4 =>
                                        .load i64 (.var p4.1) fun c1 =>
                                          eRepIgnDec rt (.var c1) fun _ _ => .jump J2.1 ())
                                  (.jump J2.1 ())) .nil)
                        fun J1 =>
                          .let_ (Op.mk (.uge i64) (.var st, .imm 1#64, ())) fun c1 =>
                            .jnz (.var c1.1)
                              (.let_ (Op.mk (.add i64) (.var bs.1, .imm 3#64, ())) fun b3 =>
                                .let_ (Op.mk (.mul i64) (.var b3.1, .imm 8#64, ())) fun o3 =>
                                  .let_ (Op.mk (.add i64) (stk, .var o3.1, ())) fun p3 =>
                                    .load i64 (.var p3.1) fun c0 =>
                                      eRepIgnDec rt (.var c0) fun _ _ => .jump J1.1 ())
                              (.jump J1.1 ()))
          (.jump exitL (.var p.1, .imm 0#64, ()))) .nil)
    fun L => .jump L.1 (top0, ())

abbrev eRepPushFrame {rs : List Ty} (rt : Arg Val i64) (st : Tup Val tRepSt)
    (tag : Val i32) (Lstep : Cont tRepSt) (Ldn5 : Cont tRepDn) : Expr Val Cont rs :=
  .group (sig := [[i64, i64, i32]])
    (fun _ => .cons (fun gr =>
      .let_ (Op.mk (.mul i64) (.var st.2.2.1, .imm 5#64, ())) fun bs =>
        .let_ (Op.mk (.mul i64) (.var bs.1, .imm 8#64, ())) fun o0 =>
          .let_ (Op.mk (.add i64) (.var gr.2.1, .var o0.1, ())) fun p0 =>
            .store (.var st.2.2.2.1) (.var p0.1)
              (.let_ (Op.mk (.add i64) (.var bs.1, .imm 1#64, ())) fun b1 =>
                .let_ (Op.mk (.mul i64) (.var b1.1, .imm 8#64, ())) fun o1 =>
                  .let_ (Op.mk (.add i64) (.var gr.2.1, .var o1.1, ())) fun p1 =>
                    .store (.var st.2.2.2.2.1) (.var p1.1)
                      (.let_ (Op.mk (.add i64) (.var bs.1, .imm 2#64, ())) fun b2 =>
                        .let_ (Op.mk (.mul i64) (.var b2.1, .imm 8#64, ())) fun o2 =>
                          .let_ (Op.mk (.add i64) (.var gr.2.1, .var o2.1, ())) fun p2 =>
                            .store (t := i64) (.imm 0#64) (.var p2.1)
                              (.let_ (Op.mk (.add i64) (.var bs.1, .imm 3#64, ())) fun b3 =>
                                .let_ (Op.mk (.mul i64) (.var b3.1, .imm 8#64, ())) fun o3 =>
                                  .let_ (Op.mk (.add i64) (.var gr.2.1, .var o3.1, ())) fun p3 =>
                                    .store (t := i64) (.imm 0#64) (.var p3.1)
                                      (.let_ (Op.mk (.add i64) (.var bs.1, .imm 4#64, ())) fun b4 =>
                                        .let_ (Op.mk (.mul i64) (.var b4.1, .imm 8#64, ()))
                                          fun o4 =>
                                          .let_ (Op.mk (.add i64) (.var gr.2.1, .var o4.1, ()))
                                            fun p4 =>
                                            .store (t := i64) (.imm 0#64) (.var p4.1)
                                              (.let_ (Op.mk (.add i64) (.var st.2.2.1, .imm 1#64,
                                                ())) fun top' =>
                                                .group (sig := [t1])
                                                  (fun _ => .cons (fun ch =>
                                                    .jump Ldn5 (.var gr.1, .var gr.2.1,
                                                      .var top'.1, .var ch.1, .var st.2.2.2.2.2.1,
                                                      .var st.2.2.2.2.2.2.1, .var gr.2.2.1, ()))
                                                    .nil)
                                                  fun Lch =>
                                                    .let_ (Op.mk (.eq i32) (.var tag, .imm 5#32,
                                                      ())) fun c5 =>
                                                      .jnz (.var c5.1)
                                                        (.call "lk_ctor_get" (as := [i64, i32])
                                                          (bs := t1) (.var st.2.2.2.1, .imm 0#32,
                                                            ()) fun g0 => .jump Lch.1 (.var g0.1,
                                                              ()))
                                                        (.group (sig := [t1])
                                                          (fun _ => .cons (fun ch2 =>
                                                            .jump Lch.1 (.var ch2.1, ())) .nil)
                                                          fun Lch2 =>
                                                            .group (sig := [[]])
                                                              (fun _ => .cons (fun _ =>
                                                                .call "lk_ctor_get"
                                                                  (as := [i64, i32]) (bs := t1)
                                                                  (.var st.2.2.2.1, .imm 1#32, ())
                                                                  fun g1 =>
                                                                    .jump Lch2.1 (.var g1.1, ()))
                                                                .nil)
                                                              fun L1 =>
                                                                .let_ (Op.mk (.eq i32) (.var tag,
                                                                  .imm 6#32, ())) fun c6 =>
                                                                  .jnz (.var c6.1) (.jump L1.1 ())
                                                                    (.let_ (Op.mk (.eq i32)
                                                                      (.var tag, .imm 7#32, ()))
                                                                      fun c7 =>
                                                                      .jnz (.var c7.1)
                                                                        (.jump L1.1 ())
                                                                        (.let_ (Op.mk (.eq i32)
                                                                          (.var tag, .imm 8#32, ()))
                                                                          fun c8 =>
                                                                          .jnz (.var c8.1)
                                                                            (.jump L1.1 ())
                                                                            (.let_ (Op.mk (.eq i32)
                                                                              (.var tag, .imm 10#32,
                                                                                ())) fun c10 =>
                                                                              .jnz (.var c10.1)
                                                                                (.jump L1.1 ())
                                                                                (.call "lk_ctor_get"
                                                                                  (as := [i64, i32])
                                                                                  (bs := t1)
                                                                                  (.var st.2.2.2.1,
                                                                                    .imm 2#32, ())
                                                                                  fun g2 =>
                                                                                    .jump Lch2.1
                                                                                (.var g2.1,
                                                                                  ()))))))))))))
      .nil)
    fun Lgr =>
      .let_ (Op.mk (.eq i64) (.var st.2.2.1, .var st.1, ())) fun ceq =>
        .jnz (.var ceq.1)
          (.let_ (Op.mk (.shl i64) (.var st.1, .imm 1#64, ())) fun ncap =>
            .let_ (Op.mk (.ule i64) (.var ncap.1, .var st.1, ())) fun cle2 =>
              .jnz (.var cle2.1)
                (.jump Lstep (.var st.1, .var st.2.1, .var st.2.2.1, .var st.2.2.2.1,
                  .var st.2.2.2.2.1, .var st.2.2.2.2.2.1, .var st.2.2.2.2.2.2.1, .imm 1#32, ()))
                (.let_ (Op.mk (.ugt i64) (.var ncap.1, .imm 0x1000000#64, ())) fun cgt =>
                  .jnz (.var cgt.1)
                    (.jump Lstep (.var st.1, .var st.2.1, .var st.2.2.1, .var st.2.2.2.1,
                      .var st.2.2.2.2.1, .var st.2.2.2.2.2.1, .var st.2.2.2.2.2.2.1, .imm 1#32, ()))
                    (.let_ (Op.mk (.mul i64) (.var ncap.1, .imm 40#64, ())) fun nsz =>
                      .call "c0_mheap_realloc" (as := t3) (bs := t1)
                        (rt, .var st.2.1, .var nsz.1, ()) fun ns =>
                        .let_ (Op.mk (.eq i64) (.var ns.1, .imm 0#64, ())) fun cns =>
                          .jnz (.var cns.1)
                            (.jump Lstep (.var st.1, .var st.2.1, .var st.2.2.1, .var st.2.2.2.1,
                              .var st.2.2.2.2.1, .var st.2.2.2.2.2.1, .var st.2.2.2.2.2.2.1,
                              .imm 1#32, ()))
                            (.jump Lgr.1 (.var ncap.1, .var ns.1, .var st.2.2.2.2.2.2.2.1, ())))))
          (.jump Lgr.1 (.var st.1, .var st.2.1, .var st.2.2.2.2.2.2.2.1, ()))

abbrev eRepDescend {rs : List Ty} (rt cp : Arg Val i64) (st : Tup Val tRepSt)
    (cbExpr : Tup Val tRepSt → Tup Cont [t1] → Expr Val Cont rs)
    (Lloop Lstep : Cont tRepSt) : Expr Val Cont rs :=
  .group (sig := [tRepDn])
    (fun _ => .cons (fun d =>
      .jump Lstep (.var d.1, .var d.2.1, .var d.2.2.1, .var d.2.2.2.1, .var st.2.2.2.2.1,
        .var d.2.2.2.2.1, .var d.2.2.2.2.2.1, .var d.2.2.2.2.2.2.1, ())) .nil)
    fun Ldn =>
      .jnz (.imm false)
        (.call "lk_inc" (as := t1) (bs := []) (.var st.2.2.2.1, ()) fun _ =>
          .jump Ldn.1 (.var st.1, .var st.2.1, .var st.2.2.1, .var st.2.2.2.1, .imm 1#32,
            .var st.2.2.2.1, .var st.2.2.2.2.2.2.2.1, ()))
        (.group (sig := [[i32, i64]])
          (fun _ => .cons (fun lk =>
            .group (sig := [tRepDn])
              (fun _ => .cons (fun d2 =>
                .jump Ldn.1 (.var d2.1, .var d2.2.1, .var d2.2.2.1, .var d2.2.2.2.1,
                  .var d2.2.2.2.2.1, .var d2.2.2.2.2.2.1, .var d2.2.2.2.2.2.2.1, ())) .nil)
              fun Ldn2 =>
                .let_ (Op.mk (.ne i64) (.var lk.2.1, .imm 0#64, ())) fun ch =>
                  .jnz (.var ch.1)
                    (.call "lk_inc" (as := t1) (bs := []) (.var lk.2.1, ()) fun _ =>
                      .jump Ldn2.1 (.var st.1, .var st.2.1, .var st.2.2.1, .var st.2.2.2.1,
                        .imm 1#32, .var lk.2.1, .var st.2.2.2.2.2.2.2.1, ()))
                    (.group (sig := [t1])
                      (fun _ => .cons (fun cb =>
                        .group (sig := [tRepDn])
                          (fun _ => .cons (fun d3 =>
                            .jump Ldn2.1 (.var d3.1, .var d3.2.1, .var d3.2.2.1, .var d3.2.2.2.1,
                              .var d3.2.2.2.2.1, .var d3.2.2.2.2.2.1, .var d3.2.2.2.2.2.2.1, ()))
                            .nil)
                          fun Ldn3 =>
                            .let_ (Op.mk (.eq i64) (.var cb.1, .imm 2#64, ())) fun c2 =>
                              .jnz (.var c2.1)
                                (.jump Ldn3.1 (.var st.1, .var st.2.1, .var st.2.2.1,
                                  .var st.2.2.2.1, .var st.2.2.2.2.2.1, .var st.2.2.2.2.2.2.1,
                                  .imm 1#32, ()))
                                (.group (sig := [tRepDn])
                                  (fun _ => .cons (fun d4 =>
                                    .jump Ldn3.1 (.var d4.1, .var d4.2.1, .var d4.2.2.1,
                                      .var d4.2.2.2.1, .var d4.2.2.2.2.1, .var d4.2.2.2.2.2.1,
                                      .var d4.2.2.2.2.2.2.1, ())) .nil)
                                  fun Ldn4 =>
                                    .let_ (Op.mk (.ne i64) (.var cb.1, .imm 0#64, ())) fun cnz =>
                                      .jnz (.var cnz.1)
                                        (eRepCacheIns rt cp (.var st.2.2.2.1) (.var st.2.2.2.2.1)
                                          (.var cb.1) (.var lk.1) fun _ _ =>
                                            .jump Ldn4.1 (.var st.1, .var st.2.1, .var st.2.2.1,
                                              .var st.2.2.2.1, .imm 1#32, .var cb.1,
                                              .var st.2.2.2.2.2.2.2.1, ()))
                                        (.call "lk_obj_tag" (as := t1) (bs := [i32])
                                          (.var st.2.2.2.1, ()) fun tag =>
                                          .group (sig := [tRepDn])
                                            (fun _ => .cons (fun d5 =>
                                              .jump Ldn4.1 (.var d5.1, .var d5.2.1, .var d5.2.2.1,
                                                .var d5.2.2.2.1, .var d5.2.2.2.2.1,
                                                .var d5.2.2.2.2.2.1, .var d5.2.2.2.2.2.2.1, ()))
                                              .nil)
                                            fun Ldn5 =>
                                              .group (sig := [[]])
                                                (fun _ => .cons (fun _ =>
                                                  .call "lk_inc" (as := t1) (bs := [])
                                                    (.var st.2.2.2.1, ()) fun _ =>
                                                    eRepCacheIns rt cp (.var st.2.2.2.1)
                                                      (.var st.2.2.2.2.1) (.var st.2.2.2.1)
                                                      (.var lk.1) fun _ _ =>
                                                        .jump Ldn5.1 (.var st.1, .var st.2.1,
                                                          .var st.2.2.1, .var st.2.2.2.1, .imm 1#32,
                                                          .var st.2.2.2.1, .var st.2.2.2.2.2.2.2.1,
                                                          ())) .nil)
                                                fun Lleaf =>
                                                  .let_ (Op.mk (.ule i32) (.var tag.1, .imm 4#32,
                                                    ())) fun cle =>
                                                    .jnz (.var cle.1) (.jump Lleaf.1 ())
                                                      (.let_ (Op.mk (.eq i32) (.var tag.1,
                                                        .imm 9#32, ())) fun c9 =>
                                                        .jnz (.var c9.1) (.jump Lleaf.1 ())
                                                          (eRepPushFrame rt st tag.1 Lloop
                                                            Ldn5.1))))) .nil)
                      fun Jcb => cbExpr st Jcb)) .nil)
          fun Llk =>
            .jnz (.imm true)
              (.call "lk_is_likely_unshared" (as := t1) (bs := [i32]) (.var st.2.2.2.1, ()) fun u =>
                .let_ (Op.mk (.eq i32) (.var u.1, .imm 0#32, ())) fun cu0 =>
                  .jnz (.var cu0.1)
                    (.let_ (Op.mk (.trunc 64 32) (.var st.2.2.2.2.1, ())) fun o32 =>
                      .call "lk_rep_cache_lookup" (as := [i64, i64, i32]) (bs := t1)
                        (cp, .var st.2.2.2.1, .var o32.1, ()) fun h =>
                        .jump Llk.1 (.imm 1#32, .var h.1, ()))
                    (.jump Llk.1 (.imm 0#32, .imm 0#64, ())))
              (.jump Llk.1 (.imm 0#32, .imm 0#64, ())))

abbrev eRepAscendStep {rs : List Ty} (rt cp : Arg Val i64) (st : Tup Val tRepSt)
    (bs node noff fst : Val i64) (tag : Val i32) (Lua : Cont tRepUp) : Expr Val Cont rs :=
  let jmpUp (L : Cont tRepUp) (u : Tup Val tRepUp) : Expr Val Cont rs :=
    .jump L (.var u.1, .var u.2.1, .var u.2.2.1, .var u.2.2.2.1, .var u.2.2.2.2.1,
      .var u.2.2.2.2.2.1, ())
  let mkStore (off1 off2 v1 : BitVec 64) (k : Expr Val Cont rs) : Expr Val Cont rs :=
    .let_ (Op.mk (.add i64) (.var bs, .imm off1, ())) fun bA =>
      .let_ (Op.mk (.mul i64) (.var bA.1, .imm 8#64, ())) fun oA =>
        .let_ (Op.mk (.add i64) (.var st.2.1, .var oA.1, ())) fun pA =>
          .store (t := i64) (.imm v1) (.var pA.1)
            (.let_ (Op.mk (.add i64) (.var bs, .imm off2, ())) fun bB =>
              .let_ (Op.mk (.mul i64) (.var bB.1, .imm 8#64, ())) fun oB =>
                .let_ (Op.mk (.add i64) (.var st.2.1, .var oB.1, ())) fun pB =>
                  .store (.var st.2.2.2.2.2.2.1) (.var pB.1) k)
  let mkLoad (off1 : BitVec 64) (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
    .let_ (Op.mk (.add i64) (.var bs, .imm off1, ())) fun bA =>
      .let_ (Op.mk (.mul i64) (.var bA.1, .imm 8#64, ())) fun oA =>
        .let_ (Op.mk (.add i64) (.var st.2.1, .var oA.1, ())) fun pA =>
          .load i64 (.var pA.1) k
  .let_ (Op.mk (.eq i32) (.var tag, .imm 5#32, ())) fun c5 =>
    .jnz (.var c5.1)
      (.group (sig := [tRepUp]) (fun _ => .cons (jmpUp Lua) .nil) fun Lu5 =>
        .let_ (Op.mk (.eq i64) (.var fst, .imm 0#64, ())) fun cs0 =>
          .jnz (.var cs0.1)
            (mkStore 2#64 3#64 1#64
              (.call "lk_ctor_get" (as := [i64, i32]) (bs := t1) (.var node, .imm 1#32, ())
                fun c1 => .jump Lu5.1 (.var st.2.2.1, .var c1.1, .var noff, .imm 0#32, .imm 0#64,
                  .var st.2.2.2.2.2.2.2.1, ())))
            (mkLoad 3#64 fun c0 =>
              .let_ (Op.mk (.sub i64) (.var st.2.2.1, .imm 1#64, ())) fun top' =>
                eRepUnshared (.var node) fun _ sc =>
                  .call "lk_expr_update_app" (as := t4) (bs := t1)
                    (rt, .var node, .var c0, .var st.2.2.2.2.2.2.1, ()) fun nn =>
                    eRepUpdTail rt cp (.var node) (.var noff) (.var st.2.2.2.2.2.2.1) (.var nn.1)
                      (.var sc.1) (.var st.2.2.2.2.2.2.2.1) fun _ r =>
                        .jump Lu5.1 (.var top'.1, .var st.2.2.2.1, .var st.2.2.2.2.1,
                          .var st.2.2.2.2.2.1, .var r.1, .var r.2.1, ())))
      (.group (sig := [tRepUp]) (fun _ => .cons (jmpUp Lua) .nil) fun Lu67 =>
        .group (sig := [[]])
          (fun _ => .cons (fun _ =>
            .group (sig := [tRepUp]) (fun _ => .cons (jmpUp Lu67.1) .nil) fun Lb =>
              .let_ (Op.mk (.eq i64) (.var fst, .imm 0#64, ())) fun cs0 =>
                .jnz (.var cs0.1)
                  (mkStore 2#64 3#64 1#64
                    (.call "lk_ctor_get" (as := [i64, i32]) (bs := t1) (.var node, .imm 2#32, ())
                      fun c2 => .let_ (Op.mk (.add i64) (.var noff, .imm 1#64, ())) fun no1 =>
                        .jump Lb.1 (.var st.2.2.1, .var c2.1, .var no1.1, .imm 0#32, .imm 0#64,
                          .var st.2.2.2.2.2.2.2.1, ())))
                  (mkLoad 3#64 fun c0 =>
                    .let_ (Op.mk (.sub i64) (.var st.2.2.1, .imm 1#64, ())) fun top' =>
                      eRepUnshared (.var node) fun _ sc =>
                        .group (sig := [t1])
                          (fun _ => .cons (fun nn =>
                            eRepUpdTail rt cp (.var node) (.var noff) (.var st.2.2.2.2.2.2.1)
                              (.var nn.1) (.var sc.1) (.var st.2.2.2.2.2.2.2.1) fun _ r =>
                                .jump Lb.1 (.var top'.1, .var st.2.2.2.1, .var st.2.2.2.2.1,
                                  .var st.2.2.2.2.2.1, .var r.1, .var r.2.1, ())) .nil)
                          fun Lnn =>
                            .let_ (Op.mk (.eq i32) (.var tag, .imm 6#32, ())) fun c6 =>
                              .jnz (.var c6.1)
                                (.call "lk_expr_update_lam" (as := t4) (bs := t1)
                                  (rt, .var node, .var c0, .var st.2.2.2.2.2.2.1, ()) fun r =>
                                  .jump Lnn.1 (.var r.1, ()))
                                (.call "lk_expr_update_forall" (as := t4) (bs := t1)
                                  (rt, .var node, .var c0, .var st.2.2.2.2.2.2.1, ()) fun r =>
                                  .jump Lnn.1 (.var r.1, ())))) .nil)
          fun L67 =>
            .let_ (Op.mk (.eq i32) (.var tag, .imm 6#32, ())) fun c6 =>
              .jnz (.var c6.1) (.jump L67.1 ())
                (.let_ (Op.mk (.eq i32) (.var tag, .imm 7#32, ())) fun c7 =>
                  .jnz (.var c7.1) (.jump L67.1 ())
                    (.group (sig := [tRepUp]) (fun _ => .cons (jmpUp Lu67.1) .nil) fun Lu8 =>
                      .let_ (Op.mk (.eq i32) (.var tag, .imm 8#32, ())) fun c8 =>
                        .jnz (.var c8.1)
                          (.group (sig := [tRepUp]) (fun _ => .cons (jmpUp Lu8.1) .nil) fun Llt =>
                            .let_ (Op.mk (.eq i64) (.var fst, .imm 0#64, ())) fun cs0 =>
                              .jnz (.var cs0.1)
                                (mkStore 2#64 3#64 1#64
                                  (.call "lk_ctor_get" (as := [i64, i32]) (bs := t1)
                                    (.var node, .imm 2#32, ()) fun c2 =>
                                    .jump Llt.1 (.var st.2.2.1, .var c2.1, .var noff, .imm 0#32,
                                      .imm 0#64, .var st.2.2.2.2.2.2.2.1, ())))
                                (.group (sig := [tRepUp]) (fun _ => .cons (jmpUp Llt.1) .nil)
                                  fun Llt2 =>
                                    .let_ (Op.mk (.eq i64) (.var fst, .imm 1#64, ())) fun cs1 =>
                                      .jnz (.var cs1.1)
                                        (mkStore 2#64 4#64 2#64
                                          (.call "lk_ctor_get" (as := [i64, i32]) (bs := t1)
                                            (.var node, .imm 3#32, ()) fun c3 =>
                                            .let_ (Op.mk (.add i64) (.var noff, .imm 1#64, ()))
                                              fun no1 => .jump Llt2.1 (.var st.2.2.1, .var c3.1,
                                                .var no1.1, .imm 0#32, .imm 0#64,
                                                .var st.2.2.2.2.2.2.2.1, ())))
                                        (mkLoad 3#64 fun c0 => mkLoad 4#64 fun c1 =>
                                          .let_ (Op.mk (.sub i64) (.var st.2.2.1, .imm 1#64, ()))
                                            fun top' =>
                                            eRepUnshared (.var node) fun _ sc =>
                                              .call "lk_expr_update_let" (as := t5) (bs := t1)
                                                (rt, .var node, .var c0, .var c1,
                                                  .var st.2.2.2.2.2.2.1, ()) fun nn =>
                                                eRepUpdTail rt cp (.var node) (.var noff)
                                                  (.var st.2.2.2.2.2.2.1) (.var nn.1) (.var sc.1)
                                                  (.var st.2.2.2.2.2.2.2.1) fun _ r =>
                                                    .jump Llt2.1 (.var top'.1, .var st.2.2.2.1,
                                                      .var st.2.2.2.2.1, .var st.2.2.2.2.2.1,
                                                      .var r.1, .var r.2.1, ()))))
                          (.let_ (Op.mk (.sub i64) (.var st.2.2.1, .imm 1#64, ())) fun top' =>
                            eRepUnshared (.var node) fun _ sc =>
                              .group (sig := [t1])
                                (fun _ => .cons (fun nn =>
                                  eRepUpdTail rt cp (.var node) (.var noff) (.var st.2.2.2.2.2.2.1)
                                    (.var nn.1) (.var sc.1) (.var st.2.2.2.2.2.2.2.1) fun _ r =>
                                      .jump Lu8.1 (.var top'.1, .var st.2.2.2.1, .var st.2.2.2.2.1,
                                        .var st.2.2.2.2.2.1, .var r.1, .var r.2.1, ())) .nil)
                                fun Lnn =>
                                  .let_ (Op.mk (.eq i32) (.var tag, .imm 10#32, ())) fun c10 =>
                                    .jnz (.var c10.1)
                                      (.call "lk_expr_update_mdata" (as := t3) (bs := t1)
                                        (rt, .var node, .var st.2.2.2.2.2.2.1, ()) fun r =>
                                        .jump Lnn.1 (.var r.1, ()))
                                      (.call "lk_expr_update_proj" (as := t3) (bs := t1)
                                        (rt, .var node, .var st.2.2.2.2.2.2.1, ()) fun r =>
                                        .jump Lnn.1 (.var r.1, ()))))))

abbrev eRepTplAll {rs : List Ty} (rt e : Arg Val i64)
    (cbExpr : Tup Val tRepSt → Tup Cont [t1] → Expr Val Cont rs)
    (kOut : Cont [i64]) : Expr Val Cont rs :=
  .jnz (.imm false) (.call "lk_inc" (as := t1) (bs := []) (e, ()) fun _ => .jump kOut (e, ()))
    (.group (sig := [t2])
      (fun _ => .cons (fun cp =>
        .let_ (Op.mk (.mul i64) (.imm 32#64, .imm 40#64, ())) fun ssz =>
          .call "c0_mheap_malloc" (as := t2) (bs := t1) (rt, .var ssz.1, ()) fun stk0 =>
            .let_ (Op.mk (.eq i64) (.var stk0.1, .imm 0#64, ())) fun c0 =>
              .jnz (.var c0.1)
                (.group (sig := [[]])
                  (fun _ => .cons (fun _ => .jump kOut (.imm 0#64, ())) .nil) fun Jc =>
                  .jnz (.imm true)
                    (.call "lk_rep_cache_destroy" (as := t2) (bs := []) (rt, .var cp.2.1, ())
                      fun _ => .call "c0_mheap_free" (as := t2) (bs := []) (rt, .var cp.1, ())
                        fun _ => .jump Jc.1 ())
                    (.jump Jc.1 ()))
                (.group (sig := [tRepSt])
                  (fun _ => .cons (fun ex =>
                    .group (sig := [t2])
                      (fun _ => .cons (fun fin =>
                        .call "c0_mheap_free" (as := t2) (bs := []) (rt, .var ex.2.1, ()) fun _ =>
                          .group (sig := [[]])
                            (fun _ => .cons (fun _ => .jump kOut (.var fin.2.1, ())) .nil)
                            fun Jc =>
                              .jnz (.imm true)
                                (.call "lk_rep_cache_destroy" (as := t2) (bs := [])
                                  (rt, .var cp.2.1, ()) fun _ =>
                                  .call "c0_mheap_free" (as := t2) (bs := []) (rt, .var cp.1, ())
                                    fun _ => .jump Jc.1 ())
                                (.jump Jc.1 ())) .nil)
                      fun Lfin =>
                        .let_ (Op.mk (.ne i32) (.var ex.2.2.2.2.2.2.2.1, .imm 0#32, ())) fun ce =>
                          .jnz (.var ce.1)
                            (eRepUnwind rt (.var ex.2.1) (.var ex.2.2.1) Lfin.1)
                            (.jump Lfin.1 (.var ex.2.2.1, .var ex.2.2.2.2.2.2.1, ()))) .nil)
                  fun Lex =>
                    .group (sig := [tRepSt])
                      (fun L => .cons (fun st =>
                        .let_ (Op.mk (.eq i32) (.var st.2.2.2.2.2.2.2.1, .imm 0#32, ())) fun ce =>
                          .jnz (.var ce.1)
                            (.group (sig := [tRepSt])
                              (fun _ => .cons (fun nx =>
                                .jump L.1 (.var nx.1, .var nx.2.1, .var nx.2.2.1, .var nx.2.2.2.1,
                                  .var nx.2.2.2.2.1, .var nx.2.2.2.2.2.1, .var nx.2.2.2.2.2.2.1,
                                  .var nx.2.2.2.2.2.2.2.1, ())) .nil)
                              fun Lstep =>
                                .let_ (Op.mk (.eq i32) (.var st.2.2.2.2.2.1, .imm 0#32, ()))
                                  fun cu =>
                                  .jnz (.var cu.1)
                                    (eRepDescend rt (.var cp.2.1) st cbExpr L.1 Lstep.1)
                                    (.let_ (Op.mk (.eq i64) (.var st.2.2.1, .imm 0#64, ()))
                                      fun ct0 =>
                                      .jnz (.var ct0.1)
                                        (.jump Lex.1 (.var st.1, .var st.2.1, .var st.2.2.1,
                                          .var st.2.2.2.1, .var st.2.2.2.2.1, .var st.2.2.2.2.2.1,
                                          .var st.2.2.2.2.2.2.1, .var st.2.2.2.2.2.2.2.1, ()))
                                        (.let_ (Op.mk (.sub i64) (.var st.2.2.1, .imm 1#64, ()))
                                          fun top1 =>
                                          .let_ (Op.mk (.mul i64) (.var top1.1, .imm 5#64, ()))
                                            fun bs =>
                                            .let_ (Op.mk (.mul i64) (.var bs.1, .imm 8#64, ()))
                                              fun o0 =>
                                              .let_ (Op.mk (.add i64) (.var st.2.1, .var o0.1, ()))
                                                fun p0 =>
                                                .load i64 (.var p0.1) fun node =>
                                                  .let_ (Op.mk (.add i64) (.var bs.1, .imm 1#64,
                                                    ())) fun b1 =>
                                                    .let_ (Op.mk (.mul i64) (.var b1.1, .imm 8#64,
                                                      ())) fun o1 =>
                                                      .let_ (Op.mk (.add i64) (.var st.2.1,
                                                        .var o1.1, ())) fun p1 =>
                                                        .load i64 (.var p1.1) fun noff =>
                                                          .let_ (Op.mk (.add i64) (.var bs.1,
                                                            .imm 2#64, ())) fun b2 =>
                                                            .let_ (Op.mk (.mul i64) (.var b2.1,
                                                              .imm 8#64, ())) fun o2 =>
                                                              .let_ (Op.mk (.add i64) (.var st.2.1,
                                                                .var o2.1, ())) fun p2 =>
                                                                .load i64 (.var p2.1) fun fst =>
                                                                  .call "lk_obj_tag" (as := t1)
                                                                    (bs := [i32]) (.var node, ())
                                                                    fun tag =>
                                                                    .group (sig := [tRepUp])
                                                                      (fun _ => .cons (fun ua =>
                                                                        .jump Lstep.1 (.var st.1,
                                                                          .var st.2.1, .var ua.1,
                                                                          .var ua.2.1,
                                                                          .var ua.2.2.1,
                                                                          .var ua.2.2.2.1,
                                                                          .var ua.2.2.2.2.1,
                                                                          .var ua.2.2.2.2.2.1, ()))
                                                                        .nil)
                                                                      fun Lua =>
                                                                        eRepAscendStep rt
                                                                          (.var cp.2.1) st bs.1
                                                                          node noff fst tag.1
                                                                          Lua.1)))
                            (.jump Lex.1 (.var st.1, .var st.2.1, .var st.2.2.1, .var st.2.2.2.1,
                              .var st.2.2.2.2.1, .var st.2.2.2.2.2.1, .var st.2.2.2.2.2.2.1,
                              .var st.2.2.2.2.2.2.2.1, ()))) .nil)
                      fun L => .jump L.1 (.imm 32#64, .var stk0.1, .imm 0#64, e,
                        .imm 0#64, .imm 0#32, .imm 0#64, .imm 0#32, ()))) .nil)
      fun Lcp =>
        .jnz (.imm true)
          (.call "c0_mheap_malloc" (as := t2) (bs := t1) (rt, .imm 408#64, ()) fun cp =>
            .let_ (Op.mk (.eq i64) (.var cp.1, .imm 0#64, ())) fun c0 =>
              .jnz (.var c0.1) (.jump kOut (.imm 0#64, ()))
                (.call "lk_rep_cache_init" (as := t1) (bs := []) (.var cp.1, ()) fun _ =>
                  .jump Lcp.1 (.var cp.1, .var cp.1, ())))
          (.jump Lcp.1 (.imm 0#64, .imm 0#64, ())))

end

private theorem wp_rep_cache_ins {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {rt cp node off res : Arg Val i64} {sc : Arg Val i32}
    {K : Mem 64 → Prop} {blk : Tup Cont [[]] → Tup Val [] → Expr Val Cont rs}
    (hs : mRepCacheIns Γc rt.val cp.val node.val off.val res.val sc.val K m)
    (hk : ∀ J m', K m' → wp Γ Q X (blk (J, ()) ()) m') :
    wp Γ Q X (eRepCacheIns rt cp node off res sc blk) m := by
  refine wp_join_0 (α := Unit) (fun _ => K) (fun J _ m' hK => hk J m' hK) fun J hJ => ?_
  dsimp only [mRepCacheIns] at hs; apply wp_ne32
  by_cases hsc : sc.val ≠ 0#32
  · rw [ite_eq_left hsc] at hs; refine wp_jnz_t (by simp [hsc]) ?_
    apply wp_trunc64_32; cstep1 hsub hs r
    refine wp_join_0 (α := Unit) (fun _ => K) (fun _ _ m' hK => hJ () m' hK) fun _ hJ2 => ?_
    apply wp_eq64; by_cases hr : r = 0#64
    · exact wp_jnz_t (by simp [hr]) (hJ2 () _ hs)
    · exact wp_jnz_f (by simp [hr]) (hJ2 () _ hs)
  · rw [ite_eq_right hsc] at hs; exact wp_jnz_f (by simp [hsc]) (hJ () _ hs)

private theorem wp_rep_unshared {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {node : Arg Val i64} {K : BitVec 32 → Mem 64 → Prop}
    {blk : Tup Cont [[i32]] → Tup Val [i32] → Expr Val Cont rs}
    (hs : mRepUnshared Γc node.val K m)
    (hk : ∀ J sc m', K sc m' → wp Γ Q X (blk (J, ()) (sc, ())) m') :
    wp Γ Q X (eRepUnshared node blk) m := by
  refine wp_join_1a (fun sc : BitVec 32 => sc) K (fun J sc m' hK => hk J sc m' hK) fun J hJ => ?_
  refine wp_jnz_t rfl ?_; dsimp only [mRepUnshared] at hs; cstep1 hsub hs u; apply wp_eq32
  by_cases hu : u = 0#32
  · rw [ite_eq_left hu] at hs; exact wp_jnz_t (by simp [hu]) (hJ 1#32 _ hs)
  · rw [ite_eq_right hu] at hs; exact wp_jnz_f (by simp [hu]) (hJ 0#32 _ hs)

private theorem wp_rep_upd_tail {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {rt cp node noff val nn : Arg Val i64}
    {sc err : Arg Val i32} {K : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    {blk : Tup Cont [[i64, i32]] → Tup Val [i64, i32] → Expr Val Cont rs}
    (hs : mRepUpdTail Γc rt.val cp.val node.val noff.val val.val nn.val sc.val err.val K m)
    (hk : ∀ J v' e' m', K v' e' m' → wp Γ Q X (blk (J, ()) (v', e', ())) m') :
    wp Γ Q X (eRepUpdTail rt cp node noff val nn sc err blk) m := by
  refine wp_join_1 (fun s : BitVec 64 × BitVec 32 => (s.1, s.2, ()))
    (fun s m' => K s.1 s.2 m') (fun J s m' hK => hk J s.1 s.2 m' hK) fun J hJ => ?_
  dsimp only [mRepUpdTail] at hs; apply wp_eq64
  by_cases hn : nn.val = 0#64
  · rw [ite_eq_left hn] at hs; exact wp_jnz_t (by simp [hn]) (hJ (val.val, 1#32) _ hs)
  · rw [ite_eq_right hn] at hs; refine wp_jnz_f (by simp [hn]) ?_
    exact wp_rep_cache_ins hsub hs fun _ m' hK => hJ (nn.val, err.val) m' hK

private theorem wp_rep_ign_dec {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {rt obj : Arg Val i64} {K : Mem 64 → Prop}
    {blk : Tup Cont [[]] → Tup Val [] → Expr Val Cont rs}
    (hs : cDec Γc rt.val obj.val K m)
    (hk : ∀ J m', K m' → wp Γ Q X (blk (J, ()) ()) m') :
    wp Γ Q X (eRepIgnDec rt obj blk) m := by
  refine wp_cDec hsub hs ?_; rintro ⟨rc, ⟨⟩⟩ m' hK
  refine wp_join_0 (α := Unit) (fun _ => K) (fun J _ m'' h => hk J m'' h) fun _ hJ => ?_
  apply wp_ne32; by_cases hrc : rc ≠ 0#32
  · exact wp_jnz_t (by simp [hrc]) (hJ () m' hK)
  · exact wp_jnz_f (by simp [hrc]) (hJ () m' hK)

private theorem wp_rep_unwind {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {rt stk top0 : Arg Val i64}
    {K : Mem 64 → Prop} {fu : Nat} {exitL : Cont [i64, i64]}
    (hs : mRepUnwind Γc rt.val stk.val K fu top0.val m)
    (hExit : ∀ top m', K m' → exitL (top, 0#64, ()) m') :
    wp Γ Q X (eRepUnwind rt stk top0 exitL) m := by
  refine wp_while_1 (ts := t1) (α := Nat × BitVec 64) (fun s => (s.2, ())) (fun s => s.1)
    (fun s m' => mRepUnwind Γc rt.val stk.val K s.1 s.2 m')
    (fun _L hL => hL (fu, top0.val) _ hs)
    fun _L ⟨nu, top⟩ _ hU ih => ?_
  cases nu with
  | zero =>
    clear ih; rcases hU with ⟨hF, hK⟩; apply wp_ugt64; exact wp_jnz_f hF (hExit top _ hK)
  | succ nu' =>
    rcases hU with ⟨hT, hU⟩; apply wp_ugt64; refine wp_jnz_t hT ?_
    apply wp_sub64; apply wp_mul64; mrd hU st
    let k2 (m2 : Mem 64) : Prop :=
      if (2#64 : BitVec 64).ule st = true then
        mRd64 (stk.val + ((top - 1#64) * 5#64 + 4#64) * 8#64) (fun c1 =>
          cDec Γc rt.val c1 (mRepUnwind Γc rt.val stk.val K nu' (top - 1#64))) m2
      else mRepUnwind Γc rt.val stk.val K nu' (top - 1#64) m2
    refine wp_join_0 (α := Unit) (fun _ => k2) (fun _ _ _ h2 => ?_) (fun _ hJ1 => ?_)
    · refine wp_join_0 (α := Unit) (fun _ => mRepUnwind Γc rt.val stk.val K nu' (top - 1#64))
        (fun _ _ _ hN => ih (nu', top - 1#64) _ (Nat.lt_succ_self nu') hN) fun _ hJ2 => ?_
      dsimp only [k2] at h2; apply wp_uge64
      by_cases h2c : (2#64 : BitVec 64).ule st = true
      · rw [ite_eq_left h2c] at h2; refine wp_jnz_t h2c ?_; mrd h2 c1
        exact wp_rep_ign_dec hsub h2 fun _ _ hN => hJ2 () _ hN
      · rw [ite_eq_right h2c] at h2; exact wp_jnz_f (Bool.eq_false_iff.mpr h2c) (hJ2 () _ h2)
    · clear ih; apply wp_uge64
      by_cases h1c : (1#64 : BitVec 64).ule st = true
      · rw [ite_eq_left h1c] at hU; refine wp_jnz_t h1c ?_; mrd hU c0
        exact wp_rep_ign_dec hsub hU fun _ _ h2 => hJ1 () _ h2
      · rw [ite_eq_right h1c] at hU; exact wp_jnz_f (Bool.eq_false_iff.mpr h1c) (hJ1 () _ hU)

private theorem wp_rep_push_frame {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {rt : Arg Val i64} {st : Tup Val tRepSt}
    {tag : Val i32} {Lstep : Cont tRepSt} {Ldn5 : Cont tRepDn}
    {kNext : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 →
      BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hLstep : ∀ a b c d e f g h m', kNext a b c d e f g h m' →
      Lstep (a, b, c, d, e, f, g, h, ()) m')
    (hLdn5 : ∀ a b c d f g h m', kNext a b c d st.2.2.2.2.1 f g h m' →
      Ldn5 (a, b, c, d, f, g, h, ()) m')
    (hs :
      let (cap, stk, top, cur, off, up, val, err, ()) := st
      let kPush (cap' stk' : BitVec 64) (m5 : Mem 64) : Prop :=
        let base := top * 5#64
        mWr64 (stk' + base * 8#64) cur
          (mWr64 (stk' + (base + 1#64) * 8#64) off
          (mWr64 (stk' + (base + 2#64) * 8#64) 0#64
          (mWr64 (stk' + (base + 3#64) * 8#64) 0#64
          (mWr64 (stk' + (base + 4#64) * 8#64) 0#64 (fun m6 =>
            let idx : BitVec 32 :=
              if tag = 5#32 then 0#32
              else if tag = 6#32 ∨ tag = 7#32 ∨ tag = 8#32 ∨ tag = 10#32 then 1#32 else 2#32
            cGet Γc cur idx (fun ch =>
              kNext cap' stk' (top + 1#64) ch off up val err) m6))))) m5
      if top = cap then
        let ncap := cap <<< (1 : Nat)
        if ncap.ule cap = true then kNext cap stk top cur off up val 1#32 m
        else if (0x1000000#64 : BitVec 64).ult ncap = true then
          kNext cap stk top cur off up val 1#32 m
        else cCall1 Γc "c0_mheap_realloc" t3 i64 (rt.val, stk, ncap * 40#64, ()) (fun ns m5 =>
          if ns = 0#64 then kNext cap stk top cur off up val 1#32 m5 else kPush ncap ns m5) m
      else kPush cap stk m) :
    wp Γ Q X (eRepPushFrame rt st tag Lstep Ldn5) m := by
  rcases st with ⟨cap, stk, top, cur, off, up, val, err, ⟨⟩⟩
  dsimp only at hs
  let kPush (cap' stk' : BitVec 64) (m5 : Mem 64) : Prop :=
    let base := top * 5#64
    mWr64 (stk' + base * 8#64) cur
      (mWr64 (stk' + (base + 1#64) * 8#64) off
      (mWr64 (stk' + (base + 2#64) * 8#64) 0#64
      (mWr64 (stk' + (base + 3#64) * 8#64) 0#64
      (mWr64 (stk' + (base + 4#64) * 8#64) 0#64 (fun m6 =>
        let idx : BitVec 32 :=
          if tag = 5#32 then 0#32
          else if tag = 6#32 ∨ tag = 7#32 ∨ tag = 8#32 ∨ tag = 10#32 then 1#32 else 2#32
        cGet Γc cur idx (fun ch => kNext cap' stk' (top + 1#64) ch off up val err) m6))))) m5
  refine wp_join_1 (ts := [i64, i64, i32])
    (fun s : BitVec 64 × BitVec 64 => (s.1, s.2, err, ()))
    (fun s m' => kPush s.1 s.2 m')
    (fun _ ⟨cap', stk'⟩ _ hP => ?_) (fun _ hJgr => ?_)
  · dsimp only [kPush] at hP; apply wp_mul64
    mwr hP; mwr hP; mwr hP; mwr hP; mwr hP; apply wp_add64
    refine wp_join_1a (t := i64) (fun ch : BitVec 64 => ch)
      (fun ch m' => kNext cap' stk' (top + 1#64) ch off up val err m')
      (fun _ ch _ hN => hLdn5 cap' stk' (top + 1#64) ch up val err _ hN) fun _ hJch => ?_
    apply wp_eq32
    by_cases h5 : tag = 5#32
    · rw [ite_eq_left h5] at hP; refine wp_jnz_t (by simp [h5]) ?_
      cstep1 hsub hP ch; exact hJch ch _ hP
    rw [ite_eq_right h5] at hP; refine wp_jnz_f (by simp [h5]) ?_
    refine wp_join_1a (t := i64) (fun ch : BitVec 64 => ch)
      (fun ch m' => kNext cap' stk' (top + 1#64) ch off up val err m')
      (fun _ ch _ hN => hJch ch _ hN) fun _ hJch2 => ?_
    refine wp_join_0 (α := Unit) (fun _ => cGet Γc cur 1#32 fun ch =>
      kNext cap' stk' (top + 1#64) ch off up val err)
      (fun _ _ _ h1 => by cstep1 hsub h1 ch; exact hJch2 ch _ h1) fun _ hJ1 => ?_
    apply wp_eq32; by_cases h6 : tag = 6#32
    · rw [ite_eq_left (Or.inl h6)] at hP; exact wp_jnz_t (by simp [h6]) (hJ1 () _ hP)
    refine wp_jnz_f (by simp [h6]) ?_; apply wp_eq32; by_cases h7 : tag = 7#32
    · rw [ite_eq_left (Or.inr (Or.inl h7))] at hP; exact wp_jnz_t (by simp [h7]) (hJ1 () _ hP)
    refine wp_jnz_f (by simp [h7]) ?_; apply wp_eq32; by_cases h8 : tag = 8#32
    · rw [ite_eq_left (Or.inr (Or.inr (Or.inl h8)))] at hP
      exact wp_jnz_t (by simp [h8]) (hJ1 () _ hP)
    refine wp_jnz_f (by simp [h8]) ?_; apply wp_eq32; by_cases h10 : tag = 10#32
    · rw [ite_eq_left (Or.inr (Or.inr (Or.inr h10)))] at hP
      exact wp_jnz_t (by simp [h10]) (hJ1 () _ hP)
    rw [ite_eq_right (by intro h; rcases h with h | h | h | h <;> contradiction)] at hP
    refine wp_jnz_f (by simp [h10]) ?_; cstep1 hsub hP ch; exact hJch2 ch _ hP
  · apply wp_eq64; by_cases htc : top = cap
    · rw [ite_eq_left htc] at hs; refine wp_jnz_t (by simp [htc]) ?_
      apply wp_shl64_1; apply wp_ule64
      by_cases hle : (cap <<< (1 : Nat)).ule cap = true
      · rw [ite_eq_left hle] at hs; exact wp_jnz_t hle (hLstep _ _ _ _ _ _ _ _ _ hs)
      rw [ite_eq_right hle] at hs; refine wp_jnz_f (Bool.eq_false_iff.mpr hle) ?_
      apply wp_ugt64
      by_cases hgt : (0x1000000#64 : BitVec 64).ult (cap <<< (1 : Nat)) = true
      · rw [ite_eq_left hgt] at hs; exact wp_jnz_t hgt (hLstep _ _ _ _ _ _ _ _ _ hs)
      rw [ite_eq_right hgt] at hs; refine wp_jnz_f (Bool.eq_false_iff.mpr hgt) ?_
      cstep1 hsub hs ns; apply wp_eq64
      by_cases hns : ns = 0#64
      · rw [ite_eq_left hns] at hs; exact wp_jnz_t (by simp [hns]) (hLstep _ _ _ _ _ _ _ _ _ hs)
      · rw [ite_eq_right hns] at hs
        exact wp_jnz_f (by simp [hns]) (hJgr (cap <<< (1 : Nat), ns) _ hs)
    · rw [ite_eq_right htc] at hs
      exact wp_jnz_f (by simp [htc]) (hJgr (cap, stk) _ hs)

private theorem wp_rep_ascend_step {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {rt cp : Arg Val i64} {st : Tup Val tRepSt}
    {node noff fst : Val i64} {tag : Val i32} {Lua : Cont tRepUp}
    {kNext : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 →
      BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hLua : ∀ c d e f g h m', kNext st.1 st.2.1 c d e f g h m' → Lua (c, d, e, f, g, h, ()) m')
    (hs :
      let (cap, stk, top, cur, off, up, val, err, ()) := st
      let top1 := top - 1#64
      let base := top1 * 5#64
      if tag = 5#32 then
        if fst = 0#64 then
          mWr64 (stk + (base + 2#64) * 8#64) 1#64 (mWr64 (stk + (base + 3#64) * 8#64) val
            (cGet Γc node 1#32 (fun c1 => kNext cap stk top c1 noff 0#32 0#64 err))) m
        else
          mRd64 (stk + (base + 3#64) * 8#64) (fun c0 =>
          mRepUnshared Γc node (fun sc =>
          cCall1 Γc "lk_expr_update_app" t4 i64 (rt.val, node, c0, val, ()) (fun nn =>
          mRepUpdTail Γc rt.val cp.val node noff val nn sc err (fun v' e' =>
            kNext cap stk top1 cur off up v' e')))) m
      else if tag = 6#32 ∨ tag = 7#32 then
        if fst = 0#64 then
          mWr64 (stk + (base + 2#64) * 8#64) 1#64 (mWr64 (stk + (base + 3#64) * 8#64) val
            (cGet Γc node 2#32 (fun c2 =>
              kNext cap stk top c2 (noff + 1#64) 0#32 0#64 err))) m
        else
          mRd64 (stk + (base + 3#64) * 8#64) (fun c0 =>
          mRepUnshared Γc node (fun sc =>
          let ufn := if tag = 6#32 then "lk_expr_update_lam" else "lk_expr_update_forall"
          cCall1 Γc ufn t4 i64 (rt.val, node, c0, val, ()) (fun nn =>
          mRepUpdTail Γc rt.val cp.val node noff val nn sc err (fun v' e' =>
            kNext cap stk top1 cur off up v' e')))) m
      else if tag = 8#32 then
        if fst = 0#64 then
          mWr64 (stk + (base + 2#64) * 8#64) 1#64 (mWr64 (stk + (base + 3#64) * 8#64) val
            (cGet Γc node 2#32 (fun c2 => kNext cap stk top c2 noff 0#32 0#64 err))) m
        else if fst = 1#64 then
          mWr64 (stk + (base + 2#64) * 8#64) 2#64 (mWr64 (stk + (base + 4#64) * 8#64) val
            (cGet Γc node 3#32 (fun c3 =>
              kNext cap stk top c3 (noff + 1#64) 0#32 0#64 err))) m
        else
          mRd64 (stk + (base + 3#64) * 8#64) (fun c0 =>
          mRd64 (stk + (base + 4#64) * 8#64) (fun c1 =>
          mRepUnshared Γc node (fun sc =>
          cCall1 Γc "lk_expr_update_let" t5 i64 (rt.val, node, c0, c1, val, ()) (fun nn =>
          mRepUpdTail Γc rt.val cp.val node noff val nn sc err (fun v' e' =>
            kNext cap stk top1 cur off up v' e'))))) m
      else
        mRepUnshared Γc node (fun sc =>
        let ufn := if tag = 10#32 then "lk_expr_update_mdata" else "lk_expr_update_proj"
        cCall1 Γc ufn t3 i64 (rt.val, node, val, ()) (fun nn =>
        mRepUpdTail Γc rt.val cp.val node noff val nn sc err (fun v' e' =>
          kNext cap stk top1 cur off up v' e'))) m) :
    wp Γ Q X (eRepAscendStep rt cp st ((st.2.2.1 - 1#64) * 5#64) node noff fst tag Lua) m := by
  rcases st with ⟨cap, stk, top, cur, off, up, val, err, ⟨⟩⟩
  dsimp only at hs
  let Up := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 64 × BitVec 32
  let invUp (s : Up) (m' : Mem 64) : Prop :=
    kNext cap stk s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 m'
  dsimp only [eRepAscendStep]
  apply wp_eq32
  by_cases h5 : tag = 5#32
  · rw [ite_eq_left h5] at hs; refine wp_jnz_t (by simp [h5]) ?_
    refine wp_join_1 (ts := tRepUp) (fun s : Up =>
      (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2, ())) invUp
      (fun _ s _ h => hLua _ _ _ _ _ _ _ h) fun _ hJ => ?_
    apply wp_eq64; by_cases hf0 : fst = 0#64
    · rw [ite_eq_left hf0] at hs; refine wp_jnz_t (by simp [hf0]) ?_
      mwr hs; mwr hs; cstep1 hsub hs c1; exact hJ (top, c1, noff, 0#32, 0#64, err) _ hs
    · rw [ite_eq_right hf0] at hs; refine wp_jnz_f (by simp [hf0]) ?_
      mrd hs c0; apply wp_sub64
      refine wp_rep_unshared hsub hs fun _ sc _ hs => ?_
      cstep1 hsub hs nn
      exact wp_rep_upd_tail hsub hs fun _ v' e' _ h => hJ (top - 1#64, cur, off, up, v', e') _ h
  rw [ite_eq_right h5] at hs; refine wp_jnz_f (by simp [h5]) ?_
  refine wp_join_1 (ts := tRepUp) (fun s : Up =>
    (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2, ())) invUp
    (fun _ s _ h => hLua _ _ _ _ _ _ _ h) fun _ hJ67 => ?_
  let body67 (m' : Mem 64) : Prop :=
    if fst = 0#64 then
      mWr64 (stk + ((top - 1#64) * 5#64 + 2#64) * 8#64) 1#64
        (mWr64 (stk + ((top - 1#64) * 5#64 + 3#64) * 8#64) val
          (cGet Γc node 2#32 (fun c2 => kNext cap stk top c2 (noff + 1#64) 0#32 0#64 err))) m'
    else
      mRd64 (stk + ((top - 1#64) * 5#64 + 3#64) * 8#64) (fun c0 =>
      mRepUnshared Γc node (fun sc =>
      let ufn := if tag = 6#32 then "lk_expr_update_lam" else "lk_expr_update_forall"
      cCall1 Γc ufn t4 i64 (rt.val, node, c0, val, ()) (fun nn =>
      mRepUpdTail Γc rt.val cp.val node noff val nn sc err (fun v' e' =>
        kNext cap stk (top - 1#64) cur off up v' e')))) m'
  refine wp_join_0 (α := Unit) (fun _ => body67) (fun _ _ _ hB => ?_) (fun _ hJL => ?_)
  · refine wp_join_1 (ts := tRepUp) (fun s : Up =>
      (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2, ())) invUp
      (fun _ s _ h => hJ67 s _ h) fun _ hJb => ?_
    dsimp only [body67] at hB; apply wp_eq64
    by_cases hf0 : fst = 0#64
    · rw [ite_eq_left hf0] at hB; refine wp_jnz_t (by simp [hf0]) ?_
      mwr hB; mwr hB; cstep1 hsub hB c2; apply wp_add64
      exact hJb (top, c2, noff + 1#64, 0#32, 0#64, err) _ hB
    · rw [ite_eq_right hf0] at hB; refine wp_jnz_f (by simp [hf0]) ?_
      mrd hB c0; apply wp_sub64
      refine wp_rep_unshared hsub hB fun _ sc _ hB => ?_
      refine wp_join_1a (t := i64) (fun nn : BitVec 64 => nn)
        (fun nn m' => mRepUpdTail Γc rt.val cp.val node noff val nn sc err
          (fun v' e' => kNext cap stk (top - 1#64) cur off up v' e') m')
        (fun _ nn _ hU => wp_rep_upd_tail hsub hU fun _ v' e' _ h =>
          hJb (top - 1#64, cur, off, up, v', e') _ h) fun _ hJnn => ?_
      apply wp_eq32; by_cases h6 : tag = 6#32
      · rw [ite_eq_left h6] at hB; refine wp_jnz_t (by simp [h6]) ?_
        cstep1 hsub hB nn; exact hJnn nn _ hB
      · rw [ite_eq_right h6] at hB; refine wp_jnz_f (by simp [h6]) ?_
        cstep1 hsub hB nn; exact hJnn nn _ hB
  · apply wp_eq32; by_cases h6 : tag = 6#32
    · rw [ite_eq_left (Or.inl h6)] at hs; exact wp_jnz_t (by simp [h6]) (hJL () _ hs)
    refine wp_jnz_f (by simp [h6]) ?_; apply wp_eq32; by_cases h7 : tag = 7#32
    · rw [ite_eq_left (Or.inr h7)] at hs; exact wp_jnz_t (by simp [h7]) (hJL () _ hs)
    rw [ite_eq_right (by intro h; rcases h with h | h <;> contradiction)] at hs
    refine wp_jnz_f (by simp [h7]) ?_; clear hJL
    refine wp_join_1 (ts := tRepUp) (fun s : Up =>
      (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2, ())) invUp
      (fun _ s _ h => hJ67 s _ h) fun _ hJ8 => ?_
    apply wp_eq32; by_cases h8 : tag = 8#32
    · rw [ite_eq_left h8] at hs; refine wp_jnz_t (by simp [h8]) ?_
      refine wp_join_1 (ts := tRepUp) (fun s : Up =>
        (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2, ())) invUp
        (fun _ s _ h => hJ8 s _ h) fun _ hJl => ?_
      apply wp_eq64; by_cases hf0 : fst = 0#64
      · rw [ite_eq_left hf0] at hs; refine wp_jnz_t (by simp [hf0]) ?_
        mwr hs; mwr hs; cstep1 hsub hs c2; exact hJl (top, c2, noff, 0#32, 0#64, err) _ hs
      rw [ite_eq_right hf0] at hs; refine wp_jnz_f (by simp [hf0]) ?_
      refine wp_join_1 (ts := tRepUp) (fun s : Up =>
        (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2, ())) invUp
        (fun _ s _ h => hJl s _ h) fun _ hJl2 => ?_
      apply wp_eq64; by_cases hf1 : fst = 1#64
      · rw [ite_eq_left hf1] at hs; refine wp_jnz_t (by simp [hf1]) ?_
        mwr hs; mwr hs; cstep1 hsub hs c3; apply wp_add64
        exact hJl2 (top, c3, noff + 1#64, 0#32, 0#64, err) _ hs
      rw [ite_eq_right hf1] at hs; refine wp_jnz_f (by simp [hf1]) ?_
      mrd hs c0; mrd hs c1; apply wp_sub64
      refine wp_rep_unshared hsub hs fun _ sc _ hs => ?_
      cstep1 hsub hs nn
      exact wp_rep_upd_tail hsub hs fun _ v' e' _ h =>
        hJl2 (top - 1#64, cur, off, up, v', e') _ h
    · rw [ite_eq_right h8] at hs; refine wp_jnz_f (by simp [h8]) ?_; apply wp_sub64
      refine wp_rep_unshared hsub hs fun _ sc _ hs => ?_
      refine wp_join_1a (t := i64) (fun nn : BitVec 64 => nn)
        (fun nn m' => mRepUpdTail Γc rt.val cp.val node noff val nn sc err
          (fun v' e' => kNext cap stk (top - 1#64) cur off up v' e') m')
        (fun _ nn _ hU => wp_rep_upd_tail hsub hU fun _ v' e' _ h =>
          hJ8 (top - 1#64, cur, off, up, v', e') _ h) fun _ hJnn => ?_
      apply wp_eq32; by_cases h10 : tag = 10#32
      · rw [ite_eq_left h10] at hs; refine wp_jnz_t (by simp [h10]) ?_
        cstep1 hsub hs nn; exact hJnn nn _ hs
      · rw [ite_eq_right h10] at hs; refine wp_jnz_f (by simp [h10]) ?_
        cstep1 hsub hs nn; exact hJnn nn _ hs

public theorem wp_replace_tpl_all {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {rt e : Arg Val i64}
    {mCb : BitVec 64 → (BitVec 64 → Mem 64 → Prop) → Mem 64 → Prop}
    {KOut : BitVec 64 → Mem 64 → Prop} {kOut : Cont [i64]}
    {cbExpr : Tup Val tRepSt → Tup Cont [t1] → Expr Val Cont rs}
    (hs : mReplaceTplAll Γc rt.val e.val mCb KOut m)
    (hOut : ∀ res m', KOut res m' → kOut (res, ()) m')
    (hCb : ∀ (st : Tup Val tRepSt) (K : BitVec 64 → Mem 64 → Prop) (m' : Mem 64)
      (J : Tup Cont [t1]), mCb st.2.2.2.1 K m' → (∀ r m'', K r m'' → J.1 (r, ()) m'') →
      wp Γ Q X (cbExpr st J) m') :
    wp Γ Q X (eRepTplAll rt e cbExpr kOut) m := by
  dsimp only [mReplaceTplAll] at hs; refine wp_jnz_f rfl ?_
  refine wp_join_1 (ts := t2) (fun cp : BitVec 64 => (cp, cp, ()))
    (fun cp m' =>
      cMalloc Γc rt.val (32#64 * 40#64) (fun stk m3 =>
        if stk = 0#64 then
          cCall0 Γc "lk_rep_cache_destroy" t2 (rt.val, cp, ())
            (cFree Γc rt.val cp (KOut 0#64)) m3
        else ∃ fuel : Nat,
          mRepLoop Γc rt.val cp mCb KOut fuel 32#64 stk 0#64 e.val 0#64 0#32 0#64 0#32 m3) m')
    (fun _ cp _ hS => ?_) (fun _ hJcp => ?_)
  rotate_left
  · refine wp_jnz_t rfl ?_; cstep1 hsub hs cp; apply wp_eq64
    by_cases hcp : cp = 0#64
    · rw [ite_eq_left hcp] at hs; exact wp_jnz_t (by simp [hcp]) (hOut 0#64 _ hs)
    · rw [ite_eq_right hcp] at hs; refine wp_jnz_f (by simp [hcp]) ?_
      cstep0 hsub hs; exact hJcp cp _ hs
  cstep1 hsub hS stk0; apply wp_eq64
  by_cases hs0 : stk0 = 0#64
  · rw [ite_eq_left hs0] at hS; refine wp_jnz_t (by simp [hs0]) ?_
    refine wp_join_0 (α := Unit) (fun _ => KOut 0#64) (fun _ _ _ h => hOut 0#64 _ h)
      fun _ hJc => ?_
    refine wp_jnz_t rfl ?_; cstep0 hsub hS; cstep0 hsub hS; exact hJc () _ hS
  rw [ite_eq_right hs0] at hS; refine wp_jnz_f (by simp [hs0]) ?_; rcases hS with ⟨fuel0, hL0⟩
  let St := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
    BitVec 64 × BitVec 32
  let kFin (stk res : BitVec 64) (m1 : Mem 64) : Prop :=
    cFree Γc rt.val stk (cCall0 Γc "lk_rep_cache_destroy" t2 (rt.val, cp, ())
      (cFree Γc rt.val cp (KOut res))) m1
  let kExit (s : St) (m0 : Mem 64) : Prop :=
    if s.2.2.2.2.2.2.2 ≠ 0#32 then
      ∃ fu : Nat, mRepUnwind Γc rt.val s.2.1 (kFin s.2.1 0#64) fu s.2.2.1 m0
    else kFin s.2.1 s.2.2.2.2.2.2.1 m0
  refine wp_join_1 (ts := tRepSt) (fun s : St =>
      (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2, ())) kExit
    (fun _ s _ hEx => ?_) (fun _ hJex => ?_)
  · rcases s with ⟨cap, stk, top, cur, off, up, val, err⟩
    refine wp_join_1 (ts := t2) (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
      (fun p m' => kFin stk p.2 m') (fun _ ⟨_, res⟩ _ hF => ?_) (fun _ hJfin => ?_)
    · dsimp only [kFin] at hF; cstep0 hsub hF
      refine wp_join_0 (α := Unit) (fun _ => KOut res) (fun _ _ _ h => hOut res _ h)
        fun _ hJc => ?_
      refine wp_jnz_t rfl ?_; cstep0 hsub hF; cstep0 hsub hF; exact hJc () _ hF
    · dsimp only [kExit] at hEx; apply wp_ne32
      by_cases herr : err ≠ 0#32
      · rw [ite_eq_left herr] at hEx; rcases hEx with ⟨fu, hU⟩
        refine wp_jnz_t (by simp [herr]) ?_
        exact wp_rep_unwind hsub hU fun t' _ hF => hJfin (t', 0#64) _ hF
      · rw [ite_eq_right herr] at hEx
        exact wp_jnz_f (by simp [herr]) (hJfin (top, val) _ hEx)
  refine wp_while_1 (ts := tRepSt) (α := Nat × St)
    (fun s => (s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
      s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2, ())) (fun s => s.1)
    (fun s m' => mRepLoop Γc rt.val cp mCb KOut s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
      s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2 m')
    (fun _L hL => hL (fuel0, (32#64, stk0, 0#64, e.val, 0#64, 0#32, 0#64, 0#32)) _ hL0)
    fun _L ⟨n, cap, stk, top, cur, off, up, val, err⟩ _ hInv ih => ?_
  cases n with
  | zero =>
    clear ih; dsimp only [mRepLoop] at hInv; apply wp_eq32; by_cases herr : err = 0#32
    · rw [ite_eq_left herr] at hInv; rcases hInv with ⟨hup, htop, hEx⟩
      refine wp_jnz_t (by simp [herr]) ?_
      refine wp_join_1 (ts := tRepSt) (fun s : St =>
        (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
          s.2.2.2.2.2.2.2, ())) (fun _ _ => False) (fun _ _ _ h => h.elim) fun _ _ => ?_
      apply wp_eq32; refine wp_jnz_f (by simp [hup]) ?_; apply wp_eq64
      exact wp_jnz_t (by simp [htop]) (hJex (cap, stk, top, cur, off, up, val, err) _ hEx)
    · rw [ite_eq_right herr] at hInv
      exact wp_jnz_f (by simp [herr]) (hJex (cap, stk, top, cur, off, up, val, err) _ hInv)
  | succ n' =>
    dsimp only [mRepLoop] at hInv; rcases hInv with ⟨herr, hInv⟩
    apply wp_eq32; refine wp_jnz_t (by simp [herr]) ?_
    let invN := fun (s : St) (m' : Mem 64) =>
      mRepLoop Γc rt.val cp mCb KOut n' s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
        s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2 m'
    refine wp_join_1 (ts := tRepSt) (fun s : St =>
      (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2, ())) invN (fun _ s _ h => ih (n', s) _ (Nat.lt_succ_self n') h)
      fun _ hJst => ?_
    apply wp_eq32
    by_cases hup : up = 0#32
    · rw [ite_eq_left hup] at hInv; refine wp_jnz_t (by simp [hup]) ?_
      let Dn := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 64 × BitVec 32
      let invDn (d : Dn) (m' : Mem 64) : Prop :=
        mRepLoop Γc rt.val cp mCb KOut n' d.1 d.2.1 d.2.2.1 d.2.2.2.1 off
          d.2.2.2.2.1 d.2.2.2.2.2.1 d.2.2.2.2.2.2 m'
      refine wp_join_1 (ts := tRepDn) (fun d : Dn =>
          (d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2, ())) invDn
        (fun _ d _ h => hJst (d.1, d.2.1, d.2.2.1, d.2.2.2.1, off, d.2.2.2.2.1,
          d.2.2.2.2.2.1, d.2.2.2.2.2.2) _ h) fun _ hJdn => ?_
      refine wp_jnz_f rfl ?_
      let kLook (sc : BitVec 32) (hit : BitVec 64) (m2 : Mem 64) : Prop :=
        if hit ≠ 0#64 then cInc Γc hit (invDn (cap, stk, top, cur, 1#32, hit, err)) m2
        else mCb cur (fun r m3 =>
          if r = 2#64 then invDn (cap, stk, top, cur, up, val, 1#32) m3
          else if r ≠ 0#64 then
            mRepCacheIns Γc rt.val cp cur off r sc (invDn (cap, stk, top, cur, 1#32, r, err)) m3
          else cTag Γc cur (fun tag m4 =>
            if tag.ule 4#32 = true ∨ tag = 9#32 then
              cInc Γc cur (mRepCacheIns Γc rt.val cp cur off cur sc
                (invDn (cap, stk, top, cur, 1#32, cur, err))) m4
            else
              let kPush (cap' stk' : BitVec 64) (m5 : Mem 64) : Prop :=
                let base := top * 5#64
                mWr64 (stk' + base * 8#64) cur
                  (mWr64 (stk' + (base + 1#64) * 8#64) off
                  (mWr64 (stk' + (base + 2#64) * 8#64) 0#64
                  (mWr64 (stk' + (base + 3#64) * 8#64) 0#64
                  (mWr64 (stk' + (base + 4#64) * 8#64) 0#64 (fun m6 =>
                    let idx : BitVec 32 :=
                      if tag = 5#32 then 0#32
                      else if tag = 6#32 ∨ tag = 7#32 ∨ tag = 8#32 ∨ tag = 10#32 then 1#32
                      else 2#32
                    cGet Γc cur idx (fun ch =>
                      invDn (cap', stk', top + 1#64, ch, up, val, err)) m6))))) m5
              if top = cap then
                let ncap := cap <<< (1 : Nat)
                if ncap.ule cap = true then invDn (cap, stk, top, cur, up, val, 1#32) m4
                else if (0x1000000#64 : BitVec 64).ult ncap = true then
                  invDn (cap, stk, top, cur, up, val, 1#32) m4
                else cCall1 Γc "c0_mheap_realloc" t3 i64 (rt.val, stk, ncap * 40#64, ())
                  (fun ns m5 =>
                    if ns = 0#64 then invDn (cap, stk, top, cur, up, val, 1#32) m5
                    else kPush ncap ns m5) m4
              else kPush cap stk m4) m3) m2
      refine wp_join_1 (fun p : BitVec 32 × BitVec 64 => (p.1, p.2, ()))
        (fun p m' => kLook p.1 p.2 m') (fun _ ⟨sc, hit⟩ _ hLk => ?_) (fun _ hJlk => ?_)
      rotate_left
      · refine wp_jnz_t rfl ?_; cstep1 hsub hInv u; apply wp_eq32
        by_cases hu : u = 0#32
        · rw [ite_eq_left hu] at hInv; refine wp_jnz_t (by simp [hu]) ?_
          apply wp_trunc64_32; cstep1 hsub hInv hit; exact hJlk (1#32, hit) _ hInv
        · rw [ite_eq_right hu] at hInv; exact wp_jnz_f (by simp [hu]) (hJlk (0#32, 0#64) _ hInv)
      dsimp only [kLook] at hLk
      refine wp_join_1 (ts := tRepDn) (fun d : Dn =>
        (d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2, ())) invDn
        (fun _ d _ h => hJdn d _ h) fun _ hJdn2 => ?_
      apply wp_ne64; by_cases hhit : hit ≠ 0#64
      · rw [ite_eq_left hhit] at hLk; refine wp_jnz_t (by simp [hhit]) ?_
        cstep0 hsub hLk; exact hJdn2 (cap, stk, top, cur, 1#32, hit, err) _ hLk
      rw [ite_eq_right hhit] at hLk; refine wp_jnz_f (by simp [hhit]) ?_
      refine wp_join_1a (fun r : BitVec 64 => r)
        (fun r m3 =>
          if r = 2#64 then invDn (cap, stk, top, cur, up, val, 1#32) m3
          else if r ≠ 0#64 then
            mRepCacheIns Γc rt.val cp cur off r sc (invDn (cap, stk, top, cur, 1#32, r, err)) m3
          else cTag Γc cur (fun tag m4 =>
            if tag.ule 4#32 = true ∨ tag = 9#32 then
              cInc Γc cur (mRepCacheIns Γc rt.val cp cur off cur sc
                (invDn (cap, stk, top, cur, 1#32, cur, err))) m4
            else
              let kPush (cap' stk' : BitVec 64) (m5 : Mem 64) : Prop :=
                let base := top * 5#64
                mWr64 (stk' + base * 8#64) cur
                  (mWr64 (stk' + (base + 1#64) * 8#64) off
                  (mWr64 (stk' + (base + 2#64) * 8#64) 0#64
                  (mWr64 (stk' + (base + 3#64) * 8#64) 0#64
                  (mWr64 (stk' + (base + 4#64) * 8#64) 0#64 (fun m6 =>
                    let idx : BitVec 32 :=
                      if tag = 5#32 then 0#32
                      else if tag = 6#32 ∨ tag = 7#32 ∨ tag = 8#32 ∨ tag = 10#32 then 1#32
                      else 2#32
                    cGet Γc cur idx (fun ch =>
                      invDn (cap', stk', top + 1#64, ch, up, val, err)) m6))))) m5
              if top = cap then
                let ncap := cap <<< (1 : Nat)
                if ncap.ule cap = true then invDn (cap, stk, top, cur, up, val, 1#32) m4
                else if (0x1000000#64 : BitVec 64).ult ncap = true then
                  invDn (cap, stk, top, cur, up, val, 1#32) m4
                else cCall1 Γc "c0_mheap_realloc" t3 i64 (rt.val, stk, ncap * 40#64, ())
                  (fun ns m5 =>
                    if ns = 0#64 then invDn (cap, stk, top, cur, up, val, 1#32) m5
                    else kPush ncap ns m5) m4
              else kPush cap stk m4) m3)
        (fun _ r _ hR => ?_)
        (fun Jcb hJcb => hCb (cap, stk, top, cur, off, up, val, err, ()) _ _ (Jcb, ()) hLk hJcb)
      refine wp_join_1 (ts := tRepDn) (fun d : Dn =>
        (d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2, ())) invDn
        (fun _ d _ h => hJdn2 d _ h) fun _ hJdn3 => ?_
      apply wp_eq64; by_cases hr2 : r = 2#64
      · rw [ite_eq_left hr2] at hR
        exact wp_jnz_t (by simp [hr2]) (hJdn3 (cap, stk, top, cur, up, val, 1#32) _ hR)
      rw [ite_eq_right hr2] at hR; refine wp_jnz_f (by simp [hr2]) ?_
      refine wp_join_1 (ts := tRepDn) (fun d : Dn =>
        (d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2, ())) invDn
        (fun _ d _ h => hJdn3 d _ h) fun _ hJdn4 => ?_
      apply wp_ne64; by_cases hr0 : r ≠ 0#64
      · rw [ite_eq_left hr0] at hR; refine wp_jnz_t (by simp [hr0]) ?_
        exact wp_rep_cache_ins hsub hR fun _ _ h => hJdn4 (cap, stk, top, cur, 1#32, r, err) _ h
      rw [ite_eq_right hr0] at hR; refine wp_jnz_f (by simp [hr0]) ?_
      cstep1 hsub hR tag
      refine wp_join_1 (ts := tRepDn) (fun d : Dn =>
        (d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2, ())) invDn
        (fun _ d _ h => hJdn4 d _ h) fun _ hJdn5 => ?_
      refine wp_join_0 (α := Unit) (fun _ => cInc Γc cur (mRepCacheIns Γc rt.val cp cur off cur sc
        (invDn (cap, stk, top, cur, 1#32, cur, err))))
        (fun _ _ _ hL => by
          cstep0 hsub hL
          exact wp_rep_cache_ins hsub hL fun _ _ h =>
            hJdn5 (cap, stk, top, cur, 1#32, cur, err) _ h) fun _ hJlf => ?_
      apply wp_ule32; by_cases h4 : tag.ule 4#32 = true
      · rw [ite_eq_left (Or.inl h4)] at hR; exact wp_jnz_t h4 (hJlf () _ hR)
      refine wp_jnz_f (Bool.eq_false_iff.mpr h4) ?_; apply wp_eq32; by_cases h9 : tag = 9#32
      · rw [ite_eq_left (Or.inr h9)] at hR; exact wp_jnz_t (by simp [h9]) (hJlf () _ hR)
      rw [ite_eq_right (by intro h; rcases h with h | h <;> contradiction)] at hR
      refine wp_jnz_f (by simp [h9]) ?_; clear hJlf
      exact wp_rep_push_frame hsub
        (fun a b c d e f g h _ hm => ih (n', (a, b, c, d, e, f, g, h)) _ (Nat.lt_succ_self n') hm)
        (fun a b c d f g h _ hm => hJdn5 (a, b, c, d, f, g, h) _ hm) hR
    · clear ih; rw [ite_eq_right hup] at hInv; rcases hInv with ⟨htop, hInv⟩
      refine wp_jnz_f (by simp [hup]) ?_; apply wp_eq64; refine wp_jnz_f (by simp [htop]) ?_
      apply wp_sub64; apply wp_mul64; mrd hInv node; mrd hInv noff; mrd hInv fst
      cstep1 hsub hInv tag
      refine wp_join_1 (ts := tRepUp) (fun s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
          BitVec 64 × BitVec 32 => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2, ()))
        (fun s m' => mRepLoop Γc rt.val cp mCb KOut n' cap stk s.1 s.2.1 s.2.2.1
          s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 m')
        (fun _ s _ h => hJst (cap, stk, s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1,
          s.2.2.2.2.2) _ h)
        fun _ hJua => wp_rep_ascend_step hsub (fun c d e f g h _ hm => hJua (c, d, e, f, g, h) _ hm)
          hInv

public theorem wp_lctx_new1 {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {rt pool : Arg Val i64}
    {K0 : Mem 64 → Prop} {K1 : BitVec 64 → Mem 64 → Prop}
    {b : Tup Cont [[.bool, i64, i32]] → Tup Val [.bool, i64, i32] → Expr Val Cont rs}
    (hs : cMalloc Γc rt.val 24#64 (fun lc m1 =>
      if lc = 0#64 then K0 m1 else cCall0 Γc "lk_lctx_init" t2 (lc, pool.val, ()) (K1 lc) m1) m)
    (h0 : ∀ m' (J : Cont [.bool, i64, i32]), K0 m' →
      wp Γ Q X (b (J, ()) (false, 0#64, 1#32, ())) m')
    (hne : ∀ lc m' (J : Cont [.bool, i64, i32]), lc ≠ 0#64 → K1 lc m' →
      wp Γ Q X (b (J, ()) (true, lc, 0#32, ())) m') :
    wp Γ Q X (.group (sig := [[.bool, i64, i32]]) (fun J => .cons (b J) .nil) fun J =>
      .call "c0_mheap_malloc" (as := t2) (bs := t1) (rt, .imm 24#64, ()) fun r =>
        .let_ (Op.mk (.eq i64) (.var r.1, .imm 0#64, ())) fun c =>
          .jnz (.var c.1) (.jump J.1 (.imm false, .imm 0#64, .imm 1#32, ()))
            (.call "lk_lctx_init" (as := t2) (bs := []) (.var r.1, pool, ()) fun _ =>
              .jump J.1 (.imm true, .var r.1, .imm 0#32, ()))) m :=
  wp_lctx_new_group hsub hs h0 hne

/-! ## 2. `replace_all_nested`, `run`, `mk_aux_rec_name_map`, `restore_nested_step`,
`restore_nested` (`5` Functions) -/

public section

/-- Callback CPS of `elim_nested_inductive_fn::replace_all_nested` inside `replace_tpl_all`. -/
@[expose] def lkReplaceAllNestedCb (Γc : Env) (rt ctx cur : BitVec 64)
    (K : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd64 ctx (fun st =>
  mRd64 (ctx + 8#64) (fun lctx =>
  mRd64 (ctx + 16#64) (fun asVec =>
  cCall Γc "lean__elim_nested_inductive_fn__replace_if_nested" t5 tExpOE
    (rt, st, lctx, asVec, cur, ()) (fun (ok, hasV, v, err, ()) m1 =>
      if ok = false then mWr32 (ctx + 24#64) err (K 2#64) m1
      else if hasV = true then cDec Γc rt 1#64 (K v) m1
      else K 0#64 m1)))) m

/-- Exact exit-free WP contract for `elim_nested_inductive_fn::replace_all_nested`. -/
@[expose] def lkReplaceAllNestedSpec (Γc : Env) : Spec t5 tExpE :=
  fun (rt, st, lctx, asVec, e, ()) m Q _ =>
    cMalloc Γc rt 32#64 (fun ctx m1 =>
      if ctx = 0#64 then Q (false, 0#64, 1#32, ()) m1
      else
        mWr64 ctx st (mWr64 (ctx + 8#64) lctx (mWr64 (ctx + 16#64) asVec
          (mWr32 (ctx + 24#64) 0#32 (mWr32 (ctx + 28#64) 0#32
            (mReplaceTplAll Γc rt e (lkReplaceAllNestedCb Γc rt ctx) (fun res m2 =>
              if res = 0#64 then
                mRd32 (ctx + 24#64) (fun ec m3 =>
                  if ec ≠ 0#32 then
                    mRd32 (ctx + 24#64) (fun ec2 =>
                      cFree Γc rt ctx (fun m4 => Q (false, 0#64, ec2, ()) m4)) m3
                  else cFree Γc rt ctx (fun m4 => Q (false, 0#64, 1#32, ()) m4) m3) m2
              else cFree Γc rt ctx (fun m3 => Q (true, res, 0#32, ()) m3) m2)))))) m1) m

theorem lean__elim_nested_inductive_fn__replace_all_nested_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkReplaceAllNestedSpec Γc xs m Q X →
      Func.wp Γ lean__elim_nested_inductive_fn__replace_all_nested.body xs m Q X := by
  dsimp [lean__elim_nested_inductive_fn__replace_all_nested]
  rintro ⟨rt, st, lctx, asVec, e, ⟨⟩⟩ m Q X hs
  unfold Func.wp lean__elim_nested_inductive_fn__replace_all_nested_body
  dsimp only [lkReplaceAllNestedSpec] at hs
  refine wp_raw_alloc_group hsub hs
    (fun _ _ hs => by rw [ite_eq_left rfl] at hs; err_dtor; exact hs)
    (fun ctx _ _ hc0 hs => ?_)
  rw [ite_eq_right hc0] at hs; ok_move
  mwr hs; mwr hs; mwr hs; mwr hs; mwr hs
  refine wp_join_1a (fun res : BitVec 64 => res)
    (fun res m2 =>
      if res = 0#64 then
        mRd32 (ctx + 24#64) (fun ec m3 =>
          if ec ≠ 0#32 then
            mRd32 (ctx + 24#64) (fun ec2 =>
              cFree Γc rt ctx (fun m4 => Q (false, 0#64, ec2, ()) m4)) m3
          else cFree Γc rt ctx (fun m4 => Q (false, 0#64, 1#32, ()) m4) m3) m2
      else cFree Γc rt ctx (fun m3 => Q (true, res, 0#32, ()) m3) m2)
    (fun _ res _ hR => ?_) (fun kOut hKout => ?_)
  · apply wp_eq64; by_cases hr0 : res = 0#64
    · rw [ite_eq_left hr0] at hR; refine wp_jnz_t (by simp [hr0]) ?_
      refine wp_join_1a (fun ec : BitVec 32 => ec)
        (fun ec m' => cFree Γc rt ctx (fun m4 => Q (false, 0#64, ec, ()) m4) m')
        (fun _ ec _ hF => by cstep0 hsub hF; exact hF) fun _ hJec => ?_
      mrd hR ec; apply wp_ne32; by_cases hec : ec ≠ 0#32
      · rw [ite_eq_left hec] at hR; refine wp_jnz_t (by simp [hec]) ?_
        mrd hR ec2; exact hJec ec2 _ hR
      · rw [ite_eq_right hec] at hR; exact wp_jnz_f (by simp [hec]) (hJec 1#32 _ hR)
    · rw [ite_eq_right hr0] at hR; refine wp_jnz_f (by simp [hr0]) ?_; cstep0 hsub hR; exact hR
  · apply wp_replace_tpl_all hsub; · exact hs
    · exact hKout
    intro stRep K m' J hCb hJ
    dsimp only [lkReplaceAllNestedCb] at hCb
    mrd hCb st'; mrd hCb lc'; mrd hCb av'; cstepOE hsub hCb ok hasV v err
    cases ok
    · simp only [↓reduceIte] at hCb; refine wp_jnz_f rfl ?_; mwr hCb
      refine wp_join_0 (α := Unit) (fun _ => K 2#64) (fun _ _ _ h => hJ 2#64 _ h) fun _ hJd => ?_
      exact wp_jnz_f rfl (hJd () _ hCb)
    simp only [Bool.true_eq_false, ↓reduceIte] at hCb; refine wp_jnz_t rfl ?_
    refine wp_join_1 (fun s : Bool × Bool × BitVec 64 × BitVec 32 =>
        (s.1, s.2.1, s.2.2.1, s.2.2.2, ()))
      (fun s m'' => s = (false, false, 0#64, 0#32) ∧
        (if hasV = true then cDec Γc rt 1#64 (K v) m'' else K 0#64 m''))
      (fun _ _ _ ⟨rfl, hH⟩ => ?_)
      (fun _ hJm => wp_jnz_t rfl (hJm (false, false, 0#64, 0#32) _ ⟨rfl, hCb⟩))
    cases hasV
    · simp only [Bool.false_eq_true, ↓reduceIte] at hH; refine wp_jnz_f rfl ?_
      refine wp_join_0 (α := Unit) (fun _ => K 0#64) (fun _ _ _ h => hJ 0#64 _ h) fun _ hJd => ?_
      exact wp_jnz_f rfl (hJd () _ hH)
    · simp only [↓reduceIte] at hH; refine wp_jnz_t rfl ?_; cdec hsub hH; exact hJ v _ hH

/-- Inner constructor-rewriting loop of `elim_nested_inductive_fn::run`. -/
@[expose] def lkRunCtorsLoop (Γc : Env) (rt st t0 it newCtors : BitVec 64)
    (Q : Post tExpE) (KDone : Mem 64 → Prop) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, cs, m => (cs = 0#64 ∨ isTaggedScalar cs = true) ∧ KDone m
  | n + 1, cs, m =>
    cs ≠ 0#64 ∧ isTaggedScalar cs = false ∧
    let cleanBase (ec : BitVec 32) (m' : Mem 64) : Prop :=
      cDelVec Γc rt newCtors (cDecMany Γc rt [it, t0]
        (fun m1 => Q (false, 0#64, ec, ()) m1)) m'
    cCall1 Γc "lk_list_head" t1 i64 (cs, ()) (fun cd =>
    cCall1 Γc "lk_ctor_decl_name" t1 i64 (cd, ()) (fun cn =>
    mRd64 (st + 8#64) (fun pool =>
    cMalloc Γc rt 24#64 (fun lc m1 =>
      if lc = 0#64 then cDec Γc rt 1#64 (cleanBase 1#32) m1
      else
        cCall0 Γc "lk_lctx_init" t2 (lc, pool, ()) (fun m2 =>
          cCall1 Γc "lk_ind_objvec_new" t1 i64 (rt, ()) (fun asVec m3 =>
            if asVec = 0#64 then cDelLctx Γc rt lc (cDec Γc rt 1#64 (cleanBase 1#32)) m3
            else
              cCall1 Γc "lk_ctor_decl_type" t1 i64 (cd, ()) (fun cty =>
              cCall Γc "lean__elim_nested_inductive_fn__get_params" t5 tExpE
                (rt, st, cty, lc, asVec, ()) (fun (okP, cty1, errP, ()) m4 =>
                  if okP = false then
                    cDelVec Γc rt asVec (cDelLctx Γc rt lc (cDec Γc rt 1#64 (cleanBase errP))) m4
                  else
                    cCall Γc "lean__elim_nested_inductive_fn__replace_all_nested" t5 tExpE
                      (rt, st, lc, asVec, cty1, ()) (fun (okR, cty2, errR, ()) m5 =>
                        if okR = false then
                          cDec Γc rt cty1 (cDelVec Γc rt asVec
                            (cDelLctx Γc rt lc (cDec Γc rt 1#64 (cleanBase errR)))) m5
                        else
                          mRd64 (asVec + 8#64) (fun asSz =>
                          mRd64 asVec (fun asD =>
                          mLctxMkBinder Γc "lk_lctx_mk_pi" rt lc asSz asD cty2
                            (fun ec => cDecMany Γc rt [cty2, cty1] (cDelVec Γc rt asVec
                              (cDelLctx Γc rt lc (cDec Γc rt 1#64 (cleanBase ec)))))
                            (fun newCty =>
                              cDecMany Γc rt [1#64, cty2, cty1] (cDelVec Γc rt asVec
                                (cDelLctx Γc rt lc (cInc Γc cn
                                  (cCall1 Γc "lk_ctor_decl_mk" t3 i64 (rt, cn, newCty, ())
                                    (fun ncd m6 =>
                                      if ncd = 0#64 then cDec Γc rt 1#64 (cleanBase 1#32) m6
                                      else cCall1 Γc "lk_ind_objvec_push_owned" t3 i32
                                        (rt, newCtors, ncd, ()) (fun okPush m7 =>
                                          if okPush = 0#32 then
                                            cDecMany Γc rt [1#64, 1#64] (cleanBase 1#32) m7
                                          else cCall1 Γc "lk_list_tail" t1 i64 (cs, ()) (fun cs' =>
                                            cDecMany Γc rt [1#64, 1#64]
                                              (lkRunCtorsLoop Γc rt st t0 it newCtors Q KDone n
                                                cs')) m7) m6)))))))) m5) m4)) m3) m2) m1)))) m

/-- Outer inductive-type loop of `elim_nested_inductive_fn::run`. -/
@[expose] def lkRunOuterLoop (Γc : Env) (rt st t0 : BitVec 64) (Q : Post tExpE) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, idx, m =>
    mRd64 (st + 208#64) (fun ntSz m1 =>
      idx.ult ntSz = false ∧
      mRd64 (st + 200#64) (fun ntD =>
      mRd64 (st + 208#64) (fun ntSz2 =>
      cCall1 Γc "lk_ind_vec_to_list" t3 i64 (rt, ntD, ntSz2, ()) (fun typesList m2 =>
        if typesList = 0#64 then cDec Γc rt t0 (fun m3 => Q (false, 0#64, 1#32, ()) m3) m2
        else
          mRd64 (st + 72#64) (fun lps1 =>
          cInc Γc lps1 (mRd64 (st + 72#64) (fun lps2 =>
          mRd64 (st + 80#64) (fun np =>
          cCall1 Γc "lk_box" t1 i64 (np, ()) (fun npBox =>
          mRd32 (st + 88#64) (fun isUns =>
          cCall1 Γc "lk_decl_mk_induct" [i64, i64, i64, i64, i32] i64
            (rt, lps2, npBox, typesList, isUns, ()) (fun decl m3 =>
              cDecMany Γc rt [1#64, t0] (fun m4 =>
                if decl = 0#64 then Q (false, 0#64, 1#32, ()) m4
                else Q (true, decl, 0#32, ()) m4) m3))))))) m2))) m1) m
  | n + 1, idx, m =>
    mRd64 (st + 208#64) (fun ntSz m1 =>
      idx.ult ntSz = true ∧
      mRd64 (st + 200#64) (fun ntD =>
      mRd64 (ntD + idx * 8#64) (fun it =>
      cInc Γc it (cCall1 Γc "lk_ind_objvec_new" t1 i64 (rt, ()) (fun newCtors m2 =>
        if newCtors = 0#64 then cDecMany Γc rt [it, t0] (fun m3 => Q (false, 0#64, 1#32, ()) m3) m2
        else
          cCall1 Γc "lk_indtype_ctors" t1 i64 (it, ()) (fun cs0 m3 =>
            ∃ fuelC : Nat,
              lkRunCtorsLoop Γc rt st t0 it newCtors Q (fun m4 =>
                mRd64 newCtors (fun ncD =>
                mRd64 (newCtors + 8#64) (fun ncSz =>
                cCall1 Γc "lk_ind_vec_to_list" t3 i64 (rt, ncD, ncSz, ()) (fun ncList m5 =>
                  if ncList = 0#64 then
                    cDelVec Γc rt newCtors (cDecMany Γc rt [it, t0]
                      (fun m6 => Q (false, 0#64, 1#32, ()) m6)) m5
                  else
                    mFlag Γc "lk_indtype_is_impredicative" it (fun f0 =>
                    mFlag Γc "lk_indtype_is_k" it (fun f1 =>
                    mFlag Γc "lk_indtype_has_projections" it (fun f2 =>
                    mFlag Γc "lk_indtype_has_eta" it (fun f3 =>
                    mFlag Γc "lk_indtype_has_large_elim" it (fun f4 =>
                      let flags := (((f0 ||| (f1 <<< (1 : Nat))) ||| (f2 <<< (2 : Nat))) |||
                        (f3 <<< (3 : Nat))) ||| (f4 <<< (4 : Nat))
                      cCall1 Γc "lk_indtype_name" t1 i64 (it, ()) (fun itNm =>
                      cInc Γc itNm (cCall1 Γc "lk_indtype_type" t1 i64 (it, ()) (fun itTy =>
                      cInc Γc itTy (cCall1 Γc "lk_indtype_mk_flags" [i64, i64, i64, i64, i32] i64
                        (rt, itNm, itTy, ncList, flags, ()) (fun newIt m6 =>
                          if newIt = 0#64 then
                            cDec Γc rt 1#64 (cDelVec Γc rt newCtors (cDecMany Γc rt [it, t0]
                              (fun m7 => Q (false, 0#64, 1#32, ()) m7))) m6
                          else
                            mRd64 (st + 200#64) (fun d1 =>
                            mRd64 (d1 + idx * 8#64) (fun oldIt =>
                            mRd64 (st + 200#64) (fun d2 =>
                            mWr64 (d2 + idx * 8#64) newIt (cDec Γc rt oldIt
                              (cDecMany Γc rt [1#64, 1#64] (cDelVec Γc rt newCtors
                                (cDec Γc rt it (lkRunOuterLoop Γc rt st t0 Q n (idx + 1#64)))))))))
                              m6)))))))))) m5))) m4) fuelC cs0 m3) m2)))) m1) m

/-- Exact exit-free WP contract for `elim_nested_inductive_fn::run`. -/
@[expose] def lkNestedRunSpec (Γc : Env) : Spec t2 tExpE :=
  fun (rt, st, ()) m Q _ =>
    mRd64 (st + 208#64) (fun ntSz m1 =>
      if ntSz = 0#64 then Q (false, 0#64, 2#32, ()) m1
      else
        mRd64 (st + 200#64) (fun ntD =>
        mRd64 (ntD + 0#64 * 8#64) (fun nt0 =>
        cCall1 Γc "lk_indtype_type" t1 i64 (nt0, ()) (fun ty0 =>
        cCall Γc "lean__elim_nested_inductive_fn__get_params" t5 tExpE
          (rt, st, ty0, st + 48#64, st + 128#64, ()) (fun (okG, t0, errG, ()) m2 =>
            if okG = false then Q (false, 0#64, errG, ()) m2
            else ∃ fuel : Nat, lkRunOuterLoop Γc rt st t0 Q fuel 0#64 m2)))) m1) m

theorem lean__elim_nested_inductive_fn__run_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkNestedRunSpec Γc xs m Q X →
      Func.wp Γ lean__elim_nested_inductive_fn__run.body xs m Q X := by
  dsimp [lean__elim_nested_inductive_fn__run]; rintro ⟨rt, st, ⟨⟩⟩ m Q X hs
  unfold Func.wp lean__elim_nested_inductive_fn__run_body; dsimp only [lkNestedRunSpec] at hs
  mrd hs ntSz; apply wp_eq64
  by_cases h0 : ntSz = 0#64
  · rw [ite_eq_left h0] at hs; exact wp_jnz_t (by simp [h0]) hs
  rw [ite_eq_right h0] at hs; refine wp_jnz_f (by simp [h0]) ?_
  mrd hs ntD; mrd hs nt0; cstep1 hsub hs ty0; cstepE hsub hs okG t0 errG
  cases okG
  · simp only [↓reduceIte] at hs; err_dtor; exact hs
  simp only [Bool.true_eq_false, ↓reduceIte] at hs; ok_move; rcases hs with ⟨fuel, hL0⟩
  refine wp_while_1 (ts := t1) (α := Nat × BitVec 64) (fun s => (s.2, ())) (fun s => s.1)
    (fun s m' => lkRunOuterLoop Γc rt st t0 Q s.1 s.2 m')
    (fun _L hL => hL (fuel, 0#64) _ hL0) fun _L ⟨n, idx⟩ _ hInv ih => ?_
  cases n with
  | zero =>
    clear ih; mrd hInv ntSz; rcases hInv with ⟨hF, hInv⟩; apply wp_ult64; refine wp_jnz_f hF ?_
    mrd hInv ntD; mrd hInv ntSz2
    refine wp_try_adopt_step hsub hInv
      (fun _ _ hInv => by rw [ite_eq_left rfl] at hInv; err_dtor; cdec hsub hInv; exact hInv)
      (fun typesList _ _ hn hInv => ?_)
    rw [ite_eq_right hn] at hInv; ok_move
    mrd hInv lps1; cstep0 hsub hInv; mrd hInv lps2; mrd hInv np; cstep1 hsub hInv npBox
    mrd hInv isUns
    refine wp_try_adopt_step hsub hInv
      (fun _ _ hInv => by
        cdec_many hsub hInv; rw [ite_eq_left rfl] at hInv; exact hInv)
      (fun decl _ _ hd0 hInv => by
        cdec_many hsub hInv; rw [ite_eq_right hd0] at hInv; exact hInv)
  | succ n' =>
    mrd hInv ntSz; rcases hInv with ⟨hT, hInv⟩; apply wp_ult64; refine wp_jnz_t hT ?_
    mrd hInv ntD; mrd hInv it; cstep0 hsub hInv
    refine wp_vec_new_group hsub hInv
      (fun _ _ hInv => by
        clear ih; rw [ite_eq_left rfl] at hInv; err_dtor; cdec_many hsub hInv; exact hInv)
      (fun newCtors _ _ hnc0 hInv => ?_)
    rw [ite_eq_right hnc0] at hInv; ok_move
    cstep1 hsub hInv cs0; rcases hInv with ⟨fuelC, hC0⟩
    let KDone (m4 : Mem 64) : Prop :=
      mRd64 newCtors (fun ncD => mRd64 (newCtors + 8#64) (fun ncSz =>
        cCall1 Γc "lk_ind_vec_to_list" t3 i64 (rt, ncD, ncSz, ()) (fun ncList m5 =>
          if ncList = 0#64 then
            cDelVec Γc rt newCtors (cDecMany Γc rt [it, t0]
              (fun m6 => Q (false, 0#64, 1#32, ()) m6)) m5
          else
            mFlag Γc "lk_indtype_is_impredicative" it (fun f0 =>
            mFlag Γc "lk_indtype_is_k" it (fun f1 =>
            mFlag Γc "lk_indtype_has_projections" it (fun f2 =>
            mFlag Γc "lk_indtype_has_eta" it (fun f3 =>
            mFlag Γc "lk_indtype_has_large_elim" it (fun f4 =>
              let flags := (((f0 ||| (f1 <<< (1 : Nat))) ||| (f2 <<< (2 : Nat))) |||
                (f3 <<< (3 : Nat))) ||| (f4 <<< (4 : Nat))
              cCall1 Γc "lk_indtype_name" t1 i64 (it, ()) (fun itNm =>
              cInc Γc itNm (cCall1 Γc "lk_indtype_type" t1 i64 (it, ()) (fun itTy =>
              cInc Γc itTy (cCall1 Γc "lk_indtype_mk_flags" [i64, i64, i64, i64, i32] i64
                (rt, itNm, itTy, ncList, flags, ()) (fun newIt m6 =>
                  if newIt = 0#64 then
                    cDec Γc rt 1#64 (cDelVec Γc rt newCtors (cDecMany Γc rt [it, t0]
                      (fun m7 => Q (false, 0#64, 1#32, ()) m7))) m6
                  else
                    mRd64 (st + 200#64) (fun d1 =>
                    mRd64 (d1 + idx * 8#64) (fun oldIt =>
                    mRd64 (st + 200#64) (fun d2 =>
                    mWr64 (d2 + idx * 8#64) newIt (cDec Γc rt oldIt
                      (cDecMany Γc rt [1#64, 1#64] (cDelVec Γc rt newCtors
                        (cDec Γc rt it (lkRunOuterLoop Γc rt st t0 Q n' (idx + 1#64)))))))))
                      m6)))))))))) m5))) m4
    refine wp_while_1 (ts := t1) (α := Nat × BitVec 64) (fun s => (s.2, ())) (fun s => s.1)
      (fun s m' => lkRunCtorsLoop Γc rt st t0 it newCtors Q KDone s.1 s.2 m')
      (fun _LC hLC => hLC (fuelC, cs0) _ hC0) fun _LC ⟨nc, cs⟩ _ hC ihC => ?_
    cases nc with
    | zero =>
      clear ihC; rcases hC with ⟨hnil, hD⟩
      refine wp_is_cons (b := false) hnil fun _ => ?_; refine wp_jnz_f rfl ?_
      dsimp only [KDone] at hD; mrd hD ncD; mrd hD ncSz
      refine wp_try_adopt_step hsub hD
        (fun _ _ hD => by
          clear ih; rw [ite_eq_left rfl] at hD; err_dtor
          cstep0 hsub hD; cdec_many hsub hD; exact hD)
        (fun ncList _ _ hn hD => ?_)
      rw [ite_eq_right hn] at hD; ok_move
      refine wp_jflag hsub hD fun _ f0 _ hD => ?_
      refine wp_jflag hsub hD fun _ f1 _ hD => ?_; pure_ops
      refine wp_jflag hsub hD fun _ f2 _ hD => ?_; pure_ops
      refine wp_jflag hsub hD fun _ f3 _ hD => ?_; pure_ops
      refine wp_jflag hsub hD fun _ f4 _ hD => ?_; pure_ops
      cstep1 hsub hD itNm; cstep0 hsub hD; cstep1 hsub hD itTy; cstep0 hsub hD
      refine wp_try_adopt_step hsub hD
        (fun _ _ hD => by
          clear ih; rw [ite_eq_left rfl] at hD; err_dtor
          cdec hsub hD; cstep0 hsub hD; cdec_many hsub hD; exact hD)
        (fun newIt _ _ hn hD => ?_)
      rw [ite_eq_right hn] at hD; ok_move
      mrd hD d1; mrd hD oldIt; mrd hD d2; mwr hD; cdec hsub hD; pure_ops
      cdec_many hsub hD; cstep0 hsub hD; cdec hsub hD
      exact ih (n', idx + 1#64) _ (Nat.lt_succ_self n') hD
    | succ nc' =>
      clear ih; rcases hC with ⟨hne, hns, hC⟩
      refine wp_is_cons (b := true) ⟨hne, hns⟩ fun _ => ?_; refine wp_jnz_t rfl ?_
      cstep1 hsub hC cd; cstep1 hsub hC cn; mrd hC pool
      refine wp_lctx_new1 hsub hC
        (fun _ _ hC => by
          clear ihC; err_dtor; cdec hsub hC; cstep0 hsub hC; cdec_many hsub hC; exact hC)
        (fun lc _ _ _ hC => ?_)
      ok_move
      refine wp_vec_new_group hsub hC
        (fun _ _ hC => by
          clear ihC; rw [ite_eq_left rfl] at hC; err_dtor
          cstep0 hsub hC; cdec hsub hC; cstep0 hsub hC; cdec_many hsub hC; exact hC)
        (fun asVec _ _ hav hC => ?_)
      rw [ite_eq_right hav] at hC; ok_move
      cstep1 hsub hC cty; cstepE hsub hC okP cty1 errP
      cases okP
      · simp only [↓reduceIte] at hC; clear ihC; err_dtor
        cstep0 hsub hC; cstep0 hsub hC; cdec hsub hC; cstep0 hsub hC; cdec_many hsub hC; exact hC
      simp only [Bool.true_eq_false, ↓reduceIte] at hC; ok_move
      cstepE hsub hC okR cty2 errR
      cases okR
      · simp only [↓reduceIte] at hC; clear ihC; err_dtor
        cdec hsub hC; cstep0 hsub hC; cstep0 hsub hC; cdec hsub hC; cstep0 hsub hC
        cdec_many hsub hC; exact hC
      simp only [Bool.true_eq_false, ↓reduceIte] at hC; ok_move
      mrd hC asSz; mrd hC asD
      refine wp_ind_lctx_mk_group hsub hC
        (fun ec _ _ hE => by
          clear ihC; err_dtor; cdec_many hsub hE; cstep0 hsub hE; cstep0 hsub hE
          cdec hsub hE; cstep0 hsub hE; cdec_many hsub hE; exact hE)
        (fun newCty _ _ _ hC => ?_)
      ok_move; dsimp only [cDecMany] at hC
      refine wp_move_assign hsub hC fun _ _ hC => ?_
      cdec hsub hC; cdec hsub hC; cstep0 hsub hC; cstep0 hsub hC; cstep0 hsub hC
      refine wp_try_adopt_step hsub hC
        (fun _ _ hC => by
          clear ihC; rw [ite_eq_left rfl] at hC; err_dtor
          cdec hsub hC; cstep0 hsub hC; cdec_many hsub hC; exact hC)
        (fun ncd _ _ hnc hC => ?_)
      rw [ite_eq_right hnc] at hC; ok_move
      refine wp_join_1 (fun s : Bool × BitVec 32 => (s.1, s.2, ()))
        (fun s m' => (s = (false, 1#32) ∧ cDecMany Γc rt [1#64, 1#64] (cDelVec Γc rt newCtors
            (cDecMany Γc rt [it, t0] (fun m1 => Q (false, 0#64, 1#32, ()) m1))) m') ∨
          (s = (true, 0#32) ∧ cCall1 Γc "lk_list_tail" t1 i64 (cs, ()) (fun cs' =>
            cDecMany Γc rt [1#64, 1#64]
              (lkRunCtorsLoop Γc rt st t0 it newCtors Q KDone nc' cs')) m'))
        (fun _ ⟨okPc, _⟩ _ hPc => ?_) (fun _ hJPc => ?_)
      rotate_left
      · clear ihC; cstep1 hsub hC okPush; apply wp_eq32
        by_cases hp : okPush = 0#32
        · rw [ite_eq_left hp] at hC
          exact wp_jnz_t (by simp [hp]) (hJPc (false, 1#32) _ (Or.inl ⟨rfl, hC⟩))
        · rw [ite_eq_right hp] at hC
          exact wp_jnz_f (by simp [hp]) (hJPc (true, 0#32) _ (Or.inr ⟨rfl, hC⟩))
      rcases hPc with ⟨hEq, hE⟩ | ⟨hEq, hO⟩
      · cases hEq; clear ihC; refine wp_jnz_f rfl ?_
        cdec_many hsub hE; cstep0 hsub hE; cdec_many hsub hE; exact hE
      · cases hEq; refine wp_jnz_t rfl ?_
        cstep1 hsub hO cs'; cdec_many hsub hO
        exact ihC (nc', cs') _ (Nat.lt_succ_self nc') hO

/-- Traversal loop of `elim_nested_inductive_result::mk_aux_rec_name_map`. -/
@[expose] def lkMkAuxRecNameMapLoop (Γc : Env) (rt st mainRec : BitVec 64) (Q : Post tExpV) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, all, _, _, m =>
    (all = 0#64 ∨ isTaggedScalar all = true) ∧
    cDec Γc rt mainRec (fun m1 => Q (true, 0#32, ()) m1) m
  | n + 1, all, i, rIdx, m =>
    all ≠ 0#64 ∧ isTaggedScalar all = false ∧
    let kStep (rIdx' : BitVec 64) (m1 : Mem 64) : Prop :=
      cCall1 Γc "lk_list_tail" t1 i64 (all, ()) (fun all' =>
        lkMkAuxRecNameMapLoop Γc rt st mainRec Q n all' (i + 1#64) rIdx') m1
    mRd64 (st + 120#64) (fun origCnt m1 =>
      if origCnt.ule i = true then
        cCall1 Γc "lk_list_head" t1 i64 (all, ()) (fun nm =>
        cCall1 Γc "lk_mk_rec_name" t2 i64 (rt, nm, ()) (fun oldRec m2 =>
          if oldRec = 0#64 then cDec Γc rt mainRec (fun m3 => Q (false, 1#32, ()) m3) m2
          else
            cCall1 Γc "lk_name_append_index_after" t3 i64 (rt, mainRec, rIdx, ()) (fun newRec m3 =>
              if newRec = 0#64 then
                cDecMany Γc rt [oldRec, mainRec] (fun m4 => Q (false, 1#32, ()) m4) m3
              else
                cCall1 Γc "lk_ind_objvec_push_owned" t3 i32 (rt, st + 224#64, oldRec, ())
                  (fun ok1 m4 =>
                    if ok1 = 0#32 then
                      cDecMany Γc rt [newRec, 1#64, mainRec] (fun m5 => Q (false, 1#32, ()) m5) m4
                    else
                      cCall1 Γc "lk_ind_objvec_push_owned" t3 i32 (rt, st + 248#64, newRec, ())
                        (fun ok2 m5 =>
                          if ok2 = 0#32 then
                            cDecMany Γc rt [1#64, 1#64, mainRec]
                              (fun m6 => Q (false, 1#32, ()) m6) m5
                          else cDecMany Γc rt [1#64, 1#64] (kStep (rIdx + 1#64)) m5) m4) m3) m2)) m1
      else kStep rIdx m1) m

/-- Exact exit-free WP contract for `elim_nested_inductive_result::mk_aux_rec_name_map`. -/
@[expose] def lkMkAuxRecNameMapSpec (Γc : Env) : Spec t4 tExpV :=
  fun (rt, st, auxEnv, origDecl, ()) m Q _ =>
    cCall1 Γc "lk_decl_induct_types" t1 i64 (origDecl, ()) (fun ts =>
    cCall1 Γc "lk_list_head" t1 i64 (ts, ()) (fun t0 =>
    cCall1 Γc "lk_indtype_name" t1 i64 (t0, ()) (fun nm0 =>
    mRd64 (st + 8#64) (fun pool =>
    cCall1 Γc "lk_env_find_rt" t4 i64 (rt, pool, auxEnv, nm0, ()) (fun ci m1 =>
      if ci = 0#64 then Q (false, 17#32, ()) m1
      else
        cCall1 Γc "lk_cinfo_is_induct" t1 i32 (ci, ()) (fun isI m2 =>
          if isI = 0#32 then Q (false, 17#32, ()) m2
          else
            cCall1 Γc "lk_mk_rec_name" t2 i64 (rt, nm0, ()) (fun mainRec m3 =>
              if mainRec = 0#64 then Q (false, 1#32, ()) m3
              else
                cCall1 Γc "lk_cinfo_val" t1 i64 (ci, ()) (fun iv =>
                cCall1 Γc "lk_induct_val_all" t1 i64 (iv, ()) (fun all0 m4 =>
                  ∃ fuel : Nat,
                    lkMkAuxRecNameMapLoop Γc rt st mainRec Q fuel all0 0#64 1#64 m4))
                  m3) m2) m1))))) m

theorem lean__elim_nested_inductive_result__mk_aux_rec_name_map_wp (Γ Γc : Env)
    (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkMkAuxRecNameMapSpec Γc xs m Q X →
      Func.wp Γ lean__elim_nested_inductive_result__mk_aux_rec_name_map.body xs m Q X := by
  dsimp [lean__elim_nested_inductive_result__mk_aux_rec_name_map]
  rintro ⟨rt, st, auxEnv, origDecl, ⟨⟩⟩ m Q X hs
  unfold Func.wp lean__elim_nested_inductive_result__mk_aux_rec_name_map_body
  dsimp only [lkMkAuxRecNameMapSpec] at hs
  cstep1 hsub hs ts; cstep1 hsub hs t0; cstep1 hsub hs nm0; mrd hs pool; cstep1 hsub hs ci
  apply wp_eq64; by_cases hci : ci = 0#64
  · rw [ite_eq_left hci] at hs; exact wp_jnz_t (by simp [hci]) hs
  rw [ite_eq_right hci] at hs; refine wp_jnz_f (by simp [hci]) ?_
  cstep1 hsub hs isI; apply wp_ne32; by_cases his : isI = 0#32
  · rw [ite_eq_left his] at hs; exact wp_jnz_f (by simp [his]) hs
  rw [ite_eq_right his] at hs; refine wp_jnz_t (by simp [his]) ?_
  refine wp_try_adopt_step hsub hs
    (fun _ _ hs => by rw [ite_eq_left rfl] at hs; err_dtor; exact hs)
    (fun mainRec _ _ hmr hs => ?_)
  rw [ite_eq_right hmr] at hs; ok_move
  cstep1 hsub hs iv; cstep1 hsub hs all0; rcases hs with ⟨fuel, hL0⟩
  refine wp_while_1 (ts := t3) (α := Nat × BitVec 64 × BitVec 64 × BitVec 64)
    (fun s => (s.2.1, s.2.2.1, s.2.2.2, ())) (fun s => s.1)
    (fun s m' => lkMkAuxRecNameMapLoop Γc rt st mainRec Q s.1 s.2.1 s.2.2.1 s.2.2.2 m')
    (fun _L hL => hL (fuel, all0, 0#64, 1#64) _ hL0)
    fun _L ⟨n, all, i, rIdx⟩ _ hInv ih => ?_
  cases n with
  | zero =>
    clear ih; rcases hInv with ⟨hnil, hEnd⟩
    refine wp_is_cons (b := false) hnil fun _ => ?_; refine wp_jnz_f rfl ?_
    cdec hsub hEnd; exact hEnd
  | succ n' =>
    rcases hInv with ⟨hne, hns, hInv⟩
    refine wp_is_cons (b := true) ⟨hne, hns⟩ fun _ => ?_; refine wp_jnz_t rfl ?_
    refine wp_join_1a (fun r' : BitVec 64 => r')
      (fun r' m1 => cCall1 Γc "lk_list_tail" t1 i64 (all, ()) (fun all' =>
        lkMkAuxRecNameMapLoop Γc rt st mainRec Q n' all' (i + 1#64) r') m1)
      (fun _ r' _ hS => by
        apply wp_add64; cstep1 hsub hS all'
        exact ih (n', all', i + 1#64, r') _ (Nat.lt_succ_self n') hS) fun _ hJr => ?_
    clear ih; mrd hInv origCnt; apply wp_uge64
    by_cases hge : origCnt.ule i = true
    · rw [ite_eq_left hge] at hInv; refine wp_jnz_t hge ?_; cstep1 hsub hInv nm
      refine wp_try_adopt_step hsub hInv
        (fun _ _ hInv => by rw [ite_eq_left rfl] at hInv; err_dtor; cdec hsub hInv; exact hInv)
        (fun oldRec _ _ hor hInv => ?_)
      rw [ite_eq_right hor] at hInv; ok_move
      refine wp_try_adopt_step hsub hInv
        (fun _ _ hInv => by
          rw [ite_eq_left rfl] at hInv; err_dtor; cdec_many hsub hInv; exact hInv)
        (fun newRec _ _ hnr hInv => ?_)
      rw [ite_eq_right hnr] at hInv; ok_move
      cstep1 hsub hInv ok1; apply wp_eq32; by_cases ho1 : ok1 = 0#32
      · rw [ite_eq_left ho1] at hInv; refine wp_jnz_t (by simp [ho1]) ?_
        cdec_many hsub hInv; exact hInv
      rw [ite_eq_right ho1] at hInv; refine wp_jnz_f (by simp [ho1]) ?_
      cstep1 hsub hInv ok2; apply wp_eq32; by_cases ho2 : ok2 = 0#32
      · rw [ite_eq_left ho2] at hInv; refine wp_jnz_t (by simp [ho2]) ?_
        cdec_many hsub hInv; exact hInv
      rw [ite_eq_right ho2] at hInv; refine wp_jnz_f (by simp [ho2]) ?_
      apply wp_add64; cdec_many hsub hInv; exact hJr (rIdx + 1#64) _ hInv
    · rw [ite_eq_right hge] at hInv
      exact wp_jnz_f (Bool.eq_false_iff.mpr hge) (hJr rIdx _ hInv)

end

private theorem lkIndNestedWp3_std3_bundle : True := by
  let _ := @wp_replace_tpl_all
  let _ := @lean__elim_nested_inductive_fn__replace_all_nested_wp
  let _ := @lean__elim_nested_inductive_fn__run_wp
  let _ := @lean__elim_nested_inductive_result__mk_aux_rec_name_map_wp
  trivial

#assert_std3 lkIndNestedWp3_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp3
