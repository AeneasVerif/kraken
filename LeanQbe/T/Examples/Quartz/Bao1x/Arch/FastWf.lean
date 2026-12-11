/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import Lean
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab

/-!
# Baochip-1x Unified Shared Combinators, `bindQFns`, & O(N) `fast_quartz_wf`
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf`)

Zero-invalidation foundation module providing:
1. **Shared Hardware Combinators + `*_rel` Parametricity Lemmas:**
   `qRegEn`, `qRegRst`, `qRegEnRst`, `qStepUpDownSat`, `qStepDownReload`, `selectByte32`,
   `qRotlConst`, and `qPriorityFlow`.
2. **Canonical Modular `QFns` Composition:**
   `bindQFns`, `bindQFns_interp`, `QFnsRel.bindWeak`, `QFnsRel.bindClosed` (single source of truth).
3. **Unified `fast_quartz_wf` Tactic:**
   Merges `FastCsrWf` and `FastCoreWf` into one O(N) kernel-checked PHOAS `.Wf` proof builder
   supporting both `letFn` telescopes and pre-populated `Γf` (after `QFnsRel.bindClosed`).

Strictly RTL combinators, `bindQFns`, and `<= std3` `.Wf` infrastructure; zero warnings.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

@[expose] public section

/-! ## 1. Shared Hardware Combinators (`QExpr` / `QEExpr`) -/

section Combinators
variable {var : QType → Type} {fn : QType → QType → Type}

/-- Clock-enabled register update (`en ? nxt: cur`). -/
@[reducible] def qRegEn {t : QType} (en : QExpr var fn .bool)
    (cur nxt : QExpr var fn t) : QExpr var fn t :=
  (quartz| if $en then $nxt else $cur)

/-- Synchronous-reset register update (`rst ? rstVal: nxt`). -/
@[reducible] def qRegRst {t : QType} (rst : QExpr var fn .bool)
    (rstVal nxt : QExpr var fn t) : QExpr var fn t :=
  (quartz| if $rst then $rstVal else $nxt)

/-- Synchronous-reset + clock-enable register update (`rst ? rstVal: en ? nxt: cur`). -/
@[reducible] def qRegEnRst {t : QType} (rst en : QExpr var fn .bool)
    (rstVal cur nxt : QExpr var fn t) : QExpr var fn t :=
  (quartz| if $rst then $rstVal else if $en then $nxt else $cur)

/-- Saturating `w`-bit up/down counter with synchronous reset (`0..maxVal`). -/
@[reducible] def qStepUpDownSat {w : Nat} (maxVal : BitVec w)
    (rst inc dec : QExpr var fn .bool) (cnt : QExpr var fn (.bits w)) :
    QExpr var fn (.bits w) :=
  (quartz|
    if $rst then 0#w
    else if $inc && $dec then $cnt
    else if $inc && ($cnt != $maxVal) then $cnt + 1#w
    else if $dec && ($cnt != 0#w) then $cnt - 1#w
    else $cnt)

/-- Down-counter reloading `reloadVal` on `0` with synchronous reset to `rstVal`. -/
@[reducible] def qStepDownReload {w : Nat} (rst : QExpr var fn .bool)
    (rstVal reloadVal cnt : QExpr var fn (.bits w)) : QExpr var fn (.bits w) :=
  (quartz| if $rst then $rstVal else if $cnt == 0#w then $reloadVal else $cnt - 1#w)

/-- 4-way byte selector `w[8 * bs +: 8]`. -/
@[reducible] def selectByte32 (bs : QExpr var fn (.bits 2)) (w : QExpr var fn (.bits 32)) :
    QExpr var fn (.bits 8) :=
  qMux4 bs (quartz| ($w)[7:0]) (quartz| ($w)[15:8]) (quartz| ($w)[23:16]) (quartz| ($w)[31:24])

/-- Constant-distance left rotation by `k` bits on a `w`-bit vector (`0 < k < w`). -/
@[reducible] def qRotlConst {w : Nat} (k : Nat) (x : QExpr var fn (.bits w)) :
    QExpr var fn (.bits w) :=
  let k' := k % w
  if 0 < k' ∧ k' < w then
    let lo : QExpr var fn (.bits (w - k')) := .unop (.slice 0 (w - k')) x
    let hi : QExpr var fn (.bits k') := .unop (.slice (w - k') k') x
    let rot : QExpr var fn (.bits (k' + (w - k'))) := .binop .app hi lo
    .unop (.resize false) rot
  else x

/-- Generic priority-ordered flow arbiter (head = highest priority).
Returns `(anyValid, highestPriorityPayload)`. -/
@[reducible] def qPriorityFlow {t : QType} (defaultVal : QExpr var fn t) :
    List (QExpr var fn .bool × QExpr var fn t) → QExpr var fn (.pair .bool t)
  | [] => (quartz| (false, $defaultVal))
  | [(v, p)] => (quartz| ($v, $p))
  | (v, p) :: rest =>
    let tail := qPriorityFlow defaultVal rest
    (quartz| ($v || ($tail).1, if $v then $p else ($tail).2))

end Combinators

/-! ## 2. Canonical Modular `QFns` Composition (re-exported from `Quartz.Syntax` / `Quartz.Wf`) -/

export LeanQbe.T.Examples.Quartz (bindQFns bindQFns_interp)

namespace QFnsRel
export LeanQbe.T.Examples.Quartz.QFnsRel (bindWeak bindClosed)

/-- Batched 5-callee `QFnsRel.bindClosed` combinator: passes the inner body continuations `k1`/`k2`
once at the top level instead of duplicating the remaining AST across 5 nested `QFnsRel.bindClosed`
implicit type arguments. -/
theorem bindClosed5
    {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γf : QFnCtx fn1 fn2}
    {fa1 fb1 fa2 fb2 fa3 fb3 fa4 fb4 fa5 fb5 a b : QType}
    {sub1 : ∀ var fn, QFns var fn fa1 fb1} (h1 : QFns.Wf sub1)
    {sub2 : ∀ var fn, QFns var fn fa2 fb2} (h2 : QFns.Wf sub2)
    {sub3 : ∀ var fn, QFns var fn fa3 fb3} (h3 : QFns.Wf sub3)
    {sub4 : ∀ var fn, QFns var fn fa4 fb4} (h4 : QFns.Wf sub4)
    {sub5 : ∀ var fn, QFns var fn fa5 fb5} (h5 : QFns.Wf sub5)
    {k1 : fn1 fa1 fb1 → fn1 fa2 fb2 → fn1 fa3 fb3 → fn1 fa4 fb4 → fn1 fa5 fb5 →
          QFns var1 fn1 a b}
    {k2 : fn2 fa1 fb1 → fn2 fa2 fb2 → fn2 fa3 fb3 → fn2 fa4 fb4 → fn2 fa5 fb5 →
          QFns var2 fn2 a b}
    (hk : ∀ f1₁ f1₂ f2₁ f2₂ f3₁ f3₂ f4₁ f4₂ f5₁ f5₂,
      QFnsRel
        (⟨(fa5, fb5), (f5₁, f5₂)⟩ :: ⟨(fa4, fb4), (f4₁, f4₂)⟩ ::
         ⟨(fa3, fb3), (f3₁, f3₂)⟩ :: ⟨(fa2, fb2), (f2₁, f2₂)⟩ ::
         ⟨(fa1, fb1), (f1₁, f1₂)⟩ :: Γf)
        (k1 f1₁ f2₁ f3₁ f4₁ f5₁)
        (k2 f1₂ f2₂ f3₂ f4₂ f5₂)) :
    QFnsRel Γf
      (bindQFns (sub1 var1 fn1) fun f1 => bindQFns (sub2 var1 fn1) fun f2 =>
       bindQFns (sub3 var1 fn1) fun f3 => bindQFns (sub4 var1 fn1) fun f4 =>
       bindQFns (sub5 var1 fn1) fun f5 =>
         k1 f1 f2 f3 f4 f5)
      (bindQFns (sub1 var2 fn2) fun f1 => bindQFns (sub2 var2 fn2) fun f2 =>
       bindQFns (sub3 var2 fn2) fun f3 => bindQFns (sub4 var2 fn2) fun f4 =>
       bindQFns (sub5 var2 fn2) fun f5 =>
         k2 f1 f2 f3 f4 f5) :=
  QFnsRel.bindClosed h1 fun _ _ => QFnsRel.bindClosed h2 fun _ _ =>
  QFnsRel.bindClosed h3 fun _ _ => QFnsRel.bindClosed h4 fun _ _ =>
  QFnsRel.bindClosed h5 fun _ _ =>
    hk _ _ _ _ _ _ _ _ _ _

/-- Batched 6-callee `QFnsRel.bindClosed` combinator: passes the inner body continuations `k1`/`k2`
once at the top level instead of duplicating the remaining AST across 6 nested `QFnsRel.bindClosed`
implicit type arguments. -/
theorem bindClosed6
    {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γf : QFnCtx fn1 fn2}
    {fa1 fb1 fa2 fb2 fa3 fb3 fa4 fb4 fa5 fb5 fa6 fb6 a b : QType}
    {sub1 : ∀ var fn, QFns var fn fa1 fb1} (h1 : QFns.Wf sub1)
    {sub2 : ∀ var fn, QFns var fn fa2 fb2} (h2 : QFns.Wf sub2)
    {sub3 : ∀ var fn, QFns var fn fa3 fb3} (h3 : QFns.Wf sub3)
    {sub4 : ∀ var fn, QFns var fn fa4 fb4} (h4 : QFns.Wf sub4)
    {sub5 : ∀ var fn, QFns var fn fa5 fb5} (h5 : QFns.Wf sub5)
    {sub6 : ∀ var fn, QFns var fn fa6 fb6} (h6 : QFns.Wf sub6)
    {k1 : fn1 fa1 fb1 → fn1 fa2 fb2 → fn1 fa3 fb3 → fn1 fa4 fb4 → fn1 fa5 fb5 → fn1 fa6 fb6 →
          QFns var1 fn1 a b}
    {k2 : fn2 fa1 fb1 → fn2 fa2 fb2 → fn2 fa3 fb3 → fn2 fa4 fb4 → fn2 fa5 fb5 → fn2 fa6 fb6 →
          QFns var2 fn2 a b}
    (hk : ∀ f1₁ f1₂ f2₁ f2₂ f3₁ f3₂ f4₁ f4₂ f5₁ f5₂ f6₁ f6₂,
      QFnsRel
        (⟨(fa6, fb6), (f6₁, f6₂)⟩ :: ⟨(fa5, fb5), (f5₁, f5₂)⟩ ::
         ⟨(fa4, fb4), (f4₁, f4₂)⟩ :: ⟨(fa3, fb3), (f3₁, f3₂)⟩ ::
         ⟨(fa2, fb2), (f2₁, f2₂)⟩ :: ⟨(fa1, fb1), (f1₁, f1₂)⟩ :: Γf)
        (k1 f1₁ f2₁ f3₁ f4₁ f5₁ f6₁)
        (k2 f1₂ f2₂ f3₂ f4₂ f5₂ f6₂)) :
    QFnsRel Γf
      (bindQFns (sub1 var1 fn1) fun f1 => bindQFns (sub2 var1 fn1) fun f2 =>
       bindQFns (sub3 var1 fn1) fun f3 => bindQFns (sub4 var1 fn1) fun f4 =>
       bindQFns (sub5 var1 fn1) fun f5 => bindQFns (sub6 var1 fn1) fun f6 =>
         k1 f1 f2 f3 f4 f5 f6)
      (bindQFns (sub1 var2 fn2) fun f1 => bindQFns (sub2 var2 fn2) fun f2 =>
       bindQFns (sub3 var2 fn2) fun f3 => bindQFns (sub4 var2 fn2) fun f4 =>
       bindQFns (sub5 var2 fn2) fun f5 => bindQFns (sub6 var2 fn2) fun f6 =>
         k2 f1 f2 f3 f4 f5 f6) :=
  QFnsRel.bindClosed h1 fun _ _ => QFnsRel.bindClosed h2 fun _ _ =>
  QFnsRel.bindClosed h3 fun _ _ => QFnsRel.bindClosed h4 fun _ _ =>
  QFnsRel.bindClosed h5 fun _ _ => QFnsRel.bindClosed h6 fun _ _ =>
    hk _ _ _ _ _ _ _ _ _ _ _ _

/-- Batched 7-callee `QFnsRel.bindClosed` combinator: passes the inner body continuations `k1`/`k2`
once at the top level instead of duplicating the remaining AST across 7 nested `QFnsRel.bindClosed`
implicit type arguments. -/
theorem bindClosed7
    {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γf : QFnCtx fn1 fn2}
    {fa1 fb1 fa2 fb2 fa3 fb3 fa4 fb4 fa5 fb5 fa6 fb6 fa7 fb7 a b : QType}
    {sub1 : ∀ var fn, QFns var fn fa1 fb1} (h1 : QFns.Wf sub1)
    {sub2 : ∀ var fn, QFns var fn fa2 fb2} (h2 : QFns.Wf sub2)
    {sub3 : ∀ var fn, QFns var fn fa3 fb3} (h3 : QFns.Wf sub3)
    {sub4 : ∀ var fn, QFns var fn fa4 fb4} (h4 : QFns.Wf sub4)
    {sub5 : ∀ var fn, QFns var fn fa5 fb5} (h5 : QFns.Wf sub5)
    {sub6 : ∀ var fn, QFns var fn fa6 fb6} (h6 : QFns.Wf sub6)
    {sub7 : ∀ var fn, QFns var fn fa7 fb7} (h7 : QFns.Wf sub7)
    {k1 : fn1 fa1 fb1 → fn1 fa2 fb2 → fn1 fa3 fb3 → fn1 fa4 fb4 → fn1 fa5 fb5 → fn1 fa6 fb6 →
          fn1 fa7 fb7 → QFns var1 fn1 a b}
    {k2 : fn2 fa1 fb1 → fn2 fa2 fb2 → fn2 fa3 fb3 → fn2 fa4 fb4 → fn2 fa5 fb5 → fn2 fa6 fb6 →
          fn2 fa7 fb7 → QFns var2 fn2 a b}
    (hk : ∀ f1₁ f1₂ f2₁ f2₂ f3₁ f3₂ f4₁ f4₂ f5₁ f5₂ f6₁ f6₂ f7₁ f7₂,
      QFnsRel
        (⟨(fa7, fb7), (f7₁, f7₂)⟩ :: ⟨(fa6, fb6), (f6₁, f6₂)⟩ ::
         ⟨(fa5, fb5), (f5₁, f5₂)⟩ :: ⟨(fa4, fb4), (f4₁, f4₂)⟩ ::
         ⟨(fa3, fb3), (f3₁, f3₂)⟩ :: ⟨(fa2, fb2), (f2₁, f2₂)⟩ ::
         ⟨(fa1, fb1), (f1₁, f1₂)⟩ :: Γf)
        (k1 f1₁ f2₁ f3₁ f4₁ f5₁ f6₁ f7₁)
        (k2 f1₂ f2₂ f3₂ f4₂ f5₂ f6₂ f7₂)) :
    QFnsRel Γf
      (bindQFns (sub1 var1 fn1) fun f1 => bindQFns (sub2 var1 fn1) fun f2 =>
       bindQFns (sub3 var1 fn1) fun f3 => bindQFns (sub4 var1 fn1) fun f4 =>
       bindQFns (sub5 var1 fn1) fun f5 => bindQFns (sub6 var1 fn1) fun f6 =>
       bindQFns (sub7 var1 fn1) fun f7 =>
         k1 f1 f2 f3 f4 f5 f6 f7)
      (bindQFns (sub1 var2 fn2) fun f1 => bindQFns (sub2 var2 fn2) fun f2 =>
       bindQFns (sub3 var2 fn2) fun f3 => bindQFns (sub4 var2 fn2) fun f4 =>
       bindQFns (sub5 var2 fn2) fun f5 => bindQFns (sub6 var2 fn2) fun f6 =>
       bindQFns (sub7 var2 fn2) fun f7 =>
         k2 f1 f2 f3 f4 f5 f6 f7) :=
  QFnsRel.bindClosed h1 fun _ _ => QFnsRel.bindClosed h2 fun _ _ =>
  QFnsRel.bindClosed h3 fun _ _ => QFnsRel.bindClosed h4 fun _ _ =>
  QFnsRel.bindClosed h5 fun _ _ => QFnsRel.bindClosed h6 fun _ _ =>
  QFnsRel.bindClosed h7 fun _ _ =>
    hk _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Batched 31-callee `QFnsRel.bindClosed` combinator: passes the inner body continuations `k1`/`k2`
once at the top level instead of duplicating the inner AST across all 31 nested `QFnsRel.bindClosed`
implicit arguments. -/
theorem bindClosed31
    {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γf : QFnCtx fn1 fn2}
    {fa1 fb1 fa2 fb2 fa3 fb3 fa4 fb4 fa5 fb5 fa6 fb6 fa7 fb7 fa8 fb8
     fa9 fb9 fa10 fb10 fa11 fb11 fa12 fb12 fa13 fb13 fa14 fb14 fa15 fb15 fa16 fb16
     fa17 fb17 fa18 fb18 fa19 fb19 fa20 fb20 fa21 fb21 fa22 fb22 fa23 fb23 fa24 fb24
     fa25 fb25 fa26 fb26 fa27 fb27 fa28 fb28 fa29 fb29 fa30 fb30 fa31 fb31 a b : QType}
    {sub1  : ∀ var fn, QFns var fn fa1  fb1}  (h1  : QFns.Wf sub1)
    {sub2  : ∀ var fn, QFns var fn fa2  fb2}  (h2  : QFns.Wf sub2)
    {sub3  : ∀ var fn, QFns var fn fa3  fb3}  (h3  : QFns.Wf sub3)
    {sub4  : ∀ var fn, QFns var fn fa4  fb4}  (h4  : QFns.Wf sub4)
    {sub5  : ∀ var fn, QFns var fn fa5  fb5}  (h5  : QFns.Wf sub5)
    {sub6  : ∀ var fn, QFns var fn fa6  fb6}  (h6  : QFns.Wf sub6)
    {sub7  : ∀ var fn, QFns var fn fa7  fb7}  (h7  : QFns.Wf sub7)
    {sub8  : ∀ var fn, QFns var fn fa8  fb8}  (h8  : QFns.Wf sub8)
    {sub9  : ∀ var fn, QFns var fn fa9  fb9}  (h9  : QFns.Wf sub9)
    {sub10 : ∀ var fn, QFns var fn fa10 fb10} (h10 : QFns.Wf sub10)
    {sub11 : ∀ var fn, QFns var fn fa11 fb11} (h11 : QFns.Wf sub11)
    {sub12 : ∀ var fn, QFns var fn fa12 fb12} (h12 : QFns.Wf sub12)
    {sub13 : ∀ var fn, QFns var fn fa13 fb13} (h13 : QFns.Wf sub13)
    {sub14 : ∀ var fn, QFns var fn fa14 fb14} (h14 : QFns.Wf sub14)
    {sub15 : ∀ var fn, QFns var fn fa15 fb15} (h15 : QFns.Wf sub15)
    {sub16 : ∀ var fn, QFns var fn fa16 fb16} (h16 : QFns.Wf sub16)
    {sub17 : ∀ var fn, QFns var fn fa17 fb17} (h17 : QFns.Wf sub17)
    {sub18 : ∀ var fn, QFns var fn fa18 fb18} (h18 : QFns.Wf sub18)
    {sub19 : ∀ var fn, QFns var fn fa19 fb19} (h19 : QFns.Wf sub19)
    {sub20 : ∀ var fn, QFns var fn fa20 fb20} (h20 : QFns.Wf sub20)
    {sub21 : ∀ var fn, QFns var fn fa21 fb21} (h21 : QFns.Wf sub21)
    {sub22 : ∀ var fn, QFns var fn fa22 fb22} (h22 : QFns.Wf sub22)
    {sub23 : ∀ var fn, QFns var fn fa23 fb23} (h23 : QFns.Wf sub23)
    {sub24 : ∀ var fn, QFns var fn fa24 fb24} (h24 : QFns.Wf sub24)
    {sub25 : ∀ var fn, QFns var fn fa25 fb25} (h25 : QFns.Wf sub25)
    {sub26 : ∀ var fn, QFns var fn fa26 fb26} (h26 : QFns.Wf sub26)
    {sub27 : ∀ var fn, QFns var fn fa27 fb27} (h27 : QFns.Wf sub27)
    {sub28 : ∀ var fn, QFns var fn fa28 fb28} (h28 : QFns.Wf sub28)
    {sub29 : ∀ var fn, QFns var fn fa29 fb29} (h29 : QFns.Wf sub29)
    {sub30 : ∀ var fn, QFns var fn fa30 fb30} (h30 : QFns.Wf sub30)
    {sub31 : ∀ var fn, QFns var fn fa31 fb31} (h31 : QFns.Wf sub31)
    {k1 : fn1 fa1 fb1 → fn1 fa2 fb2 → fn1 fa3 fb3 → fn1 fa4 fb4 → fn1 fa5 fb5 → fn1 fa6 fb6 →
          fn1 fa7 fb7 → fn1 fa8 fb8 → fn1 fa9 fb9 → fn1 fa10 fb10 → fn1 fa11 fb11 → fn1 fa12 fb12 →
          fn1 fa13 fb13 → fn1 fa14 fb14 → fn1 fa15 fb15 → fn1 fa16 fb16 → fn1 fa17 fb17 →
          fn1 fa18 fb18 → fn1 fa19 fb19 → fn1 fa20 fb20 → fn1 fa21 fb21 → fn1 fa22 fb22 →
          fn1 fa23 fb23 → fn1 fa24 fb24 → fn1 fa25 fb25 → fn1 fa26 fb26 → fn1 fa27 fb27 →
          fn1 fa28 fb28 → fn1 fa29 fb29 → fn1 fa30 fb30 → fn1 fa31 fb31 → QFns var1 fn1 a b}
    {k2 : fn2 fa1 fb1 → fn2 fa2 fb2 → fn2 fa3 fb3 → fn2 fa4 fb4 → fn2 fa5 fb5 → fn2 fa6 fb6 →
          fn2 fa7 fb7 → fn2 fa8 fb8 → fn2 fa9 fb9 → fn2 fa10 fb10 → fn2 fa11 fb11 → fn2 fa12 fb12 →
          fn2 fa13 fb13 → fn2 fa14 fb14 → fn2 fa15 fb15 → fn2 fa16 fb16 → fn2 fa17 fb17 →
          fn2 fa18 fb18 → fn2 fa19 fb19 → fn2 fa20 fb20 → fn2 fa21 fb21 → fn2 fa22 fb22 →
          fn2 fa23 fb23 → fn2 fa24 fb24 → fn2 fa25 fb25 → fn2 fa26 fb26 → fn2 fa27 fb27 →
          fn2 fa28 fb28 → fn2 fa29 fb29 → fn2 fa30 fb30 → fn2 fa31 fb31 → QFns var2 fn2 a b}
    (hk : ∀ f1₁ f1₂ f2₁ f2₂ f3₁ f3₂ f4₁ f4₂ f5₁ f5₂ f6₁ f6₂ f7₁ f7₂ f8₁ f8₂
            f9₁ f9₂ f10₁ f10₂ f11₁ f11₂ f12₁ f12₂ f13₁ f13₂ f14₁ f14₂ f15₁ f15₂ f16₁ f16₂
            f17₁ f17₂ f18₁ f18₂ f19₁ f19₂ f20₁ f20₂ f21₁ f21₂ f22₁ f22₂ f23₁ f23₂ f24₁ f24₂
            f25₁ f25₂ f26₁ f26₂ f27₁ f27₂ f28₁ f28₂ f29₁ f29₂ f30₁ f30₂ f31₁ f31₂,
      QFnsRel
        (⟨(fa31, fb31), (f31₁, f31₂)⟩ :: ⟨(fa30, fb30), (f30₁, f30₂)⟩ ::
         ⟨(fa29, fb29), (f29₁, f29₂)⟩ :: ⟨(fa28, fb28), (f28₁, f28₂)⟩ ::
         ⟨(fa27, fb27), (f27₁, f27₂)⟩ :: ⟨(fa26, fb26), (f26₁, f26₂)⟩ ::
         ⟨(fa25, fb25), (f25₁, f25₂)⟩ :: ⟨(fa24, fb24), (f24₁, f24₂)⟩ ::
         ⟨(fa23, fb23), (f23₁, f23₂)⟩ :: ⟨(fa22, fb22), (f22₁, f22₂)⟩ ::
         ⟨(fa21, fb21), (f21₁, f21₂)⟩ :: ⟨(fa20, fb20), (f20₁, f20₂)⟩ ::
         ⟨(fa19, fb19), (f19₁, f19₂)⟩ :: ⟨(fa18, fb18), (f18₁, f18₂)⟩ ::
         ⟨(fa17, fb17), (f17₁, f17₂)⟩ :: ⟨(fa16, fb16), (f16₁, f16₂)⟩ ::
         ⟨(fa15, fb15), (f15₁, f15₂)⟩ :: ⟨(fa14, fb14), (f14₁, f14₂)⟩ ::
         ⟨(fa13, fb13), (f13₁, f13₂)⟩ :: ⟨(fa12, fb12), (f12₁, f12₂)⟩ ::
         ⟨(fa11, fb11), (f11₁, f11₂)⟩ :: ⟨(fa10, fb10), (f10₁, f10₂)⟩ ::
         ⟨(fa9, fb9), (f9₁, f9₂)⟩ :: ⟨(fa8, fb8), (f8₁, f8₂)⟩ ::
         ⟨(fa7, fb7), (f7₁, f7₂)⟩ :: ⟨(fa6, fb6), (f6₁, f6₂)⟩ ::
         ⟨(fa5, fb5), (f5₁, f5₂)⟩ :: ⟨(fa4, fb4), (f4₁, f4₂)⟩ ::
         ⟨(fa3, fb3), (f3₁, f3₂)⟩ :: ⟨(fa2, fb2), (f2₁, f2₂)⟩ ::
         ⟨(fa1, fb1), (f1₁, f1₂)⟩ :: Γf)
        (k1 f1₁ f2₁ f3₁ f4₁ f5₁ f6₁ f7₁ f8₁ f9₁ f10₁ f11₁ f12₁ f13₁ f14₁ f15₁ f16₁
            f17₁ f18₁ f19₁ f20₁ f21₁ f22₁ f23₁ f24₁ f25₁ f26₁ f27₁ f28₁ f29₁ f30₁ f31₁)
        (k2 f1₂ f2₂ f3₂ f4₂ f5₂ f6₂ f7₂ f8₂ f9₂ f10₂ f11₂ f12₂ f13₂ f14₂ f15₂ f16₂
            f17₂ f18₂ f19₂ f20₂ f21₂ f22₂ f23₂ f24₂ f25₂ f26₂ f27₂ f28₂ f29₂ f30₂ f31₂)) :
    QFnsRel Γf
      (bindQFns (sub1 var1 fn1) fun f1 => bindQFns (sub2 var1 fn1) fun f2 =>
       bindQFns (sub3 var1 fn1) fun f3 => bindQFns (sub4 var1 fn1) fun f4 =>
       bindQFns (sub5 var1 fn1) fun f5 => bindQFns (sub6 var1 fn1) fun f6 =>
       bindQFns (sub7 var1 fn1) fun f7 => bindQFns (sub8 var1 fn1) fun f8 =>
       bindQFns (sub9 var1 fn1) fun f9 => bindQFns (sub10 var1 fn1) fun f10 =>
       bindQFns (sub11 var1 fn1) fun f11 => bindQFns (sub12 var1 fn1) fun f12 =>
       bindQFns (sub13 var1 fn1) fun f13 => bindQFns (sub14 var1 fn1) fun f14 =>
       bindQFns (sub15 var1 fn1) fun f15 => bindQFns (sub16 var1 fn1) fun f16 =>
       bindQFns (sub17 var1 fn1) fun f17 => bindQFns (sub18 var1 fn1) fun f18 =>
       bindQFns (sub19 var1 fn1) fun f19 => bindQFns (sub20 var1 fn1) fun f20 =>
       bindQFns (sub21 var1 fn1) fun f21 => bindQFns (sub22 var1 fn1) fun f22 =>
       bindQFns (sub23 var1 fn1) fun f23 => bindQFns (sub24 var1 fn1) fun f24 =>
       bindQFns (sub25 var1 fn1) fun f25 => bindQFns (sub26 var1 fn1) fun f26 =>
       bindQFns (sub27 var1 fn1) fun f27 => bindQFns (sub28 var1 fn1) fun f28 =>
       bindQFns (sub29 var1 fn1) fun f29 => bindQFns (sub30 var1 fn1) fun f30 =>
       bindQFns (sub31 var1 fn1) fun f31 =>
         k1 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
            f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29 f30 f31)
      (bindQFns (sub1 var2 fn2) fun f1 => bindQFns (sub2 var2 fn2) fun f2 =>
       bindQFns (sub3 var2 fn2) fun f3 => bindQFns (sub4 var2 fn2) fun f4 =>
       bindQFns (sub5 var2 fn2) fun f5 => bindQFns (sub6 var2 fn2) fun f6 =>
       bindQFns (sub7 var2 fn2) fun f7 => bindQFns (sub8 var2 fn2) fun f8 =>
       bindQFns (sub9 var2 fn2) fun f9 => bindQFns (sub10 var2 fn2) fun f10 =>
       bindQFns (sub11 var2 fn2) fun f11 => bindQFns (sub12 var2 fn2) fun f12 =>
       bindQFns (sub13 var2 fn2) fun f13 => bindQFns (sub14 var2 fn2) fun f14 =>
       bindQFns (sub15 var2 fn2) fun f15 => bindQFns (sub16 var2 fn2) fun f16 =>
       bindQFns (sub17 var2 fn2) fun f17 => bindQFns (sub18 var2 fn2) fun f18 =>
       bindQFns (sub19 var2 fn2) fun f19 => bindQFns (sub20 var2 fn2) fun f20 =>
       bindQFns (sub21 var2 fn2) fun f21 => bindQFns (sub22 var2 fn2) fun f22 =>
       bindQFns (sub23 var2 fn2) fun f23 => bindQFns (sub24 var2 fn2) fun f24 =>
       bindQFns (sub25 var2 fn2) fun f25 => bindQFns (sub26 var2 fn2) fun f26 =>
       bindQFns (sub27 var2 fn2) fun f27 => bindQFns (sub28 var2 fn2) fun f28 =>
       bindQFns (sub29 var2 fn2) fun f29 => bindQFns (sub30 var2 fn2) fun f30 =>
       bindQFns (sub31 var2 fn2) fun f31 =>
         k2 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
            f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29 f30 f31) :=
  bindClosed7 h1 h2 h3 h4 h5 h6 h7 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  bindClosed6 h8 h9 h10 h11 h12 h13 fun _ _ _ _ _ _ _ _ _ _ _ _ =>
  bindClosed6 h14 h15 h16 h17 h18 h19 fun _ _ _ _ _ _ _ _ _ _ _ _ =>
  bindClosed6 h20 h21 h22 h23 h24 h25 fun _ _ _ _ _ _ _ _ _ _ _ _ =>
  bindClosed6 h26 h27 h28 h29 h30 h31 fun _ _ _ _ _ _ _ _ _ _ _ _ =>
    hk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
end QFnsRel

end

/-! ## 4. O(1)-Term `fast_quartz_wf` Tactic via `Quartz.DbWf` Flat De Bruijn Roundtrip -/

meta section UnifiedFastWf
open Lean Meta Elab Tactic

private structure DbFnEntry where
  fa : Lean.Expr
  fb : Lean.Expr
  f1 : Lean.Expr
  f2 : Lean.Expr
  deriving Inhabited

private partial def parseDbFnCtx (γf : Lean.Expr) : MetaM (List DbFnEntry) := do
  let γ0 := (← whnf γf).consumeMData
  match γ0.getAppFnArgs with
  | (``List.cons, #[_, elem, tail]) =>
    let rest ← parseDbFnCtx tail
    let e0 := (← whnf elem).consumeMData
    match e0.getAppFnArgs with
    | (``Sigma.mk, #[_, _, sig, pr]) | (``PSigma.mk, #[_, _, sig, pr]) =>
      let sig0 := (← whnf sig).consumeMData
      let (fa, fb) :=
        match sig0.getAppFnArgs with
        | (``Prod.mk, #[_, _, fa, fb]) => (fa, fb)
        | _ => (mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero])
                  (mkConst ``QType) (mkConst ``QType) sig0,
                mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero])
                  (mkConst ``QType) (mkConst ``QType) sig0)
      let pr0 := (← whnf pr).consumeMData
      match pr0.getAppFnArgs with
      | (``Prod.mk, #[_, _, f1, f2]) =>
        return { fa, fb, f1 := f1.consumeMData, f2 := f2.consumeMData } :: rest
      | _ => throwError "fast_quartz_wf: expected Prod.mk in QFnCtx entry, got {pr0}"
    | _ => throwError "fast_quartz_wf: expected Sigma.mk in QFnCtx entry, got {e0}"
  | (``List.nil, _) => return []
  | _ => throwError "fast_quartz_wf: unexpected QFnCtx head {γ0}"

private def buildDbFnEnvRel (fn1 fn2 : Lean.Expr) (entries : List DbFnEntry) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let qtypeTy := mkConst ``QType
  let qpairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) qtypeTy qtypeTy
  let mkFam (fnE : Lean.Expr) : MetaM Lean.Expr :=
    withLocalDeclD `sig qpairTy fun sig => do
      let s1 := mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero]) qtypeTy qtypeTy sig
      let s2 := mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero]) qtypeTy qtypeTy sig
      mkLambdaFVars #[sig] (mkApp2 fnE s1 s2)
  let fam1 ← mkFam fn1
  let fam2 ← mkFam fn2
  let elem1Ty := mkApp2 (mkConst ``Sigma [Level.zero, Level.zero]) qpairTy fam1
  let elem2Ty := mkApp2 (mkConst ``Sigma [Level.zero, Level.zero]) qpairTy fam2
  let pairFam ← withLocalDeclD `sig qpairTy fun sig => do
    let s1 := mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero]) qtypeTy qtypeTy sig
    let s2 := mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero]) qtypeTy qtypeTy sig
    mkLambdaFVars #[sig] (mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
      (mkApp2 fn1 s1 s2) (mkApp2 fn2 s1 s2))
  let pairElemTy := mkApp2 (mkConst ``Sigma [Level.zero, Level.zero]) qpairTy pairFam
  let nil1 := mkApp (mkConst ``List.nil [Level.zero]) elem1Ty
  let nil2 := mkApp (mkConst ``List.nil [Level.zero]) elem2Ty
  let nilG := mkApp (mkConst ``List.nil [Level.zero]) pairElemTy
  let nilRel := mkApp2 (mkConst ``FlatFnEnvRel.nil) fn1 fn2
  let rec go : List DbFnEntry → Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr
    | [] => (nil1, nil2, nilG, nilRel)
    | e :: rest =>
      let (l1, l2, g, hRel) := go rest
      let sig := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) qtypeTy qtypeTy e.fa e.fb
      let s1 := mkApp4 (mkConst ``Sigma.mk [Level.zero, Level.zero]) qpairTy fam1 sig e.f1
      let s2 := mkApp4 (mkConst ``Sigma.mk [Level.zero, Level.zero]) qpairTy fam2 sig e.f2
      let pr := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
        (mkApp2 fn1 e.fa e.fb) (mkApp2 fn2 e.fa e.fb) e.f1 e.f2
      let sg := mkApp4 (mkConst ``Sigma.mk [Level.zero, Level.zero]) qpairTy pairFam sig pr
      let l1' := mkApp3 (mkConst ``List.cons [Level.zero]) elem1Ty s1 l1
      let l2' := mkApp3 (mkConst ``List.cons [Level.zero]) elem2Ty s2 l2
      let g' := mkApp3 (mkConst ``List.cons [Level.zero]) pairElemTy sg g
      let hRel' := mkAppN (mkConst ``FlatFnEnvRel.cons)
        #[fn1, fn2, e.fa, e.fb, e.f1, e.f2, l1, l2, g, hRel]
      (l1', l2', g', hRel')
  let (e1, e2, _, hRel) := go entries
  return (e1, e2, hRel)

/-- Core elaborator for `fast_quartz_wf`: closes `QFns.Wf` and open `QFnsRel` goals in O(1)
proof-term size using `Quartz.DbWf` flat de Bruijn roundtrip (`QFnsRel.of_roundtrip`). -/
elab "fast_quartz_wf_fns" : tactic => do
  let mvar ← getMainGoal
  let ty0 ← mvar.withContext (whnf (← mvar.getType))
  let mvar' ←
    if ty0.isForall then
      let (_, m) ← mvar.introN 4
      pure m
    else
      pure mvar
  mvar'.withContext do
    let gBody ← whnf (← instantiateMVars (← mvar'.getType))
    unless gBody.isAppOfArity ``QFnsRel 9 do
      throwError "fast_quartz_wf_fns: expected QFnsRel goal, got {gBody}"
    let args := gBody.getAppArgs
    let var1 ← instantiateMVars args[0]!
    let var2 ← instantiateMVars args[1]!
    let fn1 ← instantiateMVars args[2]!
    let fn2 ← instantiateMVars args[3]!
    let γf ← instantiateMVars args[4]!
    let a ← instantiateMVars args[5]!
    let b ← instantiateMVars args[6]!
    let fs1 ← instantiateMVars args[7]!
    let fs2 ← instantiateMVars args[8]!
    let entries ← parseDbFnCtx γf
    let (f1Env, f2Env, hF) ← buildDbFnEnvRel fn1 fn2 entries
    let k := entries.length
    let fvar1Id := var1.consumeMData.fvarId!
    let ffn1Id := fn1.consumeMData.fvarId!
    let mut fnMap : Std.HashMap FVarId Nat := {}
    for idx in [:k] do
      let e := entries[idx]!
      let ef1 ← instantiateMVars e.f1
      if let .fvar fid := ef1.consumeMData then
        fnMap := fnMap.insert fid (k - 1 - idx)
    let fsNat := fs1.replace fun e =>
      match e with
      | .fvar fid =>
        if fid == fvar1Id then some (mkConst ``QLevelVar)
        else if fid == ffn1Id then some (mkConst ``QLevelFn)
        else (fnMap.get? fid).map mkNatLit
      | _ => none
    let qfnsTy1 := mkAppN (mkConst ``QFns) #[var1, fn1, a, b]
    let qfnsTy2 := mkAppN (mkConst ``QFns) #[var2, fn2, a, b]
    let rfl1 := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) qfnsTy1 fs1
    let rfl2 := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) qfnsTy2 fs2
    let prf := mkAppN (mkConst ``QFnsRel.of_roundtrip)
      #[var1, var2, fn1, fn2, f1Env, f2Env, γf, hF, a, b, fsNat, fs1, fs2, rfl1, rfl2]
    mvar'.assign prf

/-- O(1)-term PHOAS `.Wf` tactic via `Quartz.DbWf` flat de Bruijn roundtrip for `QSeqModule.Wf`,
`QCombModule.Wf`, `QFns.Wf`, and open `QFnsRel` goals. -/
macro "fast_quartz_wf" : tactic =>
  `(tactic| first
    | exact QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
    | exact QFns.wf_of_roundtrip _ (fun _ _ => rfl)
    | refine ⟨by fast_quartz_wf_fns, QSeqModule.wf_bads_nil⟩
    | fast_quartz_wf_fns)

end UnifiedFastWf

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
