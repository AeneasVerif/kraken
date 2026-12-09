/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude

/-!
# Centralized Parametricity (`QExprRel` / `QEExprRel`) Lemmas
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers`)

Shared zero-axiom parametricity lemmas for `LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude`
combinators so individual
architectural modules never duplicate `*_rel` boilerplate or custom `wf` tactics.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch

open LeanQbe.T.Examples.Quartz

@[expose] public section

section RelLemmas
variable {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
variable {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}

theorem qexpr_cond_rel (b : Bool) {t : QType}
    {a1 b1 : QExpr var1 fn1 t} {a2 b2 : QExpr var2 fn2 t}
    (ha : QExprRel Γv Γf a1 a2) (hb : QExprRel Γv Γf b1 b2) :
    QExprRel Γv Γf (if b then a1 else b1) (if b then a2 else b2) := by
  cases b <;> assumption

theorem qeexpr_cond_rel (b : Bool) {t : QType}
    {a1 b1 : QEExpr var1 fn1 t} {a2 b2 : QEExpr var2 fn2 t}
    (ha : QEExprRel Γv Γf a1 a2) (hb : QEExprRel Γv Γf b1 b2) :
    QEExprRel Γv Γf (if b then a1 else b1) (if b then a2 else b2) := by
  cases b <;> assumption

theorem qMux4_rel {t : QType}
    {s1 : QExpr var1 fn1 (.bits 2)} {s2 : QExpr var2 fn2 (.bits 2)}
    {v01 v11 v21 v31 : QExpr var1 fn1 t} {v02 v12 v22 v32 : QExpr var2 fn2 t}
    (hs : QExprRel Γv Γf s1 s2)
    (h0 : QExprRel Γv Γf v01 v02) (h1 : QExprRel Γv Γf v11 v12)
    (h2 : QExprRel Γv Γf v21 v22) (h3 : QExprRel Γv Γf v31 v32) :
    QExprRel Γv Γf (qMux4 s1 v01 v11 v21 v31) (qMux4 s2 v02 v12 v22 v32) := by
  dsimp only [qMux4]
  exact .ite (.unop _ hs) (.ite (.unop _ hs) h3 h2) (.ite (.unop _ hs) h1 h0)

theorem qMux3_rel {t : QType}
    {s1 : QExpr var1 fn1 (.bits 2)} {s2 : QExpr var2 fn2 (.bits 2)}
    {v01 v11 v21 : QExpr var1 fn1 t} {v02 v12 v22 : QExpr var2 fn2 t}
    (hs : QExprRel Γv Γf s1 s2)
    (h0 : QExprRel Γv Γf v01 v02) (h1 : QExprRel Γv Γf v11 v12) (h2 : QExprRel Γv Γf v21 v22) :
    QExprRel Γv Γf (qMux3 s1 v01 v11 v21) (qMux3 s2 v02 v12 v22) := by
  dsimp only [qMux3]
  exact .ite (.unop _ hs) h2 (.ite (.unop _ hs) h1 h0)

theorem selectWay4_rel {t : QType}
    {s1 : QExpr var1 fn1 (.bits 2)} {s2 : QExpr var2 fn2 (.bits 2)}
    {w1 : QExpr var1 fn1 (Ways4 t)} {w2 : QExpr var2 fn2 (Ways4 t)}
    (hs : QExprRel Γv Γf s1 s2) (hw : QExprRel Γv Γf w1 w2) :
    QExprRel Γv Γf (selectWay4 s1 w1) (selectWay4 s2 w2) :=
  qMux4_rel hs (.get _ hw (.const _)) (.get _ hw (.const _))
    (.get _ hw (.const _)) (.get _ hw (.const _))

theorem mkWays4_rel {t : QType}
    {f1 : Fin 4 → QEExpr var1 fn1 t} {f2 : Fin 4 → QEExpr var2 fn2 t}
    (hf : ∀ {Γv' : QVarCtx var1 var2} (i : Fin 4), QEExprRel Γv' Γf (f1 i) (f2 i)) :
    QEExprRel Γv Γf (mkWays4 f1) (mkWays4 f2) := by
  dsimp only [mkWays4]
  refine .bind _ (hf 0) fun _ _ => .bind _ (hf 1) fun _ _ =>
         .bind _ (hf 2) fun _ _ => .bind _ (hf 3) fun _ _ => ?_
  quartz_wf_core

theorem qMask_rel {w : Nat}
    {x1 : QExpr var1 fn1 (.bits w)} {x2 : QExpr var2 fn2 (.bits w)}
    (hx : QExprRel Γv Γf x1 x2) (mask pat : BitVec w) :
    QExprRel Γv Γf (qMask x1 mask pat) (qMask x2 mask pat) :=
  .binop _ (.binop _ hx (.const _)) (.const _)

theorem qMaskAny_rel {w : Nat}
    {x1 : QExpr var1 fn1 (.bits w)} {x2 : QExpr var2 fn2 (.bits w)}
    (hx : QExprRel Γv Γf x1 x2) (cases : List (BitVec w × BitVec w)) :
    QExprRel Γv Γf (qMaskAny x1 cases) (qMaskAny x2 cases) := by
  induction cases with
  | nil => exact .const _
  | cons c cs ih =>
    cases cs with
    | nil => exact qMask_rel hx c.1 c.2
    | cons c2 cs2 => exact .binop _ (qMask_rel hx c.1 c.2) ih

theorem qRevSlice_rel {n : Nat}
    {x1 : QExpr var1 fn1 (.bits n)} {x2 : QExpr var2 fn2 (.bits n)}
    (hx : QExprRel Γv Γf x1 x2) :
    ∀ (off w : Nat), QExprRel Γv Γf (qRevSlice off w x1) (qRevSlice off w x2)
  | _, 0 => .const _
  | off, w + 1 => .binop .app (qRevSlice_rel hx (off + 1) w) (.unop (.slice off 1) hx)

theorem qRev32_rel
    {x1 : QExpr var1 fn1 (.bits 32)} {x2 : QExpr var2 fn2 (.bits 32)}
    (hx : QExprRel Γv Γf x1 x2) :
    QExprRel Γv Γf (qRev32 x1) (qRev32 x2) :=
  qRevSlice_rel hx 0 32

theorem qMapArray_rel {t : QType} {len : Nat} (idxW : Nat)
    {u1 : Nat → QExpr var1 fn1 t → QEExpr var1 fn1 t}
    {u2 : Nat → QExpr var2 fn2 t → QEExpr var2 fn2 t}
    (hu : ∀ {Γv' : QVarCtx var1 var2} (k : Nat)
            {e1 : QExpr var1 fn1 t} {e2 : QExpr var2 fn2 t},
            QExprRel Γv' Γf e1 e2 → QEExprRel Γv' Γf (u1 k e1) (u2 k e2)) :
    ∀ (n : Nat) {Γv' : QVarCtx var1 var2}
      {a1 : QExpr var1 fn1 (.array t len)} {a2 : QExpr var2 fn2 (.array t len)},
      QExprRel Γv' Γf a1 a2 →
      QEExprRel Γv' Γf (qMapArray idxW u1 n a1) (qMapArray idxW u2 n a2)
  | 0, _, _, _, ha => .ret ha
  | k + 1, _, _, _, ha => by
    dsimp only [qMapArray]
    refine .letE _ (.get _ ha (.binop .mkPair (.const _) (.const _))) fun _ _ => ?_
    refine .bind _ (hu k (.var (.head _))) fun _ _ => ?_
    refine .bind _ (.upd _ (.binop .mkPair (.const _) (.const _))
      (ha.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) (.var (.head _))) fun _ _ => ?_
    exact qMapArray_rel idxW hu k (.var (.head _))

end RelLemmas

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch
