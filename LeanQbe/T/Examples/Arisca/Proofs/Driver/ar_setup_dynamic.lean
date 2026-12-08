/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_setup_dynamic
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_aalloc
public import LeanQbe.T.Examples.Arisca.Src.Driver
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Arisca.Proofs.Driver.D2Geom
meta import Lean.Elab.Tactic

/-!
# WP Soundness Proof for `ar_setup_dynamic` (`Arisca.Proofs.Driver.ar_setup_dynamic`)

`XPost`-polymorphic (`noExit = true`, `<= std3`) WP proof for `ar_setup_dynamic`
(`ar_setup_dynamic_wp`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Src.Driver

section
set_option maxRecDepth 2048

c0_subexpr! dynAllocsExpr from ar_setup_dynamic_body at
  [letSkip 14, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2, jnzF, letSkip 2, group, body 0,
   letSkip 1, jnzF, letSkip 3, storeSkip 1, letSkip 1, storeSkip 1]

c0_subexpr! dynAllocsQ1bExpr from ar_setup_dynamic_body at
  [letSkip 14, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2, jnzF, letSkip 2, group, body 0,
   letSkip 1, jnzF, letSkip 3, storeSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 2, storeSkip 1]

c0_subexpr! dynAllocsQ2Expr from ar_setup_dynamic_body at
  [letSkip 14, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2, jnzF, letSkip 2, group, body 0,
   letSkip 1, jnzF, letSkip 3, storeSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 2, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1]

c0_subexpr! dynAllocsHalf2Expr from ar_setup_dynamic_body at
  [letSkip 14, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2, jnzF, letSkip 2, group, body 0,
   letSkip 1, jnzF, letSkip 3, storeSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 2, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 2, storeSkip 1]

c0_subexpr! dynAllocsQ3bExpr from ar_setup_dynamic_body at
  [letSkip 14, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2, jnzF, letSkip 2, group, body 0,
   letSkip 1, jnzF, letSkip 3, storeSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 2, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 2, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1]

c0_subexpr! dynAllocsQ4Expr from ar_setup_dynamic_body at
  [letSkip 14, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2, jnzF, letSkip 2, group, body 0,
   letSkip 1, jnzF, letSkip 3, storeSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 2, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 2, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 2, callSkip 1, letSkip 1, storeSkip 1]

c0_subexpr! dynAllocsQ4bExpr from ar_setup_dynamic_body at
  [letSkip 14, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2, jnzF, letSkip 2, group, body 0,
   letSkip 1, jnzF, letSkip 3, storeSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 2, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 2, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 2, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   callSkip 1, letSkip 1, storeSkip 1,
   letSkip 2, storeSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1]

c0_subexpr! dynAllocsQ5Expr from ar_setup_dynamic_body at
  [letSkip 14, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2, jnzF, letSkip 2, group, body 0,
   letSkip 1, jnzF, letSkip 3, storeSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 2, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 2, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 2, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   callSkip 1, letSkip 1, storeSkip 1,
   letSkip 2, storeSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1]

c0_subexpr! dynChecksExpr from ar_setup_dynamic_body at
  [letSkip 14, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2, jnzF, letSkip 2, group, body 0,
   letSkip 1, jnzF, letSkip 3, storeSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 2, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 1, storeSkip 1,
   letSkip 5, callSkip 1, storeSkip 1, letSkip 5, callSkip 1, storeSkip 1,
   letSkip 2, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 2, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   callSkip 1, letSkip 1, storeSkip 1,
   letSkip 2, storeSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1,
   letSkip 1, callSkip 1, letSkip 1, storeSkip 1]

end

section
set_option allowUnsafeReducibility true
attribute [semireducible]
  dynAllocsExpr dynAllocsQ1bExpr dynAllocsQ2Expr dynAllocsHalf2Expr
  dynAllocsQ3bExpr dynAllocsQ4Expr dynAllocsQ4bExpr dynAllocsQ5Expr dynChecksExpr
end

private theorem align8_add_of_mod {a b : Nat} (ha : a % 8 = 0) :
    align8 (a + b) = a + align8 b := by
  unfold align8; omega

private theorem alloc_chain {w p tp : BitVec 64} {prevTop : Nat} {nbytes : BitVec 64}
    {A delta alDelta : Nat}
    (hp : p ≠ 0#64 → p = w + BitVec.ofNat 64 (align8 prevTop) ∧
      tp.toNat = align8 prevTop + nbytes.toNat)
    (hne : p ≠ 0#64) (hprev : align8 prevTop = A) (hnb : nbytes.toNat = delta)
    (hal : align8 delta = alDelta) :
    p = w + BitVec.ofNat 64 A ∧ tp.toNat = A + delta ∧ align8 tp.toNat = A + alDelta := by
  obtain ⟨h1, h2⟩ := hp hne
  have hmod : A % 8 = 0 := hprev ▸ align8_mod prevTop
  rw [hprev] at h1
  rw [hprev, hnb] at h2
  refine ⟨h1, h2, ?_⟩
  rw [h2, align8_add_of_mod hmod, hal]

local elab "fast_ptr_omega" : tactic => open Lean Meta Elab Tactic in withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let mut g1 := g
  for d in (← getLCtx) do
    if !d.isImplementationDetail && !ty.containsFVar d.fvarId then
      if let some g2 ← observing? (g1.clear d.fvarId) then
        g1 := g2
  Lean.Elab.Tactic.replaceMainGoal [g1]
  evalTactic (← `(tactic| ((try dsimp only); try omega)))

private theorem ptr_norm {w p : BitVec 64} {a b : Nat} (h : p = w + BitVec.ofNat 64 a)
    (heq : a = b := by fast_ptr_omega) :
    p = w + BitVec.ofNat 64 b :=
  heq ▸ h

private theorem getD_set2_0 {l : List (BitVec 64)} {a b : BitVec 64} (h : l.length = 2) :
    ((l.set 0 a).set 1 b).getD 0 0#64 = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by decide),
    List.getElem?_set_self (by omega)]
  rfl

private theorem getD_set2_1 {l : List (BitVec 64)} {a b : BitVec 64} (h : l.length = 2) :
    ((l.set 0 a).set 1 b).getD 1 0#64 = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp [h])]; rfl

private theorem lengths_upd {s s' : ArCtxState} (hl : ArCtxLengthsOk s)
    (h1 : s'.g_lmask = s.g_lmask := by dsimp; try rfl)
    (h2 : s'.g_tin = s.g_tin := by dsimp; try rfl)
    (h3 : s'.g_tto = s.g_tto := by dsimp; try rfl)
    (h9 : s'.g_outs = s.g_outs := by dsimp; try rfl)
    (h10 : s'.g_innet = s.g_innet := by dsimp; try rfl)
    (h11 : s'.g_inneg = s.g_inneg := by dsimp; try rfl)
    (h12 : s'.g_lnode = s.g_lnode := by dsimp; try rfl)
    (h13 : s'.g_vs = s.g_vs := by dsimp; try rfl)
    (h4 : s'.tm.length = s.tm.length := by (try simp +zetaDelta only [List.length_set]); try rfl)
    (h5 : s'.ts.length = s.ts.length := by (try simp +zetaDelta only [List.length_set]); try rfl)
    (h6 : s'.tl.length = s.tl.length := by (try simp +zetaDelta only [List.length_set]); try rfl)
    (h7 : s'.th.length = s.th.length := by (try simp +zetaDelta only [List.length_set]); try rfl)
    (h8 : s'.pool.length = s.pool.length := by
      (try simp +zetaDelta only [List.length_set]); try rfl) :
    ArCtxLengthsOk s' :=
  ⟨h1 ▸ hl.g_lmask, h2 ▸ hl.g_tin, h3 ▸ hl.g_tto,
   h4.trans hl.tm, h5.trans hl.ts, h6.trans hl.tl, h7.trans hl.th, h8.trans hl.pool,
   h9 ▸ hl.g_outs, h10 ▸ hl.g_innet, h11 ▸ hl.g_inneg, h12 ▸ hl.g_lnode, h13 ▸ hl.g_vs⟩

private theorem bytes_to_arCtxMem_of_eq {cx : BitVec 64} {r : ArCtx} {s : ArCtxState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes cx r.toBytes ⋆ R) m) (hr : r = s.toArCtx) (hl : ArCtxLengthsOk s) :
    (arCtxMem cx s ⋆ R) m := by
  rw [hr] at hm
  exact sep_mono (fun m0 h0 => arCtxMem_of_bytes_rule cx s hl m0 h0) hm

local macro "grab_alloc" p:ident tp:ident hb:ident ht:ident hp:ident : grind =>
  `(grind| ftactic => rename_i $p:ident $tp:ident _ $hb:ident $ht:ident $hp:ident)

local elab "close_alloc_side" : tactic => open Lean Meta Elab Tactic in withMainContext do
  let ty := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  if ty.isAppOf ``LeanQbe.T.wp then return
  evalTactic (← `(tactic| first | rfl | assumption))

local macro "alloc_call" h:ident p:ident tp:ident hb:ident ht:ident hp:ident : grind =>
  `(grind|
    ((fcall $h:ident <;> ftactic => close_alloc_side);
     grab_alloc $p:ident $tp:ident $hb:ident $ht:ident $hp:ident))

open Lean Meta Elab Tactic in
private meta partial def cutStoresAux (eTy : Lean.Expr) (rem : Nat) (e : Lean.Expr) :
    MetaM (Nat × Lean.Expr) := do
  if rem == 0 then return (0, e)
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``LeanQbe.T.Expr.store && args.size == 7 then
    if rem == 1 then
      let k := args[6]!
      let fvars ← (← getLCtx).getFVars.filterM fun fv => do
        let d ← fv.fvarId!.getDecl
        return !d.isImplementationDetail && k.containsFVar fv.fvarId!
      let lam ← mkLambdaFVars fvars k
      let lamTy ← mkForallFVars fvars eTy
      let auxName ← mkAuxDeclName `dyn_cut
      withoutExporting <| addDecl <| .defnDecl {
        name := auxName, levelParams := [], type := lamTy, value := lam,
        hints := .regular 0, safety := .safe }
      setIrreducibleAttribute auxName
      return (0, mkAppN fn (args.set! 6 (mkAppN (mkConst auxName) fvars)))
    else
      let (rem', k') ← cutStoresAux eTy (rem - 1) args[6]!
      return (rem', mkAppN fn (args.set! 6 k'))
  else if (fn.isConstOf ``LeanQbe.T.Expr.let_ && args.size == 6) ||
      (fn.isConstOf ``LeanQbe.T.Expr.load && args.size == 6) ||
      (fn.isConstOf ``LeanQbe.T.Expr.call && args.size == 8) then
    let kIdx := args.size - 1
    match args[kIdx]!.consumeMData with
    | .lam nm bTy bBody bi =>
      withLocalDecl nm bi bTy fun x => do
        let (rem', b') ← cutStoresAux eTy rem (bBody.instantiate1 x)
        return (rem', mkAppN fn (args.set! kIdx (← mkLambdaFVars #[x] b')))
    | _ => return (rem, e)
  else if fn.isConstOf ``LeanQbe.T.Expr.jnz && args.size == 6 then
    if args[4]!.getAppFn.isConstOf ``LeanQbe.T.Expr.ret then
      let (rem', f') ← cutStoresAux eTy rem args[5]!
      return (rem', mkAppN fn (args.set! 5 f'))
    else
      let (rem1, t') ← cutStoresAux eTy rem args[4]!
      if rem1 == 0 then return (0, mkAppN fn (args.set! 4 t'))
      let (rem2, f') ← cutStoresAux eTy rem1 args[5]!
      return (rem2, mkAppN fn ((args.set! 4 t').set! 5 f'))
  else if fn.isConstOf ``LeanQbe.T.Expr.group && args.size == 6 then
    match args[4]!.consumeMData with
    | .lam jNm jTy jBody jBi =>
      withLocalDecl jNm jBi jTy fun js => do
        let bsE := jBody.instantiate1 js
        let bFn := bsE.getAppFn; let bArgs := bsE.getAppArgs
        if bFn.isConstOf ``LeanQbe.T.Blocks.cons && bArgs.size == 7 then
          match bArgs[5]!.consumeMData with
          | .lam xNm xTy xBody xBi =>
            withLocalDecl xNm xBi xTy fun xs => do
              let (rem', hdB') ← cutStoresAux eTy rem (xBody.instantiate1 xs)
              let hd' ← mkLambdaFVars #[xs] hdB'
              let bs' := mkAppN bFn (bArgs.set! 5 hd')
              let bodies' ← mkLambdaFVars #[js] bs'
              return (rem', mkAppN fn (args.set! 4 bodies'))
          | _ => return (rem, e)
        else return (rem, e)
    | _ => return (rem, e)
  else
    return (rem, e)

local elab "cut_wp_stores " n:num : tactic => open Lean Meta Elab Tactic in withMainContext do
  let goal ← getMainGoal
  let ty := (← instantiateMVars (← goal.getType)).cleanupAnnotations
  unless ty.isAppOfArity ``LeanQbe.T.wp 6 do throwError "cut_wp_stores: expected wp goal"
  let a := ty.getAppArgs
  let (gE, rs, qE, xE, origE, mE) := (a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!)
  let fn0 := origE.getAppFn
  let args0 := origE.getAppArgs
  let unf0 ← match fn0 with
    | .const nm us =>
      match (← getEnv).find? nm with
      | some (.defnInfo di) => pure ((di.value.instantiateLevelParams di.levelParams us).beta args0)
      | _ => pure origE
    | _ => pure origE
  let unfE :=
    if unf0.getAppFn.isConstOf ``Prod.casesOn && unf0.getAppArgs.size >= 6 then
      let ca := unf0.getAppArgs
      let pr := ca[4]!
      if pr.isAppOfArity ``Prod.mk 4 then
        let step1 := (ca[5]!.beta #[pr.getArg! 2, pr.getArg! 3]).beta (ca.extract 6 ca.size)
        if step1.getAppFn.isConstOf ``PUnit.casesOn && step1.getAppArgs.size >= 4 then
          let ua := step1.getAppArgs
          ua[3]!.beta (ua.extract 4 ua.size)
        else step1
      else unf0
    else unf0
  let eTy := mkApp3 (mkConst ``LeanQbe.T.Expr)
    (mkConst ``LeanQbe.T.Val) (mkConst ``LeanQbe.T.Cont) rs
  let (rem', cutE) ← cutStoresAux eTy n.getNat unfE
  if rem' > 0 then
    throwError "cut_wp_stores: remaining={rem'}, head={unfE.getAppFn}"
  let newGoalTy := mkAppN (mkConst ``LeanQbe.T.wp) #[gE, rs, qE, xE, cutE, mE]
  let newGoal ← mkFreshExprSyntheticOpaqueMVar newGoalTy
  let reflPf := mkApp2 (mkConst ``Eq.refl [1]) eTy origE
  let pf := mkAppN (mkConst ``FC.Ext.wp_congr_expr)
    #[gE, rs, qE, xE, mE, origE, cutE, reflPf, newGoal]
  goal.assign pf
  replaceMainGoal [newGoal.mvarId!]

local elab "kernel_wp_change " t:term : tactic => open Lean Meta Elab Tactic in withMainContext do
  let goal ← getMainGoal
  let ty := (← instantiateMVars (← goal.getType)).cleanupAnnotations
  unless ty.isAppOfArity ``LeanQbe.T.wp 6 do throwError "kernel_wp_change: expected wp goal"
  let a := ty.getAppArgs
  let (gE, rs, qE, xE, origE, mE) := (a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!)
  let eTy := mkApp3 (mkConst ``LeanQbe.T.Expr)
    (mkConst ``LeanQbe.T.Val) (mkConst ``LeanQbe.T.Cont) rs
  let targetE ← Term.elabTerm t (some eTy)
  let newGoalTy := mkAppN (mkConst ``LeanQbe.T.wp) #[gE, rs, qE, xE, targetE, mE]
  let newGoal ← mkFreshExprSyntheticOpaqueMVar newGoalTy
  let reflPf := mkApp2 (mkConst ``Eq.refl [1]) eTy origE
  let pf := mkAppN (mkConst ``FC.Ext.wp_congr_expr)
    #[gE, rs, qE, xE, mE, origE, targetE, reflPf, newGoal]
  goal.assign pf
  Lean.Elab.Tactic.replaceMainGoal [newGoal.mvarId!]

@[irreducible] private def ChecksEq (r32 : ArCtx) (s0 : ArCtxState)
    (cap p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20
      p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 tp31 : BitVec 64) : Prop :=
  r32 = ({ s0 with
    top := tp31, rs_cap := cap.setWidth 32, rs_pcap := cap * 12,
    rs_m := p1, rs_l := p2, rs_h := p3, rs_pool := p4, tcap := cap.setWidth 32,
    tm := (s0.tm.set 0 p5).set 1 p9, ts := (s0.ts.set 0 p6).set 1 p10,
    tl := (s0.tl.set 0 p7).set 1 p11, th := (s0.th.set 0 p8).set 1 p12,
    pcap := cap * 12, pool := (s0.pool.set 0 p13).set 1 p14,
    qcap := cap.setWidth 32, qm := p15, qs := p16, ql := p17, qh := p18,
    ix := p19, ix2 := p20, bx := p21, vq_off := p22, vq := p23, vq_skip := p24,
    rcap := cap.setWidth 32, rpcap := cap * 12,
    rm := p25, rl := p26, rh := p27, rm2 := p28, rl2 := p29, rh2 := p30,
    rpool := p31 } : ArCtxState).toArCtx

@[irreducible] private def InitDynEq (s1 s0 : ArCtxState) (cap : BitVec 64) : Prop :=
  s1 = { s0 with rs_cap := cap.setWidth 32, rs_pcap := cap * 12 }

private theorem dyn_checks_sound (Γ : T.Env) {cx : BitVec 64} {s0 : ArCtxState}
    {cap p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20
      p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 tp31 : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    (hlens : ArCtxLengthsOk s0)
    (hm : (arCtxMem cx { s0 with
        top := tp31, rs_cap := cap.setWidth 32, rs_pcap := cap * 12,
        rs_m := p1, rs_l := p2, rs_h := p3, rs_pool := p4, tcap := cap.setWidth 32,
        tm := (s0.tm.set 0 p5).set 1 p9, ts := (s0.ts.set 0 p6).set 1 p10,
        tl := (s0.tl.set 0 p7).set 1 p11, th := (s0.th.set 0 p8).set 1 p12,
        pcap := cap * 12, pool := (s0.pool.set 0 p13).set 1 p14,
        qcap := cap.setWidth 32, qm := p15, qs := p16, ql := p17, qh := p18,
        ix := p19, ix2 := p20, bx := p21, vq_off := p22, vq := p23, vq_skip := p24,
        rcap := cap.setWidth 32, rpcap := cap * 12,
        rm := p25, rl := p26, rh := p27, rm2 := p28, rl2 := p29, rh2 := p30,
        rpool := p31 } ⋆ R) m)
    (hFail : Q (false, ⟨⟩) m)
    (hSucc : p1 ≠ 0#64 → p2 ≠ 0#64 → p3 ≠ 0#64 → p4 ≠ 0#64 → p5 ≠ 0#64 →
      p6 ≠ 0#64 → p7 ≠ 0#64 → p8 ≠ 0#64 → p9 ≠ 0#64 → p10 ≠ 0#64 →
      p11 ≠ 0#64 → p12 ≠ 0#64 → p13 ≠ 0#64 → p14 ≠ 0#64 → p15 ≠ 0#64 →
      p16 ≠ 0#64 → p17 ≠ 0#64 → p18 ≠ 0#64 → p19 ≠ 0#64 → p20 ≠ 0#64 →
      p21 ≠ 0#64 → p22 ≠ 0#64 → p23 ≠ 0#64 → p24 ≠ 0#64 → p25 ≠ 0#64 →
      p26 ≠ 0#64 → p27 ≠ 0#64 → p28 ≠ 0#64 → p29 ≠ 0#64 → p30 ≠ 0#64 →
      p31 ≠ 0#64 → Q (true, ⟨⟩) m) :
    wp Γ Q X (dynChecksExpr cx) m := by
  obtain ⟨r32, hr32, hm_b⟩ : ∃ r32 : ArCtx,
      ChecksEq r32 s0 cap p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20
        p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 tp31 ∧
      (bytes cx r32.toBytes ⋆ R) m :=
    ⟨_, by unfold ChecksEq; rfl, sep_mono (fun m0 h0 => (arCtxMem_to_bytes_rule cx _ m0 h0).2) hm⟩
  clear hm
  delta dynChecksExpr
  sym =>
    fsteps
    all_goals ftactic =>
      first
      | exact hFail
      | (unfold ChecksEq at hr32; subst hr32
         dsimp only [ArCtxState.toArCtx, ArCtx.set_rs_m, mkC0Arr, FC.C0Arr.get,
           List.range, List.range.loop, List.map] at *
         have hd : (default : BitVec 64) = 0#64 := rfl
         simp only [hd,
             getD_set2_0 (a := p5) (b := p9) hlens.tm,
             getD_set2_1 (a := p5) (b := p9) hlens.tm,
             getD_set2_0 (a := p6) (b := p10) hlens.ts,
             getD_set2_1 (a := p6) (b := p10) hlens.ts,
             getD_set2_0 (a := p7) (b := p11) hlens.tl,
             getD_set2_1 (a := p7) (b := p11) hlens.tl,
             getD_set2_0 (a := p8) (b := p12) hlens.th,
             getD_set2_1 (a := p8) (b := p12) hlens.th,
             getD_set2_0 (a := p13) (b := p14) hlens.pool,
             getD_set2_1 (a := p13) (b := p14) hlens.pool] at *
         exact hSucc
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›)
           (by simpa [BitVec.ofNat_eq_ofNat] using ‹_›))

@[irreducible] private def Half2Cont (Γ : T.Env) (cx cap : BitVec 64) (s15 : ArCtxState)
    (baseTop : Nat) (R : Mem 64 → Prop) (Q : Post [.bool]) (X : XPost) : Prop :=
  ∀ (p15 tp15 p16 tp16 p17 tp17 p18 tp18 p19 tp19 p20 tp20 p21 tp21 p22 tp22
      p23 tp23 p24 tp24 p25 tp25 p26 tp26 p27 tp27 p28 tp28 p29 tp29 p30 tp30 p31 tp31 :
      BitVec 64) (m32 : Mem 64),
    baseTop ≤ tp31.toNat → tp31.toNat ≤ s15.wlen.toNat →
    (p15 ≠ 0#64 → p15 = s15.w + BitVec.ofNat 64 (align8 s15.top.toNat) ∧
      tp15.toNat = align8 s15.top.toNat + (4 * cap).toNat) →
    (p16 ≠ 0#64 → p16 = s15.w + BitVec.ofNat 64 (align8 tp15.toNat) ∧
      tp16.toNat = align8 tp15.toNat + (8 * cap).toNat) →
    (p17 ≠ 0#64 → p17 = s15.w + BitVec.ofNat 64 (align8 tp16.toNat) ∧
      tp17.toNat = align8 tp16.toNat + (8 * cap).toNat) →
    (p18 ≠ 0#64 → p18 = s15.w + BitVec.ofNat 64 (align8 tp17.toNat) ∧
      tp18.toNat = align8 tp17.toNat + (8 * cap).toNat) →
    (p19 ≠ 0#64 → p19 = s15.w + BitVec.ofNat 64 (align8 tp18.toNat) ∧
      tp19.toNat = align8 tp18.toNat + (4 * cap).toNat) →
    (p20 ≠ 0#64 → p20 = s15.w + BitVec.ofNat 64 (align8 tp19.toNat) ∧
      tp20.toNat = align8 tp19.toNat + (4 * cap).toNat) →
    (p21 ≠ 0#64 → p21 = s15.w + BitVec.ofNat 64 (align8 tp20.toNat) ∧
      tp21.toNat = align8 tp20.toNat + (4 * cap).toNat) →
    (p22 ≠ 0#64 → p22 = s15.w + BitVec.ofNat 64 (align8 tp21.toNat) ∧
      tp22.toNat = align8 tp21.toNat + (4 * cap + 4).toNat) →
    (p23 ≠ 0#64 → p23 = s15.w + BitVec.ofNat 64 (align8 tp22.toNat) ∧
      tp23.toNat = align8 tp22.toNat + (4 * (cap * 12)).toNat) →
    (p24 ≠ 0#64 → p24 = s15.w + BitVec.ofNat 64 (align8 tp23.toNat) ∧
      tp24.toNat = align8 tp23.toNat + cap.toNat) →
    (p25 ≠ 0#64 → p25 = s15.w + BitVec.ofNat 64 (align8 tp24.toNat) ∧
      tp25.toNat = align8 tp24.toNat + (4 * cap).toNat) →
    (p26 ≠ 0#64 → p26 = s15.w + BitVec.ofNat 64 (align8 tp25.toNat) ∧
      tp26.toNat = align8 tp25.toNat + (8 * cap).toNat) →
    (p27 ≠ 0#64 → p27 = s15.w + BitVec.ofNat 64 (align8 tp26.toNat) ∧
      tp27.toNat = align8 tp26.toNat + (8 * cap).toNat) →
    (p28 ≠ 0#64 → p28 = s15.w + BitVec.ofNat 64 (align8 tp27.toNat) ∧
      tp28.toNat = align8 tp27.toNat + (4 * cap).toNat) →
    (p29 ≠ 0#64 → p29 = s15.w + BitVec.ofNat 64 (align8 tp28.toNat) ∧
      tp29.toNat = align8 tp28.toNat + (8 * cap).toNat) →
    (p30 ≠ 0#64 → p30 = s15.w + BitVec.ofNat 64 (align8 tp29.toNat) ∧
      tp30.toNat = align8 tp29.toNat + (8 * cap).toNat) →
    (p31 ≠ 0#64 → p31 = s15.w + BitVec.ofNat 64 (align8 tp30.toNat) ∧
      tp31.toNat = align8 tp30.toNat + (4 * (cap * 12)).toNat) →
    (arCtxMem cx { s15 with
        top := tp31, qm := p15, qs := p16, ql := p17, qh := p18,
        ix := p19, ix2 := p20, bx := p21, vq_off := p22, vq := p23, vq_skip := p24,
        rcap := cap.setWidth 32, rpcap := cap * 12,
        rm := p25, rl := p26, rh := p27, rm2 := p28, rl2 := p29, rh2 := p30,
        rpool := p31 } ⋆
      (region (s15.w + BitVec.ofNat 64 baseTop) (tp31.toNat - baseTop) ⋆
       (region (s15.w + tp31) (s15.wlen.toNat - tp31.toNat) ⋆ R))) m32 →
    wp Γ Q X (dynChecksExpr cx) m32

@[irreducible] private def DynPost (cx : BitVec 64) (s0 : ArCtxState) (baseTop : Nat)
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (m' : Mem 64),
    ((ok = false ∧ ∃ s' : ArCtxState,
        s'.w = s0.w ∧ s'.wlen = s0.wlen ∧
        (arCtxMem cx s' ⋆
          region (s0.w + BitVec.ofNat 64 baseTop) (s0.wlen.toNat - baseTop) ⋆ R) m') ∨
     (ok = true ∧ ∃ (s' : ArCtxState)
        (rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64)) (rsPool : List (BitVec 32))
        (tm0 tm1 : List (BitVec 32)) (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
        (pool0 pool1 qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
        (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8))
        (rm : List (BitVec 32)) (rl rh : List (BitVec 64))
        (rm2 : List (BitVec 32)) (rl2 rh2 : List (BitVec 64))
        (rpool : List (BitVec 32)),
        let capn := s'.qcap.toNat
        let pw := s'.pcap.toNat
        16 ≤ capn ∧ capn ≤ 300000000 ∧ pw = 12 * capn ∧
        s'.rs_cap = s'.qcap ∧ s'.tcap = s'.qcap ∧ s'.rcap = s'.qcap ∧
        s'.rs_pcap = s'.pcap ∧ s'.rpcap = s'.pcap ∧
        s'.top.toNat ≤ s'.wlen.toNat ∧
        DynGeom s' s0.top.toNat capn ∧
        s' = { s0 with
          top := s'.top, rs_cap := s'.rs_cap, rs_pcap := s'.rs_pcap,
          tcap := s'.tcap, pcap := s'.pcap, qcap := s'.qcap,
          rcap := s'.rcap, rpcap := s'.rpcap,
          rs_m := s'.rs_m, rs_l := s'.rs_l, rs_h := s'.rs_h, rs_pool := s'.rs_pool,
          tm := s'.tm, ts := s'.ts, tl := s'.tl, th := s'.th, pool := s'.pool,
          qm := s'.qm, qs := s'.qs, ql := s'.ql, qh := s'.qh,
          ix := s'.ix, ix2 := s'.ix2, bx := s'.bx,
          vq_off := s'.vq_off, vq := s'.vq, vq_skip := s'.vq_skip,
          rm := s'.rm, rl := s'.rl, rh := s'.rh,
          rm2 := s'.rm2, rl2 := s'.rl2, rh2 := s'.rh2, rpool := s'.rpool } ∧
        rsM.length = capn ∧ rsL.length = capn ∧ rsH.length = capn ∧ rsPool.length = pw ∧
        tm0.length = capn ∧ tm1.length = capn ∧
        ts0.length = capn ∧ tl0.length = capn ∧ th0.length = capn ∧
        ts1.length = capn ∧ tl1.length = capn ∧ th1.length = capn ∧
        pool0.length = pw ∧ pool1.length = pw ∧
        qm.length = capn ∧ qs.length = capn ∧ ql.length = capn ∧ qh.length = capn ∧
        ix.length = capn ∧ ix2.length = capn ∧ bx.length = capn ∧
        vqOff.length = capn + 1 ∧ vq.length = pw ∧ vqSkip.length = capn ∧
        rm.length = capn ∧ rl.length = capn ∧ rh.length = capn ∧
        rm2.length = capn ∧ rl2.length = capn ∧ rh2.length = capn ∧ rpool.length = pw ∧
        (arCtxMem cx s' ⋆
          region (s0.w + BitVec.ofNat 64 baseTop) (align8 s0.top.toNat - baseTop) ⋆
          rsMem s' rsM rsL rsH rsPool ⋆
          tMem s' tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
          qMem s' qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆
          rMem s' rm rl rh rm2 rl2 rh2 rpool ⋆
          region (s'.w + s'.top) (s'.wlen.toNat - s'.top.toNat) ⋆ R) m')) →
    Q (ok, ⟨⟩) m'

@[irreducible] private def Q5Cont (Γ : T.Env) (cx : BitVec 64) (s31 : ArCtxState)
    (baseTop : Nat) (R : Mem 64 → Prop) (Q : Post [.bool]) (X : XPost) : Prop :=
  ∀ (p31 tp31 : BitVec 64) (m32 : Mem 64),
    baseTop ≤ tp31.toNat → tp31.toNat ≤ s31.wlen.toNat →
    (p31 ≠ 0#64 → p31 = s31.w + BitVec.ofNat 64 (align8 s31.top.toNat) ∧
      tp31.toNat = align8 s31.top.toNat + (4 * s31.rpcap).toNat) →
    (arCtxMem cx { s31 with top := tp31, rpool := p31 } ⋆
      (region (s31.w + BitVec.ofNat 64 baseTop) (tp31.toNat - baseTop) ⋆
       (region (s31.w + tp31) (s31.wlen.toNat - tp31.toNat) ⋆ R))) m32 →
    wp Γ Q X (dynChecksExpr cx) m32

private theorem dyn_allocs_q5 (Γ : T.Env)
    (hAlloc : ∀ xs m Q X, arAallocSpec xs m Q X →
      Γ "ar_aalloc" [i64, i64] [i64] xs m Q X)
    {cx cap : BitVec 64} {s31 : ArCtxState} {baseTop : Nat} {R : Mem 64 → Prop}
    {Q : Post [.bool]} {X : XPost} {m30 : Mem 64}
    (hm31 : (arCtxMem cx s31 ⋆
      (region (s31.w + BitVec.ofNat 64 baseTop) (s31.top.toNat - baseTop) ⋆
       (region (s31.w + s31.top) (s31.wlen.toNat - s31.top.toNat) ⋆ R))) m30)
    (hlens31 : ArCtxLengthsOk s31) (_hw31 : 0 < s31.w.toNat)
    (_hfit31 : s31.w.toNat + s31.wlen.toNat < 2 ^ 64)
    (_hbase31 : baseTop ≤ s31.top.toNat) (_htop31 : s31.top.toNat ≤ s31.wlen.toNat)
    (hrpcap : s31.rpcap = cap * 12)
    (hCont : Q5Cont Γ cx s31 baseTop R Q X) :
    wp Γ Q X (dynAllocsQ5Expr cx (cap * 12)) m30 := by
  have hDyn := dyn_alloc_has Γ hAlloc s31.w baseTop s31.wlen.toNat
  cut_wp_stores 1
  sym =>
    fsteps; alloc_call hDyn p31 tp31 hb31 ht31 hp31; fsteps
    ftactic =>
      rename_i m32 hm32
      have hm32' : (arCtxMem cx { s31 with top := tp31, rpool := p31 } ⋆
          (region (s31.w + BitVec.ofNat 64 baseTop) (tp31.toNat - baseTop) ⋆
           (region (s31.w + tp31) (s31.wlen.toNat - tp31.toNat) ⋆ R))) m32 :=
        bytes_to_arCtxMem_of_eq hm32
          (by
            try simp only [toArCtx_toArCtxState]
            dsimp only [ArCtxState.toArCtx, ArCtx.set_top, ArCtx.set_rpool])
          (lengths_upd hlens31)
      clear hm32 hm31
      rw [← hrpcap] at hp31
      kernel_wp_change (dynChecksExpr cx)
      unfold Q5Cont at hCont
      exact hCont p31 tp31 m32 hb31 ht31 hp31 hm32'

@[irreducible] private def Q4bCont (Γ : T.Env) (cx cap : BitVec 64) (s27 : ArCtxState)
    (baseTop : Nat) (R : Mem 64 → Prop) (Q : Post [.bool]) (X : XPost) : Prop :=
  ∀ (p27 tp27 p28 tp28 p29 tp29 p30 tp30 : BitVec 64) (m30 : Mem 64),
    baseTop ≤ tp30.toNat → tp30.toNat ≤ s27.wlen.toNat →
    (p27 ≠ 0#64 → p27 = s27.w + BitVec.ofNat 64 (align8 s27.top.toNat) ∧
      tp27.toNat = align8 s27.top.toNat + (8 * cap).toNat) →
    (p28 ≠ 0#64 → p28 = s27.w + BitVec.ofNat 64 (align8 tp27.toNat) ∧
      tp28.toNat = align8 tp27.toNat + (4 * cap).toNat) →
    (p29 ≠ 0#64 → p29 = s27.w + BitVec.ofNat 64 (align8 tp28.toNat) ∧
      tp29.toNat = align8 tp28.toNat + (8 * cap).toNat) →
    (p30 ≠ 0#64 → p30 = s27.w + BitVec.ofNat 64 (align8 tp29.toNat) ∧
      tp30.toNat = align8 tp29.toNat + (8 * cap).toNat) →
    (arCtxMem cx { s27 with top := tp30, rh := p27, rm2 := p28, rl2 := p29, rh2 := p30 } ⋆
      (region (s27.w + BitVec.ofNat 64 baseTop) (tp30.toNat - baseTop) ⋆
       (region (s27.w + tp30) (s27.wlen.toNat - tp30.toNat) ⋆ R))) m30 →
    wp Γ Q X (dynAllocsQ5Expr cx (cap * 12)) m30

private theorem dyn_allocs_q4b (Γ : T.Env)
    (hAlloc : ∀ xs m Q X, arAallocSpec xs m Q X →
      Γ "ar_aalloc" [i64, i64] [i64] xs m Q X)
    {cx cap : BitVec 64} {s27 : ArCtxState} {baseTop : Nat} {R : Mem 64 → Prop}
    {Q : Post [.bool]} {X : XPost} {m26 : Mem 64}
    (hm27 : (arCtxMem cx s27 ⋆
      (region (s27.w + BitVec.ofNat 64 baseTop) (s27.top.toNat - baseTop) ⋆
       (region (s27.w + s27.top) (s27.wlen.toNat - s27.top.toNat) ⋆ R))) m26)
    (hlens27 : ArCtxLengthsOk s27) (_hw27 : 0 < s27.w.toNat)
    (_hfit27 : s27.w.toNat + s27.wlen.toNat < 2 ^ 64)
    (_hbase27 : baseTop ≤ s27.top.toNat) (_htop27 : s27.top.toNat ≤ s27.wlen.toNat)
    (hCont : Q4bCont Γ cx cap s27 baseTop R Q X) :
    wp Γ Q X (dynAllocsQ4bExpr cx cap (cap * 12)) m26 := by
  have hDyn := dyn_alloc_has Γ hAlloc s27.w baseTop s27.wlen.toNat
  cut_wp_stores 4
  sym =>
    fsteps; alloc_call hDyn p27 tp27 hb27 ht27 hp27; fsteps
    alloc_call hDyn p28 tp28 hb28 ht28 hp28; fsteps
    alloc_call hDyn p29 tp29 hb29 ht29 hp29; fsteps
    alloc_call hDyn p30 tp30 hb30 ht30 hp30; fsteps
    ftactic =>
      rename_i m30 hm30
      have hm31 : (arCtxMem cx { s27 with
          top := tp30, rh := p27, rm2 := p28, rl2 := p29, rh2 := p30 } ⋆
          (region (s27.w + BitVec.ofNat 64 baseTop) (tp30.toNat - baseTop) ⋆
           (region (s27.w + tp30) (s27.wlen.toNat - tp30.toNat) ⋆ R))) m30 :=
        bytes_to_arCtxMem_of_eq hm30
          (by
            try simp only [toArCtx_toArCtxState]
            dsimp only [ArCtxState.toArCtx, ArCtx.set_top,
              ArCtx.set_rh, ArCtx.set_rm2, ArCtx.set_rl2, ArCtx.set_rh2])
          (lengths_upd hlens27)
      clear hm30 hm27
      kernel_wp_change (dynAllocsQ5Expr cx (cap * 12))
      unfold Q4bCont at hCont
      exact hCont p27 tp27 p28 tp28 p29 tp29 p30 tp30 m30 hb30 ht30 hp27 hp28 hp29 hp30 hm31

@[irreducible] private def Q4aCont (Γ : T.Env) (cx cap : BitVec 64) (s23 : ArCtxState)
    (baseTop : Nat) (R : Mem 64 → Prop) (Q : Post [.bool]) (X : XPost) : Prop :=
  ∀ (p23 tp23 p24 tp24 p25 tp25 p26 tp26 : BitVec 64) (m26 : Mem 64),
    baseTop ≤ tp26.toNat → tp26.toNat ≤ s23.wlen.toNat →
    (p23 ≠ 0#64 → p23 = s23.w + BitVec.ofNat 64 (align8 s23.top.toNat) ∧
      tp23.toNat = align8 s23.top.toNat + (4 * (cap * 12)).toNat) →
    (p24 ≠ 0#64 → p24 = s23.w + BitVec.ofNat 64 (align8 tp23.toNat) ∧
      tp24.toNat = align8 tp23.toNat + cap.toNat) →
    (p25 ≠ 0#64 → p25 = s23.w + BitVec.ofNat 64 (align8 tp24.toNat) ∧
      tp25.toNat = align8 tp24.toNat + (4 * cap).toNat) →
    (p26 ≠ 0#64 → p26 = s23.w + BitVec.ofNat 64 (align8 tp25.toNat) ∧
      tp26.toNat = align8 tp25.toNat + (8 * cap).toNat) →
    (arCtxMem cx { s23 with
        top := tp26, vq := p23, vq_skip := p24,
        rcap := cap.setWidth 32, rpcap := cap * 12, rm := p25, rl := p26 } ⋆
      (region (s23.w + BitVec.ofNat 64 baseTop) (tp26.toNat - baseTop) ⋆
       (region (s23.w + tp26) (s23.wlen.toNat - tp26.toNat) ⋆ R))) m26 →
    wp Γ Q X (dynAllocsQ4bExpr cx cap (cap * 12)) m26

private theorem dyn_allocs_q4a (Γ : T.Env)
    (hAlloc : ∀ xs m Q X, arAallocSpec xs m Q X →
      Γ "ar_aalloc" [i64, i64] [i64] xs m Q X)
    {cx cap : BitVec 64} {s23 : ArCtxState} {baseTop : Nat} {R : Mem 64 → Prop}
    {Q : Post [.bool]} {X : XPost} {m22 : Mem 64}
    (hm23 : (arCtxMem cx s23 ⋆
      (region (s23.w + BitVec.ofNat 64 baseTop) (s23.top.toNat - baseTop) ⋆
       (region (s23.w + s23.top) (s23.wlen.toNat - s23.top.toNat) ⋆ R))) m22)
    (hlens23 : ArCtxLengthsOk s23) (_hw23 : 0 < s23.w.toNat)
    (_hfit23 : s23.w.toNat + s23.wlen.toNat < 2 ^ 64)
    (_hbase23 : baseTop ≤ s23.top.toNat) (_htop23 : s23.top.toNat ≤ s23.wlen.toNat)
    (hCont : Q4aCont Γ cx cap s23 baseTop R Q X) :
    wp Γ Q X (dynAllocsQ4Expr cx cap (cap * 12)) m22 := by
  have hDyn := dyn_alloc_has Γ hAlloc s23.w baseTop s23.wlen.toNat
  cut_wp_stores 6
  sym =>
    fsteps; alloc_call hDyn p23 tp23 hb23 ht23 hp23; fsteps
    alloc_call hDyn p24 tp24 hb24 ht24 hp24; fsteps
    alloc_call hDyn p25 tp25 hb25 ht25 hp25; fsteps
    alloc_call hDyn p26 tp26 hb26 ht26 hp26; fsteps
    ftactic =>
      rename_i m26 hm26
      have hm27 : (arCtxMem cx { s23 with
          top := tp26, vq := p23, vq_skip := p24,
          rcap := cap.setWidth 32, rpcap := cap * 12, rm := p25, rl := p26 } ⋆
          (region (s23.w + BitVec.ofNat 64 baseTop) (tp26.toNat - baseTop) ⋆
           (region (s23.w + tp26) (s23.wlen.toNat - tp26.toNat) ⋆ R))) m26 :=
        bytes_to_arCtxMem_of_eq hm26
          (by
            try simp only [toArCtx_toArCtxState]
            dsimp only [ArCtxState.toArCtx, ArCtx.set_top,
              ArCtx.set_vq, ArCtx.set_vq_skip, ArCtx.set_rcap, ArCtx.set_rpcap,
              ArCtx.set_rm, ArCtx.set_rl]
            try rfl)
          (lengths_upd hlens23)
      clear hm26 hm23
      kernel_wp_change (dynAllocsQ4bExpr cx cap (cap * 12))
      unfold Q4aCont at hCont
      exact hCont p23 tp23 p24 tp24 p25 tp25 p26 tp26 m26 hb26 ht26 hp23 hp24 hp25 hp26 hm27

@[irreducible] private def Q3bCont (Γ : T.Env) (cx cap : BitVec 64) (s19 : ArCtxState)
    (baseTop : Nat) (R : Mem 64 → Prop) (Q : Post [.bool]) (X : XPost) : Prop :=
  ∀ (p19 tp19 p20 tp20 p21 tp21 p22 tp22 : BitVec 64) (m22 : Mem 64),
    baseTop ≤ tp22.toNat → tp22.toNat ≤ s19.wlen.toNat →
    (p19 ≠ 0#64 → p19 = s19.w + BitVec.ofNat 64 (align8 s19.top.toNat) ∧
      tp19.toNat = align8 s19.top.toNat + (4 * cap).toNat) →
    (p20 ≠ 0#64 → p20 = s19.w + BitVec.ofNat 64 (align8 tp19.toNat) ∧
      tp20.toNat = align8 tp19.toNat + (4 * cap).toNat) →
    (p21 ≠ 0#64 → p21 = s19.w + BitVec.ofNat 64 (align8 tp20.toNat) ∧
      tp21.toNat = align8 tp20.toNat + (4 * cap).toNat) →
    (p22 ≠ 0#64 → p22 = s19.w + BitVec.ofNat 64 (align8 tp21.toNat) ∧
      tp22.toNat = align8 tp21.toNat + (4 * cap + 4).toNat) →
    (arCtxMem cx { s19 with top := tp22, ix := p19, ix2 := p20, bx := p21, vq_off := p22 } ⋆
      (region (s19.w + BitVec.ofNat 64 baseTop) (tp22.toNat - baseTop) ⋆
       (region (s19.w + tp22) (s19.wlen.toNat - tp22.toNat) ⋆ R))) m22 →
    wp Γ Q X (dynAllocsQ4Expr cx cap (cap * 12)) m22

private theorem dyn_allocs_q3b (Γ : T.Env)
    (hAlloc : ∀ xs m Q X, arAallocSpec xs m Q X →
      Γ "ar_aalloc" [i64, i64] [i64] xs m Q X)
    {cx cap : BitVec 64} {s19 : ArCtxState} {baseTop : Nat} {R : Mem 64 → Prop}
    {Q : Post [.bool]} {X : XPost} {m18 : Mem 64}
    (hm19 : (arCtxMem cx s19 ⋆
      (region (s19.w + BitVec.ofNat 64 baseTop) (s19.top.toNat - baseTop) ⋆
       (region (s19.w + s19.top) (s19.wlen.toNat - s19.top.toNat) ⋆ R))) m18)
    (hlens19 : ArCtxLengthsOk s19) (_hw19 : 0 < s19.w.toNat)
    (_hfit19 : s19.w.toNat + s19.wlen.toNat < 2 ^ 64)
    (_hbase19 : baseTop ≤ s19.top.toNat) (_htop19 : s19.top.toNat ≤ s19.wlen.toNat)
    (hCont : Q3bCont Γ cx cap s19 baseTop R Q X) :
    wp Γ Q X (dynAllocsQ3bExpr cx cap (cap * 12)) m18 := by
  have hDyn := dyn_alloc_has Γ hAlloc s19.w baseTop s19.wlen.toNat
  cut_wp_stores 4
  sym =>
    fsteps; alloc_call hDyn p19 tp19 hb19 ht19 hp19; fsteps
    alloc_call hDyn p20 tp20 hb20 ht20 hp20; fsteps
    alloc_call hDyn p21 tp21 hb21 ht21 hp21; fsteps
    alloc_call hDyn p22 tp22 hb22 ht22 hp22; fsteps
    ftactic =>
      rename_i m22 hm22
      have hm23 : (arCtxMem cx { s19 with
          top := tp22, ix := p19, ix2 := p20, bx := p21, vq_off := p22 } ⋆
          (region (s19.w + BitVec.ofNat 64 baseTop) (tp22.toNat - baseTop) ⋆
           (region (s19.w + tp22) (s19.wlen.toNat - tp22.toNat) ⋆ R))) m22 :=
        bytes_to_arCtxMem_of_eq hm22
          (by
            try simp only [toArCtx_toArCtxState]
            dsimp only [ArCtxState.toArCtx, ArCtx.set_top,
              ArCtx.set_ix, ArCtx.set_ix2, ArCtx.set_bx, ArCtx.set_vq_off])
          (lengths_upd hlens19)
      clear hm22 hm19
      kernel_wp_change (dynAllocsQ4Expr cx cap (cap * 12))
      unfold Q3bCont at hCont
      exact hCont p19 tp19 p20 tp20 p21 tp21 p22 tp22 m22 hb22 ht22 hp19 hp20 hp21 hp22 hm23

@[irreducible] private def Q3aCont (Γ : T.Env) (cx cap : BitVec 64) (s15 : ArCtxState)
    (baseTop : Nat) (R : Mem 64 → Prop) (Q : Post [.bool]) (X : XPost) : Prop :=
  ∀ (p15 tp15 p16 tp16 p17 tp17 p18 tp18 : BitVec 64) (m18 : Mem 64),
    baseTop ≤ tp18.toNat → tp18.toNat ≤ s15.wlen.toNat →
    (p15 ≠ 0#64 → p15 = s15.w + BitVec.ofNat 64 (align8 s15.top.toNat) ∧
      tp15.toNat = align8 s15.top.toNat + (4 * cap).toNat) →
    (p16 ≠ 0#64 → p16 = s15.w + BitVec.ofNat 64 (align8 tp15.toNat) ∧
      tp16.toNat = align8 tp15.toNat + (8 * cap).toNat) →
    (p17 ≠ 0#64 → p17 = s15.w + BitVec.ofNat 64 (align8 tp16.toNat) ∧
      tp17.toNat = align8 tp16.toNat + (8 * cap).toNat) →
    (p18 ≠ 0#64 → p18 = s15.w + BitVec.ofNat 64 (align8 tp17.toNat) ∧
      tp18.toNat = align8 tp17.toNat + (8 * cap).toNat) →
    (arCtxMem cx { s15 with top := tp18, qm := p15, qs := p16, ql := p17, qh := p18 } ⋆
      (region (s15.w + BitVec.ofNat 64 baseTop) (tp18.toNat - baseTop) ⋆
       (region (s15.w + tp18) (s15.wlen.toNat - tp18.toNat) ⋆ R))) m18 →
    wp Γ Q X (dynAllocsQ3bExpr cx cap (cap * 12)) m18

private theorem dyn_allocs_q3a (Γ : T.Env)
    (hAlloc : ∀ xs m Q X, arAallocSpec xs m Q X →
      Γ "ar_aalloc" [i64, i64] [i64] xs m Q X)
    {cx cap : BitVec 64} {s15 : ArCtxState} {baseTop : Nat} {R : Mem 64 → Prop}
    {Q : Post [.bool]} {X : XPost} {m14 : Mem 64}
    (hm15 : (arCtxMem cx s15 ⋆
      (region (s15.w + BitVec.ofNat 64 baseTop) (s15.top.toNat - baseTop) ⋆
       (region (s15.w + s15.top) (s15.wlen.toNat - s15.top.toNat) ⋆ R))) m14)
    (hlens15 : ArCtxLengthsOk s15) (_hw15 : 0 < s15.w.toNat)
    (_hfit15 : s15.w.toNat + s15.wlen.toNat < 2 ^ 64)
    (_hbase15 : baseTop ≤ s15.top.toNat) (_htop15 : s15.top.toNat ≤ s15.wlen.toNat)
    (hCont : Q3aCont Γ cx cap s15 baseTop R Q X) :
    wp Γ Q X (dynAllocsHalf2Expr cx cap (cap * 12)) m14 := by
  have hDyn := dyn_alloc_has Γ hAlloc s15.w baseTop s15.wlen.toNat
  cut_wp_stores 4
  sym =>
    fsteps; alloc_call hDyn p15 tp15 hb15 ht15 hp15; fsteps
    alloc_call hDyn p16 tp16 hb16 ht16 hp16; fsteps
    alloc_call hDyn p17 tp17 hb17 ht17 hp17; fsteps
    alloc_call hDyn p18 tp18 hb18 ht18 hp18; fsteps
    ftactic =>
      rename_i m18 hm18
      have hm19 : (arCtxMem cx { s15 with
          top := tp18, qm := p15, qs := p16, ql := p17, qh := p18 } ⋆
          (region (s15.w + BitVec.ofNat 64 baseTop) (tp18.toNat - baseTop) ⋆
           (region (s15.w + tp18) (s15.wlen.toNat - tp18.toNat) ⋆ R))) m18 :=
        bytes_to_arCtxMem_of_eq hm18
          (by
            try simp only [toArCtx_toArCtxState]
            dsimp only [ArCtxState.toArCtx, ArCtx.set_top,
              ArCtx.set_qm, ArCtx.set_qs, ArCtx.set_ql, ArCtx.set_qh])
          (lengths_upd hlens15)
      clear hm18 hm15
      kernel_wp_change (dynAllocsQ3bExpr cx cap (cap * 12))
      unfold Q3aCont at hCont
      exact hCont p15 tp15 p16 tp16 p17 tp17 p18 tp18 m18 hb18 ht18 hp15 hp16 hp17 hp18 hm19

private theorem dyn_allocs_half2 (Γ : T.Env)
    (hAlloc : ∀ xs m Q X, arAallocSpec xs m Q X →
      Γ "ar_aalloc" [i64, i64] [i64] xs m Q X)
    {cx cap : BitVec 64} {s15 : ArCtxState} {baseTop : Nat} {R : Mem 64 → Prop}
    {Q : Post [.bool]} {X : XPost} {m14 : Mem 64}
    (hm15 : (arCtxMem cx s15 ⋆
      (region (s15.w + BitVec.ofNat 64 baseTop) (s15.top.toNat - baseTop) ⋆
       (region (s15.w + s15.top) (s15.wlen.toNat - s15.top.toNat) ⋆ R))) m14)
    (hlens15 : ArCtxLengthsOk s15) (hw15 : 0 < s15.w.toNat)
    (hfit15 : s15.w.toNat + s15.wlen.toNat < 2 ^ 64)
    (hbase15 : baseTop ≤ s15.top.toNat) (htop15 : s15.top.toNat ≤ s15.wlen.toNat)
    (hCont : Half2Cont Γ cx cap s15 baseTop R Q X) :
    wp Γ Q X (dynAllocsHalf2Expr cx cap (cap * 12)) m14 := by
  refine dyn_allocs_q3a Γ hAlloc hm15 hlens15 hw15 hfit15 hbase15 htop15 ?_
  unfold Q3aCont
  intro p15 tp15 p16 tp16 p17 tp17 p18 tp18 m18 hb18 ht18 hp15 hp16 hp17 hp18 hm19
  refine dyn_allocs_q3b Γ hAlloc hm19 (lengths_upd hlens15) hw15 hfit15 hb18 ht18 ?_
  unfold Q3bCont
  intro p19 tp19 p20 tp20 p21 tp21 p22 tp22 m22 hb22 ht22 hp19 hp20 hp21 hp22 hm23
  refine dyn_allocs_q4a Γ hAlloc hm23 (lengths_upd (lengths_upd hlens15)) hw15 hfit15 hb22 ht22 ?_
  unfold Q4aCont
  intro p23 tp23 p24 tp24 p25 tp25 p26 tp26 m26 hb26 ht26 hp23 hp24 hp25 hp26 hm27
  refine dyn_allocs_q4b Γ hAlloc hm27 (lengths_upd (lengths_upd (lengths_upd hlens15)))
    hw15 hfit15 hb26 ht26 ?_
  unfold Q4bCont
  intro p27 tp27 p28 tp28 p29 tp29 p30 tp30 m30 hb30 ht30 hp27 hp28 hp29 hp30 hm31
  refine dyn_allocs_q5 Γ hAlloc hm31
    (lengths_upd (lengths_upd (lengths_upd (lengths_upd hlens15)))) hw15 hfit15 hb30 ht30 rfl ?_
  unfold Q5Cont Half2Cont at *
  intro p31 tp31 m32 hb31 ht31 hp31 hm32'
  have hs32_eq : ({ { { { { s15 with
      top := tp18, qm := p15, qs := p16, ql := p17, qh := p18 } with
      top := tp22, ix := p19, ix2 := p20, bx := p21, vq_off := p22 } with
      top := tp26, vq := p23, vq_skip := p24,
      rcap := cap.setWidth 32, rpcap := cap * 12, rm := p25, rl := p26 } with
      top := tp30, rh := p27, rm2 := p28, rl2 := p29, rh2 := p30 } with
      top := tp31, rpool := p31 } : ArCtxState) =
    { s15 with
      top := tp31, qm := p15, qs := p16, ql := p17, qh := p18,
      ix := p19, ix2 := p20, bx := p21, vq_off := p22, vq := p23, vq_skip := p24,
      rcap := cap.setWidth 32, rpcap := cap * 12,
      rm := p25, rl := p26, rh := p27, rm2 := p28, rl2 := p29, rh2 := p30,
      rpool := p31 } := rfl
  rw [hs32_eq] at hm32'; clear hs32_eq
  exact hCont p15 tp15 p16 tp16 p17 tp17 p18 tp18 p19 tp19 p20 tp20 p21 tp21 p22 tp22
    p23 tp23 p24 tp24 p25 tp25 p26 tp26 p27 tp27 p28 tp28 p29 tp29 p30 tp30 p31 tp31 m32
    hb31 ht31 hp15 hp16 hp17 hp18 hp19 hp20 hp21 hp22 hp23 hp24 hp25 hp26 hp27 hp28 hp29
    hp30 hp31 hm32'

private theorem dyn_end_top_eq (top0 capn : Nat) :
    let t0 := align8 top0
    let a4 := align8 (4 * capn)
    let a8 := 8 * capn
    let ap := 4 * (12 * capn)
    let avo := align8 (4 * capn + 4)
    let avs := align8 capn
    t0 + a4 + a8 + a8 + ap + a4 + a8 + a8 + a8 + a4 + a8 + a8 + a8 + ap + ap +
      a4 + a8 + a8 + a8 + a4 + a4 + a4 + avo + ap + avs +
      a4 + a8 + a8 + a4 + a8 + a8 + ap = dynEndTop top0 capn := by
  intro t0 a4 a8 ap avo avs
  dsimp only [dynEndTop, t0, a4, a8, ap, avo, avs]
  omega

private theorem sep4_reassoc {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (A ⋆ B ⋆ C ⋆ D) m := by
  simpa only [sep_assoc] using h

private theorem dyn_finish_half1_to_half2 (Γ : T.Env)
    {cx cap : BitVec 64} {s0 s1 : ArCtxState} {baseTop : Nat} {R : Mem 64 → Prop}
    {Q : Post [.bool]} {X : XPost}
    {p1 tp1 p2 tp2 p3 tp3 p4 tp4 p5 tp5 p6 tp6 p7 tp7 p8 tp8
     p9 tp9 p10 tp10 p11 tp11 p12 tp12 p13 tp13 p14 tp14 : BitVec 64}
    (hlens : ArCtxLengthsOk s0) (hfit : s1.w.toNat + s1.wlen.toNat < 2 ^ 64)
    (hbase0 : baseTop ≤ s1.top.toNat)
    (hcap16 : 16 ≤ cap.toNat) (hcapMax : cap.toNat ≤ 300000000)
    (hs1 : InitDynEq s1 s0 cap)
    (hp1 : p1 ≠ 0#64 → p1 = s1.w + BitVec.ofNat 64 (align8 s1.top.toNat) ∧
      tp1.toNat = align8 s1.top.toNat + (4 * cap).toNat)
    (hp2 : p2 ≠ 0#64 → p2 = s1.w + BitVec.ofNat 64 (align8 tp1.toNat) ∧
      tp2.toNat = align8 tp1.toNat + (8 * cap).toNat)
    (hp3 : p3 ≠ 0#64 → p3 = s1.w + BitVec.ofNat 64 (align8 tp2.toNat) ∧
      tp3.toNat = align8 tp2.toNat + (8 * cap).toNat)
    (hp4 : p4 ≠ 0#64 → p4 = s1.w + BitVec.ofNat 64 (align8 tp3.toNat) ∧
      tp4.toNat = align8 tp3.toNat + (4 * (cap * 12)).toNat)
    (hp5 : p5 ≠ 0#64 → p5 = s1.w + BitVec.ofNat 64 (align8 tp4.toNat) ∧
      tp5.toNat = align8 tp4.toNat + (4 * cap).toNat)
    (hp6 : p6 ≠ 0#64 → p6 = s1.w + BitVec.ofNat 64 (align8 tp5.toNat) ∧
      tp6.toNat = align8 tp5.toNat + (8 * cap).toNat)
    (hp7 : p7 ≠ 0#64 → p7 = s1.w + BitVec.ofNat 64 (align8 tp6.toNat) ∧
      tp7.toNat = align8 tp6.toNat + (8 * cap).toNat)
    (hp8 : p8 ≠ 0#64 → p8 = s1.w + BitVec.ofNat 64 (align8 tp7.toNat) ∧
      tp8.toNat = align8 tp7.toNat + (8 * cap).toNat)
    (hp9 : p9 ≠ 0#64 → p9 = s1.w + BitVec.ofNat 64 (align8 tp8.toNat) ∧
      tp9.toNat = align8 tp8.toNat + (4 * cap).toNat)
    (hp10 : p10 ≠ 0#64 → p10 = s1.w + BitVec.ofNat 64 (align8 tp9.toNat) ∧
      tp10.toNat = align8 tp9.toNat + (8 * cap).toNat)
    (hp11 : p11 ≠ 0#64 → p11 = s1.w + BitVec.ofNat 64 (align8 tp10.toNat) ∧
      tp11.toNat = align8 tp10.toNat + (8 * cap).toNat)
    (hp12 : p12 ≠ 0#64 → p12 = s1.w + BitVec.ofNat 64 (align8 tp11.toNat) ∧
      tp12.toNat = align8 tp11.toNat + (8 * cap).toNat)
    (hp13 : p13 ≠ 0#64 → p13 = s1.w + BitVec.ofNat 64 (align8 tp12.toNat) ∧
      tp13.toNat = align8 tp12.toNat + (4 * (cap * 12)).toNat)
    (hp14 : p14 ≠ 0#64 → p14 = s1.w + BitVec.ofNat 64 (align8 tp13.toNat) ∧
      tp14.toNat = align8 tp13.toNat + (4 * (cap * 12)).toNat)
    (hQ : DynPost cx s0 baseTop R Q) :
    Half2Cont Γ cx cap { s1 with
      top := tp14,
      rs_m := p1, rs_l := p2, rs_h := p3, rs_pool := p4, tcap := cap.setWidth 32,
      tm := (s1.tm.set 0 p5).set 1 p9, ts := (s1.ts.set 0 p6).set 1 p10,
      tl := (s1.tl.set 0 p7).set 1 p11, th := (s1.th.set 0 p8).set 1 p12,
      pcap := cap * 12, pool := (s1.pool.set 0 p13).set 1 p14,
      qcap := cap.setWidth 32 } baseTop R Q X := by
  have hpw_nat : (cap * 12).toNat = 12 * cap.toNat := by wnf_omega
  have h4cap_nat : (4 * cap).toNat = 4 * cap.toNat := by wnf_omega
  have h8cap_nat : (8 * cap).toNat = 8 * cap.toNat := by wnf_omega
  have h4pw_nat : (4 * (cap * 12)).toNat = 4 * (12 * cap.toNat) := by wnf_omega
  have h4vo_nat : (4 * cap + 4).toNat = 4 * cap.toNat + 4 := by wnf_omega
  have hcap32_nat : (cap.setWidth 32).toNat = cap.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have ht0_le : baseTop ≤ align8 s1.top.toNat := Nat.le_trans hbase0 (align8_ge _)
  have ha8_al : align8 (8 * cap.toNat) = 8 * cap.toNat := by unfold align8; omega
  have hap_al : align8 (4 * (12 * cap.toNat)) = 4 * (12 * cap.toNat) := by unfold align8; omega
  let s15 : ArCtxState := { s0 with
    top := tp14, rs_cap := cap.setWidth 32, rs_pcap := cap * 12,
    rs_m := p1, rs_l := p2, rs_h := p3, rs_pool := p4, tcap := cap.setWidth 32,
    tm := (s0.tm.set 0 p5).set 1 p9, ts := (s0.ts.set 0 p6).set 1 p10,
    tl := (s0.tl.set 0 p7).set 1 p11, th := (s0.th.set 0 p8).set 1 p12,
    pcap := cap * 12, pool := (s0.pool.set 0 p13).set 1 p14,
    qcap := cap.setWidth 32 }
  have hs15_eq : ({ s1 with
      top := tp14,
      rs_m := p1, rs_l := p2, rs_h := p3, rs_pool := p4, tcap := cap.setWidth 32,
      tm := (s1.tm.set 0 p5).set 1 p9, ts := (s1.ts.set 0 p6).set 1 p10,
      tl := (s1.tl.set 0 p7).set 1 p11, th := (s1.th.set 0 p8).set 1 p12,
      pcap := cap * 12, pool := (s1.pool.set 0 p13).set 1 p14,
      qcap := cap.setWidth 32 } : ArCtxState) = s15 := by
    unfold InitDynEq at hs1; subst hs1; rfl
  rw [hs15_eq]; clear hs15_eq
  have hs1_w : s1.w = s0.w := by unfold InitDynEq at hs1; subst hs1; rfl
  have hs1_wl : s1.wlen = s0.wlen := by unfold InitDynEq at hs1; subst hs1; rfl
  have hs1_top : s1.top = s0.top := by unfold InitDynEq at hs1; subst hs1; rfl
  rw [hs1_w, hs1_wl] at hfit
  rw [hs1_top] at hbase0 ht0_le
  rw [hs1_w, hs1_top] at hp1
  rw [hs1_w] at hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10 hp11 hp12 hp13 hp14
  clear hs1 hs1_w hs1_wl hs1_top s1
  unfold Half2Cont DynPost at *
  intro p15 tp15 p16 tp16 p17 tp17 p18 tp18 p19 tp19 p20 tp20 p21 tp21 p22 tp22
    p23 tp23 p24 tp24 p25 tp25 p26 tp26 p27 tp27 p28 tp28 p29 tp29 p30 tp30 p31 tp31 m32
    hb31 ht31 hp15 hp16 hp17 hp18 hp19 hp20 hp21 hp22 hp23 hp24 hp25 hp26 hp27 hp28 hp29
    hp30 hp31 hm32'
  have hs32_eq : ({ s15 with
      top := tp31, qm := p15, qs := p16, ql := p17, qh := p18,
      ix := p19, ix2 := p20, bx := p21, vq_off := p22, vq := p23, vq_skip := p24,
      rcap := cap.setWidth 32, rpcap := cap * 12,
      rm := p25, rl := p26, rh := p27, rm2 := p28, rl2 := p29, rh2 := p30,
      rpool := p31 } : ArCtxState) = { s0 with
      top := tp31, rs_cap := cap.setWidth 32, rs_pcap := cap * 12,
      rs_m := p1, rs_l := p2, rs_h := p3, rs_pool := p4, tcap := cap.setWidth 32,
      tm := (s0.tm.set 0 p5).set 1 p9, ts := (s0.ts.set 0 p6).set 1 p10,
      tl := (s0.tl.set 0 p7).set 1 p11, th := (s0.th.set 0 p8).set 1 p12,
      pcap := cap * 12, pool := (s0.pool.set 0 p13).set 1 p14,
      qcap := cap.setWidth 32, qm := p15, qs := p16, ql := p17, qh := p18,
      ix := p19, ix2 := p20, bx := p21, vq_off := p22, vq := p23, vq_skip := p24,
      rcap := cap.setWidth 32, rpcap := cap * 12,
      rm := p25, rl := p26, rh := p27, rm2 := p28, rl2 := p29, rh2 := p30,
      rpool := p31 } := rfl
  have hs15_w : s15.w = s0.w := rfl
  have hs15_wl : s15.wlen = s0.wlen := rfl
  have hs15_top : s15.top = tp14 := rfl
  rw [hs32_eq, hs15_w, hs15_wl] at hm32'
  rw [hs15_wl] at ht31
  rw [hs15_w, hs15_top] at hp15
  rw [hs15_w] at hp16 hp17 hp18 hp19 hp20 hp21 hp22 hp23 hp24 hp25 hp26 hp27 hp28 hp29 hp30 hp31
  clear hs32_eq hs15_w hs15_wl hs15_top s15
  have hFail32 := dyn_fail_wrap (s0 := s0) hfit hb31 ht31 (sep4_reassoc hm32')
  refine dyn_checks_sound Γ hlens hm32'
    (hQ false _ (Or.inl (by refine ⟨rfl, _, ?_, ?_, hFail32⟩ <;> rfl)))
    fun ne1 ne2 ne3 ne4 ne5 ne6 ne7 ne8 ne9 ne10 ne11 ne12 ne13 ne14 ne15 ne16
      ne17 ne18 ne19 ne20 ne21 ne22 ne23 ne24 ne25 ne26 ne27 ne28 ne29 ne30 ne31 => ?_
  have ⟨e1, _, al1⟩ := alloc_chain hp1 ne1 (A := align8 s0.top.toNat) rfl h4cap_nat
    (alDelta := align8 (4 * cap.toNat)) rfl
  have ⟨e2, _, al2⟩ := alloc_chain hp2 ne2 al1 h8cap_nat ha8_al
  have ⟨e3, _, al3⟩ := alloc_chain hp3 ne3 al2 h8cap_nat ha8_al
  have ⟨e4, _, al4⟩ := alloc_chain hp4 ne4 al3 h4pw_nat hap_al
  have ⟨e5, _, al5⟩ := alloc_chain hp5 ne5 al4 h4cap_nat (alDelta := align8 (4 * cap.toNat)) rfl
  have ⟨e6, _, al6⟩ := alloc_chain hp6 ne6 al5 h8cap_nat ha8_al
  have ⟨e7, _, al7⟩ := alloc_chain hp7 ne7 al6 h8cap_nat ha8_al
  have ⟨e8, _, al8⟩ := alloc_chain hp8 ne8 al7 h8cap_nat ha8_al
  have ⟨e9, _, al9⟩ := alloc_chain hp9 ne9 al8 h4cap_nat (alDelta := align8 (4 * cap.toNat)) rfl
  have ⟨e10, _, al10⟩ := alloc_chain hp10 ne10 al9 h8cap_nat ha8_al
  have ⟨e11, _, al11⟩ := alloc_chain hp11 ne11 al10 h8cap_nat ha8_al
  have ⟨e12, _, al12⟩ := alloc_chain hp12 ne12 al11 h8cap_nat ha8_al
  have ⟨e13, _, al13⟩ := alloc_chain hp13 ne13 al12 h4pw_nat hap_al
  have ⟨e14, _, al14⟩ := alloc_chain hp14 ne14 al13 h4pw_nat hap_al
  have ⟨e15, _, al15⟩ := alloc_chain hp15 ne15 al14 h4cap_nat
    (alDelta := align8 (4 * cap.toNat)) rfl
  have ⟨e16, _, al16⟩ := alloc_chain hp16 ne16 al15 h8cap_nat ha8_al
  have ⟨e17, _, al17⟩ := alloc_chain hp17 ne17 al16 h8cap_nat ha8_al
  have ⟨e18, _, al18⟩ := alloc_chain hp18 ne18 al17 h8cap_nat ha8_al
  have ⟨e19, _, al19⟩ := alloc_chain hp19 ne19 al18 h4cap_nat
    (alDelta := align8 (4 * cap.toNat)) rfl
  have ⟨e20, _, al20⟩ := alloc_chain hp20 ne20 al19 h4cap_nat
    (alDelta := align8 (4 * cap.toNat)) rfl
  have ⟨e21, _, al21⟩ := alloc_chain hp21 ne21 al20 h4cap_nat
    (alDelta := align8 (4 * cap.toNat)) rfl
  have ⟨e22, _, al22⟩ := alloc_chain hp22 ne22 al21 h4vo_nat
    (alDelta := align8 (4 * cap.toNat + 4)) rfl
  have ⟨e23, _, al23⟩ := alloc_chain hp23 ne23 al22 h4pw_nat hap_al
  have ⟨e24, _, al24⟩ := alloc_chain hp24 ne24 al23 rfl (alDelta := align8 cap.toNat) rfl
  have ⟨e25, _, al25⟩ := alloc_chain hp25 ne25 al24 h4cap_nat
    (alDelta := align8 (4 * cap.toNat)) rfl
  have ⟨e26, _, al26⟩ := alloc_chain hp26 ne26 al25 h8cap_nat ha8_al
  have ⟨e27, _, al27⟩ := alloc_chain hp27 ne27 al26 h8cap_nat ha8_al
  have ⟨e28, _, al28⟩ := alloc_chain hp28 ne28 al27 h4cap_nat
    (alDelta := align8 (4 * cap.toNat)) rfl
  have ⟨e29, _, al29⟩ := alloc_chain hp29 ne29 al28 h8cap_nat ha8_al
  have ⟨e30, _, al30⟩ := alloc_chain hp30 ne30 al29 h8cap_nat ha8_al
  have ⟨e31, t31_eq, _⟩ := alloc_chain hp31 ne31 al30 h4pw_nat hap_al
  exact hQ true _ (Or.inr ⟨rfl, dyn_finish_alloc (cap := cap) hlens hfit hcap16 hcapMax
    hpw_nat hcap32_nat
    ⟨ptr_norm e1, ptr_norm e2, ptr_norm e3, ptr_norm e4⟩
    ⟨ptr_norm e5, ptr_norm e6, ptr_norm e7, ptr_norm e8, ptr_norm e9,
     ptr_norm e10, ptr_norm e11, ptr_norm e12, ptr_norm e13, ptr_norm e14⟩
    ⟨ptr_norm e15, ptr_norm e16, ptr_norm e17, ptr_norm e18, ptr_norm e19,
     ptr_norm e20, ptr_norm e21, ptr_norm e22, ptr_norm e23, ptr_norm e24⟩
    ⟨ptr_norm e25, ptr_norm e26, ptr_norm e27, ptr_norm e28, ptr_norm e29,
     ptr_norm e30, ptr_norm e31⟩
    (t31_eq.trans (dyn_end_top_eq s0.top.toNat cap.toNat))
    ht0_le ht31
    (sep4_reassoc hm32')⟩)

@[irreducible] private def Q2Cont (Γ : T.Env) (cx cap : BitVec 64) (s9 : ArCtxState)
    (baseTop : Nat) (R : Mem 64 → Prop) (Q : Post [.bool]) (X : XPost) : Prop :=
  ∀ (p9 tp9 p10 tp10 p11 tp11 p12 tp12 p13 tp13 p14 tp14 : BitVec 64) (m14 : Mem 64),
    baseTop ≤ tp14.toNat → tp14.toNat ≤ s9.wlen.toNat →
    (p9 ≠ 0#64 → p9 = s9.w + BitVec.ofNat 64 (align8 s9.top.toNat) ∧
      tp9.toNat = align8 s9.top.toNat + (4 * cap).toNat) →
    (p10 ≠ 0#64 → p10 = s9.w + BitVec.ofNat 64 (align8 tp9.toNat) ∧
      tp10.toNat = align8 tp9.toNat + (8 * cap).toNat) →
    (p11 ≠ 0#64 → p11 = s9.w + BitVec.ofNat 64 (align8 tp10.toNat) ∧
      tp11.toNat = align8 tp10.toNat + (8 * cap).toNat) →
    (p12 ≠ 0#64 → p12 = s9.w + BitVec.ofNat 64 (align8 tp11.toNat) ∧
      tp12.toNat = align8 tp11.toNat + (8 * cap).toNat) →
    (p13 ≠ 0#64 → p13 = s9.w + BitVec.ofNat 64 (align8 tp12.toNat) ∧
      tp13.toNat = align8 tp12.toNat + (4 * (cap * 12)).toNat) →
    (p14 ≠ 0#64 → p14 = s9.w + BitVec.ofNat 64 (align8 tp13.toNat) ∧
      tp14.toNat = align8 tp13.toNat + (4 * (cap * 12)).toNat) →
    (arCtxMem cx { s9 with
        top := tp14,
        tm := s9.tm.set 1 p9, ts := s9.ts.set 1 p10,
        tl := s9.tl.set 1 p11, th := s9.th.set 1 p12,
        pcap := cap * 12, pool := (s9.pool.set 0 p13).set 1 p14,
        qcap := cap.setWidth 32 } ⋆
      (region (s9.w + BitVec.ofNat 64 baseTop) (tp14.toNat - baseTop) ⋆
       (region (s9.w + tp14) (s9.wlen.toNat - tp14.toNat) ⋆ R))) m14 →
    wp Γ Q X (dynAllocsHalf2Expr cx cap (cap * 12)) m14

private theorem dyn_allocs_q2 (Γ : T.Env)
    (hAlloc : ∀ xs m Q X, arAallocSpec xs m Q X →
      Γ "ar_aalloc" [i64, i64] [i64] xs m Q X)
    {cx cap : BitVec 64} {s9 : ArCtxState} {baseTop : Nat} {R : Mem 64 → Prop}
    {Q : Post [.bool]} {X : XPost} {m8 : Mem 64}
    (hm9 : (arCtxMem cx s9 ⋆
      (region (s9.w + BitVec.ofNat 64 baseTop) (s9.top.toNat - baseTop) ⋆
       (region (s9.w + s9.top) (s9.wlen.toNat - s9.top.toNat) ⋆ R))) m8)
    (hlens9 : ArCtxLengthsOk s9) (_hw9 : 0 < s9.w.toNat)
    (_hfit9 : s9.w.toNat + s9.wlen.toNat < 2 ^ 64)
    (_hbase9 : baseTop ≤ s9.top.toNat) (_htop9 : s9.top.toNat ≤ s9.wlen.toNat)
    (hCont : Q2Cont Γ cx cap s9 baseTop R Q X) :
    wp Γ Q X (dynAllocsQ2Expr cx cap (cap * 12)) m8 := by
  have hDyn := dyn_alloc_has Γ hAlloc s9.w baseTop s9.wlen.toNat
  cut_wp_stores 5
  sym =>
    fsteps; alloc_call hDyn p9 tp9 hb9 ht9 hp9; fsteps
    alloc_call hDyn p10 tp10 hb10 ht10 hp10; fsteps
    alloc_call hDyn p11 tp11 hb11 ht11 hp11; fsteps
    alloc_call hDyn p12 tp12 hb12 ht12 hp12; fsteps
    ftactic => cut_wp_stores 3
    fsteps; alloc_call hDyn p13 tp13 hb13 ht13 hp13; fsteps
    alloc_call hDyn p14 tp14 hb14 ht14 hp14; fsteps
    ftactic =>
      rename_i m14 hm14
      have hm15 : (arCtxMem cx { s9 with
          top := tp14,
          tm := s9.tm.set 1 p9, ts := s9.ts.set 1 p10,
          tl := s9.tl.set 1 p11, th := s9.th.set 1 p12,
          pcap := cap * 12, pool := (s9.pool.set 0 p13).set 1 p14,
          qcap := cap.setWidth 32 } ⋆
          (region (s9.w + BitVec.ofNat 64 baseTop) (tp14.toNat - baseTop) ⋆
           (region (s9.w + tp14) (s9.wlen.toNat - tp14.toNat) ⋆ R))) m14 :=
        bytes_to_arCtxMem_of_eq hm14
          (by
            try simp only [toArCtx_toArCtxState]
            dsimp only [ArCtxState.toArCtx, ArCtx.set_top,
              ArCtx.set_pcap, ArCtx.set_qcap,
              ArCtx.set_tm, ArCtx.set_ts, ArCtx.set_tl, ArCtx.set_th, ArCtx.set_pool]
            rw [← mkC0Arr_set 2 0#64 s9.tm 1 p9 hlens9.tm,
                ← mkC0Arr_set 2 0#64 s9.ts 1 p10 hlens9.ts,
                ← mkC0Arr_set 2 0#64 s9.tl 1 p11 hlens9.tl,
                ← mkC0Arr_set 2 0#64 s9.th 1 p12 hlens9.th,
                ← mkC0Arr_set 2 0#64 s9.pool 0 p13 hlens9.pool,
                ← mkC0Arr_set 2 0#64 (s9.pool.set 0 p13) 1 p14 (by simp [hlens9.pool])]
            try rfl)
          (lengths_upd hlens9)
      clear hm14 hm9
      kernel_wp_change (dynAllocsHalf2Expr cx cap (cap * 12))
      unfold Q2Cont at hCont
      exact hCont p9 tp9 p10 tp10 p11 tp11 p12 tp12 p13 tp13 p14 tp14
        m14 hb14 ht14 hp9 hp10 hp11 hp12 hp13 hp14 hm15

@[irreducible] private def Q1bCont (Γ : T.Env) (cx cap : BitVec 64) (s5 : ArCtxState)
    (baseTop : Nat) (R : Mem 64 → Prop) (Q : Post [.bool]) (X : XPost) : Prop :=
  ∀ (p5 tp5 p6 tp6 p7 tp7 p8 tp8 : BitVec 64) (m8 : Mem 64),
    baseTop ≤ tp8.toNat → tp8.toNat ≤ s5.wlen.toNat →
    (p5 ≠ 0#64 → p5 = s5.w + BitVec.ofNat 64 (align8 s5.top.toNat) ∧
      tp5.toNat = align8 s5.top.toNat + (4 * cap).toNat) →
    (p6 ≠ 0#64 → p6 = s5.w + BitVec.ofNat 64 (align8 tp5.toNat) ∧
      tp6.toNat = align8 tp5.toNat + (8 * cap).toNat) →
    (p7 ≠ 0#64 → p7 = s5.w + BitVec.ofNat 64 (align8 tp6.toNat) ∧
      tp7.toNat = align8 tp6.toNat + (8 * cap).toNat) →
    (p8 ≠ 0#64 → p8 = s5.w + BitVec.ofNat 64 (align8 tp7.toNat) ∧
      tp8.toNat = align8 tp7.toNat + (8 * cap).toNat) →
    (arCtxMem cx { s5 with
        top := tp8,
        tm := s5.tm.set 0 p5, ts := s5.ts.set 0 p6,
        tl := s5.tl.set 0 p7, th := s5.th.set 0 p8 } ⋆
      (region (s5.w + BitVec.ofNat 64 baseTop) (tp8.toNat - baseTop) ⋆
       (region (s5.w + tp8) (s5.wlen.toNat - tp8.toNat) ⋆ R))) m8 →
    wp Γ Q X (dynAllocsQ2Expr cx cap (cap * 12)) m8

private theorem dyn_allocs_q1b (Γ : T.Env)
    (hAlloc : ∀ xs m Q X, arAallocSpec xs m Q X →
      Γ "ar_aalloc" [i64, i64] [i64] xs m Q X)
    {cx cap : BitVec 64} {s5 : ArCtxState} {baseTop : Nat} {R : Mem 64 → Prop}
    {Q : Post [.bool]} {X : XPost} {m4 : Mem 64}
    (hm5 : (arCtxMem cx s5 ⋆
      (region (s5.w + BitVec.ofNat 64 baseTop) (s5.top.toNat - baseTop) ⋆
       (region (s5.w + s5.top) (s5.wlen.toNat - s5.top.toNat) ⋆ R))) m4)
    (hlens5 : ArCtxLengthsOk s5) (_hw5 : 0 < s5.w.toNat)
    (_hfit5 : s5.w.toNat + s5.wlen.toNat < 2 ^ 64)
    (_hbase5 : baseTop ≤ s5.top.toNat) (_htop5 : s5.top.toNat ≤ s5.wlen.toNat)
    (hCont : Q1bCont Γ cx cap s5 baseTop R Q X) :
    wp Γ Q X (dynAllocsQ1bExpr cx cap (cap * 12)) m4 := by
  have hDyn := dyn_alloc_has Γ hAlloc s5.w baseTop s5.wlen.toNat
  cut_wp_stores 4
  sym =>
    fsteps; alloc_call hDyn p5 tp5 hb5 ht5 hp5; fsteps
    alloc_call hDyn p6 tp6 hb6 ht6 hp6; fsteps
    alloc_call hDyn p7 tp7 hb7 ht7 hp7; fsteps
    alloc_call hDyn p8 tp8 hb8 ht8 hp8; fsteps
    ftactic =>
      rename_i m8 hm8
      have hm9 : (arCtxMem cx { s5 with
          top := tp8,
          tm := s5.tm.set 0 p5, ts := s5.ts.set 0 p6,
          tl := s5.tl.set 0 p7, th := s5.th.set 0 p8 } ⋆
          (region (s5.w + BitVec.ofNat 64 baseTop) (tp8.toNat - baseTop) ⋆
           (region (s5.w + tp8) (s5.wlen.toNat - tp8.toNat) ⋆ R))) m8 :=
        bytes_to_arCtxMem_of_eq hm8
          (by
            try simp only [toArCtx_toArCtxState]
            dsimp only [ArCtxState.toArCtx, ArCtx.set_top,
              ArCtx.set_tm, ArCtx.set_ts, ArCtx.set_tl, ArCtx.set_th]
            rw [← mkC0Arr_set 2 0#64 s5.tm 0 p5 hlens5.tm,
                ← mkC0Arr_set 2 0#64 s5.ts 0 p6 hlens5.ts,
                ← mkC0Arr_set 2 0#64 s5.tl 0 p7 hlens5.tl,
                ← mkC0Arr_set 2 0#64 s5.th 0 p8 hlens5.th])
          (lengths_upd hlens5)
      clear hm8 hm5
      kernel_wp_change (dynAllocsQ2Expr cx cap (cap * 12))
      unfold Q1bCont at hCont
      exact hCont p5 tp5 p6 tp6 p7 tp7 p8 tp8 m8 hb8 ht8 hp5 hp6 hp7 hp8 hm9

@[irreducible] private def Q1aCont (Γ : T.Env) (cx cap : BitVec 64) (s1 : ArCtxState)
    (baseTop : Nat) (R : Mem 64 → Prop) (Q : Post [.bool]) (X : XPost) : Prop :=
  ∀ (p1 tp1 p2 tp2 p3 tp3 p4 tp4 : BitVec 64) (m4 : Mem 64),
    baseTop ≤ tp4.toNat → tp4.toNat ≤ s1.wlen.toNat →
    (p1 ≠ 0#64 → p1 = s1.w + BitVec.ofNat 64 (align8 s1.top.toNat) ∧
      tp1.toNat = align8 s1.top.toNat + (4 * cap).toNat) →
    (p2 ≠ 0#64 → p2 = s1.w + BitVec.ofNat 64 (align8 tp1.toNat) ∧
      tp2.toNat = align8 tp1.toNat + (8 * cap).toNat) →
    (p3 ≠ 0#64 → p3 = s1.w + BitVec.ofNat 64 (align8 tp2.toNat) ∧
      tp3.toNat = align8 tp2.toNat + (8 * cap).toNat) →
    (p4 ≠ 0#64 → p4 = s1.w + BitVec.ofNat 64 (align8 tp3.toNat) ∧
      tp4.toNat = align8 tp3.toNat + (4 * (cap * 12)).toNat) →
    (arCtxMem cx { s1 with
        top := tp4,
        rs_m := p1, rs_l := p2, rs_h := p3, rs_pool := p4, tcap := cap.setWidth 32 } ⋆
      (region (s1.w + BitVec.ofNat 64 baseTop) (tp4.toNat - baseTop) ⋆
       (region (s1.w + tp4) (s1.wlen.toNat - tp4.toNat) ⋆ R))) m4 →
    wp Γ Q X (dynAllocsQ1bExpr cx cap (cap * 12)) m4

private theorem dyn_allocs_q1a (Γ : T.Env)
    (hAlloc : ∀ xs m Q X, arAallocSpec xs m Q X →
      Γ "ar_aalloc" [i64, i64] [i64] xs m Q X)
    {cx cap : BitVec 64} {s1 : ArCtxState} {baseTop : Nat} {R : Mem 64 → Prop}
    {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    (hm : (arCtxMem cx s1 ⋆
      region (s1.w + BitVec.ofNat 64 baseTop) (s1.top.toNat - baseTop) ⋆
      region (s1.w + s1.top) (s1.wlen.toNat - s1.top.toNat) ⋆ R) m)
    (hlens1 : ArCtxLengthsOk s1) (_hw1 : 0 < s1.w.toNat)
    (_hfit1 : s1.w.toNat + s1.wlen.toNat < 2 ^ 64)
    (_hbase1 : baseTop ≤ s1.top.toNat) (_htop1 : s1.top.toNat ≤ s1.wlen.toNat)
    (hCont : Q1aCont Γ cx cap s1 baseTop R Q X) :
    wp Γ Q X (dynAllocsExpr cx cap (cap * 12)) m := by
  have hDyn := dyn_alloc_has Γ hAlloc s1.w baseTop s1.wlen.toNat
  cut_wp_stores 5
  sym =>
    fsteps; alloc_call hDyn p1 tp1 hb1 ht1 hp1; fsteps
    alloc_call hDyn p2 tp2 hb2 ht2 hp2; fsteps
    alloc_call hDyn p3 tp3 hb3 ht3 hp3; fsteps
    alloc_call hDyn p4 tp4 hb4 ht4 hp4; fsteps
    ftactic =>
      rename_i m4 hm4
      have hm5 : (arCtxMem cx { s1 with
          top := tp4,
          rs_m := p1, rs_l := p2, rs_h := p3, rs_pool := p4, tcap := cap.setWidth 32 } ⋆
          (region (s1.w + BitVec.ofNat 64 baseTop) (tp4.toNat - baseTop) ⋆
           (region (s1.w + tp4) (s1.wlen.toNat - tp4.toNat) ⋆ R))) m4 :=
        bytes_to_arCtxMem_of_eq hm4
          (by
            try simp only [toArCtx_toArCtxState]
            dsimp only [ArCtxState.toArCtx, ArCtx.set_top,
              ArCtx.set_rs_m, ArCtx.set_rs_l, ArCtx.set_rs_h, ArCtx.set_rs_pool,
              ArCtx.set_tcap]
            try rfl)
          (lengths_upd hlens1)
      clear hm4 hm
      kernel_wp_change (dynAllocsQ1bExpr cx cap (cap * 12))
      unfold Q1aCont at hCont
      exact hCont p1 tp1 p2 tp2 p3 tp3 p4 tp4 m4 hb4 ht4 hp1 hp2 hp3 hp4 hm5

private theorem dyn_allocs_sound (Γ : T.Env)
    (hAlloc : ∀ xs m Q X, arAallocSpec xs m Q X →
      Γ "ar_aalloc" [i64, i64] [i64] xs m Q X)
    {cx cap : BitVec 64} {s0 s1 : ArCtxState} {baseTop : Nat} {R : Mem 64 → Prop}
    {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    (hlens : ArCtxLengthsOk s0) (hlens1 : ArCtxLengthsOk s1) (hwpos : 0 < s1.w.toNat)
    (hfit : s1.w.toNat + s1.wlen.toNat < 2 ^ 64)
    (hbase0 : baseTop ≤ s1.top.toNat) (htop0 : s1.top.toNat ≤ s1.wlen.toNat)
    (hcap16 : 16 ≤ cap.toNat) (hcapMax : cap.toNat ≤ 300000000)
    (hm : (arCtxMem cx s1 ⋆
      region (s1.w + BitVec.ofNat 64 baseTop) (s1.top.toNat - baseTop) ⋆
      region (s1.w + s1.top) (s1.wlen.toNat - s1.top.toNat) ⋆ R) m)
    (hs1 : InitDynEq s1 s0 cap)
    (hQ : DynPost cx s0 baseTop R Q) :
    wp Γ Q X (dynAllocsExpr cx cap (cap * 12)) m := by
  refine dyn_allocs_q1a Γ hAlloc hm hlens1 hwpos hfit hbase0 htop0 ?_
  unfold Q1aCont
  intro p1 tp1 p2 tp2 p3 tp3 p4 tp4 m4 hb4 ht4 hp1 hp2 hp3 hp4 hm5
  refine dyn_allocs_q1b Γ hAlloc hm5 (lengths_upd hlens1) hwpos hfit hb4 ht4 ?_
  unfold Q1bCont
  intro p5 tp5 p6 tp6 p7 tp7 p8 tp8 m8 hb8 ht8 hp5 hp6 hp7 hp8 hm9
  refine dyn_allocs_q2 Γ hAlloc hm9 (lengths_upd (lengths_upd hlens1)) hwpos hfit hb8 ht8 ?_
  unfold Q2Cont
  intro p9 tp9 p10 tp10 p11 tp11 p12 tp12 p13 tp13 p14 tp14
    m14 hb14 ht14 hp9 hp10 hp11 hp12 hp13 hp14 hm15
  have hs15_eq : ({ { { s1 with
      top := tp4,
      rs_m := p1, rs_l := p2, rs_h := p3, rs_pool := p4, tcap := cap.setWidth 32 } with
      top := tp8,
      tm := s1.tm.set 0 p5, ts := s1.ts.set 0 p6,
      tl := s1.tl.set 0 p7, th := s1.th.set 0 p8 } with
      top := tp14,
      tm := (s1.tm.set 0 p5).set 1 p9, ts := (s1.ts.set 0 p6).set 1 p10,
      tl := (s1.tl.set 0 p7).set 1 p11, th := (s1.th.set 0 p8).set 1 p12,
      pcap := cap * 12, pool := ((s1.pool).set 0 p13).set 1 p14,
      qcap := cap.setWidth 32 } : ArCtxState) =
    { s1 with
      top := tp14,
      rs_m := p1, rs_l := p2, rs_h := p3, rs_pool := p4, tcap := cap.setWidth 32,
      tm := (s1.tm.set 0 p5).set 1 p9, ts := (s1.ts.set 0 p6).set 1 p10,
      tl := (s1.tl.set 0 p7).set 1 p11, th := (s1.th.set 0 p8).set 1 p12,
      pcap := cap * 12, pool := (s1.pool.set 0 p13).set 1 p14,
      qcap := cap.setWidth 32 } := rfl
  rw [hs15_eq] at hm15; clear hs15_eq
  exact dyn_allocs_half2 Γ hAlloc hm15 (lengths_upd hlens1) hwpos hfit hb14 ht14
    (dyn_finish_half1_to_half2 Γ hlens hfit hbase0 hcap16 hcapMax hs1
      hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10 hp11 hp12 hp13 hp14 hQ)

/-- WP soundness proof for `ar_setup_dynamic` against `arSetupDynamicSpec`. -/
public theorem ar_setup_dynamic_wp (Γ : T.Env)
    (hAlloc : ∀ xs m Q X, arAallocSpec xs m Q X →
      Γ "ar_aalloc" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, arSetupDynamicSpec xs m Q X →
      Func.wp Γ ar_setup_dynamic_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X
    ⟨s0, baseTop, R, hwpos, hfit, hbase0, htop0, hrn, hrpt, hpt0, htn0, hqn0, hpc0, htc0,
      hcnr0, hm, hQ⟩
  have hlens : ArCtxLengthsOk s0 := by ar_ctx_lengths
  have hFail0 : Q (false, ⟨⟩) m :=
    hQ false m (Or.inl ⟨rfl, s0, rfl, rfl, dyn_fail_wrap hfit hbase0 htop0 hm⟩)
  have hQp : DynPost cx s0 baseTop R Q := by unfold DynPost; exact hQ
  clear hQ
  let Q0 := Q
  change wp Γ Q0 X (ar_setup_dynamic_body Val Cont (cx, ⟨⟩)) m
  cut_wp_stores 2
  sym =>
    fsteps
    · ftactic => exact hFail0
    · ftactic =>
        kernel_wp_change (dynAllocsExpr cx 300000000#64 (300000000#64 * 12))
        exact dyn_allocs_sound Γ hAlloc
          (s1 := { s0 with rs_cap := (300000000#64).setWidth 32, rs_pcap := 300000000#64 * 12 })
          hlens (lengths_upd hlens) hwpos hfit hbase0 htop0 (by decide) (by decide)
          (by framecalc) (by unfold InitDynEq; rfl) hQp
    · ftactic => exact hFail0
    · ftactic =>
        kernel_wp_change (dynAllocsExpr cx ((s0.wlen - s0.top - 4096#64) /
            (20 + 4 * 12 + 56 + 8 * 12 + 36 + 4 + 40 + 4 * 12 + 5 + 4 * 12 : BitVec 64))
          (((s0.wlen - s0.top - 4096#64) /
            (20 + 4 * 12 + 56 + 8 * 12 + 36 + 4 + 40 + 4 * 12 + 5 + 4 * 12 : BitVec 64)) * 12))
        have h401 : (20 + 4 * 12 + 56 + 8 * 12 + 36 + 4 + 40 + 4 * 12 + 5 + 4 * 12 :
            BitVec 64) = 401#64 := rfl
        rw [h401]
        let capV := (s0.wlen - s0.top - 4096#64) / 401#64
        have hcap16 : 16 ≤ capV.toNat := by dsimp only [capV]; c0_grind
        have hcapMax : capV.toNat ≤ 300000000 := by dsimp only [capV]; c0_grind
        exact dyn_allocs_sound Γ hAlloc
          (s1 := { s0 with rs_cap := capV.setWidth 32, rs_pcap := capV * 12 })
          hlens (lengths_upd hlens) hwpos hfit hbase0 htop0 hcap16 hcapMax
          (by dsimp only [capV]; framecalc) (by unfold InitDynEq; rfl) hQp

end LeanQbe.T.Examples.Arisca.Proofs.Driver
