/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.SpecEnv
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Read-Only `Expr` Structural Equality `WP` Proofs (`Accel/Hook/ProofsEnvExpr`)

Proves `lk_ro_expr_leaf_eq_wp` (tags `0, 1, 2, 3, 4, 9`) and `lk_ro_expr_eq_wp` (all `12` Lean
`4.37.0` `Expr` constructors `0..11`) using the bounded caller-owned `LkHookWorklist` split into
an `Expr` pair stack and a `Level` pair stack (`0` `sorry`/`admit`/`native_decide`, `<= std3`,
preserving `Eq m_ro` identically).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvExpr

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore

/-! ## 1. Pure `Expr` Tag, Matchers, & Worklist Stack-Soundness Invariants -/

private def roExprTag : RoExprVal → BitVec 32
  | .bvar _ _ => 0#32
  | .fvar _ _ => 1#32
  | .mvar _ _ => 2#32
  | .sort _ _ => 3#32
  | .const _ _ _ => 4#32
  | .app _ _ _ => 5#32
  | .lam _ _ _ _ _ => 6#32
  | .forallE _ _ _ _ _ => 7#32
  | .letE _ _ _ _ _ _ => 8#32
  | .lit _ _ => 9#32
  | .mdata _ _ => 10#32
  | .proj _ _ _ _ => 11#32

private theorem roExpr_hdr_props {m_ro : Mem 64} {o : BitVec 64} {e : RoExprVal}
    (he : RoExpr m_ro o e) :
    ∃ numObjs : BitVec 32,
      (roExprTag e).toNat ≤ 11 ∧ RoExprHdr m_ro o (roExprTag e) numObjs e.data := by
  cases e with
  | bvar _ _ => rcases he with ⟨_, hh, _⟩; exact ⟨1#32, by simp [roExprTag], hh⟩
  | fvar _ _ => rcases he with ⟨_, hh, _⟩; exact ⟨1#32, by simp [roExprTag], hh⟩
  | mvar _ _ => rcases he with ⟨_, hh, _⟩; exact ⟨1#32, by simp [roExprTag], hh⟩
  | sort _ _ => rcases he with ⟨_, hh, _⟩; exact ⟨1#32, by simp [roExprTag], hh⟩
  | const _ _ _ => rcases he with ⟨_, _, hh, _⟩; exact ⟨2#32, by simp [roExprTag], hh⟩
  | app _ _ _ => rcases he with ⟨_, _, hh, _⟩; exact ⟨2#32, by simp [roExprTag], hh⟩
  | lam _ _ _ _ _ => rcases he with ⟨_, _, _, hh, _⟩; exact ⟨3#32, by simp [roExprTag], hh⟩
  | forallE _ _ _ _ _ => rcases he with ⟨_, _, _, hh, _⟩; exact ⟨3#32, by simp [roExprTag], hh⟩
  | letE _ _ _ _ _ _ => rcases he with ⟨_, _, _, _, hh, _⟩; exact ⟨4#32, by simp [roExprTag], hh⟩
  | lit _ _ => rcases he with ⟨_, hh, _⟩; exact ⟨1#32, by simp [roExprTag], hh⟩
  | mdata _ _ => rcases he with ⟨_, _, hh, _⟩; exact ⟨2#32, by simp [roExprTag], hh⟩
  | proj _ _ _ _ => rcases he with ⟨_, _, _, hh, _⟩; exact ⟨3#32, by simp [roExprTag], hh⟩

private theorem roExprHdr_tag_eq {m_ro : Mem 64} {o : BitVec 64} {e : RoExprVal}
    {tx numX : BitVec 32} (he : RoExpr m_ro o e) (hh : RoExprHdr m_ro o tx numX e.data) :
    tx = roExprTag e := by
  obtain ⟨_, _, hh'⟩ := roExpr_hdr_props he
  rcases hh with ⟨h1, _, _, ht1, _, hc1, _⟩
  rcases hh' with ⟨h2, _, _, ht2, _, hc2, _⟩
  rw [roCell64_det hc1 hc2] at ht1
  exact ht1.symm.trans ht2

private theorem roExpr_bvar_match {m_ro : Mem 64} {x y : BitVec 64} {ex ey : RoExprVal}
    (hx : RoExpr m_ro x ex) (hy : RoExpr m_ro y ey)
    (htag : roExprTag ex = roExprTag ey) (hd : ex.data = ey.data) (ht : roExprTag ey = 0#32) :
    ∃ (px0 py0 : BitVec 64) (ix iy : Nat),
      RoCell64 m_ro (x + 8#64) px0 ∧ RoCell64 m_ro (y + 8#64) py0 ∧
      RoNat m_ro px0 ix ∧ RoNat m_ro py0 iy ∧ (ix = iy → ex = ey) := by
  cases ex <;> cases ey <;> simp only [roExprTag] at htag ht <;> try cases htag <;> try cases ht
  dsimp only [RoExprVal.data] at hd; subst hd
  rcases hx with ⟨px0, _, hc0, hnx⟩; rcases hy with ⟨py0, _, hy0, hny⟩
  exact ⟨px0, py0, _, _, hc0, hy0, hnx, hny, fun h => by rw [h]⟩

private theorem roExpr_fvarMvar_match {m_ro : Mem 64} {x y : BitVec 64} {ex ey : RoExprVal}
    (hx : RoExpr m_ro x ex) (hy : RoExpr m_ro y ey)
    (htag : roExprTag ex = roExprTag ey) (hd : ex.data = ey.data)
    (ht : roExprTag ey = 1#32 ∨ roExprTag ey = 2#32) :
    ∃ (px0 py0 : BitVec 64) (nx ny : RoNameVal),
      RoCell64 m_ro (x + 8#64) px0 ∧ RoCell64 m_ro (y + 8#64) py0 ∧
      RoName m_ro px0 nx ∧ RoName m_ro py0 ny ∧ (nx = ny → ex = ey) := by
  cases ex <;> cases ey <;> simp only [roExprTag] at htag ht <;> try cases htag
  all_goals try (rcases ht with h | h <;> cases h)
  all_goals
    dsimp only [RoExprVal.data] at hd; subst hd
    rcases hx with ⟨px0, _, hc0, hnx⟩; rcases hy with ⟨py0, _, hy0, hny⟩
    exact ⟨px0, py0, _, _, hc0, hy0, hnx, hny, fun h => by rw [h]⟩

private theorem roExpr_sort_match {m_ro : Mem 64} {x y : BitVec 64} {ex ey : RoExprVal}
    (hx : RoExpr m_ro x ex) (hy : RoExpr m_ro y ey)
    (htag : roExprTag ex = roExprTag ey) (hd : ex.data = ey.data) (ht : roExprTag ey = 3#32) :
    ∃ (px0 py0 : BitVec 64) (ux uy : RoLevelVal),
      RoCell64 m_ro (x + 8#64) px0 ∧ RoCell64 m_ro (y + 8#64) py0 ∧
      RoLevel m_ro px0 ux ∧ RoLevel m_ro py0 uy ∧ (ux = uy → ex = ey) := by
  cases ex <;> cases ey <;> simp only [roExprTag] at htag ht <;> try cases htag <;> try cases ht
  dsimp only [RoExprVal.data] at hd; subst hd
  rcases hx with ⟨px0, _, hc0, hux⟩; rcases hy with ⟨py0, _, hy0, huy⟩
  exact ⟨px0, py0, _, _, hc0, hy0, hux, huy, fun h => by rw [h]⟩

private theorem roExpr_const_match {m_ro : Mem 64} {x y : BitVec 64} {ex ey : RoExprVal}
    (hx : RoExpr m_ro x ex) (hy : RoExpr m_ro y ey)
    (htag : roExprTag ex = roExprTag ey) (hd : ex.data = ey.data) (ht : roExprTag ey = 4#32) :
    ∃ (px0 px1 py0 py1 : BitVec 64) (nx ny : RoNameVal) (usx usy : List RoLevelVal),
      RoCell64 m_ro (x + 8#64) px0 ∧ RoCell64 m_ro (x + 16#64) px1 ∧
      RoCell64 m_ro (y + 8#64) py0 ∧ RoCell64 m_ro (y + 16#64) py1 ∧
      RoName m_ro px0 nx ∧ RoName m_ro py0 ny ∧
      RoListLevel m_ro px1 usx ∧ RoListLevel m_ro py1 usy ∧
      (nx = ny → usx = usy → ex = ey) := by
  cases ex <;> cases ey <;> simp only [roExprTag] at htag ht <;> try cases htag <;> try cases ht
  dsimp only [RoExprVal.data] at hd; subst hd
  rcases hx with ⟨px0, px1, _, hx0, hx1, hxn, hxu⟩
  rcases hy with ⟨py0, py1, _, hy0, hy1, hyn, hyu⟩
  exact ⟨px0, px1, py0, py1, _, _, _, _, hx0, hx1, hy0, hy1, hxn, hyn, hxu, hyu,
    fun h1 h2 => by rw [h1, h2]⟩

private theorem roExpr_app_match {m_ro : Mem 64} {x y : BitVec 64} {ex ey : RoExprVal}
    (hx : RoExpr m_ro x ex) (hy : RoExpr m_ro y ey)
    (htag : roExprTag ex = roExprTag ey) (hd : ex.data = ey.data) (ht : roExprTag ey = 5#32) :
    ∃ (px0 px1 py0 py1 : BitVec 64) (fx fy ax ay : RoExprVal),
      RoCell64 m_ro (x + 8#64) px0 ∧ RoCell64 m_ro (x + 16#64) px1 ∧
      RoCell64 m_ro (y + 8#64) py0 ∧ RoCell64 m_ro (y + 16#64) py1 ∧
      RoExpr m_ro px0 fx ∧ RoExpr m_ro py0 fy ∧
      RoExpr m_ro px1 ax ∧ RoExpr m_ro py1 ay ∧
      (fx = fy → ax = ay → ex = ey) := by
  cases ex <;> cases ey <;> simp only [roExprTag] at htag ht <;> try cases htag <;> try cases ht
  dsimp only [RoExprVal.data] at hd; subst hd
  rcases hx with ⟨px0, px1, _, hx0, hx1, hxf, hxa⟩
  rcases hy with ⟨py0, py1, _, hy0, hy1, hyf, hya⟩
  exact ⟨px0, px1, py0, py1, _, _, _, _, hx0, hx1, hy0, hy1, hxf, hyf, hxa, hya,
    fun h1 h2 => by rw [h1, h2]⟩

private theorem roExpr_lamForall_match {m_ro : Mem 64} {x y : BitVec 64} {ex ey : RoExprVal}
    (hx : RoExpr m_ro x ex) (hy : RoExpr m_ro y ey)
    (htag : roExprTag ex = roExprTag ey) (hd : ex.data = ey.data)
    (ht : roExprTag ey = 6#32 ∨ roExprTag ey = 7#32) :
    ∃ (px0 px1 px2 py0 py1 py2 : BitVec 64) (bix biy : BitVec 8)
      (nx ny : RoNameVal) (tyx tyy bdx bdy : RoExprVal),
      RoCell64 m_ro (x + 8#64) px0 ∧ RoCell64 m_ro (x + 16#64) px1 ∧
      RoCell64 m_ro (x + 24#64) px2 ∧ RoCell8 m_ro (x + 40#64) bix ∧
      RoCell64 m_ro (y + 8#64) py0 ∧ RoCell64 m_ro (y + 16#64) py1 ∧
      RoCell64 m_ro (y + 24#64) py2 ∧ RoCell8 m_ro (y + 40#64) biy ∧
      RoName m_ro px0 nx ∧ RoName m_ro py0 ny ∧
      RoExpr m_ro px1 tyx ∧ RoExpr m_ro py1 tyy ∧
      RoExpr m_ro px2 bdx ∧ RoExpr m_ro py2 bdy ∧
      (bix = biy → nx = ny → tyx = tyy → bdx = bdy → ex = ey) := by
  cases ex <;> cases ey <;> simp only [roExprTag] at htag ht <;> try cases htag
  all_goals try (rcases ht with h | h <;> cases h)
  all_goals
    dsimp only [RoExprVal.data] at hd; subst hd
    rcases hx with ⟨px0, px1, px2, _, hx0, hx1, hx2, hxbi, hxnm, hxty, hxbd⟩
    rcases hy with ⟨py0, py1, py2, _, hy0, hy1, hy2, hybi, hynm, hyty, hybd⟩
    exact ⟨px0, px1, px2, py0, py1, py2, _, _, _, _, _, _, _, _,
      hx0, hx1, hx2, hxbi, hy0, hy1, hy2, hybi, hxnm, hynm, hxty, hyty, hxbd, hybd,
      fun h1 h2 h3 h4 => by rw [h1, h2, h3, h4]⟩

private theorem roExpr_letE_match {m_ro : Mem 64} {x y : BitVec 64} {ex ey : RoExprVal}
    (hx : RoExpr m_ro x ex) (hy : RoExpr m_ro y ey)
    (htag : roExprTag ex = roExprTag ey) (hd : ex.data = ey.data) (ht : roExprTag ey = 8#32) :
    ∃ (px0 px1 px2 px3 py0 py1 py2 py3 : BitVec 64) (ndx ndy : BitVec 8)
      (nx ny : RoNameVal) (tyx tyy valx valy bdx bdy : RoExprVal),
      RoCell64 m_ro (x + 8#64) px0 ∧ RoCell64 m_ro (x + 16#64) px1 ∧
      RoCell64 m_ro (x + 24#64) px2 ∧ RoCell64 m_ro (x + 32#64) px3 ∧
      RoCell8 m_ro (x + 48#64) ndx ∧
      RoCell64 m_ro (y + 8#64) py0 ∧ RoCell64 m_ro (y + 16#64) py1 ∧
      RoCell64 m_ro (y + 24#64) py2 ∧ RoCell64 m_ro (y + 32#64) py3 ∧
      RoCell8 m_ro (y + 48#64) ndy ∧
      RoName m_ro px0 nx ∧ RoName m_ro py0 ny ∧
      RoExpr m_ro px1 tyx ∧ RoExpr m_ro py1 tyy ∧
      RoExpr m_ro px2 valx ∧ RoExpr m_ro py2 valy ∧
      RoExpr m_ro px3 bdx ∧ RoExpr m_ro py3 bdy ∧
      (ndx = ndy → nx = ny → tyx = tyy → valx = valy → bdx = bdy → ex = ey) := by
  cases ex <;> cases ey <;> simp only [roExprTag] at htag ht <;> try cases htag <;> try cases ht
  dsimp only [RoExprVal.data] at hd; subst hd
  rcases hx with ⟨px0, px1, px2, px3, _, hx0, hx1, hx2, hx3, hxnd, hxnm, hxty, hxva, hxbd⟩
  rcases hy with ⟨py0, py1, py2, py3, _, hy0, hy1, hy2, hy3, hynd, hynm, hyty, hyva, hybd⟩
  exact ⟨px0, px1, px2, px3, py0, py1, py2, py3, _, _, _, _, _, _, _, _, _, _,
    hx0, hx1, hx2, hx3, hxnd, hy0, hy1, hy2, hy3, hynd, hxnm, hynm, hxty, hyty, hxva, hyva,
    hxbd, hybd, fun h1 h2 h3 h4 h5 => by rw [h1, h2, h3, h4, h5]⟩

private theorem roExpr_lit_match {m_ro : Mem 64} {x y : BitVec 64} {ex ey : RoExprVal}
    (hx : RoExpr m_ro x ex) (hy : RoExpr m_ro y ey)
    (htag : roExprTag ex = roExprTag ey) (hd : ex.data = ey.data) (ht : roExprTag ey = 9#32) :
    ∃ (px0 py0 : BitVec 64) (lx ly : RoLitVal),
      RoCell64 m_ro (x + 8#64) px0 ∧ RoCell64 m_ro (y + 8#64) py0 ∧
      RoLit m_ro px0 lx ∧ RoLit m_ro py0 ly ∧ (lx = ly → ex = ey) := by
  cases ex <;> cases ey <;> simp only [roExprTag] at htag ht <;> try cases htag <;> try cases ht
  dsimp only [RoExprVal.data] at hd; subst hd
  rcases hx with ⟨px0, _, hx0, hxl⟩; rcases hy with ⟨py0, _, hy0, hyl⟩
  exact ⟨px0, py0, _, _, hx0, hy0, hxl, hyl, fun h => by rw [h]⟩

private theorem roExpr_mdata_match {m_ro : Mem 64} {x y : BitVec 64} {ex ey : RoExprVal}
    (hx : RoExpr m_ro x ex) (hy : RoExpr m_ro y ey)
    (htag : roExprTag ex = roExprTag ey) (hd : ex.data = ey.data) (ht : roExprTag ey = 10#32) :
    ∃ (px1 py1 : BitVec 64) (inx iny : RoExprVal),
      RoCell64 m_ro (x + 16#64) px1 ∧ RoCell64 m_ro (y + 16#64) py1 ∧
      RoExpr m_ro px1 inx ∧ RoExpr m_ro py1 iny ∧ (inx = iny → ex = ey) := by
  cases ex <;> cases ey <;> simp only [roExprTag] at htag ht <;> try cases htag <;> try cases ht
  dsimp only [RoExprVal.data] at hd; subst hd
  rcases hx with ⟨px1, _, _, _, hx1, hxi⟩; rcases hy with ⟨py1, _, _, _, hy1, hyi⟩
  exact ⟨px1, py1, _, _, hx1, hy1, hxi, hyi, fun h => by rw [h]⟩

private theorem roExpr_proj_match {m_ro : Mem 64} {x y : BitVec 64} {ex ey : RoExprVal}
    (hx : RoExpr m_ro x ex) (hy : RoExpr m_ro y ey)
    (htag : roExprTag ex = roExprTag ey) (hd : ex.data = ey.data) (ht : roExprTag ey = 11#32) :
    ∃ (px0 px1 px2 py0 py1 py2 : BitVec 64) (tnx tny : RoNameVal) (ix iy : Nat)
      (stx sty : RoExprVal),
      RoCell64 m_ro (x + 8#64) px0 ∧ RoCell64 m_ro (x + 16#64) px1 ∧
      RoCell64 m_ro (x + 24#64) px2 ∧
      RoCell64 m_ro (y + 8#64) py0 ∧ RoCell64 m_ro (y + 16#64) py1 ∧
      RoCell64 m_ro (y + 24#64) py2 ∧
      RoName m_ro px0 tnx ∧ RoName m_ro py0 tny ∧
      RoNat m_ro px1 ix ∧ RoNat m_ro py1 iy ∧
      RoExpr m_ro px2 stx ∧ RoExpr m_ro py2 sty ∧
      (tnx = tny → ix = iy → stx = sty → ex = ey) := by
  cases ex <;> cases ey <;> simp only [roExprTag] at htag ht <;> try cases htag <;> try cases ht
  dsimp only [RoExprVal.data] at hd; subst hd
  rcases hx with ⟨px0, px1, px2, _, hx0, hx1, hx2, hxnm, hxna, hxst⟩
  rcases hy with ⟨py0, py1, py2, _, hy0, hy1, hy2, hynm, hyna, hyst⟩
  exact ⟨px0, px1, px2, py0, py1, py2, _, _, _, _, _, _, hx0, hx1, hx2, hy0, hy1, hy2,
    hxnm, hynm, hxna, hyna, hxst, hyst, fun h1 h2 h3 => by rw [h1, h2, h3]⟩

private theorem roExprTag_nonleaf_cases {e : RoExprVal}
    (hle4 : ¬ (roExprTag e).toNat ≤ 4) (hne9 : roExprTag e ≠ 9#32) :
    roExprTag e = 5#32 ∨ (roExprTag e = 6#32 ∨ roExprTag e = 7#32) ∨
      roExprTag e = 8#32 ∨ roExprTag e = 10#32 ∨ roExprTag e = 11#32 := by
  cases e <;> simp [roExprTag] at hle4 hne9 ⊢

private structure exprStackOk (m_ro : Mem 64) (ea eb : RoExprVal) (wsE : List (BitVec 64))
    (sp : Nat) : Prop where
  hle : 2 * sp ≤ wsE.length
  hvalid : ∀ k (_ : k < sp),
    ∃ u v : RoExprVal,
      RoExpr m_ro (wsE[2 * k]'(by omega)) u ∧ RoExpr m_ro (wsE[2 * k + 1]'(by omega)) v
  hsound : (∀ k (_ : k < sp) u v,
      RoExpr m_ro (wsE[2 * k]'(by omega)) u →
      RoExpr m_ro (wsE[2 * k + 1]'(by omega)) v → u = v) → ea = eb

private theorem exprStackOk_pop_eq {m_ro : Mem 64} {ea eb : RoExprVal} {wsE : List (BitVec 64)}
    {sp1 : Nat} {ex ey : RoExprVal} (hok : exprStackOk m_ro ea eb wsE (sp1 + 1))
    (hx : RoExpr m_ro (wsE[2 * sp1]'(by have := hok.hle; omega)) ex)
    (hy : RoExpr m_ro (wsE[2 * sp1 + 1]'(by have := hok.hle; omega)) ey) (heq : ex = ey) :
    exprStackOk m_ro ea eb wsE sp1 := by
  rcases hok with ⟨hle, hvalid, hsound⟩
  refine ⟨by omega, fun k hk => hvalid k (by omega), fun hall => ?_⟩
  apply hsound; intro k hk u v hu hv
  by_cases hkl : k < sp1
  · exact hall k hkl u v hu hv
  · have hke : k = sp1 := by omega
    subst k; exact (roExpr_det hu hx).trans (heq.trans (roExpr_det hv hy).symm)

private theorem exprStackOk_push1 {m_ro : Mem 64} {ea eb : RoExprVal} {wsE : List (BitVec 64)}
    {sp1 : Nat} {ex ey u1 v1 : RoExprVal} {px py : BitVec 64}
    (hok : exprStackOk m_ro ea eb wsE (sp1 + 1))
    (hx : RoExpr m_ro (wsE[2 * sp1]'(by have := hok.hle; omega)) ex)
    (hy : RoExpr m_ro (wsE[2 * sp1 + 1]'(by have := hok.hle; omega)) ey)
    (hu1 : RoExpr m_ro px u1) (hv1 : RoExpr m_ro py v1) (hstep : u1 = v1 → ex = ey) :
    exprStackOk m_ro ea eb ((wsE.set (2 * sp1) px).set (2 * sp1 + 1) py) (sp1 + 1) := by
  rcases hok with ⟨hle, hvalid, hsound⟩
  have hset := ws_set_pair_get (ws := wsE) (sp := sp1) (x := px) (y := py) (by omega)
  refine ⟨by rw [hset.1]; exact hle, ?_, ?_⟩
  · intro k hk
    by_cases hkl : k < sp1
    · obtain ⟨a0, a1⟩ := hset.2.2.2 k hkl
      obtain ⟨u, v, hu, hv⟩ := hvalid k (by omega)
      exact ⟨u, v, by rwa [a0], by rwa [a1]⟩
    · have hke : k = sp1 := by omega
      subst k; exact ⟨u1, v1, by simpa [hset.2.1] using hu1, by simpa [hset.2.2.1] using hv1⟩
  · intro hall; apply hsound; intro k hk u v hu hv
    by_cases hkl : k < sp1
    · obtain ⟨a0, a1⟩ := hset.2.2.2 k hkl
      exact hall k (by omega) u v (by rwa [a0]) (by rwa [a1])
    · have hke : k = sp1 := by omega
      subst k
      have hs1 := hall sp1 (by omega) u1 v1
        (by simpa [hset.2.1] using hu1) (by simpa [hset.2.2.1] using hv1)
      exact (roExpr_det hu hx).trans ((hstep hs1).trans (roExpr_det hv hy).symm)

private theorem exprStackOk_push2 {m_ro : Mem 64} {ea eb : RoExprVal} {wsE : List (BitVec 64)}
    {sp1 : Nat} {ex ey u1 v1 u2 v2 : RoExprVal} {px1 py1 px2 py2 : BitVec 64}
    (hok : exprStackOk m_ro ea eb wsE (sp1 + 1)) (hcap : 2 * (sp1 + 2) ≤ wsE.length)
    (hx : RoExpr m_ro (wsE[2 * sp1]'(by omega)) ex)
    (hy : RoExpr m_ro (wsE[2 * sp1 + 1]'(by omega)) ey)
    (hu1 : RoExpr m_ro px1 u1) (hv1 : RoExpr m_ro py1 v1)
    (hu2 : RoExpr m_ro px2 u2) (hv2 : RoExpr m_ro py2 v2)
    (hstep : u1 = v1 → u2 = v2 → ex = ey) :
    let ws1 := (wsE.set (2 * sp1) px1).set (2 * sp1 + 1) py1
    let ws2 := (ws1.set (2 * (sp1 + 1)) px2).set (2 * (sp1 + 1) + 1) py2
    exprStackOk m_ro ea eb ws2 (sp1 + 2) := by
  intro ws1 ws2; rcases hok with ⟨hle, hvalid, hsound⟩
  have hs1 := ws_set_pair_get (ws := wsE) (sp := sp1) (x := px1) (y := py1) (by omega)
  have hs2 := ws_set_pair_get (ws := ws1) (sp := sp1 + 1) (x := px2) (y := py2)
    (by rw [hs1.1]; omega)
  refine ⟨by rw [hs2.1, hs1.1]; exact hcap, ?_, ?_⟩
  · intro k hk
    by_cases hk1 : k < sp1
    · obtain ⟨a0, a1⟩ := hs2.2.2.2 k (by omega)
      obtain ⟨b0, b1⟩ := hs1.2.2.2 k hk1
      obtain ⟨u, v, hu, hv⟩ := hvalid k (by omega)
      exact ⟨u, v, by rwa [a0, b0], by rwa [a1, b1]⟩
    · by_cases hk2 : k = sp1
      · subst k; obtain ⟨a0, a1⟩ := hs2.2.2.2 sp1 (by omega)
        exact ⟨u1, v1, by rw [a0]; simpa [ws1, hs1.2.1] using hu1,
          by rw [a1]; simpa [ws1, hs1.2.2.1] using hv1⟩
      · have hk3 : k = sp1 + 1 := by omega
        subst k; exact ⟨u2, v2, by simpa [ws2, hs2.2.1] using hu2,
          by simpa [ws2, hs2.2.2.1] using hv2⟩
  · intro hall; apply hsound; intro k hk u v hu hv
    by_cases hk1 : k < sp1
    · obtain ⟨a0, a1⟩ := hs2.2.2.2 k (by omega)
      obtain ⟨b0, b1⟩ := hs1.2.2.2 k hk1
      exact hall k (by omega) u v (by rwa [a0, b0]) (by rwa [a1, b1])
    · have hkEq : k = sp1 := by omega
      subst k; obtain ⟨a0, a1⟩ := hs2.2.2.2 sp1 (by omega)
      have he1 := hall sp1 (by omega) u1 v1
        (by rw [a0]; simpa [ws1, hs1.2.1] using hu1)
        (by rw [a1]; simpa [ws1, hs1.2.2.1] using hv1)
      have he2 := hall (sp1 + 1) (by omega) u2 v2
        (by simpa [ws2, hs2.2.1] using hu2) (by simpa [ws2, hs2.2.2.1] using hv2)
      exact (roExpr_det hu hx).trans ((hstep he1 he2).trans (roExpr_det hv hy).symm)

private theorem exprStackOk_push3 {m_ro : Mem 64} {ea eb : RoExprVal} {wsE : List (BitVec 64)}
    {sp1 : Nat} {ex ey u1 v1 u2 v2 u3 v3 : RoExprVal} {px1 py1 px2 py2 px3 py3 : BitVec 64}
    (hok : exprStackOk m_ro ea eb wsE (sp1 + 1)) (hcap : 2 * (sp1 + 3) ≤ wsE.length)
    (hx : RoExpr m_ro (wsE[2 * sp1]'(by omega)) ex)
    (hy : RoExpr m_ro (wsE[2 * sp1 + 1]'(by omega)) ey)
    (hu1 : RoExpr m_ro px1 u1) (hv1 : RoExpr m_ro py1 v1)
    (hu2 : RoExpr m_ro px2 u2) (hv2 : RoExpr m_ro py2 v2)
    (hu3 : RoExpr m_ro px3 u3) (hv3 : RoExpr m_ro py3 v3)
    (hstep : u1 = v1 → u2 = v2 → u3 = v3 → ex = ey) :
    let ws1 := (wsE.set (2 * sp1) px1).set (2 * sp1 + 1) py1
    let ws2 := (ws1.set (2 * (sp1 + 1)) px2).set (2 * (sp1 + 1) + 1) py2
    let ws3 := (ws2.set (2 * (sp1 + 2)) px3).set (2 * (sp1 + 2) + 1) py3
    exprStackOk m_ro ea eb ws3 (sp1 + 3) := by
  intro ws1 ws2 ws3; rcases hok with ⟨hle, hvalid, hsound⟩
  have hs1 := ws_set_pair_get (ws := wsE) (sp := sp1) (x := px1) (y := py1) (by omega)
  have hs2 := ws_set_pair_get (ws := ws1) (sp := sp1 + 1) (x := px2) (y := py2)
    (by rw [hs1.1]; omega)
  have hs3 := ws_set_pair_get (ws := ws2) (sp := sp1 + 2) (x := px3) (y := py3)
    (by rw [hs2.1, hs1.1]; omega)
  refine ⟨by rw [hs3.1, hs2.1, hs1.1]; exact hcap, ?_, ?_⟩
  · intro k hk
    by_cases hk1 : k < sp1
    · obtain ⟨a0, a1⟩ := hs3.2.2.2 k (by omega)
      obtain ⟨b0, b1⟩ := hs2.2.2.2 k (by omega)
      obtain ⟨c0, c1⟩ := hs1.2.2.2 k hk1
      obtain ⟨u, v, hu, hv⟩ := hvalid k (by omega)
      exact ⟨u, v, by rwa [a0, b0, c0], by rwa [a1, b1, c1]⟩
    · by_cases hk2 : k = sp1
      · subst k; obtain ⟨a0, a1⟩ := hs3.2.2.2 sp1 (by omega)
        obtain ⟨b0, b1⟩ := hs2.2.2.2 sp1 (by omega)
        exact ⟨u1, v1, by rw [a0, b0]; simpa [ws1, hs1.2.1] using hu1,
          by rw [a1, b1]; simpa [ws1, hs1.2.2.1] using hv1⟩
      · by_cases hk3 : k = sp1 + 1
        · subst k; obtain ⟨a0, a1⟩ := hs3.2.2.2 (sp1 + 1) (by omega)
          exact ⟨u2, v2, by rw [a0]; simpa [ws2, hs2.2.1] using hu2,
            by rw [a1]; simpa [ws2, hs2.2.2.1] using hv2⟩
        · have hk4 : k = sp1 + 2 := by omega
          subst k; exact ⟨u3, v3, by simpa [ws3, hs3.2.1] using hu3,
            by simpa [ws3, hs3.2.2.1] using hv3⟩
  · intro hall; apply hsound; intro k hk u v hu hv
    by_cases hk1 : k < sp1
    · obtain ⟨a0, a1⟩ := hs3.2.2.2 k (by omega)
      obtain ⟨b0, b1⟩ := hs2.2.2.2 k (by omega)
      obtain ⟨c0, c1⟩ := hs1.2.2.2 k hk1
      exact hall k (by omega) u v (by rwa [a0, b0, c0]) (by rwa [a1, b1, c1])
    · have hkEq : k = sp1 := by omega
      subst k; obtain ⟨a0, a1⟩ := hs3.2.2.2 sp1 (by omega)
      obtain ⟨b0, b1⟩ := hs2.2.2.2 sp1 (by omega)
      obtain ⟨d0, d1⟩ := hs3.2.2.2 (sp1 + 1) (by omega)
      have he1 := hall sp1 (by omega) u1 v1
        (by rw [a0, b0]; simpa [ws1, hs1.2.1] using hu1)
        (by rw [a1, b1]; simpa [ws1, hs1.2.2.1] using hv1)
      have he2 := hall (sp1 + 1) (by omega) u2 v2
        (by rw [d0]; simpa [ws2, hs2.2.1] using hu2)
        (by rw [d1]; simpa [ws2, hs2.2.2.1] using hv2)
      have he3 := hall (sp1 + 2) (by omega) u3 v3
        (by simpa [ws3, hs3.2.1] using hu3) (by simpa [ws3, hs3.2.2.1] using hv3)
      exact (roExpr_det hu hx).trans ((hstep he1 he2 he3).trans (roExpr_det hv hy).symm)

private theorem bv8_sw32_ne {a b : BitVec 8} (h : a ≠ b) : a.setWidth 32 ≠ b.setWidth 32 := by
  intro heq; apply h; bv_omega

private theorem bv64_add_nat_toNat {x : BitVec 64} {n : Nat}
    (h : x.toNat + n < 2 ^ 64) : (x + BitVec.ofNat 64 n).toNat = x.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem bv64_sp1_add1 {sp : BitVec 64} (h : 0 < sp.toNat) :
    (sp - 1 + 1).toNat = (sp - 1).toNat + 1 := by
  have h1 : (sp - 1).toNat = sp.toNat - 1 := by bv_omega
  exact bv64_add_nat_toNat (n := 1) (by have := sp.isLt; omega)

private theorem bv64_sp1_add2 {sp cap : BitVec 64} (h : 0 < sp.toNat)
    (hsp : sp.toNat ≤ cap.toNat) (hc : (sp - 1 + 2).toNat ≤ cap.toNat)
    (hcap : 16 * cap.toNat < 2 ^ 64) :
    (sp - 1 + 1 + 1).toNat = (sp - 1#64).toNat + 2 ∧
      (sp - 1 + 1 + 1).toNat ≤ cap.toNat := by
  have h1 : (sp - 1).toNat = sp.toNat - 1 := by bv_omega
  have h2 : sp - 1 + 1 + 1 = sp - 1 + 2 := by rw [BitVec.add_assoc]; rfl
  have h3 : (sp - 1 + 2).toNat = (sp - 1).toNat + 2 :=
    bv64_add_nat_toNat (n := 2) (by omega)
  rw [h2]; exact ⟨h3, hc⟩

private theorem bv64_sp1_add3 {sp cap : BitVec 64} (h : 0 < sp.toNat)
    (hsp : sp.toNat ≤ cap.toNat) (hc : (sp - 1 + 3).toNat ≤ cap.toNat)
    (hcap : 16 * cap.toNat < 2 ^ 64) :
    (sp - 1 + 1 + 1 + 1).toNat = (sp - 1#64).toNat + 3 ∧
      (sp - 1 + 1 + 1 + 1).toNat ≤ cap.toNat := by
  have h1 : (sp - 1).toNat = sp.toNat - 1 := by bv_omega
  have h2 : sp - 1 + 1 + 1 + 1 = sp - 1 + 3 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have h3 : (sp - 1 + 3).toNat = (sp - 1).toNat + 3 :=
    bv64_add_nat_toNat (n := 3) (by omega)
  rw [h2]; exact ⟨h3, hc⟩

private theorem wp_cmp_ne_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : BitVec n} {eT eF : Expr Val Cont rs} {ok}
    (hT : a ≠ b → wp Γ Q X eT m) (hF : a = b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [Ty.bits n, Ty.bits n], code := OpCode.cmp .ne (Ty.bits n) Ty.bool ok,
        args := (Arg.var (t := Ty.bits n) a, Arg.var (t := Ty.bits n) b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change ((a != b) = true → wp Γ Q X eT m) ∧ ((a != b) = false → wp Γ Q X eF m)
  exact ⟨fun h => hT (bne_iff_ne.mp h), fun h => hF (by simpa using h)⟩

private theorem wp_cmp_eq_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : BitVec n} {eT eF : Expr Val Cont rs} {ok}
    (hT : a = b → wp Γ Q X eT m) (hF : a ≠ b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [Ty.bits n, Ty.bits n], code := OpCode.cmp .eq (Ty.bits n) Ty.bool ok,
        args := (Arg.var (t := Ty.bits n) a, Arg.imm (t := Ty.bits n) b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change ((a == b) = true → wp Γ Q X eT m) ∧ ((a == b) = false → wp Γ Q X eF m)
  exact ⟨fun h => hT (beq_iff_eq.mp h), fun h => hF (by simpa using h)⟩

private theorem wp_cmp_ule_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : BitVec n} {eT eF : Expr Val Cont rs} {ok}
    (hT : a.toNat ≤ b.toNat → wp Γ Q X eT m) (hF : b.toNat < a.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [Ty.bits n, Ty.bits n], code := OpCode.cmp .ule (Ty.bits n) Ty.bool ok,
        args := (Arg.var (t := Ty.bits n) a, Arg.imm (t := Ty.bits n) b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change (a.ule b = true → wp Γ Q X eT m) ∧ (a.ule b = false → wp Γ Q X eF m)
  refine ⟨fun h => hT (by simpa [BitVec.ule] using h), fun h => hF ?_⟩
  have h' : ¬(a.toNat ≤ b.toNat) := by simpa [BitVec.ule] using h
  omega

private theorem wp_add_ugt_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a k cap : BitVec 64} {eT eF : Expr Val Cont rs} {ok}
    (hT : cap.toNat < (a + k).toNat → wp Γ Q X eT m)
    (hF : (a + k).toNat ≤ cap.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [i64])
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (t := i64) a, Arg.imm (t := i64) k, ()) }
      (fun p => .let_ (ts := [Ty.bool])
        { sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool ok,
          args := (Arg.var (t := i64) p.fst, Arg.var (t := i64) cap, ()) }
        (fun q => .jnz (Arg.var q.fst) eT eF))) m := by
  change (cap.ult (a + k) = true → wp Γ Q X eT m) ∧ (cap.ult (a + k) = false → wp Γ Q X eF m)
  refine ⟨fun h => hT (by simpa [BitVec.ult] using h), fun h => hF ?_⟩
  have h' : ¬(cap.toNat < (a + k).toNat) := by simpa [BitVec.ult] using h
  omega

private theorem bv64_shl1_mul8 (sp : BitVec 64) :
    (sp <<< (1 : BitVec 64)) * 8#64 = BitVec.ofNat 64 (8 * (2 * sp.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
    show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, show 2 ^ 1 = 2 from rfl, Nat.mod_mul_mod, Nat.mul_mod_mod]
  congr 1; omega

private theorem bv64_shl1_add1_mul8 (sp : BitVec 64) :
    ((sp <<< (1 : BitVec 64)) + 1#64) * 8#64 = BitVec.ofNat 64 (8 * (2 * sp.toNat + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
    show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, show 2 ^ 1 = 2 from rfl,
    Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
  congr 1; omega

private theorem wp_push_pair {Γ : Env} (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {pairsPtr sp x y vx vy : BitVec 64} {idx : BitVec 32} {wsE : List (BitVec 64)}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hx : RoCell64 m_ro (x + 8#64 + (idx.setWidth 64 <<< 3)) vx)
    (hy : RoCell64 m_ro (y + 8#64 + (idx.setWidth 64 <<< 3)) vy)
    (hi : 2 * sp.toNat + 1 < wsE.length)
    (hm : (Eq m_ro ⋆ (array64 pairsPtr wsE ⋆ F)) m)
    (hk : ∀ m', (Eq m_ro ⋆ (array64 pairsPtr
        ((wsE.set (2 * sp.toNat) vx).set (2 * sp.toNat + 1) vy) ⋆ F)) m' →
      wp Γ Q X (k (sp + 1, ())) m') :
    wp Γ Q X
      (.let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.shl i64,
          args := (Arg.var (t := i64) sp, Arg.imm (t := i64) 1, ()) } fun p0 =>
       .let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var (t := i64) p0.fst, Arg.imm (t := i64) 8, ()) } fun p1 =>
       .let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (t := i64) pairsPtr, Arg.var (t := i64) p1.fst, ()) } fun p2 =>
       .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var (t := i64) x, Arg.imm (t := i32) idx, ()) fun p3 =>
       .store (t := i64) (Arg.var (t := i64) p3.fst) (Arg.var (t := i64) p2.fst) (
       .let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.shl i64,
          args := (Arg.var (t := i64) sp, Arg.imm (t := i64) 1, ()) } fun p4 =>
       .let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (t := i64) p4.fst, Arg.imm (t := i64) 1, ()) } fun p5 =>
       .let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var (t := i64) p5.fst, Arg.imm (t := i64) 8, ()) } fun p6 =>
       .let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (t := i64) pairsPtr, Arg.var (t := i64) p6.fst, ()) } fun p7 =>
       .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var (t := i64) y, Arg.imm (t := i32) idx, ()) fun p8 =>
       .store (t := i64) (Arg.var (t := i64) p8.fst) (Arg.var (t := i64) p7.fst) (
       .let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (t := i64) sp, Arg.imm (t := i64) 1, ()) } k))) m := by
  change wp Γ Q X
    (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
      (Arg.var (t := i64) x, Arg.imm (t := i32) idx, ()) fun p3 =>
     .store (t := i64) (Arg.var (t := i64) p3.fst)
       (Arg.var (t := i64) (pairsPtr + (sp <<< (1 : BitVec 64)) * 8#64)) (
     .let_ (ts := [i64])
      { sig := [i64, i64], code := OpCode.shl i64,
        args := (Arg.var (t := i64) sp, Arg.imm (t := i64) 1, ()) } fun p4 =>
     .let_ (ts := [i64])
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (t := i64) p4.fst, Arg.imm (t := i64) 1, ()) } fun p5 =>
     .let_ (ts := [i64])
      { sig := [i64, i64], code := OpCode.mul i64,
        args := (Arg.var (t := i64) p5.fst, Arg.imm (t := i64) 8, ()) } fun p6 =>
     .let_ (ts := [i64])
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (t := i64) pairsPtr, Arg.var (t := i64) p6.fst, ()) } fun p7 =>
     .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
        (Arg.var (t := i64) y, Arg.imm (t := i32) idx, ()) fun p8 =>
     .store (t := i64) (Arg.var (t := i64) p8.fst) (Arg.var (t := i64) p7.fst) (
     .let_ (ts := [i64])
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (t := i64) sp, Arg.imm (t := i64) 1, ()) } k))) m
  refine wp_call_ro_ctor_get hGet hx hm ?_
  have ha0 : pairsPtr + (sp <<< (1 : BitVec 64)) * 8#64 =
      pairsPtr + BitVec.ofNat 64 (8 * (2 * sp.toNat)) := by rw [bv64_shl1_mul8]
  have ⟨hok1, hm1⟩ := store_array64 (i := 2 * sp.toNat) vx (by omega)
    (by sep_ac hm : (array64 pairsPtr wsE ⋆ (Eq m_ro ⋆ F)) m)
  refine ⟨by rw [ha0]; exact hok1, ?_⟩
  rw [ha0]
  have hm1' : (Eq m_ro ⋆ (array64 pairsPtr (wsE.set (2 * sp.toNat) vx) ⋆ F))
      (storeMem m i64 (pairsPtr + BitVec.ofNat 64 (8 * (2 * sp.toNat))) vx) := by sep_ac hm1
  change wp Γ Q X
    (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
      (Arg.var (t := i64) y, Arg.imm (t := i32) idx, ()) fun p8 =>
     .store (t := i64) (Arg.var (t := i64) p8.fst)
       (Arg.var (t := i64) (pairsPtr + ((sp <<< (1 : BitVec 64)) + 1#64) * 8#64)) (
     .let_ (ts := [i64])
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (t := i64) sp, Arg.imm (t := i64) 1, ()) } k))
    (storeMem m i64 (pairsPtr + BitVec.ofNat 64 (8 * (2 * sp.toNat))) vx)
  refine wp_call_ro_ctor_get hGet hy hm1' ?_
  have ha1 : pairsPtr + ((sp <<< (1 : BitVec 64)) + 1#64) * 8#64 =
      pairsPtr + BitVec.ofNat 64 (8 * (2 * sp.toNat + 1)) := by rw [bv64_shl1_add1_mul8]
  have ⟨hok2, hm2⟩ := store_array64 (i := 2 * sp.toNat + 1) vy (by simp; omega)
    (by sep_ac hm1' : (array64 pairsPtr (wsE.set (2 * sp.toNat) vx) ⋆ (Eq m_ro ⋆ F))
      (storeMem m i64 (pairsPtr + BitVec.ofNat 64 (8 * (2 * sp.toNat))) vx))
  refine ⟨by rw [ha1]; exact hok2, ?_⟩
  rw [ha1]
  exact hk _ (by sep_ac hm2)

private theorem roCell64_off {m_ro : Mem 64} {o k v : BitVec 64}
    (h : RoCell64 m_ro (o + (8#64 + k)) v) : RoCell64 m_ro (o + 8#64 + k) v := by
  rw [BitVec.add_assoc]; exact h

private theorem roCell8_off {m_ro : Mem 64} {o k : BitVec 64} {v : BitVec 8}
    (h : RoCell8 m_ro (o + (8#64 + k)) v) : RoCell8 m_ro (o + 8#64 + k) v := by
  rw [BitVec.add_assoc]; exact h

/-! ## 2. `lk_ro_expr_leaf_eq_wp` (Tags `0, 1, 2, 3, 4, 9`) -/

public section

theorem lk_ro_expr_leaf_eq_wp (Γ : Env)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNatEq : Γ.Has "lk_ro_nat_eq" lkRoNatEqSpec)
    (hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec)
    (hLvlEq : Γ.Has "lk_ro_level_eq_buf" lkRoLevelEqBufSpec)
    (hListLvlEq : Γ.Has "lk_ro_list_level_eq_buf" lkRoListLevelEqBufSpec)
    (hLitEq : Γ.Has "lk_ro_lit_eq" lkRoLitEqSpec) :
    ∀ xs m Q X, lkRoExprLeafEqSpec xs m Q X → Func.wp Γ lk_ro_expr_leaf_eq.body xs m Q X := by
  dsimp [lk_ro_expr_leaf_eq]
  rintro ⟨x, y, tx, lvlStk, lvlCap, maxSteps, ⟨⟩⟩ m Q X
    ⟨m_ro, ex, ey, wsL, R, hxE, hyE, hdEq, ⟨_, hhdrX⟩, ⟨_, hhdrY⟩, hwsL, hcap16, hm, hQ⟩
  unfold Func.wp lk_ro_expr_leaf_eq_body
  have htxX : tx = roExprTag ex := roExprHdr_tag_eq hxE hhdrX
  have htxY : tx = roExprTag ey := roExprHdr_tag_eq hyE hhdrY
  have htagEq : roExprTag ex = roExprTag ey := htxX.symm.trans htxY
  have hmR : (Eq m_ro ⋆ (array64 lvlStk wsL ⋆ R)) m := by sep_ac hm
  by_cases ht0 : tx = 0#32
  · obtain ⟨px0, py0, ix, iy, hxc0, hyc0, hxN, hyN, hstep⟩ :=
      roExpr_bvar_match hxE hyE htagEq hdEq (htxY.symm.trans ht0)
    rw [ht0]
    sym =>
      fsteps_nogrp
      ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hxc0) hmR ?_
      fsteps_nogrp
      ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hyc0) hmR ?_
      fsteps_nogrp
      ftactic => refine wp_call_ro_nat_eq hNatEq hxN hyN hmR ?_
      ftactic => by_cases hix : ix = iy
      · ftactic => subst hix; simp only [beq_self_eq_true, ↓reduceIte]
        fsteps; tactic => exact hQ 1#32 wsL m rfl (fun _ => hstep rfl) (Or.inr rfl) hm
      · ftactic => simp only [beq_false_of_ne hix, Bool.false_eq_true, ↓reduceIte]
        fsteps; tactic => exact hQ 0#32 wsL m rfl (fun h => by cases h) (Or.inl rfl) hm
  by_cases ht12 : tx = 1#32 ∨ tx = 2#32
  · obtain ⟨px0, py0, nx, ny, hxc0, hyc0, hxNm, hyNm, hstep⟩ :=
      roExpr_fvarMvar_match hxE hyE htagEq hdEq (by rwa [← htxY])
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (fun _ mB => mB = m) (fun _ _ mB hmB => ?_) (fun _ _ => ?_)
        · subst mB
          sym =>
            ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hxc0) hmR ?_
            fsteps_nogrp
            ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hyc0) hmR ?_
            fsteps_nogrp
            ftactic =>
              refine wp_call_ro_name_eq hNameEq hxNm hyNm hmR ?_
              intro r hrEq _ hr01
              sym =>
                fsteps
                tactic => exact hQ r wsL m rfl (fun h1 => hstep (hrEq h1)) hr01 hm
        · rcases ht12 with h | h <;> (rw [h]; sym => fsteps_nogrp; tactic => rfl)
  have ht1 : tx ≠ 1#32 := fun h => ht12 (Or.inl h)
  have ht2 : tx ≠ 2#32 := fun h => ht12 (Or.inr h)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (fun _ _ => False) (fun _ _ _ h => h.elim) (fun _ _ => ?_)
      by_cases ht3 : tx = 3#32
      · obtain ⟨px0, py0, ux, uy, hxc0, hyc0, hxL, hyL, hstep⟩ :=
          roExpr_sort_match hxE hyE htagEq hdEq (htxY.symm.trans ht3)
        rw [ht3]
        sym =>
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hxc0) hmR ?_
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hyc0) hmR ?_
          fsteps_nogrp
          ftactic =>
            refine wp_call_ro_level_eq_buf hLvlEq hxL hyL hwsL hcap16 hm ?_
            intro r wsL1 m1 hL1 hrEq hr01 hm1
            sym =>
              fsteps
              tactic => exact hQ r wsL1 m1 hL1 (fun h1 => hstep (hrEq h1)) hr01 hm1
      by_cases ht4 : tx = 4#32
      · obtain ⟨px0, px1, py0, py1, nx, ny, usx, usy, hxc0, hxc1, hyc0, hyc1,
          hxNm, hyNm, hxUs, hyUs, hstep⟩ :=
          roExpr_const_match hxE hyE htagEq hdEq (htxY.symm.trans ht4)
        rw [ht4]
        sym =>
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hxc0) hmR ?_
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hyc0) hmR ?_
          fsteps_nogrp
          ftactic =>
            refine wp_call_ro_name_eq hNameEq hxNm hyNm hmR ?_
            intro r1 hr1 _ hr101; rcases hr101 with rfl | rfl
            · sym => fsteps; tactic => exact hQ 0#32 wsL m rfl (fun h => by cases h) (Or.inl rfl) hm
            sym =>
              fsteps_nogrp
              ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hxc1) hmR ?_
              fsteps_nogrp
              ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hyc1) hmR ?_
              fsteps_nogrp
              ftactic =>
                refine wp_call_ro_list_level_eq_buf hListLvlEq hxUs hyUs hwsL hcap16 hm ?_
                intro r2 wsL1 m1 hL1 hr2 hr201 hm1
                sym =>
                  fsteps
                  tactic =>
                    exact hQ r2 wsL1 m1 hL1 (fun h1 => hstep (hr1 rfl) (hr2 h1)) hr201 hm1
      by_cases ht9 : tx = 9#32
      · obtain ⟨px0, py0, lx, ly, hxc0, hyc0, hxL, hyL, hstep⟩ :=
          roExpr_lit_match hxE hyE htagEq hdEq (htxY.symm.trans ht9)
        rw [ht9]
        sym =>
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hxc0) hmR ?_
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hyc0) hmR ?_
          fsteps_nogrp
          ftactic => refine wp_call_ro_lit_eq hLitEq hxL hyL hmR ?_
          ftactic => by_cases hl : lx = ly
          · ftactic => subst hl; simp only [beq_self_eq_true, ↓reduceIte]
            fsteps; tactic => exact hQ 1#32 wsL m rfl (fun _ => hstep rfl) (Or.inr rfl) hm
          · ftactic => simp only [beq_false_of_ne hl, Bool.false_eq_true, ↓reduceIte]
            fsteps; tactic => exact hQ 0#32 wsL m rfl (fun h => by cases h) (Or.inl rfl) hm
      sym =>
        fsteps
        tactic => exact hQ 0#32 wsL m rfl (fun h => by cases h) (Or.inl rfl) hm

theorem wp_call_ro_expr_leaf_eq {Γ : Env} (h : Γ.Has "lk_ro_expr_leaf_eq" lkRoExprLeafEqSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {x y lvlStk lvlCap maxSteps : Arg Val i64} {tx : Arg Val i32}
    {ex ey : RoExprVal} {wsL : List (BitVec 64)} {numX numY : BitVec 32}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hx : RoExpr m_ro x.val ex) (hy : RoExpr m_ro y.val ey) (hd : ex.data = ey.data)
    (hhX : RoExprHdr m_ro x.val tx.val numX ex.data)
    (hhY : RoExprHdr m_ro y.val tx.val numY ey.data)
    (hwsL : wsL.length = 2 * lvlCap.val.toNat) (hcap : 16 * lvlCap.val.toNat < 2 ^ 64)
    (hm : (Eq m_ro ⋆ (array64 lvlStk.val wsL ⋆ F)) m)
    (hk : ∀ (r : BitVec 32) (wsL' : List (BitVec 64)) (m' : Mem 64),
      wsL'.length = wsL.length → (r = 1#32 → ex = ey) → (r = 0#32 ∨ r = 1#32) →
      (Eq m_ro ⋆ (array64 lvlStk.val wsL' ⋆ F)) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "lk_ro_expr_leaf_eq" (as := [i64, i64, i32, i64, i64, i64]) (bs := [i32])
      (x, y, tx, lvlStk, lvlCap, maxSteps, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, ex, ey, wsL, F, hx, hy, hd, ⟨numX, hhX⟩, ⟨numY, hhY⟩, hwsL, hcap, by sep_ac hm,
    fun r wsL' m' hl hr h01 hm' => hk r wsL' m' hl hr h01 (by sep_ac hm')⟩

/-! ## 3. `lk_ro_expr_eq_wp` (All `12` Constructors, Zero `else if` Groups!) -/

theorem lk_ro_expr_eq_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGet8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec)
    (hNatEq : Γ.Has "lk_ro_nat_eq" lkRoNatEqSpec)
    (hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec)
    (hEData : Γ.Has "lk_ro_expr_data" lkRoExprDataSpec)
    (hLeaf : Γ.Has "lk_ro_expr_leaf_eq" lkRoExprLeafEqSpec) :
    ∀ xs m Q X, lkRoExprEqSpec xs m Q X → Func.wp Γ lk_ro_expr_eq.body xs m Q X := by
  dsimp [lk_ro_expr_eq]
  rintro ⟨a, b, wlPtr, ⟨⟩⟩ m Q X
    ⟨m_ro, ea, eb, pairsPtr, capPairs, maxSteps, ws, R, ha, hb, hNull, hNonNull⟩
  unfold Func.wp lk_ro_expr_eq_body
  by_cases hwl0 : wlPtr = 0#64
  · subst hwl0; obtain ⟨_, hQ0⟩ := hNull rfl
    by_cases hab : a = b
    · subst hab; have hEq := roExpr_det ha hb; sym => fsteps; tactic => exact fun _ => hEq
    · sym => fsteps; tactic => exact fun h => by cases h
  obtain ⟨hwsL, hcap16, hm, hQ⟩ := hNonNull hwl0
  by_cases hab : a = b
  · subst hab; have hEq := roExpr_det ha hb
    sym => fsteps; ftactic => exact hQ 1#32 ws m rfl (fun _ => hEq) (Or.inr rfl) hm
  unfold worklistMem at hm
  by_cases hp0 : pairsPtr = 0#64
  · subst hp0
    sym => fsteps; ftactic => exact hQ 0#32 ws m rfl (fun h => by cases h) (Or.inl rfl) hm
  by_cases hcapLt8 : capPairs.toNat < 8
  · have hult8 : capPairs.ult 8#64 = true := by unfold BitVec.ult; simpa using hcapLt8
    sym => fsteps; ftactic => exact hQ 0#32 ws m rfl (fun h => by cases h) (Or.inl rfl) hm
  have hult8 : capPairs.ult 8#64 = false := by unfold BitVec.ult; simp [hcapLt8]
  let exprCap := capPairs >>> (1 : BitVec 64)
  let lvlCap := capPairs - exprCap
  have hECapNat : exprCap.toNat = capPairs.toNat / 2 := by
    dsimp only [exprCap]
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
      show (1 : BitVec 64).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hLCapNat : lvlCap.toNat = capPairs.toNat - exprCap.toNat := by
    dsimp only [lvlCap]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  have hLCap16 : 16 * lvlCap.toNat < 2 ^ 64 := by omega
  have hECap16 : 16 * exprCap.toNat < 2 ^ 64 := by omega
  have hSplitK : 2 * exprCap.toNat ≤ ws.length := by omega
  let lvlStk := pairsPtr + 8 * (capPairs >>> (1 : BitVec 64) <<< (1 : BitVec 64))
  have hlvlAddr : lvlStk = pairsPtr + BitVec.ofNat 64 (8 * (2 * exprCap.toNat)) := by
    dsimp only [lvlStk]; rw [BitVec.mul_comm 8]; exact bv64_pair_addr0 (by omega)
  let wsE0 := ws.take (2 * exprCap.toNat)
  let wsL0 := ws.drop (2 * exprCap.toNat)
  have hwsE0L : wsE0.length = 2 * exprCap.toNat := List.length_take_of_le hSplitK
  have hwsL0L : wsL0.length = 2 * lvlCap.toNat := by simp [wsL0]; omega
  have hmSplit : (Eq m_ro ⋆ (array64 pairsPtr wsE0 ⋆ (array64 lvlStk wsL0 ⋆
      (cell64 wlPtr pairsPtr ⋆ cell64 (wlPtr + 8#64) capPairs ⋆
        cell64 (wlPtr + 16#64) maxSteps ⋆ R)))) m := by
    dsimp only [wsE0, wsL0]; rw [array64_split_at hSplitK, ← hlvlAddr] at hm; sep_ac hm
  let Fwl : Mem 64 → Prop :=
    cell64 wlPtr pairsPtr ⋆ cell64 (wlPtr + 8#64) capPairs ⋆ cell64 (wlPtr + 16#64) maxSteps ⋆ R
  have hFinish : ∀ (r : BitVec 32) (wsE' wsL' : List (BitVec 64)) (m' : Mem 64),
      wsE'.length = 2 * exprCap.toNat → wsL'.length = 2 * lvlCap.toNat →
      (r = 1#32 → ea = eb) → (r = 0#32 ∨ r = 1#32) →
      (Eq m_ro ⋆ (array64 pairsPtr wsE' ⋆ (array64 lvlStk wsL' ⋆ Fwl))) m' → Q (r, ()) m' := by
    intro r wsE' wsL' m' hEL hLL hSound h01 hm'
    refine hQ r (wsE' ++ wsL') m' (by simp [hEL, hLL]; omega) hSound h01 ?_
    unfold worklistMem; dsimp only [Fwl] at hm'; rw [array64_append, hEL, ← hlvlAddr]; sep_ac hm'
  clear hm hQ hNull hNonNull
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 pk1 hpk1 hpk1L hm1 m2 pk2 hpk2 hpk2L hm2
      let wsE1 := (wsE0.set 0 a).set 1 b
      have hm2' : (Eq m_ro ⋆ (array64 pairsPtr wsE1 ⋆ (array64 lvlStk wsL0 ⋆ Fwl))) m2 := by
        rw [hpk2, hpk1] at hm2; dsimp only [Fwl, wsE1]; sep_ac hm2
      let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (sp, steps, ()) m' =>
        sp.toNat ≤ exprCap.toNat ∧ steps.toNat ≤ maxSteps.toNat ∧
        ∃ wsE' wsL' : List (BitVec 64),
          wsE'.length = 2 * exprCap.toNat ∧ wsL'.length = 2 * lvlCap.toNat ∧
          (Eq m_ro ⋆ (array64 pairsPtr wsE' ⋆ (array64 lvlStk wsL' ⋆ Fwl))) m' ∧
          exprStackOk m_ro ea eb wsE' sp.toNat
      refine wp_loop_inv Inv (fun (_, steps, ()) _ => maxSteps.toNat - steps.toNat)
        (fun J hJ => ?_) (fun J (sp, steps, ()) m' hInv ih => ?_)
      · have h01 := ws_set_pair_get (ws := wsE0) (sp := 0) (x := a) (y := b) (by omega)
        refine hJ (1#64, 0#64, ()) m2
          ⟨by simp; omega, Nat.zero_le _, wsE1, wsL0, by rw [h01.1, hwsE0L],
            hwsL0L, hm2', ⟨by rw [h01.1, hwsE0L]; simp; omega, ?_, ?_⟩⟩
        · intro k hk; have hk0 : k = 0 := by simp at hk; omega
          subst k
          exact ⟨ea, eb, by simpa [wsE1, h01.2.1] using ha, by simpa [wsE1, h01.2.2.1] using hb⟩
        · intro hall; exact hall 0 (by simp) ea eb
            (by simpa [wsE1, h01.2.1] using ha) (by simpa [wsE1, h01.2.2.1] using hb)
      rcases hInv with ⟨hspLe, hstLe, wsE', wsL', hEL, hLL, hm', hOk⟩
      clear hm2' wsE1 hm2 hpk2L hpk2 pk2 m2 hm1 hpk1L hpk1 pk1 m1 hmSplit
        ha hb hab hp0 hcapLt8 hult8 wsE0 wsL0 hwsE0L hwsL0L hSplitK hwl0
      by_cases hsp0 : sp.toNat = 0
      · have hgtSp : (0#64 : BitVec 64).ult sp = false := by unfold BitVec.ult; simp [hsp0]
        have hEq : ea = eb := hOk.hsound (fun _ hk => absurd hk (by omega))
        sym =>
          fsteps
          tactic => exact hFinish 1#32 wsE' wsL' m' hEL hLL (fun _ => hEq) (Or.inr rfl) hm'
      have hspPos : 0 < sp.toNat := by omega
      have hgtSp : (0#64 : BitVec 64).ult sp = true := by unfold BitVec.ult; simpa using hspPos
      by_cases hstDone : maxSteps.toNat ≤ steps.toNat
      · have hgeSt : steps.ult maxSteps = false := by unfold BitVec.ult; simp [hstDone]
        sym =>
          fsteps
          tactic =>
            exact hFinish 0#32 wsE' wsL' m' hEL hLL (fun h => by cases h) (Or.inl rfl) hm'
      have hgeSt : steps.ult maxSteps = true := by unfold BitVec.ult; simp; omega
      have hstInc : (steps + 1).toNat = steps.toNat + 1 :=
        bv64_add_nat_toNat (n := 1) (by have := maxSteps.isLt; omega)
      have hstNextLe : (steps + 1).toNat ≤ maxSteps.toNat := by omega
      let sp1 := sp - 1#64
      have hsp1Nat : sp1.toNat = sp.toNat - 1 := by dsimp only [sp1]; bv_omega
      have hsp1Le : sp1.toNat ≤ exprCap.toNat := by omega
      have hsp1Add1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := bv64_sp1_add1 hspPos
      have hOk1 : exprStackOk m_ro ea eb wsE' (sp1.toNat + 1) := by
        rwa [show sp1.toNat + 1 = sp.toNat by omega]
      have hi0 := bv64_pair_idx0 (sp := sp1) (by omega)
      have hi1 := bv64_pair_idx1 (sp := sp1) (by omega)
      have hi0' := bv64_pair_idx0' (sp := sp1) (by omega)
      have hi1' := bv64_pair_idx1' (sp := sp1) (by omega)
      obtain ⟨ex, ey, hxE, hyE⟩ := hOk1.hvalid sp1.toNat (by omega)
      have hRet0 : Q (0#32, ()) m' :=
        hFinish 0#32 wsE' wsL' m' hEL hLL (fun h => by cases h) (Or.inl rfl) hm'
      sym =>
        fsteps_nogrp
        · tactic => omega
        · tactic =>
            have hxy' : wsE'[2 * sp1.toNat]'(by omega) = wsE'[2 * sp1.toNat + 1]'(by omega) := by
              simpa only [sp1, hi0, hi1] using hc
            exact ⟨hsp1Le, hstNextLe, wsE', wsL', hEL, hLL, hm',
              exprStackOk_pop_eq hOk1 hxE hyE (roExpr_det hxE (hxy' ▸ hyE))⟩
        ftactic =>
          simp only [show ((sp - 1#64) <<< 1 * 8#64).toNat / 8 = 2 * sp1.toNat from hi0',
            show (((sp - 1#64) <<< 1 + 1#64) * 8#64).toNat / 8 = 2 * sp1.toNat + 1 from hi1']
          obtain ⟨nx, htx11, hhdrX⟩ := roExpr_hdr_props hxE
          obtain ⟨ny, hty11, hhdrY⟩ := roExpr_hdr_props hyE
          have ⟨hdrx, hnex, hevx, htxEq, hnxObj, hcxH, hdxEq⟩ := hhdrX
          have ⟨hdry, hney, hevy, htyEq, hnyObj, hcyH, hdyEq⟩ := hhdrY
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hnex, hevx, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hney, hevy, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
        fsteps_nogrp
        ftactic => refine wp_call_ro_obj_tag_ptr hTag hnex hevx hcxH hm' ?_; rw [htxEq]
        fsteps_nogrp
        ftactic => refine wp_call_ro_obj_tag_ptr hTag hney hevy hcyH hm' ?_; rw [htyEq]
        ftactic => by_cases htxyNe : roExprTag ex ≠ roExprTag ey
        · fsteps; tactic => exact hRet0
        ftactic =>
          have htxy : roExprTag ex = roExprTag ey := Classical.not_not.mp htxyNe
          rw [htxy]
          have htxLe11 : (11#32 : BitVec 32).ult (roExprTag ey) = false := by
            unfold BitVec.ult; simp; omega
        fsteps_nogrp
        ftactic => refine wp_call_ro_expr_data hEData hhdrX hm' ?_
        fsteps_nogrp
        ftactic => refine wp_call_ro_expr_data hEData hhdrY hm' ?_
        ftactic => by_cases hdNe : ex.data ≠ ey.data
        · fsteps; tactic => exact hRet0
        ftactic =>
          have hdEq : ex.data = ey.data := Classical.not_not.mp hdNe; rw [hdEq]
          have hhdrX' : RoExprHdr m_ro (wsE'[2 * sp1.toNat]'(by omega)) (roExprTag ey) nx ex.data
            := htxy ▸ hhdrX
          clear hc hi0 hi1 hhdrX hdrx hdry hnex hevx htxEq hnxObj hcxH hdxEq
            hney hevy htyEq hnyObj hcyH hdyEq htx11 hty11 htxLe11 hgtSp hgeSt hOk htxyNe hdNe
        fsteps_nogrp
        ftactic =>
          by_cases hLeafCase : (roExprTag ey).toNat ≤ 4 ∨ roExprTag ey = 9#32
          · refine wp_join_group (fun _ mB => mB = m') (fun _ _ mB hmB => ?_) (fun _ _ => ?_)
            · subst mB
              sym =>
                ftactic =>
                  refine wp_call_ro_expr_leaf_eq hLeaf hxE hyE hdEq hhdrX' hhdrY hLL hLCap16
                    (F := array64 pairsPtr wsE' ⋆ Fwl) (by sep_ac hm') ?_
                  intro r wsL1 m1 hL1 hrEq hr01 hm1; rcases hr01 with rfl | rfl
                  · sym =>
                      fsteps
                      tactic =>
                        exact hFinish 0#32 wsE' wsL1 m1 hEL (hL1.trans hLL)
                          (fun h => by cases h) (Or.inl rfl) (by sep_ac hm1)
                  · sym =>
                      fsteps_nogrp
                      · tactic => omega
                      · tactic =>
                          exact ⟨hsp1Le, hstNextLe, wsE', wsL1, hEL, hL1.trans hLL, by sep_ac hm1,
                            exprStackOk_pop_eq hOk1 hxE hyE (hrEq rfl)⟩
            · rcases hLeafCase with hle4 | h9
              · have hle4' : (roExprTag ey).ule 4#32 = true := by unfold BitVec.ule; simp; omega
                have hle4'' : (4#32 : BitVec 32).ult (roExprTag ey) = false := by
                  unfold BitVec.ult; simp; omega
                sym => fsteps_nogrp; tactic => rfl
              · rw [h9]; sym => fsteps_nogrp; tactic => rfl
          have hne9 : roExprTag ey ≠ 9#32 := fun h => hLeafCase (Or.inr h)
          have hgt4Nat : 4 < (roExprTag ey).toNat := by omega
          have hNonLeaf := roExprTag_nonleaf_cases (fun h => hLeafCase (Or.inl h)) hne9
          have hspSub : (sp - 1).toNat = sp1.toNat := rfl
          have hspAdd1 : (sp - 1 + 1).toNat = sp1.toNat + 1 := hsp1Add1
          clear hLeafCase hhdrX' hhdrY nx ny
          refine wp_join_group (fun _ _ => False) (fun _ _ _ h => h.elim) (fun _ _ => ?_)
          dsimp only
          refine wp_cmp_ule_jnz (fun h => by simp at h; omega) (fun _ =>
            wp_cmp_eq_jnz (fun h => absurd h hne9) (fun _ => ?_))
          rcases hNonLeaf with ht5 | ht67 | ht8 | ht10 | ht11
          · obtain ⟨px0, px1, py0, py1, fx, fy, ax, ay, hxc0, hxc1, hyc0, hyc1,
              hxFn, hyFn, hxArg, hyArg, hstep⟩ := roExpr_app_match hxE hyE htxy hdEq ht5
            rw [ht5]
            refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
            refine wp_add_ugt_jnz (fun _ => hRet0) (fun hle2 => ?_)
            have ⟨hsp2Eq, hsp2Le⟩ := bv64_sp1_add2 hspPos hspLe hle2 hECap16
            have hsp2Nat : sp1.toNat + 2 ≤ exprCap.toNat := by dsimp only [sp1]; omega
            refine wp_push_pair hGet (by simpa using hxc0) (by simpa using hyc0) (by omega) hm' ?_
            intro m1 hm1; dsimp only
            refine wp_push_pair hGet (roCell64_off hxc1) (roCell64_off hyc1)
              (by simp only [List.length_set]; omega) hm1 ?_
            intro m2 hm2
            refine ih (sp - 1 + 1 + 1, steps + 1, ()) m2 (by dsimp only; omega)
              ⟨hsp2Le, hstNextLe, _, wsL', by simp [hEL], hLL, hm2, ?_⟩
            rw [hsp2Eq, hspAdd1, hspSub]
            exact exprStackOk_push2 hOk1 (by dsimp only [sp1] at hsp1Nat ⊢; omega)
              hxE hyE hxFn hyFn hxArg hyArg hstep
          · have hne5 : roExprTag ey ≠ 5#32 := by rcases ht67 with h | h <;> rw [h] <;> decide
            obtain ⟨px0, px1, px2, py0, py1, py2, bix, biy, nx, ny, tyx, tyy, bdx, bdy,
              hxc0, hxc1, hxc2, hxbi, hyc0, hyc1, hyc2, hybi, hxNm, hyNm, hxTy, hyTy,
              hxBd, hyBd, hstep⟩ := roExpr_lamForall_match hxE hyE htxy hdEq ht67
            refine wp_cmp_eq_jnz (fun h => absurd h hne5) (fun _ => ?_)
            refine wp_join_group (fun _ mB => mB = m') (fun _ _ mB hmB => ?_) (fun _ hJ => ?_)
            · subst mB
              refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off hxbi) hm' ?_
              refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off hybi) hm' ?_
              dsimp only
              refine wp_cmp_ne_jnz (fun _ => hRet0) (fun hbi32 => ?_)
              have hbi : bix = biy := by bv_omega
              refine wp_call_ro_ctor_get hGet (by simpa using hxc0) hm' ?_
              refine wp_call_ro_ctor_get hGet (by simpa using hyc0) hm' ?_
              refine wp_call_ro_name_eq hNameEq hxNm hyNm hm' ?_
              intro r hrEq _ hr01; dsimp only
              refine wp_cmp_eq_jnz (fun _ => hRet0) (fun hrNe => ?_)
              have hr1 : r = 1#32 := hr01.resolve_left hrNe
              refine wp_add_ugt_jnz (fun _ => hRet0) (fun hle2 => ?_)
              have ⟨hsp2Eq, hsp2Le⟩ := bv64_sp1_add2 hspPos hspLe hle2 hECap16
              have hsp2Nat : sp1.toNat + 2 ≤ exprCap.toNat := by dsimp only [sp1]; omega
              refine wp_push_pair hGet (roCell64_off hxc1) (roCell64_off hyc1) (by omega) hm' ?_
              intro m1 hm1; dsimp only
              refine wp_push_pair hGet (roCell64_off hxc2) (roCell64_off hyc2)
                (by simp only [List.length_set]; omega) hm1 ?_
              intro m2 hm2
              refine ih (sp - 1 + 1 + 1, steps + 1, ()) m2 (by dsimp only; omega)
                ⟨hsp2Le, hstNextLe, _, wsL', by simp [hEL], hLL, hm2, ?_⟩
              rw [hsp2Eq, hspAdd1, hspSub]
              exact exprStackOk_push2 hOk1 (by dsimp only [sp1] at hsp1Nat ⊢; omega)
                hxE hyE hxTy hyTy hxBd hyBd (hstep hbi (hrEq hr1))
            · rcases ht67 with h | h
              · rw [h]; exact wp_cmp_eq_jnz (fun _ => hJ () m' rfl) (fun hne => absurd rfl hne)
              · rw [h]; exact wp_cmp_eq_jnz (fun h => by cases h)
                  (fun _ => wp_cmp_eq_jnz (fun _ => hJ () m' rfl) (fun hne => absurd rfl hne))
          · obtain ⟨px0, px1, px2, px3, py0, py1, py2, py3, ndx, ndy, nx, ny, tyx, tyy,
              valx, valy, bdx, bdy, hxc0, hxc1, hxc2, hxc3, hxnd, hyc0, hyc1, hyc2, hyc3,
              hynd, hxNm, hyNm, hxTy, hyTy, hxVal, hyVal, hxBd, hyBd, hstep⟩ :=
              roExpr_letE_match hxE hyE htxy hdEq ht8
            rw [ht8]
            refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
            refine wp_join_group (fun _ _ => False) (fun _ _ _ h => h.elim) (fun _ _ =>
              wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
                wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)))
            refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
            refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off hxnd) hm' ?_
            refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off hynd) hm' ?_
            dsimp only
            refine wp_cmp_ne_jnz (fun _ => hRet0) (fun hnd32 => ?_)
            have hnd : ndx = ndy := by bv_omega
            refine wp_call_ro_ctor_get hGet (by simpa using hxc0) hm' ?_
            refine wp_call_ro_ctor_get hGet (by simpa using hyc0) hm' ?_
            refine wp_call_ro_name_eq hNameEq hxNm hyNm hm' ?_
            intro r hrEq _ hr01; dsimp only
            refine wp_cmp_eq_jnz (fun _ => hRet0) (fun hrNe => ?_)
            have hr1 : r = 1#32 := hr01.resolve_left hrNe
            refine wp_add_ugt_jnz (fun _ => hRet0) (fun hle3 => ?_)
            have ⟨hsp3Eq, hsp3Le⟩ := bv64_sp1_add3 hspPos hspLe hle3 hECap16
            have hsp3Nat : sp1.toNat + 3 ≤ exprCap.toNat := by dsimp only [sp1]; omega
            have hspAdd2 : (sp - 1 + 1 + 1).toNat = sp1.toNat + 2 :=
              (bv64_add_nat_toNat (n := 1) (by omega)).trans (by omega)
            refine wp_push_pair hGet (roCell64_off hxc1) (roCell64_off hyc1) (by omega) hm' ?_
            intro m1 hm1; dsimp only
            refine wp_push_pair hGet (roCell64_off hxc2) (roCell64_off hyc2)
              (by simp only [List.length_set]; omega) hm1 ?_
            intro m2 hm2; dsimp only
            refine wp_push_pair hGet (roCell64_off hxc3) (roCell64_off hyc3)
              (by simp only [List.length_set]; omega) hm2 ?_
            intro m3 hm3
            refine ih (sp - 1 + 1 + 1 + 1, steps + 1, ()) m3 (by dsimp only; omega)
              ⟨hsp3Le, hstNextLe, _, wsL', by simp [hEL], hLL, hm3, ?_⟩
            rw [hsp3Eq, hspAdd2, hspAdd1, hspSub]
            exact exprStackOk_push3 hOk1 (by dsimp only [sp1] at hsp1Nat ⊢; omega)
              hxE hyE hxTy hyTy hxVal hyVal hxBd hyBd (hstep hnd (hrEq hr1))
          · obtain ⟨px1, py1, inx, iny, hxc1, hyc1, hxIn, hyIn, hstep⟩ :=
              roExpr_mdata_match hxE hyE htxy hdEq ht10
            rw [ht10]
            refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
            refine wp_join_group (fun _ _ => False) (fun _ _ _ h => h.elim) (fun _ _ =>
              wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
                wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)))
            refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
            refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
            refine wp_add_ugt_jnz (fun _ => hRet0) (fun hle1 => ?_)
            refine wp_push_pair hGet (roCell64_off hxc1) (roCell64_off hyc1) (by omega) hm' ?_
            intro m1 hm1
            refine ih (sp - 1 + 1, steps + 1, ()) m1 (by dsimp only; omega)
              ⟨hle1, hstNextLe, _, wsL', by simp [hEL], hLL, hm1, ?_⟩
            rw [hspAdd1, hspSub]
            exact exprStackOk_push1 hOk1 hxE hyE hxIn hyIn hstep
          · obtain ⟨px0, px1, px2, py0, py1, py2, tnx, tny, ix, iy, stx, sty,
              hxc0, hxc1, hxc2, hyc0, hyc1, hyc2, hxNm, hyNm, hxN, hyN, hxSt, hySt, hstep⟩ :=
              roExpr_proj_match hxE hyE htxy hdEq ht11
            rw [ht11]
            refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
            refine wp_join_group (fun _ _ => False) (fun _ _ _ h => h.elim) (fun _ _ =>
              wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
                wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)))
            refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
            refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
            refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
            refine wp_call_ro_ctor_get hGet (by simpa using hxc0) hm' ?_
            refine wp_call_ro_ctor_get hGet (by simpa using hyc0) hm' ?_
            refine wp_call_ro_name_eq hNameEq hxNm hyNm hm' ?_
            intro r hrEq _ hr01; dsimp only
            refine wp_cmp_eq_jnz (fun _ => hRet0) (fun hrNe => ?_)
            have hr1 : r = 1#32 := hr01.resolve_left hrNe
            refine wp_call_ro_ctor_get hGet (roCell64_off hxc1) hm' ?_
            refine wp_call_ro_ctor_get hGet (roCell64_off hyc1) hm' ?_
            refine wp_call_ro_nat_eq hNatEq hxN hyN hm' ?_
            dsimp only
            refine wp_cmp_eq_jnz (fun _ => hRet0) (fun hixNe => ?_)
            have hix : ix = iy := by
              by_cases h : ix = iy
              · exact h
              · simp [beq_false_of_ne h] at hixNe
            refine wp_add_ugt_jnz (fun _ => hRet0) (fun hle1 => ?_)
            refine wp_push_pair hGet (roCell64_off hxc2) (roCell64_off hyc2) (by omega) hm' ?_
            intro m1 hm1
            refine ih (sp - 1 + 1, steps + 1, ()) m1 (by dsimp only; omega)
              ⟨hle1, hstNextLe, _, wsL', by simp [hEL], hLL, hm1, ?_⟩
            rw [hspAdd1, hspSub]
            exact exprStackOk_push1 hOk1 hxE hyE hxSt hySt (hstep (hrEq hr1) hix)

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvExpr
