/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeMData
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Proof-Gate Core Total Safety — Unconditional `< 2^31` `lk_expr_eq_core` & `lk_expr_equal`
(`SingleFile/UnivProofGateCoreSafeCore`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, `0` open structures) full
`< 2^31` total-safety WPs and `sfCanonΓL1 lkSfRtLiveMod ro` lifters (`0` mocks, `0`
`Env.override`) for `lk_expr_eq_core` and `lk_expr_equal` across ALL 12 `LkExpr` constructors.
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeCore

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.HashMap Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsMpzBridge Runtime.ProofsContainers Runtime.ProofsContainers2
open Runtime.ProofsHashMap
open Core.Name Core.Level Core.Expr Core.ExprEq Core.Abstract Core.Spec Core.ProofsTwoZone
open Core.ProofsData Core.ProofsNameLevel Core.ProofsNameLevelCtors
open Core.ProofsCoreAlgCommon Core.ProofsCoreAlgLevel Core.ProofsCoreAlgLevel2
open Core.ProofsCoreAlgPset Core.ProofsCoreAlgExprEq Core.ProofsCoreAlgExprEq2Base
open Core.ProofsCoreAlgExprEq2
open Env.Spec Env.ProofsUpstreamBase Env.Std3CleanCacheWp
open Kernel FullWpCanon FullWpEmbed FullWpBadHdr FullWpL1Env FullWpL1Env2 FullWpL1Check
open UnivArenaDriverWpBase UnivArenaDriverWpModeV
open UnivLeafQuotSafeBase UnivLeafQuotSafeEqv
open UnivProofGateCoreSafeBase UnivProofGateCoreSafeExprEq UnivProofGateCoreSafeMData
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivProofGateCoreSafeCore leaked arch imports: {arch.toList}"

/-! ## 1. Public `< 2^31` Total-Safety Specifications & Monotonicity -/

public section

/-- Full `< 2^31` total-safety spec for `lk_expr_eq_core` across ALL 12 `LkExpr` constructors
(arbitrary `compare_bi`, arbitrary `LkMData`, arbitrary `LkLevel` incl. `max`/`imax`). -/
@[expose] def lkExprEqCoreRoSafeSpec : Spec [i64, i64, i64, i64, i32] [i32] :=
  fun (rt, _pool, a, b, _compare_bi, ()) m Q _ =>
    ∃ (ea eb : LkExpr) (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧ UpExprAt mR a ea ∧ UpExprAt mR b eb ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' → Q (res, ()) m'

/-- Full `< 2^31` total-safety spec for `lk_expr_equal` across ALL 12 `LkExpr` constructors
(arbitrary `LkMData`, arbitrary `LkLevel` incl. `max`/`imax`, OOM-safe, `XPost := False`). -/
@[expose] def lkExprEqualRoSafeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (ea eb : LkExpr) (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧ UpExprAt mR a ea ∧ UpExprAt mR b eb ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' → Q (res, ()) m'

/-- `ScSpecMono` monotonicity for `lkExprEqualRoSafeSpec`. -/
theorem lkExprEqualRoSafeSpec_mono : ScSpecMono lkExprEqualRoSafeSpec := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ea, eb, regs, live, mR, hm, ha, hb, hQ⟩ hi
  exact ⟨ea, eb, regs, live, mR, hm, ha, hb,
    fun res regs' m' hg hm' => hi _ _ (hQ res regs' m' hg hm')⟩

end

/-! ## 2. Local Tactic Shorthands, `UpExprAt` Call-Lift Helpers & IR Abbreviations -/

local macro "wp_cmp" : tactic =>
  `(tactic| rw [wp] <;> dsimp only [Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits, vals, Arg.val] <;>
    rw [wp] <;> dsimp only [vals, Arg.val])

local macro "wp_ld3" : tactic =>
  `(tactic| rw [wp] <;> dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val] <;>
    rw [wp] <;> dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val] <;>
    rw [wp] <;> dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val] <;>
    rw [wp] <;> dsimp only [vals, Arg.val])

local macro "skip_tag" : tactic =>
  `(tactic| wp_cmp <;> refine eq2_cmp_f rfl ?_)

private abbrev cGet (p : BitVec 64) (i : BitVec 32) (k : Tup Val [i64] → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var p, Arg.imm i, ()) k

private abbrev cCall1 (fn : Sym) (a : BitVec 64) (k : Tup Val [i32] → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .call (as := [i64]) (bs := [i32]) fn (Arg.var a, ()) k

private abbrev cCall3 (fn : Sym) (a b c : BitVec 64) (k : Tup Val [i32] → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .call (as := [i64, i64, i64]) (bs := [i32]) fn (Arg.var a, Arg.var b, Arg.var c, ()) k

private abbrev cCall4 (fn : Sym) (a b c d : BitVec 64) (k : Tup Val [i32] → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .call (as := [i64, i64, i64, i64]) (bs := [i32]) fn
    (Arg.var a, Arg.var b, Arg.var c, Arg.var d, ()) k

private abbrev j7 (J : Cont [i64, i64, i64, i64, i64, i32, i32]) (a b c d e : BitVec 64)
    (r dn : Arg Val i32) : Expr Val Cont [i32] :=
  .jump J (Arg.var a, Arg.var b, Arg.var c, Arg.var d, Arg.var e, r, dn, ())

private theorem upExpr_wpHash {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : Mem 64 → Prop} {mR m' : Mem 64} {e : LkExpr} {p : BitVec 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hHash : Γ.Has "lk_expr_hash" lkExprHashSpec) (hF : (F ⋆ Eq mR) m')
    (he : UpExprAt mR p e) (hk : wp Γ Q X (k (lkDataHash e.data, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_expr_hash" (Arg.var p, ()) k) m' := by
  apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkExprHashSpec, lkExprDataSpec]
  have hEx : ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) e.data ⋆ R) mR := by
    cases e with
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
      rcases he with ⟨hdr, _, R, _, _, hoth, hm, _⟩
      have ho : p + 8#64 + ((1#8 : BitVec 8).setWidth 64 <<< 3) = p + 16#64 := by bv_omega
      exact ⟨hdr, _, by rw [hoth, ho]; fperm hm⟩
    | const _ _ | app _ _ | mdata _ _ =>
      rcases he with ⟨hdr, _, _, R, _, _, hoth, hm, _, _⟩
      have ho : p + 8#64 + ((2#8 : BitVec 8).setWidth 64 <<< 3) = p + 24#64 := by bv_omega
      exact ⟨hdr, _, by rw [hoth, ho]; fperm hm⟩
    | lam _ _ _ _ | forallE _ _ _ _ =>
      rcases he with ⟨hdr, _, _, _, R, _, _, hoth, hm, _, _, _⟩
      have ho : p + 8#64 + ((3#8 : BitVec 8).setWidth 64 <<< 3) = p + 32#64 := by bv_omega
      exact ⟨hdr, _, by rw [hoth, ho]; fperm hm⟩
    | proj _ _ _ =>
      rcases he with ⟨hdr, _, _, _, R, _, _, hoth, hm, _, _, _⟩
      have ho : p + 8#64 + ((3#8 : BitVec 8).setWidth 64 <<< 3) = p + 32#64 := by bv_omega
      exact ⟨hdr, _, by rw [hoth, ho]; fperm hm⟩
    | letE _ _ _ _ _ =>
      rcases he with ⟨hdr, _, _, _, _, R, _, _, hoth, hm, _, _, _, _⟩
      have ho : p + 8#64 + ((4#8 : BitVec 8).setWidth 64 <<< 3) = p + 40#64 := by bv_omega
      exact ⟨hdr, _, by rw [hoth, ho]; fperm hm⟩
  obtain ⟨hdr, R, hm⟩ := hEx
  have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆
      cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) e.data) ⋆ R) mR := by fperm hm
  have hm2 := sep_eq_lift hm1 hF
  exact ⟨hdr, e.data, R ⋆ F, by fperm hm2, hk⟩

private theorem upExpr_hdr {mR : Mem 64} {e : LkExpr} {p : BitVec 64} (he : UpExprAt mR p e) :
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      isTaggedScalar p = false ∧ hdr.tag.setWidth 32 = lkExprTag e ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) mR := by
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨hdr, _, R, hns, ht, _, hm, _⟩
    exact ⟨hdr, _, hns, by rw [ht]; rfl, by fperm hm⟩
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨hdr, _, _, R, hns, ht, _, hm, _, _⟩
    exact ⟨hdr, _, hns, by rw [ht]; rfl, by fperm hm⟩
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨hdr, _, _, _, R, hns, ht, _, hm, _, _, _⟩
    exact ⟨hdr, _, hns, by rw [ht]; rfl, by fperm hm⟩
  | letE _ _ _ _ _ =>
    rcases he with ⟨hdr, _, _, _, _, R, hns, ht, _, hm, _, _, _, _⟩
    exact ⟨hdr, _, hns, by rw [ht]; rfl, by fperm hm⟩

private theorem upExpr_wpTag {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : Mem 64 → Prop} {mR m' : Mem 64} {e : LkExpr} {p : BitVec 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hF : (F ⋆ Eq mR) m')
    (he : UpExprAt mR p e) (hk : wp Γ Q X (k (lkExprTag e, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var p, ()) k) m' := by
  obtain ⟨hdr, R, hns, ht, hm⟩ := upExpr_hdr he
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
  rw [ite_eq_right (by simp [hns])]; refine ⟨hdr, R ⋆ F, sep_eq_lift hm hF, ?_⟩; rw [ht]; exact hk

private theorem upExpr_wpIsExcl {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : Mem 64 → Prop} {mR m' : Mem 64} {e : LkExpr} {p : BitVec 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec) (hF : (F ⋆ Eq mR) m')
    (he : UpExprAt mR p e)
    (hk : ∀ b : BitVec 32, (b = 0#32 ∨ b = 1#32) → wp Γ Q X (k (b, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_is_exclusive" (Arg.var p, ()) k) m' := by
  obtain ⟨hdr, R, hns, _, hm⟩ := upExpr_hdr he
  apply wp_call_of_spec; apply hExcl; dsimp only [vals, Arg.val, lkIsExclusiveSpec]
  by_cases hp0 : p = 0#64
  · rw [ite_eq_left (Or.inl hp0)]; exact hk 0#32 (Or.inl rfl)
  · rw [ite_eq_right (by simp [hp0, hns])]
    refine ⟨hdr, R ⋆ F, sep_eq_lift hm hF, ?_⟩
    by_cases hexc : lkRcIsExcl hdr.rc
    · rw [ite_eq_left hexc]; exact hk 1#32 (Or.inr rfl)
    · rw [ite_eq_right hexc]; exact hk 0#32 (Or.inl rfl)

private theorem upExpr_wpNatBeq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : Mem 64 → Prop} {mR m' : Mem 64} {pool pa pb : BitVec 64} {na nb : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hNatBeq : Γ.Has "lk_nat_beq" Env.ProofsUpstreamBase.lkNatBeqRoSpec) (hF : (F ⋆ Eq mR) m')
    (ha : UpNatAt mR pa na) (hb : UpNatAt mR pb nb)
    (hk : ∀ r : BitVec 64, wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_nat_beq"
      (Arg.var pool, Arg.var pa, Arg.var pb, ()) k) m' := by
  apply wp_call_of_spec; apply hNatBeq
  dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNatBeqRoSpec]
  by_cases hp : pa = pb
  · rw [ite_eq_left hp]; exact hk 1#64
  · rw [ite_eq_right hp]
    exact ⟨na, nb, upNatAt_lift_m_pg hF ha, upNatAt_lift_m_pg hF hb, hk _⟩

private theorem upExpr_wpNEq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : Mem 64 → Prop} {mR m' : Mem 64} {pool pa pb : BitVec 64} {na nb : LkName}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec) (hF : (F ⋆ Eq mR) m')
    (ha : UpNameAt mR pa na) (hb : UpNameAt mR pb nb)
    (hk : ∀ r : BitVec 32, wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i32]) "lk_name_eq"
      (Arg.var pool, Arg.var pa, Arg.var pb, ()) k) m' := by
  apply wp_call_of_spec; apply hNEq; dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNameEqSpec]
  exact ⟨na, nb, upNameAt_lift_m_pg hF ha, upNameAt_lift_m_pg hF hb, hk _⟩

private theorem upExpr_wpLitEq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : Mem 64 → Prop} {mR m' : Mem 64} {pool pa pb : BitVec 64} {la lb : LkLiteral}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hLitEq : Γ.Has "lk_lit_eq" lkLitEqRoSafeSpec) (hF : (F ⋆ Eq mR) m')
    (ha : UpLitAt mR pa la) (hb : UpLitAt mR pb lb)
    (hk : ∀ r : BitVec 32, wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i32]) "lk_lit_eq"
      (Arg.var pool, Arg.var pa, Arg.var pb, ()) k) m' := by
  apply wp_call_of_spec; apply hLitEq; dsimp only [vals, Arg.val, lkLitEqRoSafeSpec]
  exact ⟨la, lb, upLitAt_lift_m_pg hF ha, upLitAt_lift_m_pg hF hb, hk⟩

private theorem upLevelFull_lift_m {F : Mem 64 → Prop} {mR m : Mem 64} (hF : (F ⋆ Eq mR) m) :
    ∀ {q : BitVec 64} {u : LkLevel}, UpLevelAtFull mR q u → UpLevelAtFull m q u
  | _, .zero, h => h
  | q, .succ u, ⟨hdr, up, R, hns, ht, ho, hmU, hu⟩ =>
    ⟨hdr, up, R ⋆ F, hns, ht, ho, by
      have h1 : ((LeanObjHdr.bytesRep.atPtr q hdr ⋆ cell64 (q + 8#64) up ⋆
          cell64 (q + 16#64) (LkLevel.succ u).data) ⋆ R) mR := by fperm hmU
      have h2 := sep_eq_lift h1 hF; fperm h2, upLevelFull_lift_m hF hu⟩
  | q, .max u v, ⟨hdr, up, vp, R, hns, ht, ho, hmU, hu, hv⟩ =>
    ⟨hdr, up, vp, R ⋆ F, hns, ht, ho, by
      have h1 : ((LeanObjHdr.bytesRep.atPtr q hdr ⋆ cell64 (q + 8#64) up ⋆
          cell64 (q + 16#64) vp ⋆ cell64 (q + 24#64) (LkLevel.max u v).data) ⋆ R) mR := by
        fperm hmU
      have h2 := sep_eq_lift h1 hF; fperm h2,
      upLevelFull_lift_m hF hu, upLevelFull_lift_m hF hv⟩
  | q, .imax u v, ⟨hdr, up, vp, R, hns, ht, ho, hmU, hu, hv⟩ =>
    ⟨hdr, up, vp, R ⋆ F, hns, ht, ho, by
      have h1 : ((LeanObjHdr.bytesRep.atPtr q hdr ⋆ cell64 (q + 8#64) up ⋆
          cell64 (q + 16#64) vp ⋆ cell64 (q + 24#64) (LkLevel.imax u v).data) ⋆ R) mR := by
        fperm hmU
      have h2 := sep_eq_lift h1 hF; fperm h2,
      upLevelFull_lift_m hF hu, upLevelFull_lift_m hF hv⟩
  | q, .param n, ⟨hdr, np, R, hns, ht, ho, hmU, hn⟩ =>
    ⟨hdr, np, R ⋆ F, hns, ht, ho, by
      have h1 : ((LeanObjHdr.bytesRep.atPtr q hdr ⋆ cell64 (q + 8#64) np ⋆
          cell64 (q + 16#64) (LkLevel.param n).data) ⋆ R) mR := by fperm hmU
      have h2 := sep_eq_lift h1 hF; fperm h2, upNameAt_lift_m_pg hF hn⟩
  | q, .mvar n, ⟨hdr, np, R, hns, ht, ho, hmU, hn⟩ =>
    ⟨hdr, np, R ⋆ F, hns, ht, ho, by
      have h1 : ((LeanObjHdr.bytesRep.atPtr q hdr ⋆ cell64 (q + 8#64) np ⋆
          cell64 (q + 16#64) (LkLevel.mvar n).data) ⋆ R) mR := by fperm hmU
      have h2 := sep_eq_lift h1 hF; fperm h2, upNameAt_lift_m_pg hF hn⟩

private theorem upExpr_wpLevelEq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt pool pa pb : BitVec 64} {la lb : LkLevel} {regs : List RegionEntry} {live : AllocMap}
    {F : Mem 64 → Prop} {mR m : Mem 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hLevEq : Γ.Has "lk_level_eq" lkLevelEqRoSafeSpec)
    (hm : (MultiHeapInv rt regs live ⋆ F ⋆ Eq mR) m)
    (ha : UpLevelAtFull mR pa la) (hb : UpLevelAtFull mR pb lb)
    (hk : ∀ r regs' m', SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' live ⋆ F ⋆ Eq mR) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_level_eq"
      (Arg.var rt, Arg.var pool, Arg.var pa, Arg.var pb, ()) k) m := by
  obtain ⟨m1, m2, hu, hd, hMH, hFEq⟩ := sep_iff.mp
    (by fperm hm : (MultiHeapInv rt regs live ⋆ (F ⋆ Eq mR)) m)
  obtain ⟨mF, mR', hu2, hd2, hF, hEq⟩ := sep_iff.mp hFEq; subst hEq
  have hm' : (MultiHeapInv rt regs live ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hd, hMH, rfl⟩
  have hSub : (F ⋆ Eq mR) m2 := sep_iff.mpr ⟨mF, mR, hu2, hd2, hF, rfl⟩
  apply wp_call_of_spec; apply hLevEq; dsimp only [vals, Arg.val, lkLevelEqRoSafeSpec]
  refine ⟨la, lb, regs, live, m2, hm', upLevelFull_lift_m hSub ha, upLevelFull_lift_m hSub hb,
    fun r regs' m' hg hm1 => ?_⟩
  exact hk r regs' m' hg (by
    have h1 : (MultiHeapInv rt regs' live ⋆ (F ⋆ Eq mR)) m' :=
      sep_mono_r (fun _ h => h ▸ hSub) hm1
    fperm h1)

private theorem upExpr_wpLevelListEq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt pool pa pb : BitVec 64} {la lb : List LkLevel} {regs : List RegionEntry} {live : AllocMap}
    {F : Mem 64 → Prop} {mR m : Mem 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hLLEq : Γ.Has "lk_level_list_eq" lkLevelListEqRoSafeSpec)
    (hm : (MultiHeapInv rt regs live ⋆ F ⋆ Eq mR) m)
    (ha : UpLevelListAtFull mR pa la) (hb : UpLevelListAtFull mR pb lb)
    (hk : ∀ r regs' m', SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' live ⋆ F ⋆ Eq mR) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_level_list_eq"
      (Arg.var rt, Arg.var pool, Arg.var pa, Arg.var pb, ()) k) m := by
  obtain ⟨m1, m2, hu, hd, hMH, hFEq⟩ := sep_iff.mp
    (by fperm hm : (MultiHeapInv rt regs live ⋆ (F ⋆ Eq mR)) m)
  obtain ⟨mF, mR', hu2, hd2, hF, hEq⟩ := sep_iff.mp hFEq; subst hEq
  have hm' : (MultiHeapInv rt regs live ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hd, hMH, rfl⟩
  have hSub : (F ⋆ Eq mR) m2 := sep_iff.mpr ⟨mF, mR, hu2, hd2, hF, rfl⟩
  have liftLL : ∀ {q us}, UpLevelListAtFull mR q us → UpLevelListAtFull m2 q us := by
    intro q us; induction us generalizing q with
    | nil => intro h; exact h
    | cons _ _ ih =>
      rintro ⟨hdr, hp, tp, R, hns, hmU, hu, hus⟩
      exact ⟨hdr, hp, tp, R ⋆ F, hns, by
        have h1 : ((LeanObjHdr.bytesRep.atPtr q hdr ⋆ cell64 (q + 8#64) hp ⋆
            cell64 (q + 16#64) tp) ⋆ R) mR := by fperm hmU
        have h2 := sep_eq_lift h1 hSub; fperm h2, upLevelFull_lift_m hSub hu, ih hus⟩
  apply wp_call_of_spec; apply hLLEq; dsimp only [vals, Arg.val, lkLevelListEqRoSafeSpec]
  refine ⟨la, lb, regs, live, m2, hm', liftLL ha, liftLL hb, fun r regs' m' hg hm1 => ?_⟩
  exact hk r regs' m' hg (by
    have h1 : (MultiHeapInv rt regs' live ⋆ (F ⋆ Eq mR)) m' :=
      sep_mono_r (fun _ h => h ▸ hSub) hm1
    fperm h1)

private theorem upSyntax_lift_m {F : Mem 64 → Prop} {mR m : Mem 64} (hF : (F ⋆ Eq mR) m) :
    ∀ {p : BitVec 64} {s : LkSyntax}, UpSyntaxAt mR p s → UpSyntaxAt m p s
  | _, .missing, h => h
  | p, .node _ _ _, ⟨hdr, ip, kp, ap, elems, R, Rarr, hns, ht, hm, hk, hlen, harr, hlist⟩ =>
    ⟨hdr, ip, kp, ap, elems, R ⋆ F, Rarr ⋆ F, hns, ht,
      by have h1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) ip ⋆
           cell64 (p + 16#64) kp ⋆ cell64 (p + 24#64) ap) ⋆ R) mR := by fperm hm
         have h2 := sep_eq_lift h1 hF; fperm h2,
      upNameAt_lift_m_pg hF hk, hlen,
      by have h1 : ((cell64 (ap + 8#64) (BitVec.ofNat 64 elems.length) ⋆
           array64 (ap + 24#64) elems) ⋆ Rarr) mR := by fperm harr
         have h2 := sep_eq_lift h1 hF; fperm h2,
      upSyntaxList_lift_m hF hlist⟩
  | p, .atom _ _, ⟨hdr, ip, vp, R, hns, ht, hm, hs⟩ =>
    ⟨hdr, ip, vp, R ⋆ F, hns, ht,
      by have h1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) ip ⋆
           cell64 (p + 16#64) vp) ⋆ R) mR := by fperm hm
         have h2 := sep_eq_lift h1 hF; fperm h2,
      lkStringMemAt_lift_m_pg hF hs⟩
  | p, .ident _ _ _ _, ⟨hdr, ip, rp, vp, pp, R, hns, ht, hm, hr, hv, hp⟩ =>
    ⟨hdr, ip, rp, vp, pp, R ⋆ F, hns, ht,
      by have h1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) ip ⋆
           cell64 (p + 16#64) rp ⋆ cell64 (p + 24#64) vp ⋆ cell64 (p + 32#64) pp) ⋆ R) mR := by
           fperm hm
         have h2 := sep_eq_lift h1 hF; fperm h2,
      upSubstringRawAt_lift_m_pg hF hr, upNameAt_lift_m_pg hF hv,
      lkListMemAt_lift_m_pg hF (fun _ _ => upPreresolvedAt_lift_m_pg hF) hp⟩
where
  upSyntaxList_lift_m {F : Mem 64 → Prop} {mR m : Mem 64} (hF : (F ⋆ Eq mR) m) :
      ∀ {ps : List (BitVec 64)} {ss : List LkSyntax},
        UpSyntaxListAt mR ps ss → UpSyntaxListAt m ps ss
    | [], [], _ => trivial
    | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨upSyntax_lift_m hF h, upSyntaxList_lift_m hF hs⟩

private theorem upDataValue_lift_m {F : Mem 64 → Prop} {mR m : Mem 64} (hF : (F ⋆ Eq mR) m) :
    ∀ {p : BitVec 64} {dv : LkDataValue}, UpDataValueAt mR p dv → UpDataValueAt m p dv
  | p, .ofString _, ⟨hdr, sp, R, hns, ht, hm, hs⟩ =>
    ⟨hdr, sp, R ⋆ F, hns, ht, by
      have h1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) sp) ⋆ R) mR := by fperm hm
      have h2 := sep_eq_lift h1 hF; fperm h2, lkStringMemAt_lift_m_pg hF hs⟩
  | p, .ofBool b, ⟨hdr, R, hns, ht, hm⟩ =>
    ⟨hdr, R ⋆ F, hns, ht, by
      have h1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell (t := i8) (p + 8#64) (if b then 1#8 else 0#8)) ⋆ R) mR := by fperm hm
      have h2 := sep_eq_lift h1 hF; fperm h2⟩
  | p, .ofName _, ⟨hdr, np, R, hns, ht, hm, hn⟩ =>
    ⟨hdr, np, R ⋆ F, hns, ht, by
      have h1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np) ⋆ R) mR := by fperm hm
      have h2 := sep_eq_lift h1 hF; fperm h2, upNameAt_lift_m_pg hF hn⟩
  | p, .ofNat _, ⟨hdr, np, R, hns, ht, hm, hn⟩ =>
    ⟨hdr, np, R ⋆ F, hns, ht, by
      have h1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np) ⋆ R) mR := by fperm hm
      have h2 := sep_eq_lift h1 hF; fperm h2, upNatAt_lift_m_pg hF hn⟩
  | p, .ofInt _, ⟨hdr, ip, R, hns, ht, hm, hi⟩ =>
    ⟨hdr, ip, R ⋆ F, hns, ht, by
      have h1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) ip) ⋆ R) mR := by fperm hm
      have h2 := sep_eq_lift h1 hF; fperm h2, upIntAt_lift_m_pg hF hi⟩
  | p, .ofSyntax _, ⟨hdr, sp, R, hns, ht, hm, hs⟩ =>
    ⟨hdr, sp, R ⋆ F, hns, ht, by
      have h1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) sp) ⋆ R) mR := by fperm hm
      have h2 := sep_eq_lift h1 hF; fperm h2, upSyntax_lift_m hF hs⟩

private theorem upExpr_wpMDataEq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt pool pa pb : BitVec 64} {mda mdb : LkMData} {regs : List RegionEntry} {live : AllocMap}
    {F : Mem 64 → Prop} {mR m : Mem 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hMdEq : Γ.Has "lk_mdata_eq" lkMDataEqRoSafeSpec)
    (hm : (MultiHeapInv rt regs live ⋆ F ⋆ Eq mR) m)
    (ha : UpMDataAt mR pa mda) (hb : UpMDataAt mR pb mdb)
    (hk : ∀ r regs' m', SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' live ⋆ F ⋆ Eq mR) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_mdata_eq"
      (Arg.var rt, Arg.var pool, Arg.var pa, Arg.var pb, ()) k) m := by
  obtain ⟨m1, m2, hu, hd, hMH, hFEq⟩ := sep_iff.mp
    (by fperm hm : (MultiHeapInv rt regs live ⋆ (F ⋆ Eq mR)) m)
  obtain ⟨mF, mR', hu2, hd2, hF, hEq⟩ := sep_iff.mp hFEq; subst hEq
  have hm' : (MultiHeapInv rt regs live ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hd, hMH, rfl⟩
  have hSub : (F ⋆ Eq mR) m2 := sep_iff.mpr ⟨mF, mR, hu2, hd2, hF, rfl⟩
  have liftMd : ∀ {q md}, UpMDataAt mR q md → UpMDataAt m2 q md := fun h =>
    lkListMemAt_lift_m_pg hSub (fun q' _ ⟨hdr, kp, vp, R, hns, hmq, hkn, hdv⟩ =>
      ⟨hdr, kp, vp, R ⋆ F, hns, by
        have h1 : ((LeanObjHdr.bytesRep.atPtr q' hdr ⋆ cell64 (q' + 8#64) kp ⋆
            cell64 (q' + 16#64) vp) ⋆ R) mR := by fperm hmq
        have h2 := sep_eq_lift h1 hSub; fperm h2,
       upNameAt_lift_m_pg hSub hkn, upDataValue_lift_m hSub hdv⟩) h
  apply wp_call_of_spec; apply hMdEq; dsimp only [vals, Arg.val, lkMDataEqRoSafeSpec]
  refine ⟨mda, mdb, regs, live, m2, hm', liftMd ha, liftMd hb, fun r regs' m' hg hm1 => ?_⟩
  exact hk r regs' m' hg (by
    have h1 : (MultiHeapInv rt regs' live ⋆ (F ⋆ Eq mR)) m' :=
      sep_mono_r (fun _ h => h ▸ hSub) hm1
    fperm h1)

private abbrev EqStackRoMem (mR : Mem 64) (st : List LkEqItem) : Prop :=
  ∀ x ∈ st, match x with
    | .pair pa pb ea eb | .mark pa pb ea eb => UpExprAt mR pa ea ∧ UpExprAt mR pb eb

private theorem eqStackRoMem_push {mR : Mem 64} {ca cb : BitVec 64} {ea eb : LkExpr}
    {st cs : List LkEqItem} {addMark : Bool}
    (hSt : EqStackRoMem mR st) (ha : UpExprAt mR ca ea) (hb : UpExprAt mR cb eb)
    (hCs : EqStackRoMem mR cs) :
    EqStackRoMem mR (st ++ (if addMark then [.mark ca cb ea eb] else []) ++ cs) := by
  intro x hx
  rcases List.mem_append.mp hx with hx1 | hx2
  · rcases List.mem_append.mp hx1 with h1 | h2
    · exact hSt x h1
    · cases addMark <;> simp at h2; subst h2; exact ⟨ha, hb⟩
  · exact hCs x hx2

private abbrev EqBrkRoInv (regs0 : List RegionEntry) (live0 : AllocMap) (psRaw : BitVec 64)
    (psCap : Nat) (stk : BitVec 64) (regs : List RegionEntry) (stkCap : Nat)
    (pb : EqPsetBuf psRaw psCap) (bs : List UInt8) : Prop :=
  SameRegionsGeom regs0 regs ∧ stk ≠ 0#64 ∧ stk ≠ psRaw ∧ live0 stk = none ∧
  bs.length = stkCap ∧ pb.Wf live0 stk

private theorem eqStkWf_toBrkRo {regs0 regs : List RegionEntry} {live0 : AllocMap}
    {psRaw cap stk top : BitVec 64} {psCap stkCap : Nat} {pb : EqPsetBuf psRaw psCap}
    {st : List LkEqItem} {tl : List UInt8}
    (hwf : EqStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tl) :
    EqBrkRoInv regs0 live0 psRaw psCap stk regs stkCap pb (bytes64 (lkTriWords st) ++ tl) :=
  ⟨hwf.geom, hwf.stk0, hwf.nePS, hwf.liveStk, hwf.bsLen, hwf.pbWf⟩

private theorem eqPset_brk_ro_wp {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDestroy : Γ.Has "lk_pset_destroy" lkPsetDestroySpec)
    {rt psRaw stk : BitVec 64} {res : BitVec 32} {regs0 regs : List RegionEntry}
    {live0 : AllocMap} {psCap stkCap : Nat} {pb : EqPsetBuf psRaw psCap} {bs : List UInt8}
    {mR m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hps0 : psRaw ≠ 0#64) (hlivePS : live0 psRaw = none)
    (hinv : EqBrkRoInv regs0 live0 psRaw psCap stk regs stkCap pb bs)
    (hm : eqStkMem rt psRaw stk regs live0 psCap stkCap pb bs mR m)
    (hQ0 : ∀ r regs' m', SameRegionsGeom regs0 regs' →
      (MultiHeapInv rt regs' live0 ⋆ Eq mR) m' → Q (r, ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var stk, ())
      fun _ => .call (as := [i64, i64]) (bs := []) "lk_pset_destroy"
        (Arg.var rt, Arg.var psRaw, ()) fun _ =>
        .call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var psRaw, ())
          fun _ => .ret (Arg.var res, ())) m := by
  rcases hinv with ⟨hgeom, hstk0, hnePS, hliveStk, hlen, hwf⟩
  have h1 := eqPset_brk_wp (res := 1#32) (target := true) (Q := fun _ m' => Q (res, ()) m') (X := X)
    hFree hDestroy hps0 hlivePS ⟨hgeom, hstk0, hnePS, hliveStk, hlen, hwf, Or.inl rfl⟩ hm
    (fun _ regs' m' hg hm' _ => hQ0 res regs' m' hg hm')
  simpa only [wp, vals, Arg.val] using h1

private theorem eq2_wp_dead0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Unit → Expr Val Cont rs} {entry : Tup Cont [[]] → Expr Val Cont rs}
    (he : ∀ J : Cont [], wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons body .nil) entry) m :=
  wp_join_state (ts := []) (α := Unit) (fun _ => ()) (fun _ _ => False)
    (fun _ _ _ h => False.elim h) fun J _ => he J

private abbrev EqActiveRo (rt psRaw : BitVec 64) (regs0 : List RegionEntry) (live0 : AllocMap)
    (psCap : Nat) (mR : Mem 64) (cap stk top ca cb : BitVec 64) (curA curB : LkExpr)
    (st : List LkEqItem) (regs : List RegionEntry) (stkCap : Nat) (pb : EqPsetBuf psRaw psCap)
    (tail : List UInt8) (m : Mem 64) : Prop :=
  EqStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail ∧
  UpExprAt mR ca curA ∧ UpExprAt mR cb curB ∧ EqStackRoMem mR st ∧
  eqStkMem rt psRaw stk regs live0 psCap stkCap pb (bytes64 (lkTriWords st) ++ tail) mR m

private abbrev EqLoopRoInv (rt psRaw : BitVec 64) (regs0 : List RegionEntry) (live0 : AllocMap)
    (psCap : Nat) (mR : Mem 64) (s : EqLoopSt psRaw psCap) (m : Mem 64) : Prop :=
  let (cap, stk, top, ca, cb, _, done, curA, curB, st, regs, stkCap, pb, tail) := s
  if done = 0#32 then
    EqActiveRo rt psRaw regs0 live0 psCap mR cap stk top ca cb curA curB st regs stkCap pb tail m
  else
    EqBrkRoInv regs0 live0 psRaw psCap stk regs stkCap pb tail ∧
    eqStkMem rt psRaw stk regs live0 psCap stkCap pb tail mR m

private abbrev optMarkAddExpr (stk top ca cb : BitVec 64) (memo : BitVec 32)
    (Jm : Cont [i64]) : Expr Val Cont [i32] :=
  eq2Cmp32 .ne (Arg.var memo) (Arg.imm 0) fun pm =>
  .jnz (Arg.var pm.fst)
    (eq2PushMarkExpr stk top ca cb fun p => .jump Jm (Arg.var p.fst, ()))
    (.jump Jm (Arg.var top, ()))

private abbrev exclPairExpr (ca cb : BitVec 64) (J : Cont [i32]) : Expr Val Cont [i32] :=
  cCall1 "lk_is_exclusive" ca fun pe1 => eq2Cmp32 .eq (Arg.var pe1.fst) (Arg.imm 0) fun pc1 =>
  .jnz (Arg.var pc1.fst)
    (cCall1 "lk_is_exclusive" cb fun pe2 => eq2Cmp32 .eq (Arg.var pe2.fst) (Arg.imm 0) fun pc2 =>
     .jnz (Arg.var pc2.fst) (.jump J (Arg.imm 1, ())) (.jump J (Arg.imm 0, ())))
    (.jump J (Arg.imm 0, ()))

private abbrev constExpr (rt pool psRaw cap stk top ca cb : BitVec 64) (res done memo : BitVec 32)
    (B Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]) : Expr Val Cont [i32] :=
  cGet ca 0 fun p38 => cGet cb 0 fun p39 => cCall3 "lk_name_eq" pool p38.fst p39.fst fun p40 =>
  eq2Cmp32 .eq (Arg.var p40.fst) (Arg.imm 0) fun p41 =>
  .jnz (Arg.var p41.fst) (j7 B cap stk top ca cb (Arg.imm 0) (Arg.imm 1))
    (cGet ca 1 fun p42 => cGet cb 1 fun p43 =>
     cCall4 "lk_level_list_eq" rt pool p42.fst p43.fst fun p44 =>
     eq2Cmp32 .ne (Arg.var p44.fst) (Arg.imm 1) fun p45 =>
     .jnz (Arg.var p45.fst) (j7 B cap stk top ca cb (Arg.var p44.fst) (Arg.imm 1))
       (.group (sig := [[i32, i32]])
         (fun _ => .cons (fun p => j7 Jpop cap stk top ca cb (Arg.var p.fst) (Arg.var p.snd.fst))
           .nil)
         fun Jm => eq2Cmp32 .ne (Arg.var memo) (Arg.imm 0) fun p46 =>
           .jnz (Arg.var p46.fst)
             (cCall4 "lk_pset_insert" rt psRaw ca cb fun pr =>
              eq2Cmp32 .eq (Arg.var pr.fst) (Arg.imm 2) fun pc =>
              .jnz (Arg.var pc.fst) (j7 B cap stk top ca cb (Arg.imm 2) (Arg.imm 1))
                (.jump Jm.fst (Arg.var res, Arg.var done, ())))
             (.jump Jm.fst (Arg.var res, Arg.var done, ()))))

private abbrev appSpineExpr (rt psRaw cap0 stk0 top0 ca0 cb0 : BitVec 64)
    (res0 done0 memo0 : BitVec 32) (B L Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]) :
    Expr Val Cont [i32] :=
  .group (sig := [[i64, i64, i64, i64, i64, i32, i32, i32, i32]])
    (fun _ => .cons (fun p =>
      let jTo J := j7 J p.fst p.snd.fst p.snd.snd.fst p.snd.snd.snd.fst p.snd.snd.snd.snd.fst
        (Arg.var p.snd.snd.snd.snd.snd.fst) (Arg.var p.snd.snd.snd.snd.snd.snd.fst)
      eq2Cmp32 .ne (Arg.var p.snd.snd.snd.snd.snd.snd.fst) (Arg.imm 0) fun p39 =>
      .jnz (Arg.var p39.fst) (jTo B)
        (eq2Cmp32 .eq (Arg.var p.snd.snd.snd.snd.snd.snd.snd.fst) (Arg.imm 2) fun p40 =>
         .jnz (Arg.var p40.fst) (jTo L) (jTo Jpop))) .nil)
    fun Jout => .group (sig := [[i64, i64, i64, i64, i64, i32, i32]])
      (fun Jsp => .cons (fun p39 =>
        let cap := p39.fst; let stk := p39.snd.fst; let top := p39.snd.snd.fst
        let ca := p39.snd.snd.snd.fst; let cb := p39.snd.snd.snd.snd.fst
        let sd := p39.snd.snd.snd.snd.snd.fst; let cm := p39.snd.snd.snd.snd.snd.snd.fst
        eq2Cmp32 .eq (Arg.var sd) (Arg.imm 0) fun p40 =>
        .jnz (Arg.var p40.fst)
          (.group (sig := [[i64, i64, i32, i32]])
            (fun _ => .cons (fun pg => .group (sig := [[i64]])
              (fun _ => .cons (fun p41 =>
                eq2PushPairGetExpr pg.snd.fst p41.fst ca cb 1 fun p53 =>
                cGet ca 0 fun p54 => cGet cb 0 fun p55 =>
                .group (sig := [[i32, i32, i32, i32]])
                  (fun _ => .cons (fun p56 =>
                    .jump Jsp.fst (Arg.var pg.fst, Arg.var pg.snd.fst, Arg.var p53.fst,
                      Arg.var p54.fst, Arg.var p55.fst, Arg.var p56.snd.snd.fst,
                      Arg.var p56.snd.snd.snd.fst, ())) .nil)
                  fun Jnext => eq2Cmp64 .eq (Arg.var p54.fst) (Arg.var p55.fst) fun p56 =>
                    .jnz (Arg.var p56.fst)
                      (.jump Jnext.fst (Arg.var pg.snd.snd.fst, Arg.var pg.snd.snd.snd.fst,
                         Arg.imm 1, Arg.var cm, ()))
                      (cCall1 "lk_expr_hash" p54.fst fun p57 =>
                       cCall1 "lk_expr_hash" p55.fst fun p58 =>
                       eq2Cmp32 .ne (Arg.var p57.fst) (Arg.var p58.fst) fun p59 =>
                       .jnz (Arg.var p59.fst)
                         (.jump Jout.fst (Arg.var pg.fst, Arg.var pg.snd.fst, Arg.var p53.fst,
                            Arg.var p54.fst, Arg.var p55.fst, Arg.imm 0, Arg.imm 1,
                            Arg.var sd, Arg.var cm, ()))
                         (cCall1 "lk_obj_tag" p54.fst fun p60 =>
                          cCall1 "lk_obj_tag" p55.fst fun p61 =>
                          eq2Cmp32 .ne (Arg.var p60.fst) (Arg.var p61.fst) fun p62 =>
                          .jnz (Arg.var p62.fst)
                            (.jump Jout.fst (Arg.var pg.fst, Arg.var pg.snd.fst, Arg.var p53.fst,
                               Arg.var p54.fst, Arg.var p55.fst, Arg.imm 0, Arg.imm 1,
                               Arg.var sd, Arg.var cm, ()))
                            (.group (sig := [[i32, i32]])
                              (fun _ => .cons (fun p63 =>
                                .jump Jnext.fst (Arg.var pg.snd.snd.fst, Arg.var pg.snd.snd.snd.fst,
                                  Arg.var p63.fst, Arg.var p63.snd.fst, ())) .nil)
                              fun Jtag => eq2Cmp32 .ne (Arg.var p60.fst) (Arg.imm 5) fun pt =>
                                .jnz (Arg.var pt.fst) (.jump Jtag.fst (Arg.imm 2, Arg.var cm, ()))
                                  (.group (sig := [[i32]])
                                    (fun _ => .cons (fun pm => .group (sig := [[i32]])
                                      (fun _ => .cons (fun psd =>
                                        .jump Jtag.fst (Arg.var psd.fst, Arg.var pm.fst, ())) .nil)
                                      fun Jsd => eq2Cmp32 .ne (Arg.var pm.fst) (Arg.imm 0) fun c =>
                                        .jnz (Arg.var c.fst)
                                          (cCall3 "lk_pset_contains" psRaw p54.fst p55.fst fun pc =>
                                           eq2Cmp32 .ne (Arg.var pc.fst) (Arg.imm 0) fun pcc =>
                                           .jnz (Arg.var pcc.fst) (.jump Jsd.fst (Arg.imm 1, ()))
                                             (.jump Jsd.fst (Arg.var sd, ())))
                                          (.jump Jsd.fst (Arg.var sd, ()))) .nil)
                                    fun Jcm => exclPairExpr p54.fst p55.fst Jcm.fst))))) .nil)
              fun Jm => optMarkAddExpr pg.snd.fst top ca cb cm Jm.fst) .nil)
            fun Jg => eq2ReallocAddExpr rt cap stk top 2
              (.jump Jout.fst (Arg.var cap, Arg.var stk, Arg.var top, Arg.var ca, Arg.var cb,
                 Arg.imm 2, Arg.imm 1, Arg.var sd, Arg.var cm, ()))
              (Arg.var res0) (Arg.var done0) Jg.fst)
          (.jump Jout.fst (Arg.var cap, Arg.var stk, Arg.var top, Arg.var ca, Arg.var cb,
             Arg.var res0, Arg.var done0, Arg.var sd, Arg.var cm, ()))) .nil)
      fun Jsp => .jump Jsp.fst (Arg.var cap0, Arg.var stk0, Arg.var top0, Arg.var ca0,
        Arg.var cb0, Arg.imm 0, Arg.var memo0, ())

private abbrev lamForallExpr (rt pool cap stk top ca cb : BitVec 64)
    (compare_bi res done memo : BitVec 32) (B L : Cont [i64, i64, i64, i64, i64, i32, i32]) :
    Expr Val Cont [i32] :=
  .group (sig := [[i32, i32]])
    (fun _ => .cons (fun p66 => .group (sig := [[i64, i64, i32, i32]])
      (fun _ => .cons (fun p68 => .group (sig := [[i64]])
        (fun _ => .cons (fun p70 =>
          eq2PushPairGetExpr p68.snd.fst p70.fst ca cb 2 fun p86 =>
          cGet ca 1 fun p87 => cGet cb 1 fun p88 =>
          j7 L p68.fst p68.snd.fst p86.fst p87.fst p88.fst
            (Arg.var p68.snd.snd.fst) (Arg.var p68.snd.snd.snd.fst)) .nil)
        fun Jm => optMarkAddExpr p68.snd.fst top ca cb memo Jm.fst) .nil)
      fun Jg => eq2ReallocAddExpr rt cap stk top 2 (j7 B cap stk top ca cb (Arg.imm 2) (Arg.imm 1))
        (Arg.var p66.fst) (Arg.var p66.snd.fst) Jg.fst) .nil)
    fun Jbi => eq2Cmp32 .ne (Arg.var compare_bi) (Arg.imm 0) fun p16 =>
      .jnz (Arg.var p16.fst)
        (cCall1 "lk_expr_binder_info" ca fun p18 => cCall1 "lk_expr_binder_info" cb fun p19 =>
         eq2Cmp32 .ne (Arg.var p18.fst) (Arg.var p19.fst) fun p20 =>
         .jnz (Arg.var p20.fst) (j7 B cap stk top ca cb (Arg.imm 0) (Arg.imm 1))
           (cGet ca 0 fun p22 => cGet cb 0 fun p23 =>
            cCall3 "lk_name_eq" pool p22.fst p23.fst fun p24 =>
            eq2Cmp32 .eq (Arg.var p24.fst) (Arg.imm 0) fun p25 =>
            .jnz (Arg.var p25.fst) (j7 B cap stk top ca cb (Arg.imm 0) (Arg.imm 1))
              (.jump Jbi.fst (Arg.var res, Arg.var done, ()))))
        (.jump Jbi.fst (Arg.var res, Arg.var done, ()))

private abbrev letEExpr (rt pool cap stk top ca cb : BitVec 64)
    (compare_bi res done memo : BitVec 32) (B L : Cont [i64, i64, i64, i64, i64, i32, i32]) :
    Expr Val Cont [i32] :=
  cCall1 "lk_expr_let_nondep" ca fun p20 => cCall1 "lk_expr_let_nondep" cb fun p21 =>
  eq2Cmp32 .ne (Arg.var p20.fst) (Arg.var p21.fst) fun p22 =>
  .jnz (Arg.var p22.fst) (j7 B cap stk top ca cb (Arg.imm 0) (Arg.imm 1))
    (.group (sig := [[i32, i32]])
      (fun _ => .cons (fun p24 => .group (sig := [[i64, i64, i32, i32]])
        (fun _ => .cons (fun p26 => .group (sig := [[i64]])
          (fun _ => .cons (fun p28 =>
            eq2PushPairGetExpr p26.snd.fst p28.fst ca cb 3 fun p44 =>
            eq2PushPairGetExpr p26.snd.fst p44.fst ca cb 2 fun p59 =>
            cGet ca 1 fun p60 => cGet cb 1 fun p61 =>
            j7 L p26.fst p26.snd.fst p59.fst p60.fst p61.fst
              (Arg.var p26.snd.snd.fst) (Arg.var p26.snd.snd.snd.fst)) .nil)
          fun Jm => optMarkAddExpr p26.snd.fst top ca cb memo Jm.fst) .nil)
        fun Jg => eq2ReallocAddExpr rt cap stk top 3 (j7 B cap stk top ca cb (Arg.imm 2)
          (Arg.imm 1)) (Arg.var p24.fst) (Arg.var p24.snd.fst) Jg.fst) .nil)
      fun Jnm => eq2Cmp32 .ne (Arg.var compare_bi) (Arg.imm 0) fun p74 =>
        .jnz (Arg.var p74.fst)
          (cGet ca 0 fun p76 => cGet cb 0 fun p77 =>
           cCall3 "lk_name_eq" pool p76.fst p77.fst fun p78 =>
           eq2Cmp32 .eq (Arg.var p78.fst) (Arg.imm 0) fun p79 =>
           .jnz (Arg.var p79.fst) (j7 B cap stk top ca cb (Arg.imm 0) (Arg.imm 1))
             (.jump Jnm.fst (Arg.var res, Arg.var done, ())))
          (.jump Jnm.fst (Arg.var res, Arg.var done, ())))

private abbrev optMarkEqExpr (rt cap stk top ca cb : BitVec 64) (res done memo : BitVec 32)
    (B : Cont [i64, i64, i64, i64, i64, i32, i32]) (Jm : Cont [i64, i64, i64, i32, i32]) :
    Expr Val Cont [i32] :=
  eq2Cmp32 .ne (Arg.var memo) (Arg.imm 0) fun pm =>
  .jnz (Arg.var pm.fst)
    (.group (sig := [[i64, i64, i32, i32]])
      (fun _ => .cons (fun pg =>
        eq2PushMarkExpr pg.snd.fst top ca cb fun pt =>
        .jump Jm (Arg.var pg.fst, Arg.var pg.snd.fst, Arg.var pt.fst,
          Arg.var pg.snd.snd.fst, Arg.var pg.snd.snd.snd.fst, ())) .nil)
      fun Jg => eq2ReallocEqExpr rt cap stk top
        (j7 B cap stk top ca cb (Arg.imm 2) (Arg.imm 1)) (Arg.var res) (Arg.var done) Jg.fst)
    (.jump Jm (Arg.var cap, Arg.var stk, Arg.var top, Arg.var res, Arg.var done, ()))

private abbrev mdataExpr (rt pool cap stk top ca cb : BitVec 64) (res done memo : BitVec 32)
    (B L : Cont [i64, i64, i64, i64, i64, i32, i32]) : Expr Val Cont [i32] :=
  cGet ca 0 fun p22 => cGet cb 0 fun p23 => cCall4 "lk_mdata_eq" rt pool p22.fst p23.fst fun p24 =>
  eq2Cmp32 .ne (Arg.var p24.fst) (Arg.imm 1) fun p25 =>
  .jnz (Arg.var p25.fst) (j7 B cap stk top ca cb (Arg.var p24.fst) (Arg.imm 1))
    (.group (sig := [[i64, i64, i64, i32, i32]])
      (fun _ => .cons (fun p27 =>
        cGet ca 1 fun p29 => cGet cb 1 fun p30 =>
        j7 L p27.fst p27.snd.fst p27.snd.snd.fst p29.fst p30.fst
          (Arg.var p27.snd.snd.snd.fst) (Arg.var p27.snd.snd.snd.snd.fst)) .nil)
      fun Jm => optMarkEqExpr rt cap stk top ca cb res done memo B Jm.fst)

private abbrev projExpr (rt pool cap stk top ca cb : BitVec 64) (res done memo : BitVec 32)
    (B L : Cont [i64, i64, i64, i64, i64, i32, i32]) : Expr Val Cont [i32] :=
  cGet ca 0 fun p24 => cGet cb 0 fun p25 => cCall3 "lk_name_eq" pool p24.fst p25.fst fun p26 =>
  eq2Cmp32 .eq (Arg.var p26.fst) (Arg.imm 0) fun p27 =>
  .jnz (Arg.var p27.fst) (j7 B cap stk top ca cb (Arg.imm 0) (Arg.imm 1))
    (cGet ca 1 fun p29 => cGet cb 1 fun p30 =>
     .call (as := [i64, i64, i64]) (bs := [i64]) "lk_nat_beq"
       (Arg.var pool, Arg.var p29.fst, Arg.var p30.fst, ()) fun p31 =>
     eq2Cmp64 .eq (Arg.var p31.fst) (Arg.imm 0) fun p32 =>
     .jnz (Arg.var p32.fst) (j7 B cap stk top ca cb (Arg.imm 0) (Arg.imm 1))
       (.group (sig := [[i64, i64, i64, i32, i32]])
         (fun _ => .cons (fun p34 =>
           cGet ca 2 fun p36 => cGet cb 2 fun p37 =>
           j7 L p34.fst p34.snd.fst p34.snd.snd.fst p36.fst p37.fst
             (Arg.var p34.snd.snd.snd.fst) (Arg.var p34.snd.snd.snd.snd.fst)) .nil)
         fun Jm => optMarkEqExpr rt cap stk top ca cb res done memo B Jm.fst))

private abbrev pass7 (J0 : Cont [i64, i64, i64, i64, i64, i32, i32])
    (k : Cont [i64, i64, i64, i64, i64, i32, i32] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  .group (sig := [[i64, i64, i64, i64, i64, i32, i32]])
    (fun _ => .cons (fun p => j7 J0 p.fst p.snd.fst p.snd.snd.fst p.snd.snd.snd.fst
      p.snd.snd.snd.snd.fst (Arg.var p.snd.snd.snd.snd.snd.fst)
      (Arg.var p.snd.snd.snd.snd.snd.snd.fst)) .nil)
    fun J => k J.fst

private abbrev nonLeafBodyExpr (rt pool psRaw cap stk top ca cb : BitVec 64)
    (ta compare_bi res done memo : BitVec 32)
    (B L Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]) : Expr Val Cont [i32] :=
  pass7 Jpop fun J11 =>
    eq2Cmp32 .eq (Arg.var ta) (Arg.imm 4) fun p37 =>
    .jnz (Arg.var p37.fst) (constExpr rt pool psRaw cap stk top ca cb res done memo B J11)
      (eq2Cmp32 .eq (Arg.var ta) (Arg.imm 5) fun p38 =>
       .jnz (Arg.var p38.fst) (appSpineExpr rt psRaw cap stk top ca cb res done memo B L J11)
         (.group (sig := [[]])
           (fun _ => .cons (fun _ =>
             lamForallExpr rt pool cap stk top ca cb compare_bi res done memo B L) .nil)
           fun Jlf =>
             eq2Cmp32 .eq (Arg.var ta) (Arg.imm 6) fun p14 =>
             .jnz (Arg.var p14.fst) (.jump Jlf.fst ())
               (eq2Cmp32 .eq (Arg.var ta) (Arg.imm 7) fun p16 =>
                .jnz (Arg.var p16.fst) (.jump Jlf.fst ())
                  (eq2Cmp32 .eq (Arg.var ta) (Arg.imm 8) fun p18 =>
                   .jnz (Arg.var p18.fst)
                     (letEExpr rt pool cap stk top ca cb compare_bi res done memo B L)
                     (eq2Cmp32 .eq (Arg.var ta) (Arg.imm 10) fun p20 =>
                      .jnz (Arg.var p20.fst)
                        (mdataExpr rt pool cap stk top ca cb res done memo B L)
                        (eq2Cmp32 .eq (Arg.var ta) (Arg.imm 11) fun p22 =>
                         .jnz (Arg.var p22.fst)
                           (projExpr rt pool cap stk top ca cb res done memo B L)
                           (j7 B cap stk top ca cb (Arg.imm 0) (Arg.imm 1))))))))

private abbrev nonLeafExpr (rt pool psRaw cap stk top ca cb : BitVec 64)
    (ta compare_bi res done : BitVec 32) (B L Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]) :
    Expr Val Cont [i32] :=
  .group (sig := [[i32]])
    (fun _ => .cons (fun p34 =>
      .group (sig := [[i32]])
        (fun _ => .cons (fun p35 =>
          pass7 Jpop fun J10 => eq2Cmp32 .eq (Arg.var p35.fst) (Arg.imm 0) fun p36 =>
            .jnz (Arg.var p36.fst)
              (nonLeafBodyExpr rt pool psRaw cap stk top ca cb ta compare_bi res done p34.fst
                B L J10)
              (j7 J10 cap stk top ca cb (Arg.var res) (Arg.var done))) .nil)
        fun J9 => eq2Cmp32 .ne (Arg.var p34.fst) (Arg.imm 0) fun p06 =>
          .jnz (Arg.var p06.fst)
            (cCall3 "lk_pset_contains" psRaw ca cb fun p08 =>
             eq2Cmp32 .ne (Arg.var p08.fst) (Arg.imm 0) fun p09 =>
             .jnz (Arg.var p09.fst) (.jump J9.fst (Arg.imm 1, ())) (.jump J9.fst (Arg.imm 0, ())))
            (.jump J9.fst (Arg.imm 0, ()))) .nil)
    fun J8 => exclPairExpr ca cb J8.fst

private abbrev popLoopExpr (rt psRaw cap stk top ca cb : BitVec 64) (res done : BitVec 32)
    (L : Cont [i64, i64, i64, i64, i64, i32, i32]) : Expr Val Cont [i32] :=
  .group (sig := [[i64, i64, i64, i32, i32]])
    (fun _ => .cons (fun p => j7 L cap stk p.fst p.snd.fst p.snd.snd.fst
      (Arg.var p.snd.snd.snd.fst) (Arg.var p.snd.snd.snd.snd.fst)) .nil)
    fun Jout => .group (sig := [[i64]])
      (fun Jlp => .cons (fun p => eq2Cmp32 .ne (Arg.imm 1) (Arg.imm 0) fun p1 =>
        .jnz (Arg.var p1.fst)
          (eq2Cmp64 .eq (Arg.var p.fst) (Arg.imm 0) fun p2 =>
           .jnz (Arg.var p2.fst)
             (.jump Jout.fst (Arg.var p.fst, Arg.var ca, Arg.var cb, Arg.imm 1, Arg.imm 1, ()))
             (eq2Op2 (.sub i64) (Arg.var p.fst) (Arg.imm 1) fun p3 =>
              eq2Op2 (.mul i64) (Arg.var p3.fst) (Arg.imm 3) fun p4 =>
              eq2Op2 (.mul i64) (Arg.var p4.fst) (Arg.imm 8) fun p5 =>
              eq2Op2 (.add i64) (Arg.var stk) (Arg.var p5.fst) fun p6 =>
              .load (t := i64) (Arg.var p6.fst) fun ld0 =>
              eq2Op2 (.add i64) (Arg.var p4.fst) (Arg.imm 1) fun p7 =>
              eq2Op2 (.mul i64) (Arg.var p7.fst) (Arg.imm 8) fun p8 =>
              eq2Op2 (.add i64) (Arg.var stk) (Arg.var p8.fst) fun p9 =>
              .load (t := i64) (Arg.var p9.fst) fun ld1 =>
              eq2Op2 (.add i64) (Arg.var p4.fst) (Arg.imm 2) fun p10 =>
              eq2Op2 (.mul i64) (Arg.var p10.fst) (Arg.imm 8) fun p11 =>
              eq2Op2 (.add i64) (Arg.var stk) (Arg.var p11.fst) fun p12 =>
              .load (t := i64) (Arg.var p12.fst) fun ld2 =>
              eq2Cmp64 .eq (Arg.var ld2) (Arg.imm 1) fun p13 =>
              .jnz (Arg.var p13.fst)
                (cCall4 "lk_pset_insert" rt psRaw ld0 ld1 fun pr =>
                 eq2Cmp32 .eq (Arg.var pr.fst) (Arg.imm 2) fun pc =>
                 .jnz (Arg.var pc.fst)
                   (.jump Jout.fst (Arg.var p3.fst, Arg.var ca, Arg.var cb, Arg.imm 2, Arg.imm 1,
                     ()))
                   (.jump Jlp.fst (Arg.var p3.fst, ())))
                (.jump Jout.fst (Arg.var p3.fst, Arg.var ld0, Arg.var ld1, Arg.var res,
                  Arg.var done, ()))))
          (.jump Jout.fst (Arg.var p.fst, Arg.var ca, Arg.var cb, Arg.var res, Arg.var done, ())))
        .nil)
      fun Jlp => .jump Jlp.fst (Arg.var top, ())

private abbrev loopStepExpr (rt pool psRaw cap stk top ca cb : BitVec 64)
    (compare_bi res done : BitVec 32)
    (B L Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]) : Expr Val Cont [i32] :=
  let jB r := j7 B cap stk top ca cb r (Arg.imm 1)
  let jP J := j7 J cap stk top ca cb (Arg.var res) (Arg.var done)
  eq2Cmp64 .ne (Arg.var ca) (Arg.var cb) fun p0 => .jnz (Arg.var p0.fst)
    (cCall1 "lk_expr_hash" ca fun ph1 => cCall1 "lk_expr_hash" cb fun ph2 =>
     eq2Cmp32 .ne (Arg.var ph1.fst) (Arg.var ph2.fst) fun phc =>
     .jnz (Arg.var phc.fst) (jB (Arg.imm 0))
       (cCall1 "lk_obj_tag" ca fun pt1 => cCall1 "lk_obj_tag" cb fun pt2 =>
        eq2Cmp32 .ne (Arg.var pt1.fst) (Arg.var pt2.fst) fun ptc =>
        .jnz (Arg.var ptc.fst) (jB (Arg.imm 0))
          (pass7 Jpop fun J1 => eq2Cmp32 .eq (Arg.var pt1.fst) (Arg.imm 0) fun pbv =>
           .jnz (Arg.var pbv.fst)
             (cGet ca 0 fun p1 => cGet cb 0 fun p2 =>
              .call (as := [i64, i64, i64]) (bs := [i64]) "lk_nat_beq"
                (Arg.var pool, Arg.var p1.fst, Arg.var p2.fst, ()) fun p3 =>
              eq2Cmp64 .eq (Arg.var p3.fst) (Arg.imm 0) fun p4 =>
              .jnz (Arg.var p4.fst) (jB (Arg.imm 0)) (jP J1))
             (pass7 J1 fun J2 => .group (sig := [[]])
                (fun _ => .cons (fun _ => cGet ca 0 fun p1 => cGet cb 0 fun p2 =>
                  cCall3 "lk_name_eq" pool p1.fst p2.fst fun p3 =>
                  eq2Cmp32 .eq (Arg.var p3.fst) (Arg.imm 0) fun p4 =>
                  .jnz (Arg.var p4.fst) (jB (Arg.imm 0)) (jP J2)) .nil)
                fun Jfm => eq2Cmp32 .eq (Arg.var pt1.fst) (Arg.imm 1) fun pf =>
                  .jnz (Arg.var pf.fst) (.jump Jfm.fst ())
                    (eq2Cmp32 .eq (Arg.var pt1.fst) (Arg.imm 2) fun pm =>
                     .jnz (Arg.var pm.fst) (.jump Jfm.fst ())
                       (pass7 J2 fun J3 => eq2Cmp32 .eq (Arg.var pt1.fst) (Arg.imm 3) fun ps =>
                        .jnz (Arg.var ps.fst)
                          (cGet ca 0 fun p1 => cGet cb 0 fun p2 =>
                           cCall4 "lk_level_eq" rt pool p1.fst p2.fst fun p3 =>
                           eq2Cmp32 .ne (Arg.var p3.fst) (Arg.imm 1) fun p4 =>
                           .jnz (Arg.var p4.fst) (jB (Arg.var p3.fst)) (jP J3))
                          (pass7 J3 fun J4 => eq2Cmp32 .eq (Arg.var pt1.fst) (Arg.imm 9) fun pl =>
                           .jnz (Arg.var pl.fst)
                             (cGet ca 0 fun p1 => cGet cb 0 fun p2 =>
                              cCall3 "lk_lit_eq" pool p1.fst p2.fst fun p3 =>
                              eq2Cmp32 .eq (Arg.var p3.fst) (Arg.imm 0) fun p4 =>
                              .jnz (Arg.var p4.fst) (jB (Arg.imm 0)) (jP J4))
                             (nonLeafExpr rt pool psRaw cap stk top ca cb pt1.fst compare_bi
                               res done B L J4))))))))
    (jP Jpop)

private theorem upExpr_fvarMvar_unpack {mR : Mem 64} {ca cb : BitVec 64} {ea eb : LkExpr}
    (ht : lkExprTag ea = lkExprTag eb) (hfm : lkExprTag eb = 1#32 ∨ lkExprTag eb = 2#32)
    (ha : UpExprAt mR ca ea) (hb : UpExprAt mR cb eb) :
    ∃ (na nb : LkName) (npa npb : BitVec 64) (RA RB : Mem 64 → Prop),
      (cell64 (ca + 8#64) npa ⋆ RA) mR ∧ (cell64 (cb + 8#64) npb ⋆ RB) mR ∧
      UpNameAt mR npa na ∧ UpNameAt mR npb nb := by
  rcases hfm with h1 | h2
  · have ha1 : lkExprTag ea = 1#32 := ht.trans h1
    cases ea <;> try (simp [lkExprTag] at ha1)
    cases eb <;> try (simp [lkExprTag] at h1)
    rcases ha with ⟨_, npa, _, _, _, _, hmA, hna⟩; rcases hb with ⟨_, npb, _, _, _, _, hmB, hnb⟩
    exact ⟨_, _, npa, npb, _, _, pk1_0 hmA, pk1_0 hmB, hna, hnb⟩
  · have ha2 : lkExprTag ea = 2#32 := ht.trans h2
    cases ea <;> try (simp [lkExprTag] at ha2)
    cases eb <;> try (simp [lkExprTag] at h2)
    rcases ha with ⟨_, npa, _, _, _, _, hmA, hna⟩; rcases hb with ⟨_, npb, _, _, _, _, hmB, hnb⟩
    exact ⟨_, _, npa, npb, _, _, pk1_0 hmA, pk1_0 hmB, hna, hnb⟩

/-! ## 3. Pop-and-Memoize Loop & Branch Total-Safety Helpers -/

private theorem eqCoreRo_popLoop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec)
    {rt psRaw cap stk top0 ca cb : BitVec 64} {res done : BitVec 32}
    {regs0 regsInit : List RegionEntry} {live0 : AllocMap} {psCap stkCap wBound : Nat}
    {pbInit : EqPsetBuf psRaw psCap} {stInit : List LkEqItem} {tailInit : List UInt8}
    {curA0 curB0 : LkExpr} {mR m0 : Mem 64} {L : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hd0 : done = 0#32)
    (hwf0 : EqStkWf regs0 regsInit live0 psRaw cap stk top0 psCap stkCap pbInit stInit tailInit)
    (hstMem0 : EqStackRoMem mR stInit) (hwLt : lkEqStackWeight stInit + 1 < wBound)
    (hm0 : eqStkMem rt psRaw stk regsInit live0 psCap stkCap pbInit
      (bytes64 (lkTriWords stInit) ++ tailInit) mR m0)
    (hL : ∀ (s : EqLoopSt psRaw psCap) (m' : Mem 64),
      EqLoopMeas s < wBound → EqLoopRoInv rt psRaw regs0 live0 psCap mR s m' →
      L (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, ()) m') :
    wp Γ Q X (popLoopExpr rt psRaw cap stk top0 ca cb res done L) m0 := by
  dsimp only [popLoopExpr]
  refine wp_join_state (ts := [i64, i64, i64, i32, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
      LkExpr × LkExpr × List LkEqItem × List RegionEntry × EqPsetBuf psRaw psCap × List UInt8)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
    (fun s m' =>
      let (t, na, nb, r, dn, ea, eb, st, regs, pb, tl) := s
      let stL : EqLoopSt psRaw psCap :=
        (cap, stk, t, na, nb, r, dn, ea, eb, st, regs, stkCap, pb, tl)
      EqLoopMeas stL < wBound ∧ EqLoopRoInv rt psRaw regs0 live0 psCap mR stL m')
    ?_ fun Jout hJout => ?_
  · rintro _ ⟨t, na, nb, r, dn, ea, eb, st, regs, pb, tl⟩ m' ⟨hmLt, hinv⟩
    exact hL (cap, stk, t, na, nb, r, dn, ea, eb, st, regs, stkCap, pb, tl) m' hmLt hinv
  · let PopS := BitVec 64 × List LkEqItem × List RegionEntry × EqPsetBuf psRaw psCap × List UInt8
    refine wp_while_record_mem (ts := [i64]) (α := PopS)
      (fun s => (s.1, ())) (fun s => s.2.1.length)
      (fun s m' =>
        let (t, st, regs, pb, tl) := s
        EqStkWf regs0 regs live0 psRaw cap stk t psCap stkCap pb st tl ∧
        EqStackRoMem mR st ∧ lkEqStackWeight st + 1 < wBound ∧
        eqStkMem rt psRaw stk regs live0 psCap stkCap pb (bytes64 (lkTriWords st) ++ tl) mR m')
      (fun _ hJ => hJ (top0, stInit, regsInit, pbInit, tailInit) m0 ⟨hwf0, hstMem0, hwLt, hm0⟩) ?_
    rintro _ ⟨t, st, regs, pb, tl⟩ m1 ⟨hwf, hstMem, hwl, hm1⟩ ih
    simp only [Blocks.get]; wp_cmp; refine eq2_cmp_t (by decide) ?_; wp_cmp
    by_cases ht0 : t = 0#64
    · subst ht0; refine eq2_cmp_t rfl ?_
      refine hJout (0#64, ca, cb, 1#32, 1#32, curA0, curB0, st, regs, pb,
        bytes64 (lkTriWords st) ++ tl) m1 ⟨by simp [EqLoopMeas]; omega, ?_⟩
      dsimp only [EqLoopRoInv]; rw [ite_eq_right (by decide)]; exact ⟨eqStkWf_toBrkRo hwf, hm1⟩
    · refine eq2_cmp_f (beq_false_of_ne ht0) ?_
      have htopLt : t.toNat < 2 ^ 59 := by have := hwf.topLe; have := hwf.capLe; omega
      let G := MultiHeapInv rt regs (eqStkLive live0 psRaw psCap stk stkCap pb) ⋆ pb.mem ⋆ Eq mR
      obtain ⟨stI, xLast, hstEq, htSub, ha0, ha1, ha2, htot', hc0, hc1, hc2, hpopMem⟩ :=
        lkTriBufPopPrep (G := G) ht0 hwf.stLen htopLt hwf.totLen hwf.stkFit
          (by unfold eqStkMem at hm1; dsimp only [G]; fperm hm1)
      let tl' := Int.toBytes 8 xLast.w0.toInt ++ Int.toBytes 8 xLast.w1.toInt ++
        Int.toBytes 8 xLast.w2.toInt ++ tl
      have htSub' : (t - 1#64).toNat = stI.length := htSub
      have hwf' : EqStkWf regs0 regs live0 psRaw cap stk (t - 1#64) psCap stkCap pb stI tl' :=
        ⟨hwf.geom, hwf.stk0, hwf.nePS, hwf.liveStk, hwf.pbWf, htSub'.symm,
         by rw [htSub']; have := hwf.stLen; have := hwf.topLe; subst hstEq; simp at *; omega,
         hwf.capPos, hwf.capLe, hwf.stkCapLe, htot', hwf.stkFit⟩
      have hstMemI : EqStackRoMem mR stI :=
        fun y hy => hstMem y (by rw [hstEq]; exact List.mem_append_left _ hy)
      have hpopM : eqStkMem rt psRaw stk regs live0 psCap stkCap pb
          (bytes64 (lkTriWords stI) ++ tl') mR m1 := by
        unfold eqStkMem; dsimp only [G] at hpopMem; fperm hpopMem
      rw [wp]; dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val]
      wp_ld3; refine load_cell64_step _ hc0 ha0 ?_
      wp_ld3; refine load_cell64_step _ hc1 ha1 ?_
      wp_ld3; refine load_cell64_step _ hc2 ha2 ?_; wp_cmp
      cases xLast with
      | mark pa pb' ma mb =>
        dsimp only [LkEqItem.w0, LkEqItem.w1, LkEqItem.w2]
        refine eq2_cmp_t rfl ?_
        have hwtLt : lkEqStackWeight stI < lkEqStackWeight st := by
          rw [hstEq, lkEqStackWeight_append]; simp [lkEqStackWeight, lkEqItemWeight]
        apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
        refine eqPset_insert_step (R := bytes stk (bytes64 (lkTriWords stI) ++ tl') ⋆ Eq mR)
          hwf'.pbWf (by unfold eqStkMem at hpopM; fperm hpopM)
          fun r regs' pbN m2 hgeom' hpbWf' hm2 hr => ?_
        have hwfN := hwf'.withPset hgeom' hpbWf'
        have hm2' : eqStkMem rt psRaw stk regs' live0 psCap stkCap pbN
            (bytes64 (lkTriWords stI) ++ tl') mR m2 := by unfold eqStkMem; fperm hm2
        wp_cmp
        by_cases hr2 : r = 2#32
        · subst hr2; refine eq2_cmp_t rfl ?_
          refine hJout (t - 1#64, ca, cb, 2#32, 1#32, curA0, curB0, stI, regs', pbN,
            bytes64 (lkTriWords stI) ++ tl') m2 ⟨by simp [EqLoopMeas]; omega, ?_⟩
          dsimp only [EqLoopRoInv]; rw [ite_eq_right (by decide)]
          exact ⟨eqStkWf_toBrkRo hwfN, hm2'⟩
        · refine eq2_cmp_f (beq_false_of_ne hr2) ?_
          exact ih (t - 1#64, stI, regs', pbN, tl') m2
            (by rw [hstEq]; simp) ⟨hwfN, hstMemI, by omega, hm2'⟩
      | pair pa pb' ea eb =>
        dsimp only [LkEqItem.w0, LkEqItem.w1, LkEqItem.w2]
        refine eq2_cmp_f (show ((0#64 : BitVec 64) == 1#64) = false from rfl) ?_
        have hmemP := hstMem (.pair pa pb' ea eb) (by rw [hstEq]; simp)
        have hwtEq : lkExprSize ea + lkExprSize eb + lkEqStackWeight stI =
            lkEqStackWeight st := by
          rw [hstEq, lkEqStackWeight_append]; simp only [lkEqStackWeight, lkEqItemWeight]; omega
        refine hJout (t - 1#64, pa, pb', res, done, ea, eb, stI, regs, pb, tl') m1
          ⟨by simp only [EqLoopMeas, hd0]; rw [ite_eq_right (by decide)]; omega, ?_⟩
        dsimp only [EqLoopRoInv]; rw [ite_eq_left hd0]
        exact ⟨hwf', hmemP.1, hmemP.2, hstMemI, hpopM⟩

private theorem eqCoreRo_const_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hLLEq : Γ.Has "lk_level_list_eq" lkLevelListEqRoSafeSpec)
    (hIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec)
    {rt pool psRaw cap stk top ca cb : BitVec 64} {res done memo : BitVec 32}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {na nb : LkName} {usa usb : List LkLevel} {mR m : Mem 64}
    {B Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hAct : EqActiveRo rt psRaw regs0 live0 psCap mR
      cap stk top ca cb (.const na usa) (.const nb usb) st regs stkCap pb tail m)
    (hB : ∀ r regs' pb' m', EqBrkRoInv regs0 live0 psRaw psCap stk regs' stkCap pb'
        (bytes64 (lkTriWords st) ++ tail) →
      eqStkMem rt psRaw stk regs' live0 psCap stkCap pb' (bytes64 (lkTriWords st) ++ tail) mR m' →
      B (cap, stk, top, ca, cb, r, 1#32, ()) m')
    (hPop : ∀ regs' pb' m',
      EqActiveRo rt psRaw regs0 live0 psCap mR
        cap stk top ca cb (.const na usa) (.const nb usb) st regs' stkCap pb' tail m' →
      Jpop (cap, stk, top, ca, cb, res, done, ()) m') :
    wp Γ Q X (constExpr rt pool psRaw cap stk top ca cb res done memo B Jpop) m := by
  rcases hAct with ⟨hwf, hmemA, hmemB, hstMem, hm⟩
  have hmemA' := hmemA; have hmemB' := hmemB
  rcases hmemA with ⟨_, npa, uspa, _, _, _, _, hmA, hna, husa⟩
  rcases hmemB with ⟨_, npb, uspb, _, _, _, _, hmB, hnb, husb⟩
  dsimp only [constExpr, cGet, cCall3, cCall4, j7]
  refine eq2_wpGet hGet (by bv_omega) (pk2_0 hmA) (eqStkMem_R hm) ?_
  refine eq2_wpGet hGet (by bv_omega) (pk2_0 hmB) (eqStkMem_R hm) ?_
  refine upExpr_wpNEq hNEq (eqStkMem_R hm) hna hnb fun rn => ?_; wp_cmp
  by_cases hrn : rn = 0#32
  · subst hrn; exact eq2_cmp_t rfl (hB 0#32 regs pb m (eqStkWf_toBrkRo hwf) hm)
  · refine eq2_cmp_f (beq_false_of_ne hrn) ?_
    refine eq2_wpGet hGet (by bv_omega) (pk2_1 hmA) (eqStkMem_R hm) ?_
    refine eq2_wpGet hGet (by bv_omega) (pk2_1 hmB) (eqStkMem_R hm) ?_
    refine upExpr_wpLevelListEq hLLEq (F := bytes stk (bytes64 (lkTriWords st) ++ tail) ⋆ pb.mem)
      (by unfold eqStkMem at hm; fperm hm) husa husb fun rL regs1 m1 hgeom1 hm1 => ?_
    have hwf1 := hwf.withGeom hgeom1
    have hm1' : eqStkMem rt psRaw stk regs1 live0 psCap stkCap pb
        (bytes64 (lkTriWords st) ++ tail) mR m1 := by unfold eqStkMem; fperm hm1
    wp_cmp
    by_cases hr1 : rL = 1#32
    · subst hr1; refine eq2_cmp_f (by decide) ?_
      refine wp_join_state (ts := [i32, i32])
        (α := List RegionEntry × EqPsetBuf psRaw psCap) (fun _ => (res, done, ()))
        (fun s m' =>
          EqActiveRo rt psRaw regs0 live0 psCap mR
            cap stk top ca cb (.const na usa) (.const nb usb) st s.1 stkCap s.2 tail m')
        (fun _ ⟨regs', pb'⟩ m' ha => hPop regs' pb' m' ha) fun Jm hJm => ?_
      wp_cmp
      by_cases hm0 : memo = 0#32
      · subst hm0
        exact eq2_cmp_f (by decide) (hJm (regs1, pb) m1 ⟨hwf1, hmemA', hmemB', hstMem, hm1'⟩)
      · refine eq2_cmp_t (bne_iff_ne.mpr hm0) ?_
        apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
        refine eqPset_insert_step (R := bytes stk (bytes64 (lkTriWords st) ++ tail) ⋆ Eq mR)
          hwf1.pbWf (by unfold eqStkMem at hm1'; fperm hm1')
          fun rI regs2 pb2 m2 hgeom2 hpbWf2 hm2 _ => ?_
        have hwf2 := hwf1.withPset hgeom2 hpbWf2
        have hm2' : eqStkMem rt psRaw stk regs2 live0 psCap stkCap pb2
            (bytes64 (lkTriWords st) ++ tail) mR m2 := by unfold eqStkMem; fperm hm2
        wp_cmp
        by_cases hr2 : rI = 2#32
        · subst hr2; exact eq2_cmp_t rfl (hB 2#32 regs2 pb2 m2 (eqStkWf_toBrkRo hwf2) hm2')
        · exact eq2_cmp_f (beq_false_of_ne hr2)
            (hJm (regs2, pb2) m2 ⟨hwf2, hmemA', hmemB', hstMem, hm2'⟩)
    · exact eq2_cmp_t (bne_iff_ne.mpr hr1) (hB rL regs1 pb m1 (eqStkWf_toBrkRo hwf1) hm1')

private theorem eqCoreRo_appSpine_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec)
    (hCont : Γ.Has "lk_pset_contains" lkPsetContainsSpec)
    {rt psRaw cap0 stk0 top0 ca0 cb0 : BitVec 64} {res0 done0 memo0 : BitVec 32}
    {regs0 regsInit : List RegionEntry} {live0 : AllocMap} {psCap stkCap0 : Nat}
    {pb : EqPsetBuf psRaw psCap} {st0 : List LkEqItem} {tail0 : List UInt8}
    {fa0 aa0 fb0 ab0 : LkExpr} {mR m0 : Mem 64}
    {B L Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]} (hd0 : done0 = 0#32)
    (hAct0 : EqActiveRo rt psRaw regs0 live0 psCap mR
      cap0 stk0 top0 ca0 cb0 (.app fa0 aa0) (.app fb0 ab0) st0 regsInit stkCap0 pb tail0 m0)
    (hB : ∀ cap stk top ca cb r regs stkCap bs m',
      EqBrkRoInv regs0 live0 psRaw psCap stk regs stkCap pb bs →
      eqStkMem rt psRaw stk regs live0 psCap stkCap pb bs mR m' →
      B (cap, stk, top, ca, cb, r, 1#32, ()) m')
    (hL : ∀ cap stk top ca cb curA curB st regs stkCap tail m',
      lkExprSize curA + lkExprSize curB + lkEqStackWeight st <
        lkExprSize (.app fa0 aa0) + lkExprSize (.app fb0 ab0) + lkEqStackWeight st0 →
      EqActiveRo rt psRaw regs0 live0 psCap mR
        cap stk top ca cb curA curB st regs stkCap pb tail m' →
      L (cap, stk, top, ca, cb, res0, done0, ()) m')
    (hPop : ∀ cap stk top ca cb curA curB st regs stkCap tail m',
      lkEqStackWeight st + 1 <
        lkExprSize (.app fa0 aa0) + lkExprSize (.app fb0 ab0) + lkEqStackWeight st0 + 1 →
      EqActiveRo rt psRaw regs0 live0 psCap mR
        cap stk top ca cb curA curB st regs stkCap pb tail m' →
      Jpop (cap, stk, top, ca, cb, res0, done0, ()) m') :
    wp Γ Q X (appSpineExpr rt psRaw cap0 stk0 top0 ca0 cb0 res0 done0 memo0 B L Jpop) m0 := by
  let w0 := lkExprSize (.app fa0 aa0) + lkExprSize (.app fb0 ab0) + lkEqStackWeight st0
  let OutS := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
    BitVec 32 × BitVec 32 × LkExpr × LkExpr × List LkEqItem × List RegionEntry × Nat × List UInt8
  dsimp only [appSpineExpr, optMarkAddExpr, exclPairExpr, j7]
  refine wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32, i32, i32]) (α := OutS)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
      s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1, ()))
    (fun s m' =>
      let (cap, stk, top, ca, cb, r, dn, sd, _cm, curA, curB, st, regs, stkCap, tl) := s
      if dn ≠ 0#32 then
        dn = 1#32 ∧ EqBrkRoInv regs0 live0 psRaw psCap stk regs stkCap pb tl ∧
        eqStkMem rt psRaw stk regs live0 psCap stkCap pb tl mR m'
      else
        r = res0 ∧ dn = done0 ∧ lkExprSize curA + lkExprSize curB + lkEqStackWeight st < w0 ∧
        (sd = 2#32 ∨ sd = 1#32) ∧
        EqActiveRo rt psRaw regs0 live0 psCap mR
          cap stk top ca cb curA curB st regs stkCap pb tl m') ?_ fun Jout hJout => ?_
  · rintro _ ⟨cap, stk, top, ca, cb, r, dn, sd, cm, curA, curB, st, regs, stkCap, tl⟩ m' hInv
    dsimp only at hInv; simp only [Blocks.get]; wp_cmp
    by_cases hdn : dn = 0#32
    · rw [ite_eq_right (not_not_intro hdn)] at hInv
      rcases hInv with ⟨rfl, rfl, hwLt, hsd, hAct⟩
      refine eq2_cmp_f (by simp [hdn]) ?_; wp_cmp
      rcases hsd with rfl | rfl
      · exact eq2_cmp_t rfl (hL cap stk top ca cb curA curB st regs stkCap tl m' hwLt hAct)
      · exact eq2_cmp_f (by decide) (hPop cap stk top ca cb curA curB st regs stkCap tl m'
          (by have := lkExprSize_pos curA; have := lkExprSize_pos curB; omega) hAct)
    · rw [ite_eq_left hdn] at hInv; rcases hInv with ⟨rfl, hb, hm'⟩
      exact eq2_cmp_t (by decide) (hB cap stk top ca cb r regs stkCap tl m' hb hm')
  · let SpS := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
      LkExpr × LkExpr × List LkEqItem × List RegionEntry × Nat × List UInt8
    refine wp_while_record_mem (ts := [i64, i64, i64, i64, i64, i32, i32]) (α := SpS)
      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, ()))
      (fun s => if s.2.2.2.2.2.1 = 0#32 then lkExprSize s.2.2.2.2.2.2.2.1 + 1 else 0)
      (fun s m' =>
        let (cap, stk, top, ca, cb, sd, _cm, curA, curB, st, regs, stkCap, tl) := s
        EqActiveRo rt psRaw regs0 live0 psCap mR
          cap stk top ca cb curA curB st regs stkCap pb tl m' ∧
        ((sd = 0#32 ∧ (∃ fa aa fb ab, curA = .app fa aa ∧ curB = .app fb ab) ∧
          lkExprSize curA + lkExprSize curB + lkEqStackWeight st ≤ w0) ∨
         ((sd = 2#32 ∨ sd = 1#32) ∧
          lkExprSize curA + lkExprSize curB + lkEqStackWeight st < w0)))
      (fun _ hJ => hJ (cap0, stk0, top0, ca0, cb0, 0#32, memo0, .app fa0 aa0, .app fb0 ab0,
        st0, regsInit, stkCap0, tail0) m0
        ⟨hAct0, Or.inl ⟨rfl, ⟨fa0, aa0, fb0, ab0, rfl, rfl⟩, Nat.le_refl _⟩⟩) ?_
    rintro _ ⟨cap, stk, top, ca, cb, sd, cm, curA, curB, st, regs, stkCap, tl⟩ m1 ⟨hAct, hSt⟩ ih
    simp only [Blocks.get]; wp_cmp
    rcases hSt with ⟨rfl, ⟨fa, aa, fb, ab, rfl, rfl⟩, hwLe⟩ | ⟨hsd, hwLt⟩
    · refine eq2_cmp_t rfl ?_
      rcases hAct with ⟨hwf, hmemA, hmemB, hstMem, hm1⟩
      have hmemA' := hmemA; have hmemB' := hmemB
      rcases hmemA with ⟨_, fpa, apa, _, _, _, _, hmA, hfa, haa⟩
      rcases hmemB with ⟨_, fpb, apb, _, _, _, _, hmB, hfb, hab⟩
      refine wp_join_state (ts := [i64, i64, i32, i32])
        (α := BitVec 64 × BitVec 64 × List RegionEntry × Nat × List UInt8)
        (fun s => (s.1, s.2.1, res0, done0, ()))
        (fun s m2 =>
          let (cap', stk', regs', stkCap', tl') := s
          EqStkWf regs0 regs' live0 psRaw cap' stk' top psCap stkCap' pb st tl' ∧
          top.toNat + 2 ≤ cap'.toNat ∧
          eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
            (bytes64 (lkTriWords st) ++ tl') mR m2) ?_ fun Jg hJg => ?_
      · rintro _ ⟨cap', stk', regs', stkCap', tl'⟩ m2 ⟨hwf2, htop2, hm2⟩
        refine wp_join_state (ts := [i64]) (α := BitVec 64 × List LkEqItem × List UInt8)
          (fun s => (s.1, ()))
          (fun s m3 =>
            let (topM, stM, tlM) := s
            EqStkWf regs0 regs' live0 psRaw cap' stk' topM psCap stkCap' pb stM tlM ∧
            topM.toNat + 1 ≤ cap'.toNat ∧
            stM = st ++ (if cm != 0#32 then [.mark ca cb (.app fa aa) (.app fb ab)] else []) ∧
            eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
              (bytes64 (lkTriWords stM) ++ tlM) mR m3) ?_ fun Jm hJm => ?_
        · rintro _ ⟨topM, stM, tlM⟩ m3 ⟨hwfM, htop1, hstM, hm3⟩
          have htopLt : topM.toNat < 2 ^ 59 := by have := hwfM.capLe; omega
          have htl24 : 24 ≤ tlM.length := by
            have := hwfM.totLen; have := hwfM.stLen; have := hwfM.stkCapLe; omega
          refine lkTriBufPushPairGetStep (ea := aa) (eb := ab) hGet (by bv_omega) (by bv_omega)
            (pk2_1 hmA) (pk2_1 hmB) hwfM.stLen htopLt htl24 hwfM.totLen hwfM.stkFit hm3
            fun m4 hm4 => ?_
          let stN := stM ++ [.pair apa apb aa ab]
          have hwfN := hwfM.push1 (.pair apa apb aa ab) htop1
          have hstMemN : EqStackRoMem mR stN := by
            dsimp only [stN]; rw [hstM]
            exact eqStackRoMem_push hstMem hmemA' hmemB'
              (fun _ h => by simp at h; subst h; exact ⟨haa, hab⟩)
          have hActN : EqActiveRo rt psRaw regs0 live0 psCap mR
              cap' stk' (topM + 1#64) fpa fpb fa fb stN regs' stkCap' pb (tlM.drop 24) m4 :=
            ⟨hwfN, hfa, hfb, hstMemN, hm4⟩
          have hwDrop : lkExprSize fa + lkExprSize fb + lkEqStackWeight stN < w0 := by
            have : lkEqStackWeight (if cm != 0#32 then [.mark ca cb (.app fa aa) (.app fb ab)]
                else []) ≤ 1 := by
              cases (cm != 0#32) <;> simp [lkEqStackWeight, lkEqItemWeight]
            dsimp only [stN]; rw [hstM, lkEqStackWeight_append, lkEqStackWeight_append]
            simp only [lkEqStackWeight, lkEqItemWeight, lkExprSize] at hwLe ⊢; omega
          have hmDec : lkExprSize fa + 1 < lkExprSize (.app fa aa) + 1 := by
            simp only [lkExprSize]; have := lkExprSize_pos aa; omega
          dsimp only [cGet]
          refine eq2_wpGet hGet (by bv_omega) (pk2_0 hmA) (eqStkMem_R hm4) ?_
          refine eq2_wpGet hGet (by bv_omega) (pk2_0 hmB) (eqStkMem_R hm4) ?_
          refine wp_join_state (ts := [i32, i32, i32, i32]) (α := BitVec 32 × BitVec 32)
            (fun s => (res0, done0, s.1, s.2, ()))
            (fun s m' => m' = m4 ∧
              ((s.1 = 0#32 ∧ ∃ f1 a1 f2 a2, fa = .app f1 a1 ∧ fb = .app f2 a2) ∨
               s.1 = 2#32 ∨ s.1 = 1#32)) ?_ fun Jnext hJnext => ?_
          · rintro _ ⟨sd', cm'⟩ m4' ⟨hm4', hs'⟩; subst m4'
            rcases hs' with ⟨rfl, happs⟩ | rfl | rfl
            · exact ih (cap', stk', topM + 1#64, fpa, fpb, 0#32, cm', fa, fb, stN, regs', stkCap',
                tlM.drop 24) m4 (by simp; omega) ⟨hActN, Or.inl ⟨rfl, happs, by omega⟩⟩
            · exact ih (cap', stk', topM + 1#64, fpa, fpb, 2#32, cm', fa, fb, stN, regs', stkCap',
                tlM.drop 24) m4 (by simp) ⟨hActN, Or.inr ⟨Or.inl rfl, hwDrop⟩⟩
            · exact ih (cap', stk', topM + 1#64, fpa, fpb, 1#32, cm', fa, fb, stN, regs', stkCap',
                tlM.drop 24) m4 (by simp) ⟨hActN, Or.inr ⟨Or.inr rfl, hwDrop⟩⟩
          · wp_cmp
            by_cases hfptr : fpa = fpb
            · subst hfptr
              exact eq2_cmp_t (by simp) (hJnext (1#32, cm) m4 ⟨rfl, Or.inr (Or.inr rfl)⟩)
            · refine eq2_cmp_f (beq_false_of_ne hfptr) ?_; dsimp only [cCall1]
              refine upExpr_wpHash hHash (eqStkMem_R hm4) hfa ?_
              refine upExpr_wpHash hHash (eqStkMem_R hm4) hfb ?_; wp_cmp
              by_cases hh : lkDataHash fa.data = lkDataHash fb.data
              · rw [hh]; refine eq2_cmp_f (by simp) ?_
                refine upExpr_wpTag hTag (eqStkMem_R hm4) hfa ?_
                refine upExpr_wpTag hTag (eqStkMem_R hm4) hfb ?_; wp_cmp
                by_cases ht : lkExprTag fa = lkExprTag fb
                · rw [ht]; refine eq2_cmp_f (by simp) ?_
                  refine wp_join_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
                    (fun s => (s.1, s.2, ()))
                    (fun s m' => m' = m4 ∧
                      ((s.1 = 0#32 ∧ ∃ f1 a1 f2 a2, fa = .app f1 a1 ∧ fb = .app f2 a2) ∨
                       s.1 = 2#32 ∨ s.1 = 1#32))
                    (fun _ s m' h => hJnext s m' h) fun Jtag hJtag => ?_
                  wp_cmp
                  by_cases ht5 : lkExprTag fb = 5#32
                  · rw [ht5]; refine eq2_cmp_f (by decide) ?_
                    have hfa5 : lkExprTag fa = 5#32 := ht.trans ht5
                    have happs : ∃ f1 a1 f2 a2, fa = .app f1 a1 ∧ fb = .app f2 a2 := by
                      cases fa <;> try simp [lkExprTag] at hfa5
                      cases fb <;> try simp [lkExprTag] at ht5
                      exact ⟨_, _, _, _, rfl, rfl⟩
                    refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun s => (s, ()))
                      (fun _ m' => m' = m4) ?_ fun Jcm hJcm => ?_
                    · rintro _ cm' m4' hm4'; subst m4'
                      refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun s => (s, ()))
                        (fun s m' => m' = m4 ∧ (s = 0#32 ∨ s = 1#32))
                        (fun _ sd' m4' ⟨h4', hsd'⟩ => by
                          subst m4'
                          rcases hsd' with rfl | rfl
                          · exact hJtag (0#32, cm') m4 ⟨rfl, Or.inl ⟨rfl, happs⟩⟩
                          · exact hJtag (1#32, cm') m4 ⟨rfl, Or.inr (Or.inr rfl)⟩)
                        fun Jsd hJsd => ?_
                      wp_cmp
                      by_cases hcm0 : cm' = 0#32
                      · subst hcm0; exact eq2_cmp_f (by decide) (hJsd 0#32 m4 ⟨rfl, Or.inl rfl⟩)
                      · refine eq2_cmp_t (bne_iff_ne.mpr hcm0) ?_
                        dsimp only [cCall3]; apply wp_call_of_spec; apply hCont
                        dsimp only [vals, Arg.val]
                        refine eqPset_contains_step (R := MultiHeapInv rt regs'
                          (eqStkLive live0 psRaw psCap stk' stkCap' pb) ⋆
                          bytes stk' (bytes64 (lkTriWords stN) ++ tlM.drop 24) ⋆ Eq mR)
                          hwfN.pbWf (by unfold eqStkMem at hm4; fperm hm4) fun r hr => ?_
                        wp_cmp
                        rcases hr with rfl | ⟨rfl, _⟩
                        · exact eq2_cmp_f (by decide) (hJsd 0#32 m4 ⟨rfl, Or.inl rfl⟩)
                        · exact eq2_cmp_t (by decide) (hJsd 1#32 m4 ⟨rfl, Or.inr rfl⟩)
                    · refine upExpr_wpIsExcl hExcl (eqStkMem_R hm4) hfa fun b1 hb1 => ?_; wp_cmp
                      rcases hb1 with rfl | rfl
                      · refine eq2_cmp_t rfl ?_
                        refine upExpr_wpIsExcl hExcl (eqStkMem_R hm4) hfb fun b2 hb2 => ?_; wp_cmp
                        rcases hb2 with rfl | rfl
                        · exact eq2_cmp_t rfl (hJcm 1#32 m4 rfl)
                        · exact eq2_cmp_f (by decide) (hJcm 0#32 m4 rfl)
                      · exact eq2_cmp_f (by decide) (hJcm 0#32 m4 rfl)
                  · exact eq2_cmp_t (bne_iff_ne.mpr ht5)
                      (hJtag (2#32, cm) m4 ⟨rfl, Or.inr (Or.inl rfl)⟩)
                · refine eq2_cmp_t (bne_iff_ne.mpr ht) ?_
                  exact hJout (cap', stk', topM + 1#64, fpa, fpb, 0#32, 1#32, 0#32, cm, fa, fb,
                    stN, regs', stkCap', bytes64 (lkTriWords stN) ++ tlM.drop 24) m4
                    (by dsimp only; rw [ite_eq_left (by decide)]
                        exact ⟨rfl, eqStkWf_toBrkRo hwfN, hm4⟩)
              · refine eq2_cmp_t (bne_iff_ne.mpr hh) ?_
                exact hJout (cap', stk', topM + 1#64, fpa, fpb, 0#32, 1#32, 0#32, cm, fa, fb,
                  stN, regs', stkCap', bytes64 (lkTriWords stN) ++ tlM.drop 24) m4
                  (by dsimp only; rw [ite_eq_left (by decide)]
                      exact ⟨rfl, eqStkWf_toBrkRo hwfN, hm4⟩)
        · exact eq2OptPushMarkAdd_wp (ea := .app fa aa) (eb := .app fb ab) (by decide) htop2 hwf2
            hm2 fun tM sM lM m3 hwfM htop1 hstM hm3 => hJm (tM, sM, lM) m3 ⟨hwfM, htop1, hstM, hm3⟩
      · exact lkTriBufReallocAdd hRealloc (by decide) hwf hm1
          (fun m' hm' => hJout (cap, stk, top, ca, cb, 2#32, 1#32, 0#32, cm, .app fa aa,
            .app fb ab, st, regs, stkCap, bytes64 (lkTriWords st) ++ tl) m'
            (by dsimp only; rw [ite_eq_left (by decide)]; exact ⟨rfl, eqStkWf_toBrkRo hwf, hm'⟩))
          fun cap' stk' regs' stkCap' tl' m2 hwf2 htop2 hm2 =>
            hJg (cap', stk', regs', stkCap', tl') m2 ⟨hwf2, htop2, hm2⟩
    · have hne0 : sd ≠ 0#32 := by rcases hsd with rfl | rfl <;> decide
      refine eq2_cmp_f (beq_false_of_ne hne0) ?_
      exact hJout (cap, stk, top, ca, cb, res0, done0, sd, cm, curA, curB, st, regs, stkCap, tl)
        m1 (by dsimp only; rw [ite_eq_right (not_not_intro hd0)]
               exact ⟨rfl, rfl, hwLt, hsd, hAct⟩)

private theorem eqCoreRo_lamForall_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    {rt pool psRaw cap stk top ca cb : BitVec 64} {compare_bi res done memo : BitVec 32}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {curA curB : LkExpr} {mR m : Mem 64} {B L : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hAct : EqActiveRo rt psRaw regs0 live0 psCap mR
      cap stk top ca cb curA curB st regs stkCap pb tail m)
    (hTag : (lkExprTag curA = 6#32 ∧ lkExprTag curB = 6#32) ∨
            (lkExprTag curA = 7#32 ∧ lkExprTag curB = 7#32))
    (hB : ∀ r bs m', EqBrkRoInv regs0 live0 psRaw psCap stk regs stkCap pb bs →
      eqStkMem rt psRaw stk regs live0 psCap stkCap pb bs mR m' →
      B (cap, stk, top, ca, cb, r, 1#32, ()) m')
    (hL : ∀ cap' stk' top' na nb ea eb st' regs' stkCap' tail' m',
      lkExprSize ea + lkExprSize eb + lkEqStackWeight st' <
        lkExprSize curA + lkExprSize curB + lkEqStackWeight st →
      EqActiveRo rt psRaw regs0 live0 psCap mR
        cap' stk' top' na nb ea eb st' regs' stkCap' pb tail' m' →
      L (cap', stk', top', na, nb, res, done, ()) m') :
    wp Γ Q X (lamForallExpr rt pool cap stk top ca cb compare_bi res done memo B L) m := by
  rcases hAct with ⟨hwf, hmemA, hmemB, hstMem, hm⟩
  have hUnpack : ∃ (na nb : LkName) (ta tb ba bb : LkExpr) (bia bib : LkBinderInfo)
      (hdrA hdrB : LeanObjHdr) (npa npb tpa tpb bpa bpb : BitVec 64) (RA RB : Mem 64 → Prop),
      isTaggedScalar ca = false ∧ isTaggedScalar cb = false ∧
      (hdrA.tag = 6#8 ∨ hdrA.tag = 7#8) ∧ (hdrB.tag = 6#8 ∨ hdrB.tag = 7#8) ∧
      (LeanObjHdr.bytesRep.atPtr ca hdrA ⋆ cell64 (ca + 8#64) npa ⋆ cell64 (ca + 16#64) tpa ⋆
        cell64 (ca + 24#64) bpa ⋆ cell64 (ca + 32#64) curA.data ⋆
        cell (t := i8) (ca + 40#64) bia.toU8 ⋆ RA) mR ∧
      (LeanObjHdr.bytesRep.atPtr cb hdrB ⋆ cell64 (cb + 8#64) npb ⋆ cell64 (cb + 16#64) tpb ⋆
        cell64 (cb + 24#64) bpb ⋆ cell64 (cb + 32#64) curB.data ⋆
        cell (t := i8) (cb + 40#64) bib.toU8 ⋆ RB) mR ∧
      UpNameAt mR npa na ∧ UpNameAt mR npb nb ∧ UpExprAt mR tpa ta ∧ UpExprAt mR tpb tb ∧
      UpExprAt mR bpa ba ∧ UpExprAt mR bpb bb ∧
      lkExprSize curA = lkExprSize ta + lkExprSize ba + 1 ∧
      lkExprSize curB = lkExprSize tb + lkExprSize bb + 1 := by
    rcases hTag with ⟨ha6, hb6⟩ | ⟨ha7, hb7⟩
    · cases curA <;> try simp [lkExprTag] at ha6
      cases curB <;> try simp [lkExprTag] at hb6
      rcases hmemA with ⟨hdrA, npa, tpa, bpa, RA, hnsa, hta, _, hmA, hna, htaM, hbaM⟩
      rcases hmemB with ⟨hdrB, npb, tpb, bpb, RB, hnsb, htb, _, hmB, hnb, htbM, hbbM⟩
      exact ⟨_, _, _, _, _, _, _, _, hdrA, hdrB, npa, npb, tpa, tpb, bpa, bpb, RA, RB, hnsa, hnsb,
        Or.inl hta, Or.inl htb, hmA, hmB, hna, hnb, htaM, htbM, hbaM, hbbM, rfl, rfl⟩
    · cases curA <;> try simp [lkExprTag] at ha7
      cases curB <;> try simp [lkExprTag] at hb7
      rcases hmemA with ⟨hdrA, npa, tpa, bpa, RA, hnsa, hta, _, hmA, hna, htaM, hbaM⟩
      rcases hmemB with ⟨hdrB, npb, tpb, bpb, RB, hnsb, htb, _, hmB, hnb, htbM, hbbM⟩
      exact ⟨_, _, _, _, _, _, _, _, hdrA, hdrB, npa, npb, tpa, tpb, bpa, bpb, RA, RB, hnsa, hnsb,
        Or.inr hta, Or.inr htb, hmA, hmB, hna, hnb, htaM, htbM, hbaM, hbbM, rfl, rfl⟩
  obtain ⟨na, nb, ta, tb, ba, bb, bia, bib, hdrA, hdrB, npa, npb, tpa, tpb, bpa, bpb, RA, RB,
    hnsa, hnsb, hta, htb, hmA, hmB, hna, hnb, htaM, htbM, hbaM, hbbM, hszA, hszB⟩ := hUnpack
  dsimp only [lamForallExpr, optMarkAddExpr, cGet, cCall1, cCall3, j7]
  refine wp_join_state (ts := [i32, i32]) (α := Unit) (fun _ => (res, done, ()))
    (fun _ m1 => m1 = m) ?_ fun Jbi hJbi => ?_
  · rintro _ _ m1 hm1; subst m1
    refine wp_join_state (ts := [i64, i64, i32, i32])
      (α := BitVec 64 × BitVec 64 × List RegionEntry × Nat × List UInt8)
      (fun s => (s.1, s.2.1, res, done, ()))
      (fun s m2 =>
        let (cap', stk', regs', stkCap', tl') := s
        EqStkWf regs0 regs' live0 psRaw cap' stk' top psCap stkCap' pb st tl' ∧
        top.toNat + 2 ≤ cap'.toNat ∧
        eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
          (bytes64 (lkTriWords st) ++ tl') mR m2) ?_ fun Jg hJg => ?_
    · rintro _ ⟨cap', stk', regs', stkCap', tl'⟩ m2 ⟨hwf2, htop2, hm2⟩
      refine wp_join_state (ts := [i64]) (α := BitVec 64 × List LkEqItem × List UInt8)
        (fun s => (s.1, ()))
        (fun s m3 =>
          let (topM, stM, tlM) := s
          EqStkWf regs0 regs' live0 psRaw cap' stk' topM psCap stkCap' pb stM tlM ∧
          topM.toNat + 1 ≤ cap'.toNat ∧
          stM = st ++ (if memo != 0#32 then [.mark ca cb curA curB] else []) ∧
          eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
            (bytes64 (lkTriWords stM) ++ tlM) mR m3) ?_ fun Jm hJm => ?_
      · rintro _ ⟨topM, stM, tlM⟩ m3 ⟨hwfM, htop1, hstM, hm3⟩
        have htopLt : topM.toNat < 2 ^ 59 := by have := hwfM.capLe; omega
        have htl24 : 24 ≤ tlM.length := by
          have := hwfM.totLen; have := hwfM.stLen; have := hwfM.stkCapLe; omega
        refine lkTriBufPushPairGetStep (ea := ba) (eb := bb) hGet (by bv_omega) (by bv_omega)
          (pkB3_2 hmA) (pkB3_2 hmB) hwfM.stLen htopLt htl24 hwfM.totLen hwfM.stkFit hm3
          fun m4 hm4 => ?_
        refine eq2_wpGet hGet (by bv_omega) (pkB3_1 hmA) (eqStkMem_R hm4) ?_
        refine eq2_wpGet hGet (by bv_omega) (pkB3_1 hmB) (eqStkMem_R hm4) ?_
        let stN := stM ++ [.pair bpa bpb ba bb]
        have hwfN := hwfM.push1 (.pair bpa bpb ba bb) htop1
        have hstMemN : EqStackRoMem mR stN := by
          dsimp only [stN]; rw [hstM]
          exact eqStackRoMem_push hstMem hmemA hmemB
            (fun _ h => by simp at h; subst h; exact ⟨hbaM, hbbM⟩)
        refine hL cap' stk' (topM + 1#64) tpa tpb ta tb stN regs' stkCap' (tlM.drop 24) m4 ?_
          ⟨hwfN, htaM, htbM, hstMemN, hm4⟩
        have : lkEqStackWeight (if memo != 0#32 then [.mark ca cb curA curB] else []) ≤ 1 := by
          cases (memo != 0#32) <;> simp [lkEqStackWeight, lkEqItemWeight]
        dsimp only [stN]; rw [hstM, lkEqStackWeight_append, lkEqStackWeight_append]
        simp only [lkEqStackWeight, lkEqItemWeight]; omega
      · exact eq2OptPushMarkAdd_wp (ea := curA) (eb := curB) (by decide) htop2 hwf2 hm2
          fun tM sM lM m3 hwfM htop1 hstM hm3 => hJm (tM, sM, lM) m3 ⟨hwfM, htop1, hstM, hm3⟩
    · exact lkTriBufReallocAdd hRealloc (by decide) hwf hm
        (fun m' hm' => hB 2#32 (bytes64 (lkTriWords st) ++ tail) m' (eqStkWf_toBrkRo hwf) hm')
        fun cap' stk' regs' stkCap' tl' m2 hwf2 htop2 hm2 =>
          hJg (cap', stk', regs', stkCap', tl') m2 ⟨hwf2, htop2, hm2⟩
  · wp_cmp
    by_cases hcbi : compare_bi = 0#32
    · subst hcbi; exact eq2_cmp_f (by decide) (hJbi () m rfl)
    · refine eq2_cmp_t (bne_iff_ne.mpr hcbi) ?_
      refine eq2_wpBinderInfo hBI (eqStkMem_R hm) hnsa hta (pkB3_bi hmA) ?_
      refine eq2_wpBinderInfo hBI (eqStkMem_R hm) hnsb htb (pkB3_bi hmB) ?_; wp_cmp
      by_cases hbi : bia = bib
      · subst hbi; refine eq2_cmp_f (by simp) ?_
        refine eq2_wpGet hGet (by bv_omega) (pkB3_0 hmA) (eqStkMem_R hm) ?_
        refine eq2_wpGet hGet (by bv_omega) (pkB3_0 hmB) (eqStkMem_R hm) ?_
        refine upExpr_wpNEq hNEq (eqStkMem_R hm) hna hnb fun rn => ?_; wp_cmp
        by_cases hrn : rn = 0#32
        · subst hrn
          exact eq2_cmp_t rfl (hB 0#32 (bytes64 (lkTriWords st) ++ tail) m (eqStkWf_toBrkRo hwf) hm)
        · exact eq2_cmp_f (beq_false_of_ne hrn) (hJbi () m rfl)
      · have hbiNe : bia.toU8.setWidth 32 ≠ bib.toU8.setWidth 32 :=
          fun h => hbi ((lkBinderInfo_toU8_w32_eq_iff bia bib).mp h)
        exact eq2_cmp_t (bne_iff_ne.mpr hbiNe)
          (hB 0#32 (bytes64 (lkTriWords st) ++ tail) m (eqStkWf_toBrkRo hwf) hm)

private theorem eqCoreRo_letE_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hND : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec)
    {rt pool psRaw cap stk top ca cb : BitVec 64} {compare_bi res done memo : BitVec 32}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {na nb : LkName} {ta tb va vb ba bb : LkExpr} {nda ndb : Bool} {mR m : Mem 64}
    {B L : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hAct : EqActiveRo rt psRaw regs0 live0 psCap mR
      cap stk top ca cb (.letE na ta va ba nda) (.letE nb tb vb bb ndb) st regs stkCap pb tail m)
    (hB : ∀ r bs m', EqBrkRoInv regs0 live0 psRaw psCap stk regs stkCap pb bs →
      eqStkMem rt psRaw stk regs live0 psCap stkCap pb bs mR m' →
      B (cap, stk, top, ca, cb, r, 1#32, ()) m')
    (hL : ∀ cap' stk' top' pa pb' ea eb st' regs' stkCap' tail' m',
      lkExprSize ea + lkExprSize eb + lkEqStackWeight st' <
        lkExprSize (.letE na ta va ba nda) + lkExprSize (.letE nb tb vb bb ndb) +
          lkEqStackWeight st →
      EqActiveRo rt psRaw regs0 live0 psCap mR
        cap' stk' top' pa pb' ea eb st' regs' stkCap' pb tail' m' →
      L (cap', stk', top', pa, pb', res, done, ()) m') :
    wp Γ Q X (letEExpr rt pool cap stk top ca cb compare_bi res done memo B L) m := by
  rcases hAct with ⟨hwf, hmemA, hmemB, hstMem, hm⟩
  rcases hmemA with ⟨hdrA, npa, tpa, vpa, bpa, RA, hnsa, hta, hothA, hmA, hna, htaM, hvaM, hbaM⟩
  rcases hmemB with ⟨hdrB, npb, tpb, vpb, bpb, RB, hnsb, htb, hothB, hmB, hnb, htbM, hvbM, hbbM⟩
  have hmemA' : UpExprAt mR ca (.letE na ta va ba nda) :=
    ⟨hdrA, npa, tpa, vpa, bpa, RA, hnsa, hta, hothA, hmA, hna, htaM, hvaM, hbaM⟩
  have hmemB' : UpExprAt mR cb (.letE nb tb vb bb ndb) :=
    ⟨hdrB, npb, tpb, vpb, bpb, RB, hnsb, htb, hothB, hmB, hnb, htbM, hvbM, hbbM⟩
  dsimp only [letEExpr, optMarkAddExpr, cGet, cCall1, cCall3, j7]
  refine eq2_wpLetNondep hND (eqStkMem_R hm) hnsa hta (pkB4_nd hmA) ?_
  refine eq2_wpLetNondep hND (eqStkMem_R hm) hnsb htb (pkB4_nd hmB) ?_; wp_cmp
  by_cases hnd : nda = ndb
  · subst hnd; refine eq2_cmp_f (by simp) ?_
    refine wp_join_state (ts := [i32, i32]) (α := Unit) (fun _ => (res, done, ()))
      (fun _ m1 => m1 = m) ?_ fun Jnm hJnm => ?_
    · rintro _ _ m1 hm1; subst m1
      refine wp_join_state (ts := [i64, i64, i32, i32])
        (α := BitVec 64 × BitVec 64 × List RegionEntry × Nat × List UInt8)
        (fun s => (s.1, s.2.1, res, done, ()))
        (fun s m2 =>
          let (cap', stk', regs', stkCap', tl') := s
          EqStkWf regs0 regs' live0 psRaw cap' stk' top psCap stkCap' pb st tl' ∧
          top.toNat + 3 ≤ cap'.toNat ∧
          eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
            (bytes64 (lkTriWords st) ++ tl') mR m2) ?_ fun Jg hJg => ?_
      · rintro _ ⟨cap', stk', regs', stkCap', tl'⟩ m2 ⟨hwf2, htop3, hm2⟩
        refine wp_join_state (ts := [i64]) (α := BitVec 64 × List LkEqItem × List UInt8)
          (fun s => (s.1, ()))
          (fun s m3 =>
            let (topM, stM, tlM) := s
            EqStkWf regs0 regs' live0 psRaw cap' stk' topM psCap stkCap' pb stM tlM ∧
            topM.toNat + 2 ≤ cap'.toNat ∧
            stM = st ++ (if memo != 0#32 then
              [.mark ca cb (.letE na ta va ba nda) (.letE nb tb vb bb nda)] else []) ∧
            eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
              (bytes64 (lkTriWords stM) ++ tlM) mR m3) ?_ fun Jm hJm => ?_
        · rintro _ ⟨topM, stM, tlM⟩ m3 ⟨hwfM, htop2, hstM, hm3⟩
          have htopLt1 : topM.toNat < 2 ^ 59 := by have := hwfM.capLe; omega
          have htl48 : 48 ≤ tlM.length := by
            have := hwfM.totLen; have := hwfM.stLen; have := hwfM.stkCapLe; omega
          refine lkTriBufPushPairGetStep (ea := ba) (eb := bb) hGet (by bv_omega) (by bv_omega)
            (pkB4_3 hmA) (pkB4_3 hmB) hwfM.stLen htopLt1 (by omega) hwfM.totLen hwfM.stkFit hm3
            fun m4 hm4 => ?_
          have hwf4 := hwfM.push1 (.pair bpa bpb ba bb) (by omega)
          have htopLt2 : (topM + 1#64).toNat < 2 ^ 59 := by
            have := hwf4.topLe; have := hwf4.capLe; omega
          have htl24 : 24 ≤ (tlM.drop 24).length := by rw [List.length_drop]; omega
          refine lkTriBufPushPairGetStep (ea := va) (eb := vb) hGet (by bv_omega) (by bv_omega)
            (pkB4_2 hmA) (pkB4_2 hmB) hwf4.stLen htopLt2 htl24 hwf4.totLen hwf4.stkFit hm4
            fun m5 hm5 => ?_
          refine eq2_wpGet hGet (by bv_omega) (pkB4_1 hmA) (eqStkMem_R hm5) ?_
          refine eq2_wpGet hGet (by bv_omega) (pkB4_1 hmB) (eqStkMem_R hm5) ?_
          let stN := stM ++ [.pair bpa bpb ba bb] ++ [.pair vpa vpb va vb]
          have hwfN := hwf4.push1 (.pair vpa vpb va vb)
            (by rw [bv64_add1_toNat (by have := hwfM.capLe; omega)]; omega)
          have hstEq : stN = st ++ (if memo != 0#32 then
              [.mark ca cb (.letE na ta va ba nda) (.letE nb tb vb bb nda)] else []) ++
              [.pair bpa bpb ba bb, .pair vpa vpb va vb] := by
            dsimp only [stN]; rw [hstM, List.append_assoc]; rfl
          have hstMemN : EqStackRoMem mR stN := by
            rw [hstEq]
            exact eqStackRoMem_push hstMem hmemA' hmemB' fun _ h => by
              simp at h; rcases h with rfl | rfl; exact ⟨hbaM, hbbM⟩; exact ⟨hvaM, hvbM⟩
          refine hL cap' stk' (topM + 1#64 + 1#64) tpa tpb ta tb stN regs' stkCap'
            ((tlM.drop 24).drop 24) m5 ?_ ⟨hwfN, htaM, htbM, hstMemN, hm5⟩
          have : lkEqStackWeight (if memo != 0#32 then
              [.mark ca cb (.letE na ta va ba nda) (.letE nb tb vb bb nda)] else []) ≤ 1 := by
            cases (memo != 0#32) <;> simp [lkEqStackWeight, lkEqItemWeight]
          rw [hstEq, lkEqStackWeight_append, lkEqStackWeight_append]
          simp only [lkEqStackWeight, lkEqItemWeight, lkExprSize]; omega
        · exact eq2OptPushMarkAdd_wp (ea := .letE na ta va ba nda) (eb := .letE nb tb vb bb nda)
            (by decide) htop3 hwf2 hm2
            fun tM sM lM m3 hwfM htop2 hstM hm3 => hJm (tM, sM, lM) m3 ⟨hwfM, htop2, hstM, hm3⟩
      · exact lkTriBufReallocAdd hRealloc (by decide) hwf hm
          (fun m' hm' => hB 2#32 (bytes64 (lkTriWords st) ++ tail) m' (eqStkWf_toBrkRo hwf) hm')
          fun cap' stk' regs' stkCap' tl' m2 hwf2 htop3 hm2 =>
            hJg (cap', stk', regs', stkCap', tl') m2 ⟨hwf2, htop3, hm2⟩
    · wp_cmp
      by_cases hcbi : compare_bi = 0#32
      · subst hcbi; exact eq2_cmp_f (by decide) (hJnm () m rfl)
      · refine eq2_cmp_t (bne_iff_ne.mpr hcbi) ?_
        refine eq2_wpGet hGet (by bv_omega) (pkB4_0 hmA) (eqStkMem_R hm) ?_
        refine eq2_wpGet hGet (by bv_omega) (pkB4_0 hmB) (eqStkMem_R hm) ?_
        refine upExpr_wpNEq hNEq (eqStkMem_R hm) hna hnb fun rn => ?_; wp_cmp
        by_cases hrn : rn = 0#32
        · subst hrn
          exact eq2_cmp_t rfl (hB 0#32 (bytes64 (lkTriWords st) ++ tail) m (eqStkWf_toBrkRo hwf) hm)
        · exact eq2_cmp_f (beq_false_of_ne hrn) (hJnm () m rfl)
  · have hndNe : (if nda then 1#8 else 0#8).setWidth 32 ≠ (if ndb then 1#8 else 0#8).setWidth 32 :=
      fun h => hnd ((lkNondep_w32_eq_iff nda ndb).mp h)
    exact eq2_cmp_t (bne_iff_ne.mpr hndNe)
      (hB 0#32 (bytes64 (lkTriWords st) ++ tail) m (eqStkWf_toBrkRo hwf) hm)

private theorem eqCoreRo_mdata_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hMdEq : Γ.Has "lk_mdata_eq" lkMDataEqRoSafeSpec)
    {rt pool psRaw cap stk top ca cb : BitVec 64} {res done memo : BitVec 32}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {mda mdb : LkMData} {ea eb : LkExpr} {mR m : Mem 64}
    {B L : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hAct : EqActiveRo rt psRaw regs0 live0 psCap mR
      cap stk top ca cb (.mdata mda ea) (.mdata mdb eb) st regs stkCap pb tail m)
    (hB : ∀ r regs' bs m', EqBrkRoInv regs0 live0 psRaw psCap stk regs' stkCap pb bs →
      eqStkMem rt psRaw stk regs' live0 psCap stkCap pb bs mR m' →
      B (cap, stk, top, ca, cb, r, 1#32, ()) m')
    (hL : ∀ cap' stk' top' pa pb' st' regs' stkCap' tail' m',
      lkExprSize ea + lkExprSize eb + lkEqStackWeight st' <
        lkExprSize (.mdata mda ea) + lkExprSize (.mdata mdb eb) + lkEqStackWeight st →
      EqActiveRo rt psRaw regs0 live0 psCap mR
        cap' stk' top' pa pb' ea eb st' regs' stkCap' pb tail' m' →
      L (cap', stk', top', pa, pb', res, done, ()) m') :
    wp Γ Q X (mdataExpr rt pool cap stk top ca cb res done memo B L) m := by
  rcases hAct with ⟨hwf, hmemA, hmemB, hstMem, hm⟩
  rcases hmemA with ⟨hdrA, mpa, epa, RA, hnsa, hta, hothA, hmA, hma, hea⟩
  rcases hmemB with ⟨hdrB, mpb, epb, RB, hnsb, htb, hothB, hmB, hmb, heb⟩
  have hmemA' : UpExprAt mR ca (.mdata mda ea) :=
    ⟨hdrA, mpa, epa, RA, hnsa, hta, hothA, hmA, hma, hea⟩
  have hmemB' : UpExprAt mR cb (.mdata mdb eb) :=
    ⟨hdrB, mpb, epb, RB, hnsb, htb, hothB, hmB, hmb, heb⟩
  dsimp only [mdataExpr, optMarkEqExpr, cGet, cCall4, j7]
  refine eq2_wpGet hGet (by bv_omega) (pk2_0 hmA) (eqStkMem_R hm) ?_
  refine eq2_wpGet hGet (by bv_omega) (pk2_0 hmB) (eqStkMem_R hm) ?_
  refine upExpr_wpMDataEq hMdEq (F := bytes stk (bytes64 (lkTriWords st) ++ tail) ⋆ pb.mem)
    (by unfold eqStkMem at hm; fperm hm) hma hmb fun rM regs1 m1 hgeom1 hm1 => ?_
  have hwf1 := hwf.withGeom hgeom1
  have hm1' : eqStkMem rt psRaw stk regs1 live0 psCap stkCap pb
      (bytes64 (lkTriWords st) ++ tail) mR m1 := by unfold eqStkMem; fperm hm1
  wp_cmp
  by_cases hr1 : rM = 1#32
  · subst hr1; refine eq2_cmp_f (by decide) ?_
    refine wp_join_state (ts := [i64, i64, i64, i32, i32])
      (α := BitVec 64 × BitVec 64 × BitVec 64 × List LkEqItem × List RegionEntry × Nat ×
        List UInt8)
      (fun s => (s.1, s.2.1, s.2.2.1, res, done, ()))
      (fun s m2 =>
        let (cap', stk', top', st', regs', stkCap', tl') := s
        EqStkWf regs0 regs' live0 psRaw cap' stk' top' psCap stkCap' pb st' tl' ∧
        st' = st ++ (if memo != 0#32 then [.mark ca cb (.mdata mda ea) (.mdata mdb eb)] else []) ∧
        eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
          (bytes64 (lkTriWords st') ++ tl') mR m2) ?_ fun Jm hJm => ?_
    · rintro _ ⟨cap', stk', top', st', regs', stkCap', tl'⟩ m2 ⟨hwf2, hst', hm2⟩
      refine eq2_wpGet hGet (by bv_omega) (pk2_1 hmA) (eqStkMem_R hm2) ?_
      refine eq2_wpGet hGet (by bv_omega) (pk2_1 hmB) (eqStkMem_R hm2) ?_
      have hstMem' : EqStackRoMem mR st' := by
        rw [hst', ← List.append_nil (st ++ _)]
        exact eqStackRoMem_push hstMem hmemA' hmemB' (fun _ h => by cases h)
      refine hL cap' stk' top' epa epb st' regs' stkCap' tl' m2 ?_ ⟨hwf2, hea, heb, hstMem', hm2⟩
      have : lkEqStackWeight (if memo != 0#32 then
          [.mark ca cb (.mdata mda ea) (.mdata mdb eb)] else []) ≤ 1 := by
        cases (memo != 0#32) <;> simp [lkEqStackWeight, lkEqItemWeight]
      rw [hst', lkEqStackWeight_append]; simp only [lkExprSize]; omega
    · exact eq2OptPushMarkEq_wp hRealloc (ea := .mdata mda ea) (eb := .mdata mdb eb) hwf1 hm1'
        (fun m' hm' => hB 2#32 regs1 (bytes64 (lkTriWords st) ++ tail) m'
          (eqStkWf_toBrkRo hwf1) hm')
        fun cap' stk' top' st' regs' stkCap' tl' m2 hwf2 hst' hm2 =>
          hJm (cap', stk', top', st', regs', stkCap', tl') m2 ⟨hwf2, hst', hm2⟩
  · exact eq2_cmp_t (bne_iff_ne.mpr hr1)
      (hB rM regs1 (bytes64 (lkTriWords st) ++ tail) m1 (eqStkWf_toBrkRo hwf1) hm1')

private theorem eqCoreRo_proj_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" Env.ProofsUpstreamBase.lkNatBeqRoSpec)
    {rt pool psRaw cap stk top ca cb : BitVec 64} {res done memo : BitVec 32}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {sna snb : LkName} {ia ib : Nat} {ea eb : LkExpr} {mR m : Mem 64}
    {B L : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hAct : EqActiveRo rt psRaw regs0 live0 psCap mR
      cap stk top ca cb (.proj sna ia ea) (.proj snb ib eb) st regs stkCap pb tail m)
    (hB : ∀ r bs m', EqBrkRoInv regs0 live0 psRaw psCap stk regs stkCap pb bs →
      eqStkMem rt psRaw stk regs live0 psCap stkCap pb bs mR m' →
      B (cap, stk, top, ca, cb, r, 1#32, ()) m')
    (hL : ∀ cap' stk' top' pa pb' st' regs' stkCap' tail' m',
      lkExprSize ea + lkExprSize eb + lkEqStackWeight st' <
        lkExprSize (.proj sna ia ea) + lkExprSize (.proj snb ib eb) + lkEqStackWeight st →
      EqActiveRo rt psRaw regs0 live0 psCap mR
        cap' stk' top' pa pb' ea eb st' regs' stkCap' pb tail' m' →
      L (cap', stk', top', pa, pb', res, done, ()) m') :
    wp Γ Q X (projExpr rt pool cap stk top ca cb res done memo B L) m := by
  rcases hAct with ⟨hwf, hmemA, hmemB, hstMem, hm⟩
  rcases hmemA with ⟨hdrA, spa, ipa, epa, RA, hnsa, hta, hothA, hmA, hna, hia, hea⟩
  rcases hmemB with ⟨hdrB, spb, ipb, epb, RB, hnsb, htb, hothB, hmB, hnb, hib, heb⟩
  have hmemA' : UpExprAt mR ca (.proj sna ia ea) :=
    ⟨hdrA, spa, ipa, epa, RA, hnsa, hta, hothA, hmA, hna, hia, hea⟩
  have hmemB' : UpExprAt mR cb (.proj snb ib eb) :=
    ⟨hdrB, spb, ipb, epb, RB, hnsb, htb, hothB, hmB, hnb, hib, heb⟩
  dsimp only [projExpr, optMarkEqExpr, cGet, cCall3, j7]
  refine eq2_wpGet hGet (by bv_omega) (pk3_0 hmA) (eqStkMem_R hm) ?_
  refine eq2_wpGet hGet (by bv_omega) (pk3_0 hmB) (eqStkMem_R hm) ?_
  refine upExpr_wpNEq hNEq (eqStkMem_R hm) hna hnb fun rn => ?_; wp_cmp
  by_cases hrn : rn = 0#32
  · subst hrn
    exact eq2_cmp_t rfl (hB 0#32 (bytes64 (lkTriWords st) ++ tail) m (eqStkWf_toBrkRo hwf) hm)
  · refine eq2_cmp_f (beq_false_of_ne hrn) ?_
    refine eq2_wpGet hGet (by bv_omega) (pk3_1 hmA) (eqStkMem_R hm) ?_
    refine eq2_wpGet hGet (by bv_omega) (pk3_1 hmB) (eqStkMem_R hm) ?_
    refine upExpr_wpNatBeq hNatBeq (eqStkMem_R hm) hia hib fun rnat => ?_; wp_cmp
    by_cases hr0 : rnat = 0#64
    · subst hr0
      exact eq2_cmp_t rfl (hB 0#32 (bytes64 (lkTriWords st) ++ tail) m (eqStkWf_toBrkRo hwf) hm)
    · refine eq2_cmp_f (beq_false_of_ne hr0) ?_
      refine wp_join_state (ts := [i64, i64, i64, i32, i32])
        (α := BitVec 64 × BitVec 64 × BitVec 64 × List LkEqItem × List RegionEntry × Nat ×
          List UInt8)
        (fun s => (s.1, s.2.1, s.2.2.1, res, done, ()))
        (fun s m2 =>
          let (cap', stk', top', st', regs', stkCap', tl') := s
          EqStkWf regs0 regs' live0 psRaw cap' stk' top' psCap stkCap' pb st' tl' ∧
          st' = st ++ (if memo != 0#32 then
            [.mark ca cb (.proj sna ia ea) (.proj snb ib eb)] else []) ∧
          eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
            (bytes64 (lkTriWords st') ++ tl') mR m2) ?_ fun Jm hJm => ?_
      · rintro _ ⟨cap', stk', top', st', regs', stkCap', tl'⟩ m2 ⟨hwf2, hst', hm2⟩
        refine eq2_wpGet hGet (by bv_omega) (pk3_2 hmA) (eqStkMem_R hm2) ?_
        refine eq2_wpGet hGet (by bv_omega) (pk3_2 hmB) (eqStkMem_R hm2) ?_
        have hstMem' : EqStackRoMem mR st' := by
          rw [hst', ← List.append_nil (st ++ _)]
          exact eqStackRoMem_push hstMem hmemA' hmemB' (fun _ h => by cases h)
        refine hL cap' stk' top' epa epb st' regs' stkCap' tl' m2 ?_ ⟨hwf2, hea, heb, hstMem', hm2⟩
        have : lkEqStackWeight (if memo != 0#32 then
            [.mark ca cb (.proj sna ia ea) (.proj snb ib eb)] else []) ≤ 1 := by
          cases (memo != 0#32) <;> simp [lkEqStackWeight, lkEqItemWeight]
        rw [hst', lkEqStackWeight_append]; simp only [lkExprSize]; omega
      · exact eq2OptPushMarkEq_wp hRealloc (ea := .proj sna ia ea) (eb := .proj snb ib eb) hwf hm
          (fun m' hm' => hB 2#32 (bytes64 (lkTriWords st) ++ tail) m' (eqStkWf_toBrkRo hwf) hm')
          fun cap' stk' top' st' regs' stkCap' tl' m2 hwf2 hst' hm2 =>
            hJm (cap', stk', top', st', regs', stkCap', tl') m2 ⟨hwf2, hst', hm2⟩

private theorem eqCoreRo_nonLeaf_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec)
    (hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hND : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" Env.ProofsUpstreamBase.lkNatBeqRoSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hLLEq : Γ.Has "lk_level_list_eq" lkLevelListEqRoSafeSpec)
    (hMdEq : Γ.Has "lk_mdata_eq" lkMDataEqRoSafeSpec)
    (hCont : Γ.Has "lk_pset_contains" lkPsetContainsSpec)
    (hIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec)
    {rt pool psRaw cap stk top ca cb : BitVec 64} {compare_bi res done : BitVec 32}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {curA curB : LkExpr} {mR m : Mem 64}
    {B L Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]} (hd0 : done = 0#32)
    (hTagEq : lkExprTag curA = lkExprTag curB)
    (hNotLeaf : lkExprTag curA ≠ 0#32 ∧ lkExprTag curA ≠ 1#32 ∧ lkExprTag curA ≠ 2#32 ∧
      lkExprTag curA ≠ 3#32 ∧ lkExprTag curA ≠ 9#32)
    (hAct : EqActiveRo rt psRaw regs0 live0 psCap mR
      cap stk top ca cb curA curB st regs stkCap pb tail m)
    (hB : ∀ cap' stk' top' ca' cb' r regs' stkCap' pb' bs m',
      EqBrkRoInv regs0 live0 psRaw psCap stk' regs' stkCap' pb' bs →
      eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb' bs mR m' →
      B (cap', stk', top', ca', cb', r, 1#32, ()) m')
    (hL : ∀ cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m',
      lkExprSize ea + lkExprSize eb + lkEqStackWeight st' <
        lkExprSize curA + lkExprSize curB + lkEqStackWeight st →
      EqActiveRo rt psRaw regs0 live0 psCap mR
        cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m' →
      L (cap', stk', top', ca', cb', res, done, ()) m')
    (hPop : ∀ cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m',
      lkEqStackWeight st' + 1 <
        lkExprSize curA + lkExprSize curB + lkEqStackWeight st + 1 →
      EqActiveRo rt psRaw regs0 live0 psCap mR
        cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m' →
      Jpop (cap', stk', top', ca', cb', res, done, ()) m') :
    wp Γ Q X (nonLeafExpr rt pool psRaw cap stk top ca cb (lkExprTag curA) compare_bi res done
      B L Jpop) m := by
  dsimp only [nonLeafExpr, nonLeafBodyExpr, exclPairExpr, pass7, cCall1, cCall3, j7]
  refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun s => (s, ())) (fun _ m1 => m1 = m)
    ?_ fun J8 hJ8 => ?_
  · rintro _ memo m1 hm1; subst m1
    refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun s => (s, ()))
      (fun s m2 => m2 = m ∧ (s = 0#32 ∨ s = 1#32)) ?_ fun J9 hJ9 => ?_
    · rintro _ cached m2 ⟨hm2, hca⟩; subst m2
      refine eq2_wp_pass7 fun J10 hJ10 => ?_; wp_cmp
      rcases hca with rfl | rfl
      · refine eq2_cmp_t rfl ?_; refine eq2_wp_pass7 fun J11 hJ11 => ?_
        have hPop11 : ∀ cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m',
            lkEqStackWeight st' + 1 <
              lkExprSize curA + lkExprSize curB + lkEqStackWeight st + 1 →
            EqActiveRo rt psRaw regs0 live0 psCap mR
              cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m' →
            J11 (cap', stk', top', ca', cb', res, done, ()) m' :=
          fun cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m' hw ha =>
            hJ11 _ _ _ _ _ _ _ _ (hJ10 _ _ _ _ _ _ _ _ (hPop cap' stk' top' ca' cb' ea eb st' regs'
              stkCap' pb' tail' m' hw ha))
        have hB0 : ∀ r bs m', EqBrkRoInv regs0 live0 psRaw psCap stk regs stkCap pb bs →
            eqStkMem rt psRaw stk regs live0 psCap stkCap pb bs mR m' →
            B (cap, stk, top, ca, cb, r, 1#32, ()) m' :=
          fun r bs m' hb hm' => hB cap stk top ca cb r regs stkCap pb bs m' hb hm'
        have hL0 : ∀ cap' stk' top' pa pb' ea eb st' regs' stkCap' tl' m',
            lkExprSize ea + lkExprSize eb + lkEqStackWeight st' <
              lkExprSize curA + lkExprSize curB + lkEqStackWeight st →
            EqActiveRo rt psRaw regs0 live0 psCap mR
              cap' stk' top' pa pb' ea eb st' regs' stkCap' pb tl' m' →
            L (cap', stk', top', pa, pb', res, done, ()) m' :=
          fun cap' stk' top' pa pb' ea eb st' regs' stkCap' tl' m' hlt ha =>
            hL cap' stk' top' pa pb' ea eb st' regs' stkCap' pb tl' m' hlt ha
        cases curA with
        | bvar _ | fvar _ | mvar _ | sort _ | lit _ => simp [lkExprTag] at hNotLeaf
        | const na usa =>
          cases curB <;> try (simp [lkExprTag] at hTagEq)
          wp_cmp; refine eq2_cmp_t rfl ?_
          exact eqCoreRo_const_wp hGet hNEq hLLEq hIns hAct
            (fun r regs' pb' m' hb hm' => hB cap stk top ca cb r regs' stkCap pb' _ m' hb hm')
            fun regs' pb' m' ha => hPop11 cap stk top ca cb _ _ st regs' stkCap pb' tail m'
              (by simp [lkExprSize]) ha
        | app fa aa =>
          cases curB <;> try (simp [lkExprTag] at hTagEq)
          skip_tag; wp_cmp; refine eq2_cmp_t rfl ?_
          exact eqCoreRo_appSpine_wp hRealloc hGet hHash hTag hExcl hCont hd0 hAct
            (fun cap' stk' top' ca' cb' r regs' stkCap' bs m' hb hm' =>
              hB cap' stk' top' ca' cb' r regs' stkCap' pb bs m' hb hm')
            hL0 fun cap' stk' top' ca' cb' ea eb st' regs' stkCap' tl' m' hw ha =>
              hPop11 cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb tl' m' hw ha
        | lam na ta ba bia =>
          cases curB <;> try (simp [lkExprTag] at hTagEq)
          skip_tag; skip_tag
          refine wp_join_state (ts := []) (α := Unit) (fun _ => ()) (fun _ m1 => m1 = m)
            (fun _ _ m1 hm1 => by
              subst m1
              exact eqCoreRo_lamForall_wp hRealloc hGet hNEq hBI hAct (Or.inl ⟨rfl, rfl⟩) hB0 hL0)
            fun Jlf hJlf => ?_; wp_cmp; exact eq2_cmp_t rfl (hJlf () m rfl)
        | forallE na ta ba bia =>
          cases curB <;> try (simp [lkExprTag] at hTagEq)
          skip_tag; skip_tag
          refine wp_join_state (ts := []) (α := Unit) (fun _ => ()) (fun _ m1 => m1 = m)
            (fun _ _ m1 hm1 => by
              subst m1
              exact eqCoreRo_lamForall_wp hRealloc hGet hNEq hBI hAct (Or.inr ⟨rfl, rfl⟩) hB0 hL0)
            fun Jlf hJlf => ?_; skip_tag; wp_cmp; exact eq2_cmp_t rfl (hJlf () m rfl)
        | letE na ta va ba nda =>
          cases curB <;> try (simp [lkExprTag] at hTagEq)
          skip_tag; skip_tag
          refine eq2_wp_dead0 fun _ => ?_; skip_tag; skip_tag; wp_cmp; refine eq2_cmp_t rfl ?_
          exact eqCoreRo_letE_wp hRealloc hGet hNEq hND hAct hB0 hL0
        | mdata mda ea =>
          cases curB <;> try (simp [lkExprTag] at hTagEq)
          skip_tag; skip_tag
          refine eq2_wp_dead0 fun _ => ?_; skip_tag; skip_tag; skip_tag; wp_cmp
          refine eq2_cmp_t rfl ?_
          exact eqCoreRo_mdata_wp hRealloc hGet hMdEq hAct
            (fun r regs' bs m' hb hm' => hB cap stk top ca cb r regs' stkCap pb bs m' hb hm')
            fun cap' stk' top' pa pb' st' regs' stkCap' tl' m' hlt ha =>
              hL cap' stk' top' pa pb' _ _ st' regs' stkCap' pb tl' m' hlt ha
        | proj sna ia ea =>
          cases curB <;> try (simp [lkExprTag] at hTagEq)
          skip_tag; skip_tag
          refine eq2_wp_dead0 fun _ => ?_; skip_tag; skip_tag; skip_tag; skip_tag; wp_cmp
          refine eq2_cmp_t rfl ?_
          exact eqCoreRo_proj_wp hRealloc hGet hNEq hNatBeq hAct hB0
            fun cap' stk' top' pa pb' st' regs' stkCap' tl' m' hlt ha =>
              hL cap' stk' top' pa pb' _ _ st' regs' stkCap' pb tl' m' hlt ha
      · refine eq2_cmp_f (by decide) ?_
        exact hJ10 _ _ _ _ _ _ _ _ (hPop cap stk top ca cb curA curB st regs stkCap pb tail m
          (by have := lkExprSize_pos curA; have := lkExprSize_pos curB; omega) hAct)
    · wp_cmp
      by_cases hm0 : memo = 0#32
      · subst hm0; exact eq2_cmp_f (by decide) (hJ9 0#32 m ⟨rfl, Or.inl rfl⟩)
      · refine eq2_cmp_t (bne_iff_ne.mpr hm0) ?_
        apply wp_call_of_spec; apply hCont; dsimp only [vals, Arg.val]
        refine eqPset_contains_step (R := MultiHeapInv rt regs
          (eqStkLive live0 psRaw psCap stk stkCap pb) ⋆
          bytes stk (bytes64 (lkTriWords st) ++ tail) ⋆ Eq mR)
          hAct.1.pbWf (by have hm' := hAct.2.2.2.2; unfold eqStkMem at hm'; fperm hm')
          fun r hr => ?_
        wp_cmp
        rcases hr with rfl | ⟨rfl, _⟩
        · exact eq2_cmp_f (by decide) (hJ9 0#32 m ⟨rfl, Or.inl rfl⟩)
        · exact eq2_cmp_t (by decide) (hJ9 1#32 m ⟨rfl, Or.inr rfl⟩)
  · refine upExpr_wpIsExcl hExcl (eqStkMem_R hAct.2.2.2.2) hAct.2.1 fun b1 hb1 => ?_; wp_cmp
    rcases hb1 with rfl | rfl
    · refine eq2_cmp_t rfl ?_
      refine upExpr_wpIsExcl hExcl (eqStkMem_R hAct.2.2.2.2) hAct.2.2.1 fun b2 hb2 => ?_; wp_cmp
      rcases hb2 with rfl | rfl
      · exact eq2_cmp_t rfl (hJ8 1#32 m rfl)
      · exact eq2_cmp_f (by decide) (hJ8 0#32 m rfl)
    · exact eq2_cmp_f (by decide) (hJ8 0#32 m rfl)

private theorem eqCoreRo_loopStep_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec)
    (hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hND : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" Env.ProofsUpstreamBase.lkNatBeqRoSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hLevEq : Γ.Has "lk_level_eq" lkLevelEqRoSafeSpec)
    (hLLEq : Γ.Has "lk_level_list_eq" lkLevelListEqRoSafeSpec)
    (hLitEq : Γ.Has "lk_lit_eq" lkLitEqRoSafeSpec)
    (hMdEq : Γ.Has "lk_mdata_eq" lkMDataEqRoSafeSpec)
    (hCont : Γ.Has "lk_pset_contains" lkPsetContainsSpec)
    (hIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec)
    {rt pool psRaw cap stk top ca cb : BitVec 64} {compare_bi res done : BitVec 32}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {curA curB : LkExpr} {mR m : Mem 64}
    {B L Jpop : Cont [i64, i64, i64, i64, i64, i32, i32]} (hd0 : done = 0#32)
    (hAct : EqActiveRo rt psRaw regs0 live0 psCap mR
      cap stk top ca cb curA curB st regs stkCap pb tail m)
    (hB : ∀ cap' stk' top' ca' cb' r regs' stkCap' pb' bs m',
      EqBrkRoInv regs0 live0 psRaw psCap stk' regs' stkCap' pb' bs →
      eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb' bs mR m' →
      B (cap', stk', top', ca', cb', r, 1#32, ()) m')
    (hL : ∀ cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m',
      lkExprSize ea + lkExprSize eb + lkEqStackWeight st' <
        lkExprSize curA + lkExprSize curB + lkEqStackWeight st →
      EqActiveRo rt psRaw regs0 live0 psCap mR
        cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m' →
      L (cap', stk', top', ca', cb', res, done, ()) m')
    (hPop : ∀ cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m',
      lkEqStackWeight st' + 1 <
        lkExprSize curA + lkExprSize curB + lkEqStackWeight st + 1 →
      EqActiveRo rt psRaw regs0 live0 psCap mR
        cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tail' m' →
      Jpop (cap', stk', top', ca', cb', res, done, ()) m') :
    wp Γ Q X (loopStepExpr rt pool psRaw cap stk top ca cb compare_bi res done B L Jpop) m := by
  dsimp only [loopStepExpr, pass7, cGet, cCall1, cCall3, cCall4, j7]; wp_cmp
  by_cases hptr : ca = cb
  · subst hptr; refine eq2_cmp_f (by simp) ?_
    refine hPop cap stk top ca ca curA curB st regs stkCap pb tail m ?_ hAct
    have := lkExprSize_pos curA; have := lkExprSize_pos curB; omega
  · refine eq2_cmp_t (bne_iff_ne.mpr hptr) ?_
    refine upExpr_wpHash hHash (eqStkMem_R hAct.2.2.2.2) hAct.2.1 ?_
    refine upExpr_wpHash hHash (eqStkMem_R hAct.2.2.2.2) hAct.2.2.1 ?_; wp_cmp
    by_cases hh : lkDataHash curA.data = lkDataHash curB.data
    · rw [hh]; refine eq2_cmp_f (by simp) ?_
      refine upExpr_wpTag hTag (eqStkMem_R hAct.2.2.2.2) hAct.2.1 ?_
      refine upExpr_wpTag hTag (eqStkMem_R hAct.2.2.2.2) hAct.2.2.1 ?_; wp_cmp
      by_cases ht : lkExprTag curA = lkExprTag curB
      · rw [ht]; refine eq2_cmp_f (by simp) ?_
        refine eq2_wp_pass7 fun J1 hJ1 => ?_; wp_cmp
        by_cases ht0 : lkExprTag curB = 0#32
        · rw [ht0]; refine eq2_cmp_t rfl ?_; have ha0 : lkExprTag curA = 0#32 := ht.trans ht0
          cases curA <;> try (simp [lkExprTag] at ha0)
          cases curB <;> try (simp [lkExprTag] at ht0)
          rcases hAct.2.1 with ⟨_, ipa, _, _, _, _, hmA, hia⟩
          rcases hAct.2.2.1 with ⟨_, ipb, _, _, _, _, hmB, hib⟩
          refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmA) (eqStkMem_R hAct.2.2.2.2) ?_
          refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmB) (eqStkMem_R hAct.2.2.2.2) ?_
          refine upExpr_wpNatBeq hNatBeq (eqStkMem_R hAct.2.2.2.2) hia hib fun r => ?_; wp_cmp
          by_cases hr0 : r = 0#64
          · subst hr0
            exact eq2_cmp_t rfl (hB cap stk top ca cb 0#32 regs stkCap pb _ m
              (eqStkWf_toBrkRo hAct.1) hAct.2.2.2.2)
          · refine eq2_cmp_f (beq_false_of_ne hr0) ?_
            exact hJ1 _ _ _ _ _ _ _ _ (hPop cap stk top ca cb _ _ st regs stkCap pb tail m
              (by simp [lkExprSize]) hAct)
        · refine eq2_cmp_f (beq_false_of_ne ht0) ?_
          refine eq2_wp_pass7 fun J2 hJ2 => ?_
          refine wp_join_state (ts := []) (α := Unit) (fun _ => ())
            (fun _ m1 => m1 = m ∧ (lkExprTag curB = 1#32 ∨ lkExprTag curB = 2#32))
            ?_ fun Jfm hJfm => ?_
          · rintro _ _ m1 ⟨hm1, hfm⟩; subst m1
            obtain ⟨na, nb, npa, npb, _, _, hcA, hcB, hna, hnb⟩ :=
              upExpr_fvarMvar_unpack ht hfm hAct.2.1 hAct.2.2.1
            refine eq2_wpGet hGet (by bv_omega) hcA (eqStkMem_R hAct.2.2.2.2) ?_
            refine eq2_wpGet hGet (by bv_omega) hcB (eqStkMem_R hAct.2.2.2.2) ?_
            refine upExpr_wpNEq hNEq (eqStkMem_R hAct.2.2.2.2) hna hnb fun rn => ?_; wp_cmp
            by_cases hrn : rn = 0#32
            · subst hrn
              exact eq2_cmp_t rfl (hB cap stk top ca cb 0#32 regs stkCap pb _ m
                (eqStkWf_toBrkRo hAct.1) hAct.2.2.2.2)
            · refine eq2_cmp_f (beq_false_of_ne hrn) ?_
              refine hJ2 _ _ _ _ _ _ _ _ (hJ1 _ _ _ _ _ _ _ _ (hPop cap stk top ca cb curA curB st
                regs stkCap pb tail m ?_ hAct))
              have := lkExprSize_pos curA; have := lkExprSize_pos curB; omega
          · wp_cmp
            by_cases ht1 : lkExprTag curB = 1#32
            · rw [ht1]; exact eq2_cmp_t rfl (hJfm () m ⟨rfl, Or.inl ht1⟩)
            · refine eq2_cmp_f (beq_false_of_ne ht1) ?_; wp_cmp
              by_cases ht2 : lkExprTag curB = 2#32
              · rw [ht2]; exact eq2_cmp_t rfl (hJfm () m ⟨rfl, Or.inr ht2⟩)
              · refine eq2_cmp_f (beq_false_of_ne ht2) ?_
                refine eq2_wp_pass7 fun J3 hJ3 => ?_; wp_cmp
                by_cases ht3 : lkExprTag curB = 3#32
                · rw [ht3]; refine eq2_cmp_t rfl ?_
                  have ha3 : lkExprTag curA = 3#32 := ht.trans ht3
                  cases curA <;> try (simp [lkExprTag] at ha3)
                  cases curB <;> try (simp [lkExprTag] at ht3)
                  rcases hAct.2.1 with ⟨_, upa, _, _, _, _, hmA, hua⟩
                  rcases hAct.2.2.1 with ⟨_, upb, _, _, _, _, hmB, hub⟩
                  refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmA) (eqStkMem_R hAct.2.2.2.2) ?_
                  refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmB) (eqStkMem_R hAct.2.2.2.2) ?_
                  refine upExpr_wpLevelEq hLevEq
                    (F := bytes stk (bytes64 (lkTriWords st) ++ tail) ⋆ pb.mem)
                    (by have hm' := hAct.2.2.2.2; unfold eqStkMem at hm'; fperm hm') hua hub
                    fun rL regs1 m1 hgeom1 hm1 => ?_
                  have hwf1 := hAct.1.withGeom hgeom1
                  have hm1' : eqStkMem rt psRaw stk regs1 live0 psCap stkCap pb
                      (bytes64 (lkTriWords st) ++ tail) mR m1 := by unfold eqStkMem; fperm hm1
                  wp_cmp
                  by_cases hr1 : rL = 1#32
                  · subst hr1; refine eq2_cmp_f (by decide) ?_
                    exact hJ3 _ _ _ _ _ _ _ _ (hJ2 _ _ _ _ _ _ _ _ (hJ1 _ _ _ _ _ _ _ _
                      (hPop cap stk top ca cb _ _ st regs1 stkCap pb tail m1
                        (by simp [lkExprSize])
                        ⟨hwf1, hAct.2.1, hAct.2.2.1, hAct.2.2.2.1, hm1'⟩)))
                  · exact eq2_cmp_t (bne_iff_ne.mpr hr1)
                      (hB cap stk top ca cb rL regs1 stkCap pb _ m1 (eqStkWf_toBrkRo hwf1) hm1')
                · refine eq2_cmp_f (beq_false_of_ne ht3) ?_
                  refine eq2_wp_pass7 fun J4 hJ4 => ?_; wp_cmp
                  by_cases ht9 : lkExprTag curB = 9#32
                  · rw [ht9]; refine eq2_cmp_t rfl ?_
                    have ha9 : lkExprTag curA = 9#32 := ht.trans ht9
                    cases curA <;> try (simp [lkExprTag] at ha9)
                    cases curB <;> try (simp [lkExprTag] at ht9)
                    rcases hAct.2.1 with ⟨_, lpa, _, _, _, _, hmA, hla⟩
                    rcases hAct.2.2.1 with ⟨_, lpb, _, _, _, _, hmB, hlb⟩
                    refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmA) (eqStkMem_R hAct.2.2.2.2) ?_
                    refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmB) (eqStkMem_R hAct.2.2.2.2) ?_
                    refine upExpr_wpLitEq hLitEq (eqStkMem_R hAct.2.2.2.2) hla hlb fun rl => ?_
                    wp_cmp
                    by_cases hrl : rl = 0#32
                    · subst hrl
                      exact eq2_cmp_t rfl (hB cap stk top ca cb 0#32 regs stkCap pb _ m
                        (eqStkWf_toBrkRo hAct.1) hAct.2.2.2.2)
                    · refine eq2_cmp_f (beq_false_of_ne hrl) ?_
                      exact hJ4 _ _ _ _ _ _ _ _ (hJ3 _ _ _ _ _ _ _ _ (hJ2 _ _ _ _ _ _ _ _
                        (hJ1 _ _ _ _ _ _ _ _ (hPop cap stk top ca cb _ _ st regs stkCap pb tail m
                          (by simp [lkExprSize]) hAct))))
                  · refine eq2_cmp_f (beq_false_of_ne ht9) ?_
                    rw [← ht]
                    exact eqCoreRo_nonLeaf_wp hRealloc hGet hHash hTag hExcl hBI hND hNatBeq hNEq
                      hLLEq hMdEq hCont hIns hd0 ht
                      ⟨by rw [ht]; exact ht0, by rw [ht]; exact ht1, by rw [ht]; exact ht2,
                       by rw [ht]; exact ht3, by rw [ht]; exact ht9⟩ hAct hB hL
                      fun cap' stk' top' ca' cb' ea eb st' regs' stkCap' pb' tl' m' hw ha =>
                        hJ4 _ _ _ _ _ _ _ _ (hJ3 _ _ _ _ _ _ _ _ (hJ2 _ _ _ _ _ _ _ _
                          (hJ1 _ _ _ _ _ _ _ _ (hPop cap' stk' top' ca' cb' ea eb st' regs' stkCap'
                            pb' tl' m' hw ha))))
      · exact eq2_cmp_t (bne_iff_ne.mpr ht)
          (hB cap stk top ca cb 0#32 regs stkCap pb _ m (eqStkWf_toBrkRo hAct.1) hAct.2.2.2.2)
    · exact eq2_cmp_t (bne_iff_ne.mpr hh)
        (hB cap stk top ca cb 0#32 regs stkCap pb _ m (eqStkWf_toBrkRo hAct.1) hAct.2.2.2.2)

private theorem list_sub_filt {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : xs.filter p = ys) : List.Sublist ys xs := h ▸ List.filter_sublist

private theorem lkCore_sub_of_parts8_co {m o mp nm lv ex hm eq : List Fn}
    (hM : List.Sublist m c0MultiHeapMod.fns) (hO : List.Sublist o lkObj_fns)
    (hMp : List.Sublist mp lkMpz_fns) (hN : List.Sublist nm lkName_fns)
    (hL : List.Sublist lv lkLevel_fns) (hE : List.Sublist ex lkExpr_fns)
    (hH : List.Sublist hm lkHashMap_fns) (hQ : List.Sublist eq lkExprEq_fns) :
    List.Sublist (m ++ o ++ mp ++ nm ++ lv ++ ex ++ hm ++ eq) lkCoreFullMod.fns := by
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
  have h1 := ((hM.trans (List.sublist_append_left _ lkMpzLimbPrims)).append hO).append hMp
  exact ((((((h1.append hN).append hL).append hE).append hH).append hQ).trans
    (List.sublist_append_left _ _)).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))

private theorem exprEqCore_sub_core_co :
    List.Sublist ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag,
      lk_is_exclusive, lk_ctor_get, lk_nat_beq, lk_name_eq, lk_level_eq, lk_level_list_eq,
      lk_expr_hash, lk_expr_binder_info, lk_expr_let_nondep, lk_lit_eq, lk_pset_init,
      lk_pset_destroy, lk_pset_contains, lk_pset_insert, lk_mdata_eq] ++ [lk_expr_eq_core])
      lkCoreFullMod.fns := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sub_filt (fun f =>
      f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" || f.name == "c0_mheap_realloc") rfl
  have hO : List.Sublist [lk_obj_tag, lk_is_exclusive, lk_ctor_get] lkObj_fns :=
    list_sub_filt (fun f =>
      f.name == "lk_obj_tag" || f.name == "lk_is_exclusive" || f.name == "lk_ctor_get") rfl
  have hMp : List.Sublist [lk_nat_beq] lkMpz_fns := list_sub_filt (·.name == "lk_nat_beq") rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns := list_sub_filt (·.name == "lk_name_eq") rfl
  have hL : List.Sublist [lk_level_eq, lk_level_list_eq] lkLevel_fns :=
    list_sub_filt (fun f => f.name == "lk_level_eq" || f.name == "lk_level_list_eq") rfl
  have hE : List.Sublist [lk_expr_hash, lk_expr_binder_info, lk_expr_let_nondep, lk_lit_eq]
      lkExpr_fns :=
    list_sub_filt (fun f =>
      f.name == "lk_expr_hash" || f.name == "lk_expr_binder_info" ||
      f.name == "lk_expr_let_nondep" || f.name == "lk_lit_eq") rfl
  have hH : List.Sublist [lk_pset_init, lk_pset_destroy, lk_pset_contains, lk_pset_insert]
      lkHashMap_fns :=
    list_sub_filt (fun f =>
      f.name == "lk_pset_init" || f.name == "lk_pset_destroy" ||
      f.name == "lk_pset_contains" || f.name == "lk_pset_insert") rfl
  have hQ : List.Sublist [lk_mdata_eq, lk_expr_eq_core] lkExprEq_fns :=
    list_sub_filt (fun f => f.name == "lk_mdata_eq" || f.name == "lk_expr_eq_core") rfl
  have h := lkCore_sub_of_parts8_co hM hO hMp hN hL hE hH hQ
  simpa only [List.nil_append, List.append_nil, List.cons_append] using h

private theorem exprEqual_sub_core_co :
    List.Sublist ([lk_expr_eq_core] ++ [lk_expr_equal]) lkCoreFullMod.fns := by
  have hQ : List.Sublist [lk_expr_eq_core, lk_expr_equal] lkExprEq_fns :=
    list_sub_filt (fun f => f.name == "lk_expr_eq_core" || f.name == "lk_expr_equal") rfl
  have h := lkCore_sub_of_parts8_co (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ
  simpa only [List.nil_append, List.append_nil, List.cons_append] using h

/-! ## 4. Public Total-Safety WPs & `sfCanonΓL1 lkSfRtLiveMod ro` Lifters -/

public section

attribute [local irreducible] sfCanonΓL1

/-- Total-safety WP for compiled `lk_expr_eq_core` across ALL 12 `LkExpr` constructors (`< 2^31`,
arbitrary `compare_bi`, arbitrary `LkMData`, arbitrary `LkLevel` incl. `max`/`imax`, OOM-safe). -/
theorem lk_expr_eq_core_roSafe_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" Env.ProofsUpstreamBase.lkNatBeqRoSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hLevEq : Γ.Has "lk_level_eq" lkLevelEqRoSafeSpec)
    (hLLEq : Γ.Has "lk_level_list_eq" lkLevelListEqRoSafeSpec)
    (hHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hND : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec)
    (hLitEq : Γ.Has "lk_lit_eq" lkLitEqRoSafeSpec)
    (hMdEq : Γ.Has "lk_mdata_eq" lkMDataEqRoSafeSpec)
    (hPsetInit : Γ.Has "lk_pset_init" Runtime.ProofsContainers.lkPsetInitSpec)
    (hPsetDest : Γ.Has "lk_pset_destroy" lkPsetDestroySpec)
    (hCont : Γ.Has "lk_pset_contains" lkPsetContainsSpec)
    (hIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec) :
    ∀ xs m Q X, lkExprEqCoreRoSafeSpec xs m Q X → Func.wp Γ lk_expr_eq_core.body xs m Q X := by
  rintro ⟨rt, pool, a, b, compare_bi, ⟨⟩⟩ m0 Q X ⟨ea0, eb0, regs0, live0, mR, hm0, ha0, hb0, hQ0⟩
  have hm0emp : (MultiHeapInv rt regs0 live0 ⋆ emp ⋆ Eq mR) m0 := by
    have h1 : (MultiHeapInv rt regs0 live0 ⋆ emp ⋆ Eq mR) =
        (MultiHeapInv rt regs0 live0 ⋆ Eq mR) := by rw [sep_assoc, emp_sep]
    rwa [h1]
  change wp Γ Q X _ m0; dsimp only [lk_expr_eq_core, lk_expr_eq_core_body]
  wp_cmp
  by_cases hptr0 : a = b
  · subst hptr0; exact eq2_cmp_t (by simp) (hQ0 1#32 regs0 m0 (SameRegionsGeom.refl regs0) hm0)
  · refine eq2_cmp_f (beq_false_of_ne hptr0) ?_
    refine upExpr_wpHash hHash hm0 ha0 ?_; refine upExpr_wpHash hHash hm0 hb0 ?_; wp_cmp
    by_cases hh0 : lkDataHash ea0.data = lkDataHash eb0.data
    · rw [hh0]; refine eq2_cmp_f (by simp) ?_
      refine upExpr_wpTag hTag hm0 ha0 ?_; refine upExpr_wpTag hTag hm0 hb0 ?_; wp_cmp
      by_cases ht0 : lkExprTag ea0 = lkExprTag eb0
      · rw [ht0]; refine eq2_cmp_f (by simp) ?_; wp_cmp
        by_cases h0 : lkExprTag eb0 = 0#32
        · rw [h0]; refine eq2_cmp_t rfl ?_; have ha0t : lkExprTag ea0 = 0#32 := ht0.trans h0
          cases ea0 <;> try (simp [lkExprTag] at ha0t)
          cases eb0 <;> try (simp [lkExprTag] at h0)
          rcases ha0 with ⟨_, ipa, _, _, _, _, hmA, hia⟩
          rcases hb0 with ⟨_, ipb, _, _, _, _, hmB, hib⟩
          refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun s => (s, ()))
            (fun _ m' => m' = m0)
            (fun _ r m' hm' => by subst m'; exact hQ0 r regs0 m0 (SameRegionsGeom.refl regs0) hm0)
            fun Jb hJb => ?_
          refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmA) hm0 ?_
          refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmB) hm0 ?_
          refine upExpr_wpNatBeq hNatBeq hm0 hia hib fun r => ?_; wp_cmp
          by_cases hr0 : r = 0#64
          · subst hr0; exact eq2_cmp_f (by decide) (hJb 0#32 m0 rfl)
          · exact eq2_cmp_t (bne_iff_ne.mpr hr0) (hJb 1#32 m0 rfl)
        · refine eq2_cmp_f (beq_false_of_ne h0) ?_
          refine wp_join_state (ts := []) (α := Unit) (fun _ => ())
            (fun _ m1 => m1 = m0 ∧ (lkExprTag eb0 = 1#32 ∨ lkExprTag eb0 = 2#32))
            ?_ fun Jfm hJfm => ?_
          · rintro _ _ m1 ⟨hm1, hfm⟩; subst m1
            obtain ⟨na, nb, npa, npb, _, _, hcA, hcB, hna, hnb⟩ :=
              upExpr_fvarMvar_unpack ht0 hfm ha0 hb0
            refine eq2_wpGet hGet (by bv_omega) hcA hm0 ?_
            refine eq2_wpGet hGet (by bv_omega) hcB hm0 ?_
            exact upExpr_wpNEq hNEq hm0 hna hnb fun r =>
              hQ0 r regs0 m0 (SameRegionsGeom.refl regs0) hm0
          · wp_cmp
            by_cases h1 : lkExprTag eb0 = 1#32
            · rw [h1]; exact eq2_cmp_t rfl (hJfm () m0 ⟨rfl, Or.inl h1⟩)
            · refine eq2_cmp_f (beq_false_of_ne h1) ?_; wp_cmp
              by_cases h2 : lkExprTag eb0 = 2#32
              · rw [h2]; exact eq2_cmp_t rfl (hJfm () m0 ⟨rfl, Or.inr h2⟩)
              · refine eq2_cmp_f (beq_false_of_ne h2) ?_; wp_cmp
                by_cases h3 : lkExprTag eb0 = 3#32
                · rw [h3]; refine eq2_cmp_t rfl ?_; have ha3 : lkExprTag ea0 = 3#32 := ht0.trans h3
                  cases ea0 <;> try (simp [lkExprTag] at ha3)
                  cases eb0 <;> try (simp [lkExprTag] at h3)
                  rcases ha0 with ⟨_, upa, _, _, _, _, hmA, hua⟩
                  rcases hb0 with ⟨_, upb, _, _, _, _, hmB, hub⟩
                  refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmA) hm0 ?_
                  refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmB) hm0 ?_
                  refine upExpr_wpLevelEq hLevEq hm0emp hua hub fun r regs' m' hg hm' =>
                    hQ0 r regs' m' hg (by rw [sep_assoc, emp_sep] at hm'; exact hm')
                · refine eq2_cmp_f (beq_false_of_ne h3) ?_; wp_cmp
                  by_cases h9 : lkExprTag eb0 = 9#32
                  · rw [h9]; refine eq2_cmp_t rfl ?_
                    have ha9 : lkExprTag ea0 = 9#32 := ht0.trans h9
                    cases ea0 <;> try (simp [lkExprTag] at ha9)
                    cases eb0 <;> try (simp [lkExprTag] at h9)
                    rcases ha0 with ⟨_, lpa, _, _, _, _, hmA, hla⟩
                    rcases hb0 with ⟨_, lpb, _, _, _, _, hmB, hlb⟩
                    refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmA) hm0 ?_
                    refine eq2_wpGet hGet (by bv_omega) (pk1_0 hmB) hm0 ?_
                    exact upExpr_wpLitEq hLitEq hm0 hla hlb fun r =>
                      hQ0 r regs0 m0 (SameRegionsGeom.refl regs0) hm0
                  · refine eq2_cmp_f (beq_false_of_ne h9) ?_; wp_cmp
                    by_cases h4 : lkExprTag eb0 = 4#32
                    · rw [h4]; refine eq2_cmp_t rfl ?_
                      have ha4 : lkExprTag ea0 = 4#32 := ht0.trans h4
                      cases ea0 <;> try (simp [lkExprTag] at ha4)
                      cases eb0 <;> try (simp [lkExprTag] at h4)
                      rcases ha0 with ⟨_, npa, uspa, _, _, _, _, hmA, hna, husa⟩
                      rcases hb0 with ⟨_, npb, uspb, _, _, _, _, hmB, hnb, husb⟩
                      refine eq2_wpGet hGet (by bv_omega) (pk2_0 hmA) hm0 ?_
                      refine eq2_wpGet hGet (by bv_omega) (pk2_0 hmB) hm0 ?_
                      refine upExpr_wpNEq hNEq hm0 hna hnb fun rn => ?_; wp_cmp
                      by_cases hrn : rn = 0#32
                      · subst hrn
                        exact eq2_cmp_t rfl (hQ0 0#32 regs0 m0 (SameRegionsGeom.refl regs0) hm0)
                      · refine eq2_cmp_f (beq_false_of_ne hrn) ?_
                        refine eq2_wpGet hGet (by bv_omega) (pk2_1 hmA) hm0 ?_
                        refine eq2_wpGet hGet (by bv_omega) (pk2_1 hmB) hm0 ?_
                        refine upExpr_wpLevelListEq hLLEq hm0emp husa husb fun r regs' m' hg hm' =>
                          hQ0 r regs' m' hg (by rw [sep_assoc, emp_sep] at hm'; exact hm')
                    · refine eq2_cmp_f (beq_false_of_ne h4) ?_
                      apply wp_call_of_spec; apply hMalloc
                      dsimp only [vals, Arg.val, c0MheapMallocSpec]
                      refine ⟨regs0, live0, Eq mR, hm0, ?_⟩
                      rintro psRaw m1 (⟨rfl, _, hm1⟩ | ⟨regs1, psCap, hgeom1, hps0, _, hps24, _, _,
                        _, hpsFit, hlivePS, hm1⟩)
                      · wp_cmp
                        exact eq2_cmp_t rfl (hQ0 2#32 regs0 m1 (SameRegionsGeom.refl regs0) hm1)
                      · wp_cmp; refine eq2_cmp_f (beq_false_of_ne hps0) ?_
                        obtain ⟨e0, c0, l0, hm1h⟩ := eq2_region_to_psetHdr
                          (F := MultiHeapInv rt regs1 (AllocMap.insert live0 psRaw psCap) ⋆ Eq mR)
                          hps24 (by omega) (by fperm hm1)
                        apply wp_call_of_spec; apply hPsetInit
                        dsimp only [vals, Arg.val, Runtime.ProofsContainers.lkPsetInitSpec]
                        refine ⟨e0, c0, l0, MultiHeapInv rt regs1 (live0.insert psRaw psCap) ⋆
                          region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR, by fperm hm1h,
                          fun m2 hm2 => ?_⟩
                        rw [wp]; dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val]
                        apply wp_call_of_spec; apply hMalloc
                        dsimp only [vals, Arg.val, c0MheapMallocSpec]
                        refine ⟨regs1, AllocMap.insert live0 psRaw psCap,
                          lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24)
                            ⋆ Eq mR, by fperm hm2, ?_⟩
                        rintro stk0 m3 (⟨rfl, _, hm3⟩ | ⟨regs2, stkCap0, hgeom2, hstk0, _, hstkLe,
                          _, _, _, hstkFit, hliveStk0, hm3⟩)
                        · wp_cmp; refine eq2_cmp_t rfl ?_
                          exact eqPset_oom_cleanup hFree hPsetDest hgeom1 hps0 hlivePS hps24
                            (by omega) (by fperm hm3) fun regs' m' hg hm' =>
                              hQ0 2#32 regs' m' hg hm'
                        · wp_cmp; refine eq2_cmp_f (beq_false_of_ne hstk0) ?_
                          have hnePS0 : stk0 ≠ psRaw := fun h => by
                            subst h; simp [AllocMap.insert] at hliveStk0
                          have hliveStk : live0 stk0 = none := by
                            simpa [AllocMap.insert, hnePS0] using hliveStk0
                          obtain ⟨tail0, htail0Len, hm3b⟩ := region_sep_unpack
                            (by fperm hm3 : (region stk0 stkCap0 ⋆
                              (MultiHeapInv rt regs2 ((AllocMap.insert live0 psRaw psCap).insert
                                stk0 stkCap0) ⋆ lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆
                               region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR)) m3)
                          let pb0 : EqPsetBuf psRaw psCap := ⟨0#64, 0#64, 0#64, [], 0⟩
                          have hpb0Wf : pb0.Wf live0 stk0 :=
                            ⟨hps24, by omega, ⟨fun _ => rfl, fun _ => rfl⟩, Nat.le_refl _,
                             by change (0#64 : BitVec 64).toNat < 2 ^ 59; decide,
                             fun h => absurd rfl h⟩
                          have hwf0 : EqStkWf regs0 regs2 live0 psRaw 32#64 stk0 0#64 psCap
                              stkCap0 pb0 [] tail0 :=
                            ⟨SameRegionsGeom.trans hgeom1 hgeom2, hstk0, hnePS0, hliveStk, hpb0Wf,
                             rfl, by decide, by decide, by decide,
                             by change (32#64 * 24#64).toNat ≤ _ at hstkLe; simpa using hstkLe,
                             by simpa using htail0Len, hstkFit⟩
                          have hm3e : eqStkMem rt psRaw stk0 regs2 live0 psCap stkCap0 pb0
                              (bytes64 (lkTriWords []) ++ tail0) mR m3 := by
                            unfold eqStkMem eqStkLive EqPsetBuf.mem lkSlot24BufFoot
                            simp only [pb0, lkTriWords, bytes64, ↓reduceIte]; fperm hm3b
                          let p7 {α : Type _} (s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
                              BitVec 64 × BitVec 32 × BitVec 32 × α) :
                              Tup Val [i64, i64, i64, i64, i64, i32, i32] :=
                            (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1,
                              s.2.2.2.2.2.2.1, ())
                          let BrkS := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
                            BitVec 32 × BitVec 32 × List RegionEntry × Nat × EqPsetBuf psRaw psCap ×
                            List UInt8
                          refine wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32])
                            (α := BrkS) p7
                            (fun s m' =>
                              let (_, stk, _, _, _, _, _, regs, stkCap, pb, bs) := s
                              EqBrkRoInv regs0 live0 psRaw psCap stk regs stkCap pb bs ∧
                              eqStkMem rt psRaw stk regs live0 psCap stkCap pb bs mR m')
                            (fun _ ⟨_, stk, _, _, _, res, _, regs, stkCap, pb, bs⟩ m' ⟨hb, hm'⟩ =>
                              eqPset_brk_ro_wp hFree hPsetDest hps0 hlivePS hb hm' hQ0)
                            fun B hB => ?_
                          refine wp_while_record_mem (ts := [i64, i64, i64, i64, i64, i32, i32])
                            (α := EqLoopSt psRaw psCap) p7 EqLoopMeas
                            (EqLoopRoInv rt psRaw regs0 live0 psCap mR)
                            (fun _ hJ => hJ (32#64, stk0, 0#64, a, b, 1#32, 0#32, ea0, eb0, [],
                              regs2, stkCap0, pb0, tail0) m3
                              (by dsimp only [EqLoopRoInv]; rw [ite_eq_left rfl]
                                  exact ⟨hwf0, ha0, hb0, (fun _ h => by cases h), hm3e⟩)) ?_
                          rintro _ ⟨cap, stk, top, ca, cb, res, done, curA, curB, st, regs, stkCap,
                            pb, tl⟩ mL hInv ih
                          simp only [Blocks.get]; wp_cmp
                          by_cases hd0 : done = 0#32
                          · subst hd0; dsimp only [EqLoopRoInv] at hInv
                            rw [ite_eq_left rfl] at hInv
                            refine eq2_cmp_t rfl ?_
                            let meas0 := lkExprSize curA + lkExprSize curB + lkEqStackWeight st + 1
                            refine wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32])
                              (α := EqLoopSt psRaw psCap) p7
                              (fun s m' =>
                                let (cap', stk', top', ca', cb', _, dn', ea', eb', st', regs',
                                  stkCap', pb', tl') := s
                                dn' = 0#32 ∧ lkEqStackWeight st' + 1 < meas0 ∧
                                EqActiveRo rt psRaw regs0 live0 psCap mR
                                  cap' stk' top' ca' cb' ea' eb' st' regs' stkCap' pb' tl' m')
                              ?_ fun Jpop hJpop => ?_
                            · rintro _ ⟨cap', stk', top', ca', cb', r', dn', ea', eb', st', regs',
                                stkCap', pb', tl'⟩ m' ⟨hdn', hwl, hAct'⟩
                              exact eqCoreRo_popLoop_wp (curA0 := ea') (curB0 := eb') hIns hdn'
                                hAct'.1 hAct'.2.2.2.1 hwl hAct'.2.2.2.2 fun s' m'' hlt' hinv' =>
                                  ih s' m'' (by simpa [EqLoopMeas] using hlt') hinv'
                            · exact eqCoreRo_loopStep_wp hRealloc hGet hHash hTag hExcl hBI hND
                                hNatBeq hNEq hLevEq hLLEq hLitEq hMdEq hCont hIns rfl hInv
                                (fun cap' stk' top' ca' cb' r' regs' stkCap' pb' bs m' hb hm' =>
                                  hB (cap', stk', top', ca', cb', r', 1#32, regs', stkCap', pb', bs)
                                    m' ⟨hb, hm'⟩)
                                (fun cap' stk' top' ca' cb' ea' eb' st' regs' stkCap' pb' tl' m'
                                    hlt' ha' =>
                                  ih (cap', stk', top', ca', cb', res, 0#32, ea', eb', st', regs',
                                      stkCap', pb', tl') m'
                                    (by simp only [EqLoopMeas]; rw [ite_eq_right (by decide),
                                      ite_eq_right (by decide)]; omega)
                                    (by dsimp only [EqLoopRoInv]; rw [ite_eq_left rfl]; exact ha'))
                                fun cap' stk' top' ca' cb' ea' eb' st' regs' stkCap' pb' tl' m'
                                    hwl' ha' =>
                                  hJpop (cap', stk', top', ca', cb', res, 0#32, ea', eb', st',
                                    regs', stkCap', pb', tl') m' ⟨rfl, hwl', ha'⟩
                          · dsimp only [EqLoopRoInv] at hInv; rw [ite_eq_right hd0] at hInv
                            exact eq2_cmp_f (beq_false_of_ne hd0)
                              (hB (cap, stk, top, ca, cb, res, done, regs, stkCap, pb, tl) mL hInv)
      · exact eq2_cmp_t (bne_iff_ne.mpr ht0) (hQ0 0#32 regs0 m0 (SameRegionsGeom.refl regs0) hm0)
    · exact eq2_cmp_t (bne_iff_ne.mpr hh0) (hQ0 0#32 regs0 m0 (SameRegionsGeom.refl regs0) hm0)

/-- Total-safety WP for compiled `lk_expr_equal` across ALL 12 `LkExpr` constructors (`< 2^31`). -/
theorem lk_expr_equal_roSafe_wp (Γ : Env)
    (hCore : Γ.Has "lk_expr_eq_core" lkExprEqCoreRoSafeSpec) :
    ∀ xs m Q X, lkExprEqualRoSafeSpec xs m Q X → Func.wp Γ lk_expr_equal.body xs m Q X := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m0 Q X ⟨ea, eb, regs0, live0, mR, hm0, ha, hb, hQ0⟩
  change wp Γ Q X _ m0; dsimp only [lk_expr_equal, lk_expr_equal_body]
  apply wp_call_of_spec; apply hCore; dsimp only [vals, Arg.val, lkExprEqCoreRoSafeSpec]
  exact ⟨ea, eb, regs0, live0, mR, hm0, ha, hb, hQ0⟩

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkExprEqCoreRoSafeSpec` for compiled
`lk_expr_eq_core` (`0` mocks, `0` `Env.override`, `XPost := False`). -/
theorem sfCanonΓL1_has_expr_eq_core_roSafe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_eq_core" lkExprEqCoreRoSafeSpec :=
  sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag,
      lk_is_exclusive, lk_ctor_get, lk_nat_beq, lk_name_eq, lk_level_eq, lk_level_list_eq,
      lk_expr_hash, lk_expr_binder_info, lk_expr_let_nondep, lk_lit_eq, lk_pset_init,
      lk_pset_destroy, lk_pset_contains, lk_pset_insert, lk_mdata_eq])
    (f := lk_expr_eq_core) (lkCore_sub_rtCoreEnv_d2 exprEqCore_sub_core_co)
    (by t_kernel_rfl) lk_expr_eq_core_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_expr_eq_core_roSafe_wp _ (sfCanonΓL1_has_mheap_malloc ro hnd)
      (sfCanonΓL1_has_mheap_realloc ro hnd) (sfCanonΓL1_has_mheap_free ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) (sfCanonΓL1_has_is_exclusive ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (sfCanonΓL1_has_nat_beq_ro ro hnd)
      (sfCanonΓL1_has_name_eq_ro ro hnd) (sfCanonΓL1_has_level_eq_roSafe ro hnd)
      (sfCanonΓL1_has_level_list_eq_roSafe ro hnd) (sfCanonΓL1_has_expr_hash ro hnd)
      (sfCanonΓL1_has_expr_binder_info ro hnd) (sfCanonΓL1_has_expr_let_nondep ro hnd)
      (sfCanonΓL1_has_lit_eq_roSafe ro hnd) (sfCanonΓL1_has_mdata_eq_roSafe ro hnd)
      (sfCanonΓL1_has_pset_init ro hnd) (sfCanonΓL1_has_pset_destroy ro hnd)
      (sfCanonΓL1_has_pset_contains ro hnd) (sfCanonΓL1_has_pset_insert_strong ro hnd)
      xs m Q _ hs)

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkExprEqualRoSafeSpec` for compiled `lk_expr_equal`
(`0` mocks, `0` `Env.override`, `XPost := False`). -/
theorem sfCanonΓL1_has_expr_equal_roSafe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_equal" lkExprEqualRoSafeSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_expr_eq_core]) (f := lk_expr_equal)
    (lkCore_sub_rtCoreEnv_d2 exprEqual_sub_core_co) (by t_kernel_rfl) lk_expr_equal_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_expr_equal_roSafe_wp _ (sfCanonΓL1_has_expr_eq_core_roSafe ro hnd)
      xs m Q _ hs)

end

/-! ## 5. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkExprEqCoreRoSafeSpec
#assert_std3 lkExprEqualRoSafeSpec
#assert_std3 lkExprEqualRoSafeSpec_mono
#assert_std3 lk_expr_eq_core_roSafe_wp
#assert_std3 lk_expr_equal_roSafe_wp
#assert_std3 sfCanonΓL1_has_expr_eq_core_roSafe
#assert_std3 sfCanonΓL1_has_expr_equal_roSafe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeCore
