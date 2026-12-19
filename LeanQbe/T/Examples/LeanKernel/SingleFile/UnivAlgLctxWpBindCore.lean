/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope
public import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
public import LeanQbe.T.Examples.LeanKernel.Core.Abstract
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Real-C0 `lk_lctx_mk_binding` / `mk_pi` / `mk_lambda` Core WPs & Fast-Path Core Callees
(`SingleFile/UnivAlgLctxWpBindCore`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) core C0 WP layer for Wave-E3 Targets
**4 & 5** directly against REAL compiled C0 bodies in `lkSfRtLiveMod` / `lkSfFullMod` (ZERO mocks!):

1. **Real Compiled Fast-Path C0 WPs (`4` Core C0 bodies):**
   `lk_expr_abstract_fast_wp`, `lk_expr_has_loose_bvar_fast_wp`,
   `lk_expr_shift_loose_bvars_core_fast_wp`, and `lk_expr_lower_loose_bvars_fast_wp`.
2. **Exact `SfAlgLctxStateAt` Stealing Transitions for Binder/Let Constructors:**
   `sfaSt_exprMkLam_spec`, `sfaSt_exprMkForall_spec`, `sfaSt_exprMkLet_spec` (exact `LkRcInv`,
   `LkHeapTcWf`, `LkHeapFVarsFreshForGen`, and OOM rollback!).
3. **Real Compiled C0 WPs for `lk_lctx_mk_binding`, `lk_lctx_mk_pi`, and `lk_lctx_mk_lambda`:**
   `lk_lctx_mk_binding_ext_wp`, `lk_lctx_mk_pi_ext_wp`, and `lk_lctx_mk_lambda_ext_wp` directly on
   the REAL compiled C0 bodies (`LocalCtx.lean:639-732`) with full `scoped_obj_ref` RAII cleanup,
   parameterized over ANY monotone `(absSpec, hasBVarSpec, lowSpec)`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  hiding LkLiveObjAtH LkHeapNoDanglingH LkHeapMpzWf LiveFootprint
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFresh
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgLctxWpBindCore leaked arch imports: {arch.toList}"

private theorem lkExprObjDataAt_of_ctor {rt : BitVec 64} {H : LkHeapMap} {p d : BitVec 64}
    {t : Nat} {os : List (BitVec 64)} {tail : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hct : LkTwoZoneCtor H LkPersistMap.empty p t os (scalarToBytes i64 d ++ tail)) :
    ∃ hdr : LeanObjHdr, lkExprObjDataAt p hdr d m := by
  obtain ⟨hdr, F, _, hoth, hfit, hm⟩ := liveCtor_sep hinv hct
  have hlen8 : (scalarToBytes i64 d).length = 8 := scalarToBytes_length i64 d
  rw [bytes_append_split _ _ _ 8 hlen8 (by omega)] at hm
  have hlen : os.length < 256 := by rw [← hoth]; exact hdr.other.isLt
  have h1 : (BitVec.ofNat 8 os.length).setWidth 64 <<< 3 = BitVec.ofNat 64 (os.length * 8) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt hlen, Nat.mul_comm]
  have h2 : BitVec.ofNat 64 (8 + os.length * 8) = 8#64 + BitVec.ofNat 64 (os.length * 8) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : 8 + os.length * 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : os.length * 8 < 2 ^ 64)]
  have hbytes : bytes (p + BitVec.ofNat 64 (8 + os.length * 8)) (scalarToBytes i64 d) =
      cell64 (p + 8#64 + (BitVec.ofNat 8 os.length).setWidth 64 <<< 3) d := by
    rw [h1, BitVec.add_assoc, ← h2]; rfl
  rw [hbytes] at hm
  have hothEq : hdr.other = BitVec.ofNat 8 os.length := by
    apply BitVec.eq_of_toNat_eq; rw [hoth, BitVec.toNat_ofNat]
    have := hdr.other.isLt; rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨hdr, _, by rw [hothEq]; fperm hm⟩

private theorem liveExprIn_liveObjAt_b {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : LkLiveObjAtH H p := by
  have hc : ∀ {t os sc}, LkTwoZoneCtor H LkPersistMap.empty p t os sc → LkLiveObjAtH H p := by
    intro t os sc ⟨_, _, h⟩; rcases h with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, h, _⟩; exact hc h
  | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, h, _⟩; exact hc h
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, h, _⟩; exact hc h
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, h, _⟩; exact hc h

private theorem list_count_cons_b (q x : BitVec 64) (xs : List (BitVec 64)) :
    (x :: xs).count q = (if q = x then 1 else 0) + xs.count q := by
  by_cases h : q = x
  · subst h; simp [Nat.add_comm]
  · simp [h, Ne.symm h]

private theorem sfaSt_hle_trans_b {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {H0 H1 H2 : LkHeapMap} {R R1 : BitVec 64 → Nat}
    (hnd0 : LkHeapNoDanglingH H0)
    (hR0 : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H0 q)
    (hsub : ∀ q, rcSupp (rcFull cfg.R_env R) q → rcSupp (rcFull cfg.R_env R1) q)
    (h01 : LkHeapLeOn (sfRcReach cfg H0 R) H0 H1)
    (h12 : LkHeapLeOn (sfRcReach cfg H1 R1) H1 H2) :
    LkHeapLeOn (sfRcReach cfg H0 R) H0 H2 :=
  LkHeapLeOn.trans h01 (LkHeapLeOn.anti (fun q hq =>
    heapReach_mono_root hsub q
      (heapReach_of_heapLeOn (liveFootprint_reach hnd0 hR0) h01 (fun _ h => TwoZoneReach.root h)
        q hq)) h12)

private theorem lkObjTagSpec_mono_b {o m} {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : lkObjTagSpec (o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkObjTagSpec (o, ()) m Q2 X2 := by
  dsimp only [lkObjTagSpec] at h ⊢
  by_cases hs : isTaggedScalar o = true
  · rw [ite_eq_left hs] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hs] at h ⊢
    rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, himp _ _ hq⟩

private theorem lkCtorGetSpec_mono_b {o i m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkCtorGetSpec (o, i, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkCtorGetSpec (o, i, ()) m Q2 X2 := by
  rcases h with ⟨v, R, hm, hq⟩; exact ⟨v, R, hm, himp _ _ hq⟩

private theorem lkCtorGetU8Spec_mono_b {o off m} {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : lkCtorGetU8Spec (o, off, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkCtorGetU8Spec (o, off, ()) m Q2 X2 := by
  rcases h with ⟨v, R, hm, hq⟩; exact ⟨v, R, hm, himp _ _ hq⟩

private theorem lkLctxFindDeclSpec_mono_b {lctx fid m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkLctxFindDeclSpec (lctx, fid, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkLctxFindDeclSpec (lctx, fid, ()) m Q2 X2 := by
  dsimp only [lkLctxFindDeclSpec] at h ⊢
  by_cases hb : lctx = 0#64 ∨ fid = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hb] at h ⊢
    rcases h with ⟨NA, tg, hd, ni, pl, nds, Rc, h1, h2, h3, h4, h5, hq⟩
    exact ⟨NA, tg, hd, ni, pl, nds, Rc, h1, h2, h3, h4, h5, himp _ _ hq⟩

private theorem lkLctxValidateFvarsSpec_mono_b {lctx num fvars m} {Q1 Q2 : Post [i32]}
    {X1 X2 : XPost} (h : lkLctxValidateFvarsSpec (lctx, num, fvars, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkLctxValidateFvarsSpec (lctx, num, fvars, ()) m Q2 X2 := by
  dsimp only [lkLctxValidateFvarsSpec] at h ⊢
  by_cases h1 : lctx = 0#64
  · rw [ite_eq_left h1] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h1] at h ⊢
    by_cases h2 : num = 0#64
    · rw [ite_eq_left h2] at h ⊢; exact himp _ _ h
    · rw [ite_eq_right h2] at h ⊢
      by_cases h3 : fvars = 0#64
      · rw [ite_eq_left h3] at h ⊢; exact himp _ _ h
      · rw [ite_eq_right h3] at h ⊢
        rcases h with ⟨fvPtrs, Rf, hl, hfit, harr, hlist⟩
        refine ⟨fvPtrs, Rf, hl, hfit, harr, ?_⟩
        clear h1 h2 h3 hl hfit harr
        induction fvPtrs generalizing m with
        | nil => exact himp _ _ hlist
        | cons p rest ih =>
          dsimp only [lkLctxValidateFvarsList, lkLctxFindDeclFvarSpec] at hlist ⊢
          by_cases hb : lctx = 0#64 ∨ p = 0#64 ∨ isTaggedScalar p = true
          · rw [ite_eq_left hb] at hlist ⊢; rw [ite_eq_left rfl] at hlist ⊢; exact himp _ _ hlist
          · rw [ite_eq_right hb] at hlist ⊢
            rcases hlist with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
            by_cases ht : hdr.tag ≠ 1#8
            · rw [ite_eq_left ht] at hbr ⊢; rw [ite_eq_left rfl] at hbr ⊢; exact himp _ _ hbr
            · rw [ite_eq_right ht] at hbr ⊢
              rcases hbr with ⟨fid, Rf1, hmF, hfd⟩
              refine ⟨fid, Rf1, hmF, lkLctxFindDeclSpec_mono_b hfd fun (d, ()) m1 h1 => ?_⟩
              by_cases hd0 : d = 0#64
              · rw [ite_eq_left hd0] at h1 ⊢; exact himp _ _ h1
              · rw [ite_eq_right hd0] at h1 ⊢; exact ih h1

public section

theorem lkExprObjDataAt_of_liveExpr {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {e : LkExpr} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p e) :
    ∃ hdr : LeanObjHdr, lkExprObjDataAt p hdr e.data m := by
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, h, _⟩
    exact lkExprObjDataAt_of_ctor (tail := []) hinv (by simpa using h)
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, h, _⟩
    exact lkExprObjDataAt_of_ctor (tail := []) hinv (by simpa using h)
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, h, _⟩
    exact lkExprObjDataAt_of_ctor (tail := []) hinv (by simpa using h)
  | lam _ _ _ _ | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, h, _⟩
    exact lkExprObjDataAt_of_ctor hinv h
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, h, _⟩
    exact lkExprObjDataAt_of_ctor hinv h

/-! ## 1. Real Compiled Fast-Path C0 WPs (`abstract`, `has_loose_bvar`, `lower_loose_bvars`) -/

/-- Exact fast-path specification of `lk_expr_abstract(rt, pool, e, n, subst)`:
when `n = 0` OR `(lkDataHasFVar d = false ∧ lkDataHasExprMVar d = false)`, runs `lk_inc(e)` and
returns `e` directly from REAL `lk_expr_abstract.body` with ZERO heap allocation! -/
@[expose] def lkExprAbstractFastSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (_, _, e, n, _, ()) m Q _ =>
    (n = 0#64 ∨
      ∃ (hdr : LeanObjHdr) (d : BitVec 64), lkExprObjDataAt e hdr d m ∧
        lkDataHasFVar d = false ∧ lkDataHasExprMVar d = false) ∧
    lkIncSpec (e, ()) m (fun () m' => Q (e, ()) m') (fun _ _ _ _ => False)

theorem lkExprAbstractFastSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprAbstractFastSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprAbstractFastSpec xs m Q2 X2 :=
  ⟨h.1, lkIncSpec_mono h.2 fun () _ h1 => himp _ _ h1⟩

theorem lk_expr_abstract_fast_wp (Γ : Env)
    (hHasFVar : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec)
    (hHasEMVar : Γ.Has "lk_expr_has_expr_mvar" lkExprHasExprMVarSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkExprAbstractFastSpec xs m Q X → Func.wp Γ lk_expr_abstract.body xs m Q X := by
  dsimp [lk_expr_abstract]; rintro ⟨rt, pool, e, n, subst, ⟨⟩⟩ m Q X ⟨hcond, hinc⟩
  unfold Func.wp lk_expr_abstract_body
  by_cases hn0 : n = 0#64
  · subst hn0
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      exact lkIncSpec_mono hinc fun () m' hQ => by sym => fsteps
  · rcases hcond with h0 | ⟨hdr, d, ⟨Rd, hd⟩, hfv0, hmv0⟩
    · exact absurd h0 hn0
    · sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hHasFVar; dsimp only [vals, Arg.val, lkExprHasFVarSpec,
          lkExprDataSpec]
        refine ⟨hdr, d, Rd, hd, ?_⟩
        rw [hfv0]; simp only [Bool.false_eq_true, ↓reduceIte]
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hHasEMVar; dsimp only [vals, Arg.val, lkExprHasExprMVarSpec,
            lkExprDataSpec]
          refine ⟨hdr, d, Rd, hd, ?_⟩
          rw [hmv0]; simp only [Bool.false_eq_true, ↓reduceIte]
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
            exact lkIncSpec_mono hinc fun () m' hQ => by sym => fsteps

/-- Exact fast-path specification of `lk_expr_has_loose_bvar(rt, e, idx)`:
when `lkDataLooseBVarRange d ≤ idx.toNat`, returns `0#32` directly from REAL
`lk_expr_has_loose_bvar.body` in O(1) without touching `C0MultiHeap`! -/
@[expose] def lkExprHasLooseBVarFastSpec : Spec [i64, i64, i64] [i32] :=
  fun (_, e, idx, ()) m Q _ =>
    ∃ (hdr : LeanObjHdr) (d : BitVec 64), lkExprObjDataAt e hdr d m ∧
      lkDataLooseBVarRange d ≤ idx.toNat ∧ Q (0#32, ()) m

theorem lkExprHasLooseBVarFastSpec_mono {xs m} {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : lkExprHasLooseBVarFastSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprHasLooseBVarFastSpec xs m Q2 X2 :=
  let ⟨hdr, d, hd, hle, hQ⟩ := h; ⟨hdr, d, hd, hle, himp _ _ hQ⟩

theorem lk_expr_has_loose_bvar_fast_wp (Γ : Env)
    (hRange : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec) :
    ∀ xs m Q X, lkExprHasLooseBVarFastSpec xs m Q X →
      Func.wp Γ lk_expr_has_loose_bvar.body xs m Q X := by
  dsimp [lk_expr_has_loose_bvar]; rintro ⟨rt, e, idx, ⟨⟩⟩ m Q X ⟨hdr, d, ⟨Rd, hd⟩, hle, hQ⟩
  unfold Func.wp lk_expr_has_loose_bvar_body
  apply wp_call_of_spec; apply hRange; dsimp only [vals, Arg.val, lkExprLooseBVarRangeSpec,
    lkExprDataSpec]
  refine ⟨hdr, d, Rd, hd, ?_⟩
  have hlt : lkDataLooseBVarRange d < 2 ^ 64 := by
    have := idx.isLt; omega
  have hule : (BitVec.ofNat 64 (lkDataLooseBVarRange d)).ule idx = true := by
    rw [BitVec.ule_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact decide_eq_true hle
  sym => fsteps

/-- Exact fast-path specification of `lk_expr_shift_loose_bvars_core(rt, e, s, d, is_lower)`:
when `d = 0 ∨ (is_lower ≠ 0 ∧ s < d) ∨ lkDataLooseBVarRange ed ≤ s`, runs `lk_inc(e)` and returns
`e` directly from REAL `lk_expr_shift_loose_bvars_core.body`! -/
@[expose] def lkExprShiftLooseBVarsCoreFastSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (_, e, s, d, isLow, ()) m Q _ =>
    (d = 0#64 ∨ (isLow ≠ 0#32 ∧ s.toNat < d.toNat) ∨
      ∃ (hdr : LeanObjHdr) (ed : BitVec 64), lkExprObjDataAt e hdr ed m ∧
        lkDataLooseBVarRange ed ≤ s.toNat) ∧
    lkIncSpec (e, ()) m (fun () m' => Q (e, ()) m') (fun _ _ _ _ => False)

theorem lkExprShiftLooseBVarsCoreFastSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprShiftLooseBVarsCoreFastSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprShiftLooseBVarsCoreFastSpec xs m Q2 X2 :=
  ⟨h.1, lkIncSpec_mono h.2 fun () _ h1 => himp _ _ h1⟩

theorem lk_expr_shift_loose_bvars_core_fast_wp (Γ : Env)
    (hRange : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkExprShiftLooseBVarsCoreFastSpec xs m Q X →
      Func.wp Γ lk_expr_shift_loose_bvars_core.body xs m Q X := by
  dsimp [lk_expr_shift_loose_bvars_core]; rintro ⟨rt, e, s, d, isLow, ⟨⟩⟩ m Q X ⟨hcond, hinc⟩
  unfold Func.wp lk_expr_shift_loose_bvars_core_body
  by_cases hd0 : d = 0#64
  · subst hd0
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      exact lkIncSpec_mono hinc fun () m' hQ => by sym => fsteps
  · by_cases hsl : isLow ≠ 0#32 ∧ s.toNat < d.toNat
    · have his : isLow ≠ 0#32 := hsl.1
      have hult : s.ult d = true := by rw [BitVec.ult_eq_decide]; exact decide_eq_true hsl.2
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        exact lkIncSpec_mono hinc fun () m' hQ => by sym => fsteps
    · rcases hcond with h0 | h1 | ⟨hdr, ed, ⟨Rd, hed⟩, hle⟩
      · exact absurd h0 hd0
      · exact absurd h1 hsl
      · have hlt : lkDataLooseBVarRange ed < 2 ^ 64 := by have := s.isLt; omega
        have hule : (BitVec.ofNat 64 (lkDataLooseBVarRange ed)).ule s = true := by
          rw [BitVec.ule_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          exact decide_eq_true hle
        by_cases his : isLow = 0#32
        · subst his
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hRange; dsimp only [vals, Arg.val,
              lkExprLooseBVarRangeSpec, lkExprDataSpec]
            refine ⟨hdr, ed, Rd, hed, ?_⟩
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              exact lkIncSpec_mono hinc fun () m' hQ => by sym => fsteps
        · have hultF : s.ult d = false := by
            rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]; exact fun h => hsl ⟨his, h⟩
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hRange; dsimp only [vals, Arg.val,
              lkExprLooseBVarRangeSpec, lkExprDataSpec]
            refine ⟨hdr, ed, Rd, hed, ?_⟩
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              exact lkIncSpec_mono hinc fun () m' hQ => by sym => fsteps

/-- Exact fast-path specification of `lk_expr_lower_loose_bvars(rt, e, s, d)`. -/
@[expose] def lkExprLowerLooseBVarsFastSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, e, s, d, ()) m Q X =>
    lkExprShiftLooseBVarsCoreFastSpec (rt, e, s, d, 1#32, ()) m Q X

theorem lkExprLowerLooseBVarsFastSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprLowerLooseBVarsFastSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprLowerLooseBVarsFastSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, e, s, d, ⟨⟩⟩
  dsimp only [lkExprLowerLooseBVarsFastSpec] at h ⊢
  exact lkExprShiftLooseBVarsCoreFastSpec_mono (X1 := X1) (X2 := X2) h himp

theorem lk_expr_lower_loose_bvars_fast_wp (Γ : Env)
    (hShift : Γ.Has "lk_expr_shift_loose_bvars_core" lkExprShiftLooseBVarsCoreFastSpec) :
    ∀ xs m Q X, lkExprLowerLooseBVarsFastSpec xs m Q X →
      Func.wp Γ lk_expr_lower_loose_bvars.body xs m Q X := by
  dsimp [lk_expr_lower_loose_bvars]; rintro ⟨rt, e, s, d, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_expr_lower_loose_bvars_body
  apply wp_call_of_spec; apply hShift; dsimp only [vals, Arg.val]
  exact lkExprShiftLooseBVarsCoreFastSpec_mono (X1 := X) (X2 := X) hspec
    fun (r, ()) m' hQ => by sym => fsteps

/-! ## 2. Exact `SfAlgLctxStateAt` Stealing Transitions for `mk_lam`, `mk_forall`, `mk_let` -/

theorem ctor_pay_atPtr_3_u64_u8 (p c0 c1 c2 v : BitVec 64) (b : BitVec 8) (cap : Nat) :
    (LkObjPayload.ctor [c0, c1, c2] (scalarToBytes i64 v ++ [b.toNat.toUInt8])).atPtr p cap =
    (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) c2 ⋆
     cell64 (p + 32#64) v ⋆ cell (t := i8) (p + 40#64) b ⋆ region (p + 41#64) (cap - 41)) := by
  funext m
  have hlen8 : (scalarToBytes i64 v).length = 8 := scalarToBytes_length i64 v
  have hlen9 : (scalarToBytes i64 v ++ [b.toNat.toUInt8]).length = 9 := by simp [hlen8]
  have hbytes : bytes (p + 32#64) (scalarToBytes i64 v) = cell64 (p + 32#64) v := rfl
  simp only [LkObjPayload.atPtr, array64, List.length_cons, List.length_nil, hlen9]
  rw [bytes_append_split _ _ _ 8 hlen8 (by omega),
    show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + BitVec.ofNat 64 (8 + (0 + 1 + 1 + 1) * 8) = p + 32#64 from rfl,
    show p + 32#64 + BitVec.ofNat 64 8 = p + 40#64 by rw [BitVec.add_assoc]; rfl,
    show p + BitVec.ofNat 64 (8 + (0 + 1 + 1 + 1) * 8 + 9) = p + 41#64 from rfl,
    hbytes, cell_i8_eq_bytes_f, show 8 + (0 + 1 + 1 + 1) * 8 + 9 = 41 from rfl]
  simp only [sep_emp, sep_assoc]

theorem ctor_pay_atPtr_4_u64_u8 (p c0 c1 c2 c3 v : BitVec 64) (b : BitVec 8) (cap : Nat) :
    (LkObjPayload.ctor [c0, c1, c2, c3] (scalarToBytes i64 v ++ [b.toNat.toUInt8])).atPtr p cap =
    (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) c2 ⋆
     cell64 (p + 32#64) c3 ⋆ cell64 (p + 40#64) v ⋆ cell (t := i8) (p + 48#64) b ⋆
     region (p + 49#64) (cap - 49)) := by
  funext m
  have hlen8 : (scalarToBytes i64 v).length = 8 := scalarToBytes_length i64 v
  have hlen9 : (scalarToBytes i64 v ++ [b.toNat.toUInt8]).length = 9 := by simp [hlen8]
  have hbytes : bytes (p + 40#64) (scalarToBytes i64 v) = cell64 (p + 40#64) v := rfl
  simp only [LkObjPayload.atPtr, array64, List.length_cons, List.length_nil, hlen9]
  rw [bytes_append_split _ _ _ 8 hlen8 (by omega),
    show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
    show p + BitVec.ofNat 64 (8 + (0 + 1 + 1 + 1 + 1) * 8) = p + 40#64 from rfl,
    show p + 40#64 + BitVec.ofNat 64 8 = p + 48#64 by rw [BitVec.add_assoc]; rfl,
    show p + BitVec.ofNat 64 (8 + (0 + 1 + 1 + 1 + 1) * 8 + 9) = p + 49#64 from rfl,
    hbytes, cell_i8_eq_bytes_f, show 8 + (0 + 1 + 1 + 1 + 1) * 8 + 9 = 49 from rfl]
  simp only [sep_emp, sep_assoc]

/-- Shared helper discharging stealing `lk_expr_mk_lam` (`isLam = true`) and `lk_expr_mk_forall`
(`isLam = false`) on `SfAlgLctxStateAt` with exact `LkRcInv`, `LkHeapTcWf`, and
`LkHeapFVarsFreshForGen`! -/
private theorem sfaSt_exprMkBinder_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin
    ngPfx ngIdx H R A F Δ lps k m} (isLam : Bool) {unp typ bdp : BitVec 64} {biW : BitVec 32}
    {nm : LkName} {tyE bdE : LkExpr} {bi : LkBinderInfo} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H (rcAdd1 (rcAdd1 (rcAdd1 R unp) typ) bdp) A F Δ lps k m)
    (hun : LiveNameIn H unp nm) (hty : LiveExprIn H typ tyE) (hbd : LiveExprIn H bdp bdE)
    (hbi : biW = bi.toU8.setWidth 32)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H'
        (if res = 0#64 then R else rcAdd1 R res) A F Δ lps k m' →
      (res ≠ 0#64 → H res = none ∧ LkHeapExt H H' ∧
        LiveExprIn H' res (if isLam then .lam nm tyE bdE bi else .forallE nm tyE bdE bi)) →
      Q (res, ()) m') :
    lkExprMkBinderExtSpec (if isLam then 6 else 7) (if isLam then 29#32 else 31#32)
      (cfg.base.rt, unp, typ, bdp, biW, ()) m Q X := by
  have hinv := hm.pack.to_liveHeapInv
  obtain ⟨tHdr, htyAt⟩ := lkExprObjDataAt_of_liveExpr hinv hty
  obtain ⟨bHdr, hbdAt⟩ := lkExprObjDataAt_of_liveExpr hinv hbd
  rcases hm with ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
  let Frest : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ F
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ :=
    lkTwoZoneExt_unpack_mh (by dsimp only [Frest]; fperm hmem :
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest) m)
  refine ⟨tHdr, bHdr, tyE.data, bdE.data, regs, live, rm, R0, htyAt, hbdAt, hmU,
    fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    have hm1St : SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H
        (rcAdd1 (rcAdd1 (rcAdd1 R unp) typ) bdp) A F Δ lps k m1 :=
      ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat, hpref, hndV,
        hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr,
        by dsimp only [Frest] at hm1Ext; fperm hm1Ext⟩
    have hcomm : rcAdd1 (rcAdd1 (rcAdd1 R unp) typ) bdp =
        rcAdd1 (rcAdd1 (rcAdd1 R bdp) typ) unp := by funext q; simp only [rcAdd1]; omega
    refine sfaSt_dec_spec (hcomm ▸ hm1St) fun _ H2 m2 hle12 hm2St => ?_
    refine sfaSt_dec_spec hm2St fun _ H3 m3 hle23 hm3St => ?_
    refine sfaSt_dec_spec hm3St fun _ H4 m4 hle34 hm4St => ?_
    have hR0live : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := fun q hq =>
      hRlive q (by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)
    have hle02 : LkHeapLeOn (sfRcReach cfg H R) H H2 :=
      LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hle12
    have hle03 := sfaSt_hle_trans_b hndH hR0live
      (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hle02 hle23
    have hle04 := sfaSt_hle_trans_b hndH hR0live (fun _ h => h) hle03 hle34
    exact hQ 0#64 H4 m4 hle04 (by rw [ite_eq_left rfl]; exact hm4St) fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hns, h48, hcapEq, hliveNone, hm'⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eNew : LkExpr := if isLam then .lam nm tyE bdE bi else .forallE nm tyE bdE bi
    have hDataEq : lkExprBinderData (if isLam then 29#32 else 31#32) tyE.data bdE.data =
        eNew.data := by
      cases isLam with
      | false => exact lkExprBinderData_forall_eq_data nm tyE bdE bi
      | true => exact lkExprBinderData_lam_eq_data nm tyE bdE bi
    have hbiEq : (biW &&& 3#32).setWidth 8 = bi.toU8 := by rw [hbi]; exact lkBinderInfo_mask_eq bi
    let tagN : Nat := if isLam then 6 else 7
    let scB : List UInt8 := scalarToBytes i64 eNew.data ++ [bi.toU8.toNat.toUInt8]
    have hscLen : scB.length = 9 := by simp [scB, scalarToBytes_length, show i64.bytes = 8 from rfl]
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr tagN 3 9, cap := cap, pay := .ctor [unp, typ, bdp] scB }
    obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
      lkCtorObj_wf_cs_lctx tagN [unp, typ, bdp] scB cap
        (by cases isLam <;> decide) (by simp [lkMaxCtorNumObjs])
        (by rw [hscLen]; decide)
        (by rw [hscLen]; simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h48)
        hcapLt (by rw [hscLen]; simp [lkCtorAlignedSize, lkCtorRawSize, lkAlign8])
    have hhdrEq : eo.hdr = lkMkCtorHdr tagN [unp, typ, bdp].length scB.length := by
      simp [eo, hscLen]
    let eo2 : LkHeapObj :=
      { hdr := lkMkCtorHdr tagN [unp, typ, bdp].length scB.length, cap := cap,
        pay := .ctor [unp, typ, bdp] scB }
    have heoEq : eo = eo2 := by simp [eo, eo2, hscLen]
    have hm'Pay : (MultiHeapInv cfg.base.rt regs' (live.insert p cap) ⋆
        lkRtMetaMem cfg.base.rt
          { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo, scB, tagN]; rw [ctor_pay_atPtr_3_u64_u8, ← hDataEq, ← hbiEq]; fperm hm'
    obtain ⟨hfresh, hm'Ext⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hns heoRc
      hliveNone (hhdrEq.symm ▸ heoWf) rfl hm'Pay
    let R_tot : BitVec 64 → Nat :=
      fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull cfg.R_env R q
    have hRtotLive : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
      hRlive q (by simp only [rcSupp, rcFull, rcAdd1, R_tot] at hq ⊢; omega)
    have hunLive := liveNameIn_liveObjAt_f hun
    have htyLive := liveExprIn_liveObjAt_b hty
    have hbdLive := liveExprIn_liveObjAt_b hbd
    obtain ⟨addrs, hacc⟩ := hrc
    have haccP : LkRcAcc H addrs (rcAddList R_tot [unp, typ, bdp]) := by
      refine ⟨hacc.1, hacc.2.1, fun q o hq => ?_⟩
      have hcnt : [unp, typ, bdp].count q =
          (if q = unp then 1 else 0) + (if q = typ then 1 else 0) + (if q = bdp then 1 else 0) := by
        rw [list_count_cons_b, list_count_cons_b, list_count_cons_b, List.count_nil]; omega
      have hEq : rcAddList R_tot [unp, typ, bdp] q =
          (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
          rcFull cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 R unp) typ) bdp) q := by
        simp only [rcAddList, R_tot, rcFull, rcAdd1, hcnt]; omega
      rw [hEq]; exact hacc.2.2 q o hq
    have hrcP : LkRcInv (H.insert p eo) (rcAdd1 R_tot p) :=
      ⟨p :: addrs, lkRcAcc_alloc_steal_list haccP hndH hRtotLive hp0 hns hfresh rfl rfl
        fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;>
            exact lkLiveObjAt_ne_of_fresh hfresh hp0 hns (by assumption)⟩
    have hsumP : (fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull cfg.R_env (rcAdd1 R p) q) = rcAdd1 R_tot p := by
      funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
    have hle := lkHeapLe_of_alloc (obj := eo) hfresh
    have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eo) q := fun q hq =>
      hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
        let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
    have hRlive' : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + rcUnit ngPfx r +
        sfTcCachesMapRc cs r + R_pin r) + rcFull cfg.R_env (rcAdd1 R p) r) q →
        LkLiveObjAtH (H.insert p eo) q := by
      intro q hq; rw [hsumP] at hq; unfold rcSupp rcAdd1 at hq
      by_cases hqp : q = p
      · subst hqp; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
      · rw [ite_eq_right hqp, Nat.add_zero] at hq; exact hup q (hRtotLive q hq)
    have hCtor : LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p tagN [unp, typ, bdp] scB :=
      ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], by rw [hhdrEq]; exact heoTag,
        by rw [hhdrEq]; exact heoOth, rfl⟩⟩
    have heNew : LiveExprIn (H.insert p eo) p eNew := by
      cases isLam
      · exact ⟨unp, typ, bdp, hCtor, liveNameIn_mono hle hun, liveExprIn_mono hle hty,
          liveExprIn_mono hle hbd⟩
      · exact ⟨unp, typ, bdp, hCtor, liveNameIn_mono hle hun, liveExprIn_mono hle hty,
          liveExprIn_mono hle hbd⟩
    obtain ⟨hmdT, hempT⟩ := htc.2.2 typ tyE hty
    obtain ⟨hmdB, hempB⟩ := htc.2.2 bdp bdE hbd
    have hmdNew : lkMDataDepth eNew ≤ cfg.base.M := by
      cases isLam <;> exact Nat.zero_le _
    have hempNew : LkExprEmptyMData eNew := by
      cases isLam <;> exact ⟨hempT, hempB⟩
    have hfrNew : ∀ j, lkExprNoFVar (lkNgenAt ng j) eNew := fun j => by
      cases isLam <;> exact ⟨hfvFr typ tyE hty j, hfvFr bdp bdE hbd j⟩
    obtain ⟨hext, hSt'⟩ := sfaSt_repack_insert_expr hFr hdisj hwfH hndH htc hmpz hmpzB hcs0
      hfresh hp0 hns (fun _ _ _ _ _ hc => by cases hc)
      (fun c hc => by
        dsimp only [eo, LkObjPayload.children] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with hEq | hEq | hEq <;> rw [hEq] <;> assumption)
      (heoEq.symm ▸ heoCs)
      heNew hmdNew hempNew hfrNew (hsumP.symm ▸ hrcP) hRlive'
      (fun q hq => hRtotLive q (by simp only [rcSupp, rcFull, R_tot] at hq ⊢; omega))
      hcs hfl hcompat hpref hndV hch hlp hrlp hngPfx hngIdx hngLe hfvFr hvlFr hstFr
      (by dsimp only [Frest] at hm'Ext; fperm hm'Ext)
    exact hQ p (H.insert p eo) m' hle.to_on (by rw [ite_eq_right hp0]; exact hSt') fun _ =>
      ⟨hfresh, hext, heNew⟩

theorem sfaSt_exprMkLam_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin
    ngPfx ngIdx H R A F Δ lps k m} {unp typ bdp : BitVec 64} {biW : BitVec 32}
    {nm : LkName} {tyE bdE : LkExpr} {bi : LkBinderInfo} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H (rcAdd1 (rcAdd1 (rcAdd1 R unp) typ) bdp) A F Δ lps k m)
    (hun : LiveNameIn H unp nm) (hty : LiveExprIn H typ tyE) (hbd : LiveExprIn H bdp bdE)
    (hbi : biW = bi.toU8.setWidth 32)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H'
        (if res = 0#64 then R else rcAdd1 R res) A F Δ lps k m' →
      (res ≠ 0#64 → H res = none ∧ LkHeapExt H H' ∧ LiveExprIn H' res (.lam nm tyE bdE bi)) →
      Q (res, ()) m') :
    lkExprMkBinderExtSpec 6 29#32 (cfg.base.rt, unp, typ, bdp, biW, ()) m Q X :=
  sfaSt_exprMkBinder_spec true hm hun hty hbd hbi hQ

theorem sfaSt_exprMkForall_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin
    ngPfx ngIdx H R A F Δ lps k m} {unp typ bdp : BitVec 64} {biW : BitVec 32}
    {nm : LkName} {tyE bdE : LkExpr} {bi : LkBinderInfo} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H (rcAdd1 (rcAdd1 (rcAdd1 R unp) typ) bdp) A F Δ lps k m)
    (hun : LiveNameIn H unp nm) (hty : LiveExprIn H typ tyE) (hbd : LiveExprIn H bdp bdE)
    (hbi : biW = bi.toU8.setWidth 32)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H'
        (if res = 0#64 then R else rcAdd1 R res) A F Δ lps k m' →
      (res ≠ 0#64 → H res = none ∧ LkHeapExt H H' ∧ LiveExprIn H' res (.forallE nm tyE bdE bi)) →
      Q (res, ()) m') :
    lkExprMkBinderExtSpec 7 31#32 (cfg.base.rt, unp, typ, bdp, biW, ()) m Q X :=
  sfaSt_exprMkBinder_spec false hm hun hty hbd hbi hQ

theorem sfaSt_exprMkLet_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin
    ngPfx ngIdx H R A F Δ lps k m} {unp typ valp bdp : BitVec 64}
    {nm : LkName} {tyE valE bdE : LkExpr} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R unp) typ) valp) bdp) A F Δ lps k m)
    (hun : LiveNameIn H unp nm) (hty : LiveExprIn H typ tyE)
    (hval : LiveExprIn H valp valE) (hbd : LiveExprIn H bdp bdE)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H'
        (if res = 0#64 then R else rcAdd1 R res) A F Δ lps k m' →
      (res ≠ 0#64 → H res = none ∧ LkHeapExt H H' ∧
        LiveExprIn H' res (.letE nm tyE valE bdE false)) →
      Q (res, ()) m') :
    lkExprMkLetExtSpec (cfg.base.rt, unp, typ, valp, bdp, 0#32, ()) m Q X := by
  have hinv := hm.pack.to_liveHeapInv
  obtain ⟨tHdr, htyAt⟩ := lkExprObjDataAt_of_liveExpr hinv hty
  obtain ⟨vHdr, hvalAt⟩ := lkExprObjDataAt_of_liveExpr hinv hval
  obtain ⟨bHdr, hbdAt⟩ := lkExprObjDataAt_of_liveExpr hinv hbd
  rcases hm with ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
  let Frest : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ F
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ :=
    lkTwoZoneExt_unpack_mh (by dsimp only [Frest]; fperm hmem :
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest) m)
  refine ⟨tHdr, vHdr, bHdr, tyE.data, valE.data, bdE.data, regs, live, rm, R0,
    htyAt, hvalAt, hbdAt, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    have hm1St : SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H
        (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R unp) typ) valp) bdp) A F Δ lps k m1 :=
      ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat, hpref, hndV,
        hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr,
        by dsimp only [Frest] at hm1Ext; fperm hm1Ext⟩
    have hcomm : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R unp) typ) valp) bdp =
        rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R bdp) valp) typ) unp := by
      funext q; simp only [rcAdd1]; omega
    refine sfaSt_dec_spec (hcomm ▸ hm1St) fun _ H2 m2 hle12 hm2St => ?_
    refine sfaSt_dec_spec hm2St fun _ H3 m3 hle23 hm3St => ?_
    refine sfaSt_dec_spec hm3St fun _ H4 m4 hle34 hm4St => ?_
    refine sfaSt_dec_spec hm4St fun _ H5 m5 hle45 hm5St => ?_
    have hR0live : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := fun q hq =>
      hRlive q (by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)
    have hle02 : LkHeapLeOn (sfRcReach cfg H R) H H2 :=
      LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hle12
    have hle03 := sfaSt_hle_trans_b hndH hR0live
      (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hle02 hle23
    have hle04 := sfaSt_hle_trans_b hndH hR0live
      (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hle03 hle34
    have hle05 := sfaSt_hle_trans_b hndH hR0live (fun _ h => h) hle04 hle45
    exact hQ 0#64 H5 m5 hle05 (by rw [ite_eq_left rfl]; exact hm5St) fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hns, h56, hcapEq, hliveNone, hm'⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eNew : LkExpr := .letE nm tyE valE bdE false
    have hDataEq : lkExprLetData tyE.data valE.data bdE.data 0#32 = eNew.data :=
      lkExprLetData_eq_data nm tyE valE bdE false
    let scL : List UInt8 := scalarToBytes i64 eNew.data ++ [(0#8 : BitVec 8).toNat.toUInt8]
    have hscLen : scL.length = 9 := by simp [scL, scalarToBytes_length, show i64.bytes = 8 from rfl]
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 8 4 9, cap := cap, pay := .ctor [unp, typ, valp, bdp] scL }
    obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
      lkCtorObj_wf_cs_lctx 8 [unp, typ, valp, bdp] scL cap
        (by decide) (by simp [lkMaxCtorNumObjs]) (by rw [hscLen]; decide)
        (by rw [hscLen]; simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h56)
        hcapLt (by rw [hscLen]; simp [lkCtorAlignedSize, lkCtorRawSize, lkAlign8])
    have hm'Pay : (MultiHeapInv cfg.base.rt regs' (live.insert p cap) ⋆
        lkRtMetaMem cfg.base.rt
          { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo, scL]; rw [ctor_pay_atPtr_4_u64_u8, ← hDataEq]
      simp only [show ((0#32 : BitVec 32) != 0#32) = false from rfl, Bool.false_eq_true,
        ↓reduceIte] at hm'
      fperm hm'
    have hhdrEq : eo.hdr = lkMkCtorHdr 8 [unp, typ, valp, bdp].length scL.length := by
      simp [eo, hscLen]
    let eo2 : LkHeapObj :=
      { hdr := lkMkCtorHdr 8 [unp, typ, valp, bdp].length scL.length, cap := cap,
        pay := .ctor [unp, typ, valp, bdp] scL }
    have heoEq : eo = eo2 := by simp [eo, eo2, hscLen]
    obtain ⟨hfresh, hm'Ext⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hns heoRc
      hliveNone (hhdrEq.symm ▸ heoWf) rfl hm'Pay
    let R_tot : BitVec 64 → Nat :=
      fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull cfg.R_env R q
    have hRtotLive : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
      hRlive q (by simp only [rcSupp, rcFull, rcAdd1, R_tot] at hq ⊢; omega)
    have hunLive := liveNameIn_liveObjAt_f hun
    have htyLive := liveExprIn_liveObjAt_b hty
    have hvalLive := liveExprIn_liveObjAt_b hval
    have hbdLive := liveExprIn_liveObjAt_b hbd
    obtain ⟨addrs, hacc⟩ := hrc
    have haccP : LkRcAcc H addrs (rcAddList R_tot [unp, typ, valp, bdp]) := by
      refine ⟨hacc.1, hacc.2.1, fun q o hq => ?_⟩
      have hcnt : [unp, typ, valp, bdp].count q =
          (if q = unp then 1 else 0) + (if q = typ then 1 else 0) +
          (if q = valp then 1 else 0) + (if q = bdp then 1 else 0) := by
        rw [list_count_cons_b, list_count_cons_b, list_count_cons_b, list_count_cons_b,
          List.count_nil]; omega
      have hEq : rcAddList R_tot [unp, typ, valp, bdp] q =
          (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
          rcFull cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R unp) typ) valp) bdp) q := by
        simp only [rcAddList, R_tot, rcFull, rcAdd1, hcnt]; omega
      rw [hEq]; exact hacc.2.2 q o hq
    have hrcP : LkRcInv (H.insert p eo) (rcAdd1 R_tot p) :=
      ⟨p :: addrs, lkRcAcc_alloc_steal_list haccP hndH hRtotLive hp0 hns hfresh rfl rfl
        fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl <;>
            exact lkLiveObjAt_ne_of_fresh hfresh hp0 hns (by assumption)⟩
    have hsumP : (fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull cfg.R_env (rcAdd1 R p) q) = rcAdd1 R_tot p := by
      funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
    have hle := lkHeapLe_of_alloc (obj := eo) hfresh
    have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eo) q := fun q hq =>
      hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
        let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
    have hRlive' : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + rcUnit ngPfx r +
        sfTcCachesMapRc cs r + R_pin r) + rcFull cfg.R_env (rcAdd1 R p) r) q →
        LkLiveObjAtH (H.insert p eo) q := by
      intro q hq; rw [hsumP] at hq; unfold rcSupp rcAdd1 at hq
      by_cases hqp : q = p
      · subst hqp; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
      · rw [ite_eq_right hqp, Nat.add_zero] at hq; exact hup q (hRtotLive q hq)
    have heNew : LiveExprIn (H.insert p eo) p eNew :=
      ⟨unp, typ, valp, bdp,
        ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], by rw [hhdrEq]; exact heoTag,
          by rw [hhdrEq]; exact heoOth, rfl⟩⟩,
        liveNameIn_mono hle hun, liveExprIn_mono hle hty, liveExprIn_mono hle hval,
        liveExprIn_mono hle hbd⟩
    obtain ⟨hmdT, hempT⟩ := htc.2.2 typ tyE hty
    obtain ⟨hmdV, hempV⟩ := htc.2.2 valp valE hval
    obtain ⟨hmdB, hempB⟩ := htc.2.2 bdp bdE hbd
    have hmdNew : lkMDataDepth eNew ≤ cfg.base.M := Nat.zero_le _
    have hempNew : LkExprEmptyMData eNew := ⟨hempT, hempV, hempB⟩
    have hfrNew : ∀ j, lkExprNoFVar (lkNgenAt ng j) eNew := fun j =>
      ⟨hfvFr typ tyE hty j, hfvFr valp valE hval j, hfvFr bdp bdE hbd j⟩
    obtain ⟨hext, hSt'⟩ := sfaSt_repack_insert_expr hFr hdisj hwfH hndH htc hmpz hmpzB hcs0
      hfresh hp0 hns (fun _ _ _ _ _ hc => by cases hc)
      (fun c hc => by
        dsimp only [eo, LkObjPayload.children] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with hEq | hEq | hEq | hEq <;> rw [hEq] <;> assumption)
      (heoEq.symm ▸ heoCs)
      heNew hmdNew hempNew hfrNew (hsumP.symm ▸ hrcP) hRlive'
      (fun q hq => hRtotLive q (by simp only [rcSupp, rcFull, R_tot] at hq ⊢; omega))
      hcs hfl hcompat hpref hndV hch hlp hrlp hngPfx hngIdx hngLe hfvFr hvlFr hstFr
      (by dsimp only [Frest] at hm'Ext; fperm hm'Ext)
    exact hQ p (H.insert p eo) m' hle.to_on (by rw [ite_eq_right hp0]; exact hSt') fun _ =>
      ⟨hfresh, hext, heNew⟩

/-! ## 3. Real Compiled C0 WPs for `lk_lctx_mk_binding`, `lk_lctx_mk_pi`, `lk_lctx_mk_lambda` -/

/-- Exact reverse-loop continuation specification of `lk_lctx_mk_binding` (`LocalCtx.lean:658-718`),
parameterized over ANY monotone `(absSpec, hasBVarSpec, lowSpec)`! -/
@[expose] def lkLctxMkBindingLoopExtSpec
    (absSpec : Spec [i64, i64, i64, i64, i64] [i64])
    (hasBVarSpec : Spec [i64, i64, i64] [i32])
    (lowSpec : Spec [i64, i64, i64, i64] [i64])
    (rt lctx pool fvars : BitVec 64) (isLam remDead : Bool) :
    Nat → BitVec 64 → Mem 64 → Post [i64] → Prop
  | 0, curR, m, Q => Q (curR, ()) m
  | k + 1, curR, m, Q =>
    ∃ (fv : BitVec 64) (Rf : Mem 64 → Prop),
      (cell64 (fvars + BitVec.ofNat 64 k * 8#64) fv ⋆ Rf) m ∧
      if fv = 0#64 ∨ isTaggedScalar fv = true then
        lkDecExtCoreSpec (rt, curR, ()) m (fun _ m1 => Q (0#64, ()) m1) (fun _ _ _ _ => False)
      else
        lkObjTagSpec (fv, ()) m
          (fun (ftag, ()) m1 =>
            if ftag ≠ 1#32 then
              lkDecExtCoreSpec (rt, curR, ()) m1 (fun _ m2 => Q (0#64, ()) m2)
                (fun _ _ _ _ => False)
            else
              lkCtorGetSpec (fv, 0#32, ()) m1
                (fun (fid, ()) m2 =>
                  lkLctxFindDeclSpec (lctx, fid, ()) m2
                    (fun (decl, ()) m3 =>
                      if decl = 0#64 then
                        lkDecExtCoreSpec (rt, curR, ()) m3 (fun _ m4 => Q (0#64, ()) m4)
                          (fun _ _ _ _ => False)
                      else
                        lkCtorGetSpec (decl, 2#32, ()) m3
                          (fun (uname, ()) m4 =>
                            lkCtorGetSpec (decl, 3#32, ()) m4
                              (fun (dtype, ()) m5 =>
                                lkObjTagSpec (decl, ()) m5
                                  (fun (dtag, ()) m6 =>
                                    if dtag = 1#32 then
                                      let contLet (keep : BitVec 32) (m7 : Mem 64) : Prop :=
                                        if keep ≠ 0#32 then
                                          absSpec (rt, pool, dtype, BitVec.ofNat 64 k, fvars, ()) m7
                                            (fun (atype, ()) m8 =>
                                              if atype = 0#64 then
                                                lkDecExtCoreSpec (rt, curR, ()) m8
                                                  (fun _ m9 => Q (0#64, ()) m9)
                                                  (fun _ _ _ _ => False)
                                              else
                                                lkCtorGetSpec (decl, 4#32, ()) m8
                                                  (fun (dval, ()) m9 =>
                                                    absSpec (rt, pool, dval, BitVec.ofNat 64 k,
                                                      fvars, ()) m9
                                                      (fun (aval, ()) m10 =>
                                                        if aval = 0#64 then
                                                          lkDecExtCoreSpec (rt, atype, ()) m10
                                                            (fun _ m11 =>
                                                              lkDecExtCoreSpec (rt, curR, ()) m11
                                                                (fun _ m12 => Q (0#64, ()) m12)
                                                                (fun _ _ _ _ => False))
                                                            (fun _ _ _ _ => False)
                                                        else
                                                          lkIncSpec (uname, ()) m10
                                                            (fun () m11 =>
                                                              lkExprMkLetExtSpec (rt, uname, atype,
                                                                aval, curR, 0#32, ()) m11
                                                                (fun (nextR, ()) m12 =>
                                                                  if nextR = 0#64 then
                                                                    Q (0#64, ()) m12
                                                                  else
                                                                    lkLctxMkBindingLoopExtSpec
                                                                      absSpec hasBVarSpec lowSpec
                                                                      rt lctx pool fvars isLam
                                                                      remDead k nextR m12 Q)
                                                                (fun _ _ _ _ => False))
                                                            (fun _ _ _ _ => False))
                                                      (fun _ _ _ _ => False))
                                                  (fun _ _ _ _ => False))
                                            (fun _ _ _ _ => False)
                                        else
                                          lowSpec (rt, curR, 1#64, 1#64, ()) m7
                                            (fun (nextR, ()) m8 =>
                                              if nextR = 0#64 then
                                                lkDecExtCoreSpec (rt, curR, ()) m8
                                                  (fun _ m9 => Q (0#64, ()) m9)
                                                  (fun _ _ _ _ => False)
                                              else
                                                lkDecExtCoreSpec (rt, curR, ()) m8
                                                  (fun _ m9 =>
                                                    lkLctxMkBindingLoopExtSpec absSpec hasBVarSpec
                                                      lowSpec rt lctx pool fvars isLam remDead k
                                                      nextR m9 Q)
                                                  (fun _ _ _ _ => False))
                                            (fun _ _ _ _ => False)
                                      if remDead then
                                        hasBVarSpec (rt, curR, 0#64, ()) m6
                                          (fun (has0, ()) m7 =>
                                            if has0 = 2#32 then
                                              lkDecExtCoreSpec (rt, curR, ()) m7
                                                (fun _ m8 => Q (0#64, ()) m8) (fun _ _ _ _ => False)
                                            else contLet has0 m7)
                                          (fun _ _ _ _ => False)
                                      else contLet 1#32 m6
                                    else
                                      absSpec (rt, pool, dtype, BitVec.ofNat 64 k, fvars, ()) m6
                                        (fun (atype, ()) m7 =>
                                          if atype = 0#64 then
                                            lkDecExtCoreSpec (rt, curR, ()) m7
                                              (fun _ m8 => Q (0#64, ()) m8) (fun _ _ _ _ => False)
                                          else
                                            lkCtorGetU8Spec (decl, 32#32, ()) m7
                                              (fun (bi, ()) m8 =>
                                                lkIncSpec (uname, ()) m8
                                                  (fun () m9 =>
                                                    lkExprMkBinderExtSpec
                                                      (if isLam then 6 else 7)
                                                      (if isLam then 29#32 else 31#32)
                                                      (rt, uname, atype, curR, bi, ()) m9
                                                      (fun (nextR, ()) m10 =>
                                                        if nextR = 0#64 then Q (0#64, ()) m10
                                                        else
                                                          lkLctxMkBindingLoopExtSpec absSpec
                                                            hasBVarSpec lowSpec rt lctx pool fvars
                                                            isLam remDead k nextR m10 Q)
                                                      (fun _ _ _ _ => False))
                                                  (fun _ _ _ _ => False))
                                              (fun _ _ _ _ => False))
                                        (fun _ _ _ _ => False))
                                  (fun _ _ _ _ => False))
                              (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)

/-- Full continuation specification of `lk_lctx_mk_binding(rt, lctx, num, fvars, body, flags)`. -/
@[expose] def lkLctxMkBindingExtSpec
    (absSpec : Spec [i64, i64, i64, i64, i64] [i64])
    (hasBVarSpec : Spec [i64, i64, i64] [i32])
    (lowSpec : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, lctx, num, fvars, body, flags, ()) m Q _ =>
    if lctx = 0#64 ∨ body = 0#64 then
      Q (0#64, ()) m
    else
      lkLctxValidateFvarsSpec (lctx, num, fvars, ()) m
        (fun (ok, ()) m1 =>
          if ok = 0#32 then Q (0#64, ()) m1
          else
            ∃ (pool : BitVec 64) (Rp : Mem 64 → Prop),
              (cell64 (lctx + 16#64) pool ⋆ Rp) m1 ∧
              absSpec (rt, pool, body, num, fvars, ()) m1
                (fun (r0, ()) m2 =>
                  if r0 = 0#64 then Q (0#64, ()) m2
                  else
                    lkLctxMkBindingLoopExtSpec absSpec hasBVarSpec lowSpec rt lctx pool fvars
                      (decide ((flags &&& 1#32) ≠ 0#32)) (decide ((flags &&& 2#32) ≠ 0#32))
                      num.toNat r0 m2 Q)
                (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)

/-- Full specification of `lk_lctx_mk_pi(rt, lctx, num, fvars, body, remove_dead_let)`. -/
@[expose] def lkLctxMkPiExtSpec
    (absSpec : Spec [i64, i64, i64, i64, i64] [i64])
    (hasBVarSpec : Spec [i64, i64, i64] [i32])
    (lowSpec : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, lctx, num, fvars, body, remDead, ()) m Q X =>
    lkLctxMkBindingExtSpec absSpec hasBVarSpec lowSpec
      (rt, lctx, num, fvars, body, if remDead ≠ 0#32 then 2#32 else 0#32, ()) m Q X

/-- Full specification of `lk_lctx_mk_lambda(rt, lctx, num, fvars, body, remove_dead_let)`. -/
@[expose] def lkLctxMkLambdaExtSpec
    (absSpec : Spec [i64, i64, i64, i64, i64] [i64])
    (hasBVarSpec : Spec [i64, i64, i64] [i32])
    (lowSpec : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, lctx, num, fvars, body, remDead, ()) m Q X =>
    lkLctxMkBindingExtSpec absSpec hasBVarSpec lowSpec
      (rt, lctx, num, fvars, body, if remDead ≠ 0#32 then 3#32 else 1#32, ()) m Q X

private theorem lkLctxMkBindingLoopExtSpec_mono
    {absSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    {hasBVarSpec : Spec [i64, i64, i64] [i32]}
    {lowSpec : Spec [i64, i64, i64, i64] [i64]}
    (hAbsM : ∀ xs m Q1 Q2 X1 X2, absSpec xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') →
      absSpec xs m Q2 X2)
    (hHasM : ∀ xs m Q1 Q2 X1 X2, hasBVarSpec xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') →
      hasBVarSpec xs m Q2 X2)
    (hLowM : ∀ xs m Q1 Q2 X1 X2, lowSpec xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') →
      lowSpec xs m Q2 X2)
    {rt lctx pool fvars : BitVec 64} {isLam remDead : Bool} :
    ∀ {k curR m} {Q1 Q2 : Post [i64]},
      lkLctxMkBindingLoopExtSpec absSpec hasBVarSpec lowSpec rt lctx pool fvars isLam remDead
        k curR m Q1 →
      (∀ r m', Q1 r m' → Q2 r m') →
      lkLctxMkBindingLoopExtSpec absSpec hasBVarSpec lowSpec rt lctx pool fvars isLam remDead
        k curR m Q2
  | 0, _, _, _, _, h, himp => himp _ _ h
  | k + 1, curR, m, Q1, Q2, ⟨fv, Rf, hfv, hbr⟩, himp => by
    refine ⟨fv, Rf, hfv, ?_⟩
    by_cases hsc : fv = 0#64 ∨ isTaggedScalar fv = true
    · rw [ite_eq_left hsc] at hbr ⊢; exact lkDecExtCoreSpec_mono hbr fun _ m1 h1 => himp _ _ h1
    · rw [ite_eq_right hsc] at hbr ⊢
      refine lkObjTagSpec_mono_b hbr fun (ftag, ()) m1 h1 => ?_
      dsimp only at h1 ⊢
      by_cases hft : ftag ≠ 1#32
      · rw [ite_eq_left hft] at h1 ⊢; exact lkDecExtCoreSpec_mono h1 fun _ m2 h2 => himp _ _ h2
      · rw [ite_eq_right hft] at h1 ⊢
        refine lkCtorGetSpec_mono_b h1 fun (fid, ()) m2 h2 =>
          lkLctxFindDeclSpec_mono_b h2 fun (decl, ()) m3 h3 => ?_
        dsimp only at h3 ⊢
        by_cases hd0 : decl = 0#64
        · rw [ite_eq_left hd0] at h3 ⊢; exact lkDecExtCoreSpec_mono h3 fun _ m4 h4 => himp _ _ h4
        · rw [ite_eq_right hd0] at h3 ⊢
          refine lkCtorGetSpec_mono_b h3 fun (uname, ()) m4 h4 =>
            lkCtorGetSpec_mono_b h4 fun (dtype, ()) m5 h5 =>
              lkObjTagSpec_mono_b h5 fun (dtag, ()) m6 h6 => ?_
          dsimp only at h6 ⊢
          by_cases hdt : dtag = 1#32
          · rw [ite_eq_left hdt] at h6 ⊢
            have hcont : ∀ (keep : BitVec 32) m7,
                (if keep ≠ 0#32 then
                  absSpec (rt, pool, dtype, BitVec.ofNat 64 k, fvars, ()) m7
                    (fun (atype, ()) m8 =>
                      if atype = 0#64 then
                        lkDecExtCoreSpec (rt, curR, ()) m8 (fun _ m9 => Q1 (0#64, ()) m9)
                          (fun _ _ _ _ => False)
                      else
                        lkCtorGetSpec (decl, 4#32, ()) m8
                          (fun (dval, ()) m9 =>
                            absSpec (rt, pool, dval, BitVec.ofNat 64 k, fvars, ()) m9
                              (fun (aval, ()) m10 =>
                                if aval = 0#64 then
                                  lkDecExtCoreSpec (rt, atype, ()) m10
                                    (fun _ m11 => lkDecExtCoreSpec (rt, curR, ()) m11
                                      (fun _ m12 => Q1 (0#64, ()) m12) (fun _ _ _ _ => False))
                                    (fun _ _ _ _ => False)
                                else
                                  lkIncSpec (uname, ()) m10
                                    (fun () m11 =>
                                      lkExprMkLetExtSpec (rt, uname, atype, aval, curR, 0#32, ())
                                        m11
                                        (fun (nextR, ()) m12 =>
                                          if nextR = 0#64 then Q1 (0#64, ()) m12
                                          else lkLctxMkBindingLoopExtSpec absSpec hasBVarSpec
                                            lowSpec rt lctx pool fvars isLam remDead k nextR m12 Q1)
                                        (fun _ _ _ _ => False))
                                    (fun _ _ _ _ => False))
                              (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False)
                else
                  lowSpec (rt, curR, 1#64, 1#64, ()) m7
                    (fun (nextR, ()) m8 =>
                      if nextR = 0#64 then
                        lkDecExtCoreSpec (rt, curR, ()) m8 (fun _ m9 => Q1 (0#64, ()) m9)
                          (fun _ _ _ _ => False)
                      else
                        lkDecExtCoreSpec (rt, curR, ()) m8
                          (fun _ m9 => lkLctxMkBindingLoopExtSpec absSpec hasBVarSpec lowSpec
                            rt lctx pool fvars isLam remDead k nextR m9 Q1)
                          (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False)) →
                (if keep ≠ 0#32 then
                  absSpec (rt, pool, dtype, BitVec.ofNat 64 k, fvars, ()) m7
                    (fun (atype, ()) m8 =>
                      if atype = 0#64 then
                        lkDecExtCoreSpec (rt, curR, ()) m8 (fun _ m9 => Q2 (0#64, ()) m9)
                          (fun _ _ _ _ => False)
                      else
                        lkCtorGetSpec (decl, 4#32, ()) m8
                          (fun (dval, ()) m9 =>
                            absSpec (rt, pool, dval, BitVec.ofNat 64 k, fvars, ()) m9
                              (fun (aval, ()) m10 =>
                                if aval = 0#64 then
                                  lkDecExtCoreSpec (rt, atype, ()) m10
                                    (fun _ m11 => lkDecExtCoreSpec (rt, curR, ()) m11
                                      (fun _ m12 => Q2 (0#64, ()) m12) (fun _ _ _ _ => False))
                                    (fun _ _ _ _ => False)
                                else
                                  lkIncSpec (uname, ()) m10
                                    (fun () m11 =>
                                      lkExprMkLetExtSpec (rt, uname, atype, aval, curR, 0#32, ())
                                        m11
                                        (fun (nextR, ()) m12 =>
                                          if nextR = 0#64 then Q2 (0#64, ()) m12
                                          else lkLctxMkBindingLoopExtSpec absSpec hasBVarSpec
                                            lowSpec rt lctx pool fvars isLam remDead k nextR m12 Q2)
                                        (fun _ _ _ _ => False))
                                    (fun _ _ _ _ => False))
                              (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False)
                else
                  lowSpec (rt, curR, 1#64, 1#64, ()) m7
                    (fun (nextR, ()) m8 =>
                      if nextR = 0#64 then
                        lkDecExtCoreSpec (rt, curR, ()) m8 (fun _ m9 => Q2 (0#64, ()) m9)
                          (fun _ _ _ _ => False)
                      else
                        lkDecExtCoreSpec (rt, curR, ()) m8
                          (fun _ m9 => lkLctxMkBindingLoopExtSpec absSpec hasBVarSpec lowSpec
                            rt lctx pool fvars isLam remDead k nextR m9 Q2)
                          (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False)) := by
              intro keep m7 hc
              by_cases hkp : keep ≠ 0#32
              · rw [ite_eq_left hkp] at hc ⊢
                refine hAbsM _ _ _ _ _ _ hc fun (atype, ()) m8 h8 => ?_
                dsimp only at h8 ⊢
                by_cases ha0 : atype = 0#64
                · rw [ite_eq_left ha0] at h8 ⊢
                  exact lkDecExtCoreSpec_mono h8 fun _ m9 h9 => himp _ _ h9
                · rw [ite_eq_right ha0] at h8 ⊢
                  refine lkCtorGetSpec_mono_b h8 fun (dval, ()) m9 h9 =>
                    hAbsM _ _ _ _ _ _ h9 fun (aval, ()) m10 h10 => ?_
                  dsimp only at h10 ⊢
                  by_cases hv0 : aval = 0#64
                  · rw [ite_eq_left hv0] at h10 ⊢
                    exact lkDecExtCoreSpec_mono h10 fun _ m11 h11 =>
                      lkDecExtCoreSpec_mono h11 fun _ m12 h12 => himp _ _ h12
                  · rw [ite_eq_right hv0] at h10 ⊢
                    refine lkIncSpec_mono h10 fun () m11 h11 =>
                      lkExprMkLetExtSpec_mono h11 fun (nextR, ()) m12 h12 => ?_
                    dsimp only at h12 ⊢
                    by_cases hn0 : nextR = 0#64
                    · rw [ite_eq_left hn0] at h12 ⊢; exact himp _ _ h12
                    · rw [ite_eq_right hn0] at h12 ⊢
                      exact lkLctxMkBindingLoopExtSpec_mono hAbsM hHasM hLowM h12 himp
              · rw [ite_eq_right hkp] at hc ⊢
                refine hLowM _ _ _ _ _ _ hc fun (nextR, ()) m8 h8 => ?_
                dsimp only at h8 ⊢
                by_cases hn0 : nextR = 0#64
                · rw [ite_eq_left hn0] at h8 ⊢
                  exact lkDecExtCoreSpec_mono h8 fun _ m9 h9 => himp _ _ h9
                · rw [ite_eq_right hn0] at h8 ⊢
                  exact lkDecExtCoreSpec_mono h8 fun _ m9 h9 =>
                    lkLctxMkBindingLoopExtSpec_mono hAbsM hHasM hLowM h9 himp
            cases remDead
            · exact hcont 1#32 m6 h6
            · refine hHasM _ _ _ _ _ _ h6 fun (has0, ()) m7 h7 => ?_
              dsimp only at h7 ⊢
              by_cases ho : has0 = 2#32
              · rw [ite_eq_left ho] at h7 ⊢
                exact lkDecExtCoreSpec_mono h7 fun _ m8 h8 => himp _ _ h8
              · rw [ite_eq_right ho] at h7 ⊢; exact hcont has0 m7 h7
          · rw [ite_eq_right hdt] at h6 ⊢
            refine hAbsM _ _ _ _ _ _ h6 fun (atype, ()) m7 h7 => ?_
            dsimp only at h7 ⊢
            by_cases ha0 : atype = 0#64
            · rw [ite_eq_left ha0] at h7 ⊢
              exact lkDecExtCoreSpec_mono h7 fun _ m8 h8 => himp _ _ h8
            · rw [ite_eq_right ha0] at h7 ⊢
              refine lkCtorGetU8Spec_mono_b h7 fun (bi, ()) m8 h8 =>
                lkIncSpec_mono h8 fun () m9 h9 =>
                  lkExprMkBinderExtSpec_mono h9 fun (nextR, ()) m10 h10 => ?_
              dsimp only at h10 ⊢
              by_cases hn0 : nextR = 0#64
              · rw [ite_eq_left hn0] at h10 ⊢; exact himp _ _ h10
              · rw [ite_eq_right hn0] at h10 ⊢
                exact lkLctxMkBindingLoopExtSpec_mono hAbsM hHasM hLowM h10 himp

theorem lkLctxMkBindingExtSpec_mono
    {absSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    {hasBVarSpec : Spec [i64, i64, i64] [i32]}
    {lowSpec : Spec [i64, i64, i64, i64] [i64]}
    (hAbsM : ∀ xs m Q1 Q2 X1 X2, absSpec xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') →
      absSpec xs m Q2 X2)
    (hHasM : ∀ xs m Q1 Q2 X1 X2, hasBVarSpec xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') →
      hasBVarSpec xs m Q2 X2)
    (hLowM : ∀ xs m Q1 Q2 X1 X2, lowSpec xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') →
      lowSpec xs m Q2 X2)
    {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkLctxMkBindingExtSpec absSpec hasBVarSpec lowSpec xs m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkLctxMkBindingExtSpec absSpec hasBVarSpec lowSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, lctx, num, fvars, body, flags, ⟨⟩⟩
  dsimp only [lkLctxMkBindingExtSpec] at h ⊢
  by_cases hb : lctx = 0#64 ∨ body = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hb] at h ⊢
    refine lkLctxValidateFvarsSpec_mono_b h fun (ok, ()) m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases hok0 : ok = 0#32
    · rw [ite_eq_left hok0] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right hok0] at h1 ⊢
      rcases h1 with ⟨pool, Rp, hpool, habs⟩
      refine ⟨pool, Rp, hpool, hAbsM _ _ _ _ _ _ habs fun (r0, ()) m2 h2 => ?_⟩
      dsimp only at h2 ⊢
      by_cases hr0 : r0 = 0#64
      · rw [ite_eq_left hr0] at h2 ⊢; exact himp _ _ h2
      · rw [ite_eq_right hr0] at h2 ⊢
        exact lkLctxMkBindingLoopExtSpec_mono hAbsM hHasM hLowM h2 himp

private def mkBindingKeepPost
    (absSpec : Spec [i64, i64, i64, i64, i64] [i64])
    (hasBVarSpec : Spec [i64, i64, i64] [i32])
    (lowSpec : Spec [i64, i64, i64, i64] [i64])
    (rt lctx pool fvars decl uname dtype curR : BitVec 64)
    (isL remD : Bool) (k : Nat) (Q : Post [i64]) :
    Tup Val [i32] → Mem 64 → Prop :=
  fun (kp, ()) mK =>
    let loop := lkLctxMkBindingLoopExtSpec absSpec hasBVarSpec lowSpec rt lctx pool fvars isL remD k
    if kp ≠ 0#32 then
      absSpec (rt, pool, dtype, BitVec.ofNat 64 k, fvars, ()) mK
        (fun (at0, ()) m8 =>
          if at0 = 0#64 then
            lkDecExtCoreSpec (rt, curR, ()) m8 (fun _ m1 => Q (0#64, ()) m1) (fun _ _ _ _ => False)
          else
            lkCtorGetSpec (decl, 4#32, ()) m8
              (fun (dv, ()) m9 =>
                absSpec (rt, pool, dv, BitVec.ofNat 64 k, fvars, ()) m9
                  (fun (av, ()) m10 =>
                    if av = 0#64 then
                      lkDecExtCoreSpec (rt, at0, ()) m10
                        (fun _ m11 => lkDecExtCoreSpec (rt, curR, ()) m11
                          (fun _ m1 => Q (0#64, ()) m1) (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False)
                    else
                      lkIncSpec (uname, ()) m10
                        (fun () m11 => lkExprMkLetExtSpec
                          (rt, uname, at0, av, curR, 0#32, ()) m11
                          (fun (nr, ()) m12 =>
                            if nr = 0#64 then Q (0#64, ()) m12 else loop nr m12 Q)
                          (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)
    else
      lowSpec (rt, curR, 1#64, 1#64, ()) mK
        (fun (nr, ()) m8 =>
          if nr = 0#64 then
            lkDecExtCoreSpec (rt, curR, ()) m8 (fun _ m1 => Q (0#64, ()) m1) (fun _ _ _ _ => False)
          else
            lkDecExtCoreSpec (rt, curR, ()) m8 (fun _ m9 => loop nr m9 Q) (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)

/-- **REAL Compiled C0 WP of `lk_lctx_mk_binding.body` (`LocalCtx.lean:639-720`):**
handles null guards, `lk_lctx_validate_fvars`, initial `lk_expr_abstract`, full reverse `while`
loop over `i = num .. 1` (both `ldecl` keep/dead-let and `cdecl` lam/forall branches) with exact
`scoped_obj_ref` RAII `own_r`/`own_ty` OOM cleanup! -/
theorem lk_lctx_mk_binding_ext_wp (Γ : Env)
    {absSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    {hasBVarSpec : Spec [i64, i64, i64] [i32]}
    {lowSpec : Spec [i64, i64, i64, i64] [i64]}
    (hAbsM : ∀ xs m Q1 Q2 X1 X2, absSpec xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') →
      absSpec xs m Q2 X2)
    (hHasM : ∀ xs m Q1 Q2 X1 X2, hasBVarSpec xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') →
      hasBVarSpec xs m Q2 X2)
    (hLowM : ∀ xs m Q1 Q2 X1 X2, lowSpec xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') →
      lowSpec xs m Q2 X2)
    (hVal : Γ.Has "lk_lctx_validate_fvars" lkLctxValidateFvarsSpec)
    (hAbs : Γ.Has "lk_expr_abstract" absSpec)
    (hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hFind : Γ.Has "lk_lctx_find_decl" lkLctxFindDeclSpec)
    (hHasBVar : Γ.Has "lk_expr_has_loose_bvar" hasBVarSpec)
    (hLow : Γ.Has "lk_expr_lower_loose_bvars" lowSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMkLet : Γ.Has "lk_expr_mk_let" lkExprMkLetExtSpec)
    (hMkLam : Γ.Has "lk_expr_mk_lam" (lkExprMkBinderExtSpec 6 29#32))
    (hMkForall : Γ.Has "lk_expr_mk_forall" (lkExprMkBinderExtSpec 7 31#32)) :
    ∀ xs m Q X, lkLctxMkBindingExtSpec absSpec hasBVarSpec lowSpec xs m Q X →
      Func.wp Γ lk_lctx_mk_binding.body xs m Q X := by
  dsimp [lk_lctx_mk_binding]; rintro ⟨rt, lctx, num, fvars, body, flags, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lctx_mk_binding_body; dsimp only [lkLctxMkBindingExtSpec] at hspec
  by_cases hb : lctx = 0#64 ∨ body = 0#64
  · rw [ite_eq_left hb] at hspec
    rcases hb with rfl | rfl
    · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · sym => fsteps
  · rw [ite_eq_right hb] at hspec
    have hl0 : lctx ≠ 0#64 := fun h => hb (Or.inl h)
    have hb0 : body ≠ 0#64 := fun h => hb (Or.inr h)
    clear hb
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hVal; dsimp only [vals, Arg.val]
      refine lkLctxValidateFvarsSpec_mono_b hspec fun (ok, ()) m1 h1 => ?_
      dsimp only at h1
      by_cases hok0 : ok = 0#32
      · rw [ite_eq_left hok0] at h1; subst hok0; sym => fsteps
      · rw [ite_eq_right hok0] at h1
        rcases h1 with ⟨pool, Rp, hpool, habs⟩
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hAbs; dsimp only [vals, Arg.val]
          refine hAbsM _ _ _ _ _ _ habs fun (r0, ()) m2 h2 => ?_
          dsimp only at h2
          by_cases hr0 : r0 = 0#64
          · rw [ite_eq_left hr0] at h2; subst hr0; sym => fsteps
          · rw [ite_eq_right hr0] at h2
            clear hpool Rp hok0 hl0 hb0
            sym => fsteps_nogrp; ftactic =>
              refine wp_while_record (ts := [i64, i64, i64]) (α := BitVec 64 × BitVec 64)
                (fun st => (rt, st.1, st.2, ())) (fun st => st.2.toNat)
                (fun _ => True)
                (fun st m =>
                  lkLctxMkBindingLoopExtSpec absSpec hasBVarSpec lowSpec rt lctx pool fvars
                    (decide ((flags &&& 1#32) ≠ 0#32)) (decide ((flags &&& 2#32) ≠ 0#32))
                    st.2.toNat st.1 m Q)
                emp
                (fun _L hL => hL (r0, num) m2 trivial (by rw [sep_emp]; exact h2))
                fun _L st m0 _ hm0 ih => ?_
              rcases st with ⟨curR, curI⟩; rw [sep_emp] at hm0; dsimp only [Blocks.get] at hm0 ⊢
              by_cases hi0 : curI = 0#64
              · subst hi0
                simp only [BitVec.toNat_ofNat, Nat.zero_mod, lkLctxMkBindingLoopExtSpec] at hm0
                have hultF : (0#64 : BitVec 64).ult 0#64 = false := by decide
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                  refine dec_ext_scalar_f (by decide) m0 _ _ ?_
                  sym => fsteps
              · have hpos : 0 < curI.toNat := by
                  have hne : curI.toNat ≠ 0 := fun h => hi0 (BitVec.eq_of_toNat_eq h)
                  omega
                have hultT : (0#64 : BitVec 64).ult curI = true := by
                  rw [BitVec.ult_eq_decide]; exact decide_eq_true hpos
                obtain ⟨k, hk⟩ : ∃ k, curI.toNat = k + 1 := ⟨curI.toNat - 1, by omega⟩
                have h1n : (1 : BitVec 64).toNat = 1 := rfl
                have hsubEq : curI - 1 = BitVec.ofNat 64 k := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1n]; omega)), hk, h1n,
                    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := curI.isLt; omega)]; omega
                have hsubLt : (curI - 1).toNat < curI.toNat := by
                  rw [hsubEq, hk, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by have := curI.isLt; omega)]; omega
                have hsubNat : (curI - 1).toNat = k := by
                  rw [hsubEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := curI.isLt; omega)]
                rw [hk] at hm0; rcases hm0 with ⟨fv, Rf, hfvCell, hbr⟩
                have haddrEq : fvars + ((curI - 1) <<< 3) =
                    fvars + BitVec.ofNat 64 k * 8#64 := by
                  rw [hsubEq]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]
                rw [← haddrEq] at hfvCell
                sym => fsteps_nogrp; ftactic =>
                  by_cases hfv0 : fv = 0#64
                  · subst hfv0; rw [ite_eq_left (Or.inl rfl)] at hbr
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      exact lkDecExtCoreSpec_mono hbr fun _ _ hQ' => by sym => fsteps
                  · sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hIsSc
                      dsimp only [vals, Arg.val, lkIsScalarSpec]
                      by_cases hsc : isTaggedScalar fv = true
                      · rw [hsc]; rw [ite_eq_left (Or.inr hsc)] at hbr
                        sym => fsteps; ftactic =>
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          exact lkDecExtCoreSpec_mono hbr fun _ _ hQ' => by sym => fsteps
                      · have hscF : isTaggedScalar fv = false := Bool.eq_false_iff.mpr hsc
                        rw [hscF]; rw [ite_eq_right (fun h => h.elim hfv0 hsc)] at hbr
                        sym => fsteps; ftactic =>
                          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                          refine lkObjTagSpec_mono_b hbr fun (ftag, ()) m1 h1 => ?_
                          dsimp only at h1
                          by_cases hft : ftag ≠ 1#32
                          · rw [ite_eq_left hft] at h1
                            sym => fsteps; ftactic =>
                              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                              exact lkDecExtCoreSpec_mono h1 fun _ _ hQ' => by sym => fsteps
                          · rw [ite_eq_right hft] at h1
                            have hft1 : ftag = 1#32 := Classical.byContradiction hft; subst hft1
                            sym => fsteps; ftactic =>
                              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                              refine lkCtorGetSpec_mono_b h1 fun (fid, ()) m2 h2 => ?_
                              sym => fsteps; ftactic =>
                                apply wp_call_of_spec; apply hFind; dsimp only [vals, Arg.val]
                                refine lkLctxFindDeclSpec_mono_b h2 fun (decl, ()) m3 h3 => ?_
                                dsimp only at h3
                                by_cases hd0 : decl = 0#64
                                · rw [ite_eq_left hd0] at h3; subst hd0
                                  sym => fsteps; ftactic =>
                                    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                    exact lkDecExtCoreSpec_mono h3 fun _ _ hQ' => by sym => fsteps
                                · rw [ite_eq_right hd0] at h3
                                  sym => fsteps; ftactic =>
                                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                                    refine lkCtorGetSpec_mono_b h3 fun (uname, ()) m4 h4 => ?_
                                    sym => fsteps; ftactic =>
                                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                                      refine lkCtorGetSpec_mono_b h4 fun (dtype, ()) m5 h5 => ?_
                                      clear hfvCell Rf
                                      let isL := decide ((flags &&& 1#32) ≠ 0#32)
                                      let remD := decide ((flags &&& 2#32) ≠ 0#32)
                                      let Pout : Tup Val [i64, i64] → Mem 64 → Prop :=
                                        fun p m' => p.1 = rt ∧
                                          lkLctxMkBindingLoopExtSpec absSpec hasBVarSpec lowSpec
                                            rt lctx pool fvars isL remD k p.2.1 m' Q
                                      sym => fsteps_nogrp; ftactic =>
                                        refine wp_join_group (ts := [i64, i64]) Pout ?_ ?_
                                        · intro _ ⟨rt', nextR, ⟨⟩⟩ m' hNext
                                          rcases hNext with ⟨rfl, hNext⟩
                                          sym => fsteps; ftactic =>
                                            refine ih (nextR, curI - 1) m' hsubLt trivial ?_
                                            rw [sep_emp, hsubNat]; exact hNext
                                        · intro Jout hJout
                                          clear ih hsubLt hsubNat haddrEq hpos hultT hk h1n hfv0
                                            hscF hft hd0 hVal hIsSc hFind
                                          sym => fsteps_nogrp; ftactic =>
                                            apply wp_call_of_spec; apply hTag
                                            dsimp only [vals, Arg.val]
                                            refine lkObjTagSpec_mono_b h5 fun (dtag, ()) m6 h6 => ?_
                                            dsimp only at h6; clear hTag
                                            by_cases hdt : dtag = 1#32
                                            · rw [ite_eq_left hdt] at h6; subst hdt
                                              clear hGetU8 hMkLam hMkForall
                                              let Pkeep := mkBindingKeepPost absSpec hasBVarSpec
                                                lowSpec rt lctx pool fvars decl uname dtype curR
                                                isL remD k Q
                                              sym => fsteps_nogrp; ftactic =>
                                                refine wp_join_group (ts := [i32]) Pkeep ?_ ?_
                                                · intro _ ⟨keep, ⟨⟩⟩ mK hK
                                                  dsimp only [Blocks.get, Pkeep,
                                                    mkBindingKeepPost] at hK ⊢
                                                  by_cases hkp : keep = 0#32
                                                  · subst hkp; clear hAbs hAbsM hGet hInc hMkLet
                                                      hHasBVar hHasM hsubEq h6
                                                    rw [ite_eq_right (by decide)] at hK
                                                    sym => fsteps; ftactic =>
                                                      apply wp_call_of_spec; apply hLow
                                                      dsimp only [vals, Arg.val]
                                                      refine hLowM _ _ _ _ _ _ hK
                                                        fun (nr, ()) m8 h8 => ?_
                                                      dsimp only at h8
                                                      by_cases hn0 : nr = 0#64
                                                      · rw [ite_eq_left hn0] at h8; subst hn0
                                                        sym => fsteps; ftactic =>
                                                          apply wp_call_of_spec; apply hDec
                                                          dsimp only [vals, Arg.val]
                                                          exact lkDecExtCoreSpec_mono h8
                                                            fun _ _ hQ9 => by sym => fsteps
                                                      · rw [ite_eq_right hn0] at h8
                                                        sym => fsteps; ftactic =>
                                                          apply wp_call_of_spec; apply hDec
                                                          dsimp only [vals, Arg.val]
                                                          refine lkDecExtCoreSpec_mono h8
                                                            fun _ m9 h9 => ?_
                                                          sym => fsteps; ftactic =>
                                                            exact ⟨rfl, h9⟩
                                                  · rw [ite_eq_left hkp] at hK
                                                    clear hLow hLowM hHasBVar hHasM h6
                                                    sym => fsteps; ftactic =>
                                                      apply wp_call_of_spec; apply hAbs
                                                      dsimp only [vals, Arg.val]; rw [hsubEq]
                                                      refine hAbsM _ _ _ _ _ _ hK
                                                        fun (at0, ()) m8 h8 => ?_
                                                      dsimp only at h8
                                                      by_cases ha0 : at0 = 0#64
                                                      · rw [ite_eq_left ha0] at h8; subst ha0
                                                        sym => fsteps; ftactic =>
                                                          apply wp_call_of_spec; apply hDec
                                                          dsimp only [vals, Arg.val]
                                                          exact lkDecExtCoreSpec_mono h8
                                                            fun _ _ hQ9 => by sym => fsteps
                                                      · rw [ite_eq_right ha0] at h8
                                                        sym => fsteps; ftactic =>
                                                          apply wp_call_of_spec; apply hGet
                                                          dsimp only [vals, Arg.val]
                                                          refine lkCtorGetSpec_mono_b h8
                                                            fun (dv, ()) m9 h9 => ?_
                                                          sym => fsteps; ftactic =>
                                                            apply wp_call_of_spec; apply hAbs
                                                            dsimp only [vals, Arg.val]
                                                            refine hAbsM _ _ _ _ _ _ h9
                                                              fun (av, ()) m10 h10 => ?_
                                                            dsimp only at h10
                                                            by_cases hv0 : av = 0#64
                                                            · rw [ite_eq_left hv0] at h10
                                                              subst hv0
                                                              sym => fsteps; ftactic =>
                                                                apply wp_call_of_spec; apply hDec
                                                                dsimp only [vals, Arg.val]
                                                                refine lkDecExtCoreSpec_mono h10
                                                                  fun _ _ h11 => ?_
                                                                sym => fsteps; ftactic =>
                                                                  apply wp_call_of_spec; apply hDec
                                                                  dsimp only [vals, Arg.val]
                                                                  exact lkDecExtCoreSpec_mono h11
                                                                    fun _ _ hQ12 => by sym => fsteps
                                                            · rw [ite_eq_right hv0] at h10
                                                              sym => fsteps; ftactic =>
                                                                apply wp_call_of_spec; apply hInc
                                                                dsimp only [vals, Arg.val]
                                                                refine lkIncSpec_mono h10
                                                                  fun () m11 h11 => ?_
                                                                sym => fsteps; ftactic =>
                                                                  apply wp_call_of_spec
                                                                  apply hMkLet
                                                                  dsimp only [vals, Arg.val]
                                                                  refine lkExprMkLetExtSpec_mono h11
                                                                    fun (nr, ()) m12 h12 => ?_
                                                                  dsimp only at h12
                                                                  by_cases hn0 : nr = 0#64
                                                                  · rw [ite_eq_left hn0] at h12
                                                                    subst hn0
                                                                    sym => fsteps; ftactic =>
                                                                      apply wp_call_of_spec
                                                                      apply hDec
                                                                      dsimp only [vals, Arg.val]
                                                                      refine dec_ext_scalar_f
                                                                        (by decide) m12 _ _ ?_
                                                                      sym => fsteps; ftactic =>
                                                                        apply wp_call_of_spec
                                                                        apply hDec
                                                                        dsimp only [vals, Arg.val]
                                                                        exact dec_ext_scalar_f
                                                                          (by decide) m12 _ _
                                                                          (by sym => fsteps)
                                                                  · rw [ite_eq_right hn0] at h12
                                                                    sym => fsteps; ftactic =>
                                                                      apply wp_call_of_spec
                                                                      apply hDec
                                                                      dsimp only [vals, Arg.val]
                                                                      refine dec_ext_scalar_f
                                                                        (by decide) m12 _ _ ?_
                                                                      sym => fsteps; ftactic =>
                                                                        apply wp_call_of_spec
                                                                        apply hDec
                                                                        dsimp only [vals, Arg.val]
                                                                        refine dec_ext_scalar_f
                                                                          (by decide) m12 _ _ ?_
                                                                        sym => fsteps; ftactic =>
                                                                          exact ⟨rfl, h12⟩
                                                · intro Jkeep hJkeep
                                                  clear hAbs hAbsM hGet hInc hMkLet hLow hLowM
                                                    hsubEq
                                                  by_cases hrem : (flags &&& 2#32) = 0#32
                                                  · have hdecF : remD = false :=
                                                      decide_eq_false (fun hn => hn hrem)
                                                    rw [show decide ((flags &&& 2#32) ≠ 0#32) =
                                                      false from hdecF] at h6
                                                    simp only [Bool.false_eq_true, ↓reduceIte] at h6
                                                    sym => fsteps; ftactic =>
                                                      dsimp only [Pkeep, mkBindingKeepPost]
                                                      rw [ite_eq_left (by decide), hdecF]; exact h6
                                                  · have hdecT : remD = true :=
                                                      decide_eq_true hrem
                                                    rw [show decide ((flags &&& 2#32) ≠ 0#32) =
                                                      true from hdecT] at h6
                                                    simp only [↓reduceIte] at h6
                                                    sym => fsteps; ftactic =>
                                                      apply wp_call_of_spec; apply hHasBVar
                                                      dsimp only [vals, Arg.val]
                                                      refine hHasM _ _ _ _ _ _ h6
                                                        fun (has0, ()) m7 h7 => ?_
                                                      dsimp only at h7
                                                      by_cases hoom : has0 = 2#32
                                                      · rw [ite_eq_left hoom] at h7; subst hoom
                                                        sym => fsteps; ftactic =>
                                                          apply wp_call_of_spec; apply hDec
                                                          dsimp only [vals, Arg.val]
                                                          exact lkDecExtCoreSpec_mono h7
                                                            fun _ _ hQ8 => by sym => fsteps
                                                      · rw [ite_eq_right hoom] at h7
                                                        sym => fsteps; ftactic =>
                                                          dsimp only [Pkeep, mkBindingKeepPost]
                                                          rw [hdecT]; exact h7
                                            · rw [ite_eq_right hdt] at h6
                                              clear hHasBVar hHasM hLow hLowM hMkLet hGet
                                              sym => fsteps; ftactic =>
                                                apply wp_call_of_spec; apply hAbs
                                                dsimp only [vals, Arg.val]; rw [hsubEq]
                                                refine hAbsM _ _ _ _ _ _ h6
                                                  fun (at0, ()) m7 h7 => ?_
                                                dsimp only at h7; clear hAbs hAbsM hsubEq h6
                                                by_cases ha0 : at0 = 0#64
                                                · rw [ite_eq_left ha0] at h7; subst ha0
                                                  sym => fsteps; ftactic =>
                                                    apply wp_call_of_spec; apply hDec
                                                    dsimp only [vals, Arg.val]
                                                    exact lkDecExtCoreSpec_mono h7
                                                      fun _ _ hQ8 => by sym => fsteps
                                                · rw [ite_eq_right ha0] at h7
                                                  sym => fsteps; ftactic =>
                                                    apply wp_call_of_spec; apply hGetU8
                                                    dsimp only [vals, Arg.val]
                                                    refine lkCtorGetU8Spec_mono_b h7
                                                      fun (bi, ()) m8 h8 => ?_
                                                    clear hGetU8 h7
                                                    sym => fsteps; ftactic =>
                                                      apply wp_call_of_spec; apply hInc
                                                      dsimp only [vals, Arg.val]
                                                      refine lkIncSpec_mono h8 fun () m9 h9 => ?_
                                                      clear hInc h8
                                                      let Pc : Tup Val [i64] → Mem 64 → Prop :=
                                                        fun (nr, ()) m10 =>
                                                          if nr = 0#64 then Q (0#64, ()) m10
                                                          else Pout (rt, nr, ()) m10
                                                      sym => fsteps_nogrp; ftactic =>
                                                        refine wp_join_group (ts := [i64]) Pc ?_ ?_
                                                        · intro _ ⟨nr, ⟨⟩⟩ m10 h10
                                                          clear hMkLam hMkForall h9
                                                          dsimp only [Blocks.get, Pc] at h10 ⊢
                                                          by_cases hn0 : nr = 0#64
                                                          · rw [ite_eq_left hn0] at h10; subst hn0
                                                            sym => fsteps; ftactic =>
                                                              apply wp_call_of_spec; apply hDec
                                                              dsimp only [vals, Arg.val]
                                                              exact dec_ext_scalar_f
                                                                (by decide) m10 _ _
                                                                (by sym => fsteps)
                                                          · rw [ite_eq_right hn0] at h10
                                                            sym => fsteps; ftactic =>
                                                              apply wp_call_of_spec; apply hDec
                                                              dsimp only [vals, Arg.val]
                                                              exact dec_ext_scalar_f
                                                                (by decide) m10 _ _ (by
                                                                  sym => fsteps)
                                                        · intro Jc hJc
                                                          clear hDec hJout
                                                          by_cases hlam : (flags &&& 1#32) = 0#32
                                                          · have hdlF : isL = false :=
                                                              decide_eq_false (fun hn => hn hlam)
                                                            have h1F : decide ((flags &&& 1#32) ≠
                                                              0#32) = false := hdlF
                                                            rw [h1F] at h9
                                                            simp only [Bool.false_eq_true,
                                                              ↓reduceIte] at h9
                                                            sym => fsteps; ftactic =>
                                                              apply wp_call_of_spec
                                                              apply hMkForall
                                                              dsimp only [vals, Arg.val]
                                                              refine lkExprMkBinderExtSpec_mono h9
                                                                fun (nr, ()) m10 h10 => ?_
                                                              sym => fsteps; ftactic =>
                                                                dsimp only [Pc, Pout] at h10 ⊢
                                                                by_cases hn0 : nr = 0#64
                                                                · rw [ite_eq_left hn0] at h10 ⊢
                                                                  exact h10
                                                                · rw [ite_eq_right hn0] at h10 ⊢
                                                                  exact ⟨rfl, by rwa [hdlF]⟩
                                                          · have hdlT : isL = true :=
                                                              decide_eq_true hlam
                                                            have h1T : decide ((flags &&& 1#32) ≠
                                                              0#32) = true := hdlT
                                                            rw [h1T] at h9
                                                            simp only [↓reduceIte] at h9
                                                            sym => fsteps; ftactic =>
                                                              apply wp_call_of_spec; apply hMkLam
                                                              dsimp only [vals, Arg.val]
                                                              refine lkExprMkBinderExtSpec_mono h9
                                                                fun (nr, ()) m10 h10 => ?_
                                                              sym => fsteps; ftactic =>
                                                                dsimp only [Pc, Pout] at h10 ⊢
                                                                by_cases hn0 : nr = 0#64
                                                                · rw [ite_eq_left hn0] at h10 ⊢
                                                                  exact h10
                                                                · rw [ite_eq_right hn0] at h10 ⊢
                                                                  exact ⟨rfl, by rwa [hdlT]⟩
/-- **REAL Compiled C0 WP of `lk_lctx_mk_pi.body` (`LocalCtx.lean:728-732`, Target 4)!** -/
theorem lk_lctx_mk_pi_ext_wp (Γ : Env)
    {absSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    {hasBVarSpec : Spec [i64, i64, i64] [i32]}
    {lowSpec : Spec [i64, i64, i64, i64] [i64]}
    (hAbsM : ∀ xs m Q1 Q2 X1 X2, absSpec xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') →
      absSpec xs m Q2 X2)
    (hHasM : ∀ xs m Q1 Q2 X1 X2, hasBVarSpec xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') →
      hasBVarSpec xs m Q2 X2)
    (hLowM : ∀ xs m Q1 Q2 X1 X2, lowSpec xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') →
      lowSpec xs m Q2 X2)
    (hBind : Γ.Has "lk_lctx_mk_binding" (lkLctxMkBindingExtSpec absSpec hasBVarSpec lowSpec)) :
    ∀ xs m Q X, lkLctxMkPiExtSpec absSpec hasBVarSpec lowSpec xs m Q X →
      Func.wp Γ lk_lctx_mk_pi.body xs m Q X := by
  dsimp [lk_lctx_mk_pi]; rintro ⟨rt, lctx, num, fvars, body, remDead, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lctx_mk_pi_body; dsimp only [lkLctxMkPiExtSpec] at hspec
  by_cases hr : remDead = 0#32
  · subst hr; rw [ite_eq_right (by decide)] at hspec
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hBind; dsimp only [vals, Arg.val]
      exact lkLctxMkBindingExtSpec_mono hAbsM hHasM hLowM hspec fun (r, ()) m' hQ => by
        sym => fsteps
  · rw [ite_eq_left hr] at hspec
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hBind; dsimp only [vals, Arg.val]
      exact lkLctxMkBindingExtSpec_mono hAbsM hHasM hLowM hspec fun (r, ()) m' hQ => by
        sym => fsteps

/-- **REAL Compiled C0 WP of `lk_lctx_mk_lambda.body` (`LocalCtx.lean:722-726`, Target 5)!** -/
theorem lk_lctx_mk_lambda_ext_wp (Γ : Env)
    {absSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    {hasBVarSpec : Spec [i64, i64, i64] [i32]}
    {lowSpec : Spec [i64, i64, i64, i64] [i64]}
    (hAbsM : ∀ xs m Q1 Q2 X1 X2, absSpec xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') →
      absSpec xs m Q2 X2)
    (hHasM : ∀ xs m Q1 Q2 X1 X2, hasBVarSpec xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') →
      hasBVarSpec xs m Q2 X2)
    (hLowM : ∀ xs m Q1 Q2 X1 X2, lowSpec xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') →
      lowSpec xs m Q2 X2)
    (hBind : Γ.Has "lk_lctx_mk_binding" (lkLctxMkBindingExtSpec absSpec hasBVarSpec lowSpec)) :
    ∀ xs m Q X, lkLctxMkLambdaExtSpec absSpec hasBVarSpec lowSpec xs m Q X →
      Func.wp Γ lk_lctx_mk_lambda.body xs m Q X := by
  dsimp [lk_lctx_mk_lambda]; rintro ⟨rt, lctx, num, fvars, body, remDead, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lctx_mk_lambda_body; dsimp only [lkLctxMkLambdaExtSpec] at hspec
  by_cases hr : remDead = 0#32
  · subst hr; rw [ite_eq_right (by decide)] at hspec
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hBind; dsimp only [vals, Arg.val]
      exact lkLctxMkBindingExtSpec_mono hAbsM hHasM hLowM hspec fun (r, ()) m' hQ => by
        sym => fsteps
  · rw [ite_eq_left hr] at hspec
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hBind; dsimp only [vals, Arg.val]
      exact lkLctxMkBindingExtSpec_mono hAbsM hHasM hLowM hspec fun (r, ()) m' hQ => by
        sym => fsteps

end

#assert_std3 lkExprObjDataAt_of_liveExpr
#assert_std3 lkExprAbstractFastSpec
#assert_std3 lkExprAbstractFastSpec_mono
#assert_std3 lk_expr_abstract_fast_wp
#assert_std3 lkExprHasLooseBVarFastSpec
#assert_std3 lkExprHasLooseBVarFastSpec_mono
#assert_std3 lk_expr_has_loose_bvar_fast_wp
#assert_std3 lkExprShiftLooseBVarsCoreFastSpec
#assert_std3 lkExprShiftLooseBVarsCoreFastSpec_mono
#assert_std3 lk_expr_shift_loose_bvars_core_fast_wp
#assert_std3 lkExprLowerLooseBVarsFastSpec
#assert_std3 lkExprLowerLooseBVarsFastSpec_mono
#assert_std3 lk_expr_lower_loose_bvars_fast_wp
#assert_std3 ctor_pay_atPtr_3_u64_u8
#assert_std3 ctor_pay_atPtr_4_u64_u8
#assert_std3 sfaSt_exprMkLam_spec
#assert_std3 sfaSt_exprMkForall_spec
#assert_std3 sfaSt_exprMkLet_spec
#assert_std3 lkLctxMkBindingLoopExtSpec
#assert_std3 lkLctxMkBindingExtSpec
#assert_std3 lkLctxMkPiExtSpec
#assert_std3 lkLctxMkLambdaExtSpec
#assert_std3 lkLctxMkBindingExtSpec_mono
#assert_std3 lk_lctx_mk_binding_ext_wp
#assert_std3 lk_lctx_mk_pi_ext_wp
#assert_std3 lk_lctx_mk_lambda_ext_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
