/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFresh
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Target 3 (`lk_lctx_validate_fvars`), `LkLctxScopeExtH`/`LctxPushOwnedC` Bridges &
Non-Stuck Obstruction (`SingleFile/UnivAlgLctxWpScope`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) module delivering:

1. **Target 3 (`liveVLCtxChainWfCastB_to_chainAt_full`, `sfa_validateFvars_ok`,
   `sfa_validateFvars_wp`, `sfa_validateFvars_u64Vec_ok`):** Full read-only real-C0 discharge of
   `lk_lctx_validate_fvars.body` on `SfAlgLctxInvAt` with exact `1#32 ↔ ∀ e ∈ fvEs, ∃ fid e',
   e = .fvar fid ∧ vLCtxLookupFVar Δ.entries fid = some e'`!
2. **Exact `LkLctxScopeExtH` + `LctxPushOwnedC` + `FreshOwnedH` + `BorrowStepH` Bridges:**
   Under `LkAllStuck H`, `lkLctxPushGeom_to_scopeExt_and_pushOwned` lifts `LkLctxPushGeom` (from
   REAL `lk_lctx_mk_{c,l}decl_fresh`) into ALL FOUR Wave-D ownership contracts (`BorrowStepH`,
   `LkLctxScopeExtH`, `FreshOwnedH`, and `LctxPushOwnedC`, including across `UINT_MAX` prefix
   rotation!), packaged as `sfa_mkCdeclFresh_scopeExt_ok` and `sfa_mkLdeclFresh_scopeExt_ok`.
3. **Candid Machine-Checked Obstruction (`lkLctxScopeExtH_nonstuck_shared_obstruction`):**
   Explicit 2-object (`rc = 2#32` shared object + `rc = 1#32` pushed node) counterexample proving
   that raw `LkDecStep`-based `LkLctxScopeExtH` is refutable on non-stuck shared heaps (mirroring
   `UnivTcCicUnifiedWp.tcLowerCicInvH_dec_drop_unscoped_obstruction`), justifying exact `LkRcInv`
   for arbitrary non-stuck refcounts!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  hiding LkLiveObjAtH LkHeapNoDanglingH LkHeapMpzWf LiveFootprint
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
  hiding lkExprLC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
  hiding u64VecMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFresh
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgLctxWpScope leaked arch imports: {arch.toList}"

public section

/-! ## 1. Exact Target 3 (`lk_lctx_validate_fvars` on `SfAlgLctxInvAt`) -/

/-- Exact `↔` bridge between `lkLctxChainLookup` on `LiveVLCtxChainWfCastB` and `vLCtxLookupFVar`:
returns the exact `cdecl`/`ldecl` fields (`uname`, `bi`, `tyE`, `valE`) on hit! -/
theorem liveVLCtxChainWfCastB_to_chainAt_full {InBound bud env oc lkenv lps v rt H m}
    (hinv : LkLiveHeapInv rt H m) :
    ∀ {head : BitVec 64} {es : List (Option LkName × VLocalDecl)},
      VLCtx.FVarsNodup es →
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H head es →
      ∃ nodes : List LkLctxNode, lkLctxChainAt (LiveNatIn H) m nodes head ∧
        ∀ id,
          (lkLctxChainLookup id.hash id nodes ≠ 0#64 ↔
            ∃ e', vLCtxLookupFVar es id = some e') ∧
          (∀ d, lkLctxChainLookup id.hash id nodes = d → d ≠ 0#64 →
            ∃ (hdr : LeanObjHdr) (unp typ : BitVec 64) (un : LkName) (tyE : LkExpr),
              isTaggedScalar d = false ∧
              (∃ R, (LeanObjHdr.bytesRep.atPtr d hdr ⋆ R) m) ∧
              (∃ R, (cell64 (d + 24#64) unp ⋆ R) m) ∧
              (∃ R, (cell64 (d + 32#64) typ ⋆ R) m) ∧
              LiveNameIn H unp un ∧ LiveExprIn H typ tyE ∧
              ((hdr.tag = 0#8 ∧ ∃ (bi : LkBinderInfo),
                  (∃ R, (cell (t := i8) (d + 40#64) bi.toU8 ⋆ R) m) ∧
                  ∃ idxp fidp, LkTwoZoneCtor H LkPersistMap.empty d 0
                    [idxp, fidp, unp, typ] [bi.toU8.toNat.toUInt8]) ∨
               (hdr.tag = 1#8 ∧ ∃ (valp : BitVec 64) (valE : LkExpr),
                  (∃ R, (cell64 (d + 40#64) valp ⋆ R) m) ∧
                  LiveExprIn H valp valE ∧
                  ∃ idxp fidp, LkTwoZoneCtor H LkPersistMap.empty d 1
                    [idxp, fidp, unp, typ, valp] []))) := by
  intro head es hnd hch
  induction es generalizing head with
  | nil =>
    refine ⟨[], Or.inr (by rw [hch]; decide), fun id => ⟨?_, fun d hlu hne => by
      simp [lkLctxChainLookup] at hlu; exact absurd hlu.symm hne⟩⟩
    simp [lkLctxChainLookup, vLCtxLookupFVar]
  | cons entry rest ih =>
    rcases entry with ⟨fv?, decl⟩
    cases decl with
    | vlam ty' =>
      rcases hch with ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, u,
        hc, hdc, _, hfid, hun, htyE, rfl, _, _, _, _, _, hrest⟩
      obtain ⟨nodesR, hchR, hsemR⟩ := ih hnd.2 hrest
      obtain ⟨chdr, F1, _, _, _, hmNode⟩ := liveCtor_sep hinv hc
      rw [array64_cons, array64_cons, array64_nil,
        show head + 8#64 + 8 = head + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [dp, np].length = 2 from rfl,
        show bytes (head + BitVec.ofNat 64 (8 + 2 * 8)) (scalarToBytes i64 fid.hash) =
          cell64 (head + 24#64) fid.hash from rfl] at hmNode
      obtain ⟨dhdr, F2, hdtag, _, _, hmDecl⟩ := liveCtor_sep hinv hdc
      rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
        show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl,
        show dp + 16#64 + 8 = dp + 24#64 by rw [BitVec.add_assoc]; rfl,
        show dp + 24#64 + 8 = dp + 32#64 by rw [BitVec.add_assoc]; rfl,
        show dp + BitVec.ofNat 64 (8 + [idxp, fidp, unp, typ].length * 8) = dp + 40#64 from rfl,
        cell_i8_eq_bytes_f] at hmDecl
      let nd : LkLctxNode := ⟨dp, fid.hash, fidp, fid⟩
      refine ⟨nd :: nodesR,
        ⟨hc.1, hc.2.1, ⟨_, by fperm hmNode⟩, ⟨_, by fperm hmNode⟩, ⟨_, by fperm hmDecl⟩,
          liveNameIn_to_lkNameMemAt hinv hfid, np, _, by fperm hmNode, hchR⟩, fun id => ?_⟩
      by_cases hfidEq : fid = id
      · subst hfidEq
        have hlu : lkLctxChainLookup fid.hash fid (nd :: nodesR) = dp := by
          simp [lkLctxChainLookup, nd]
        have hdtag0 : dhdr.tag = 0#8 := BitVec.eq_of_toNat_eq hdtag
        refine ⟨by rw [hlu]; simp [hdc.1, vLCtxLookupFVar], fun d hdEq _ => ?_⟩
        rw [hlu] at hdEq; subst hdEq
        exact ⟨dhdr, unp, typ, un, tyE, hdc.2.1, ⟨_, by fperm hmDecl⟩, ⟨_, by fperm hmDecl⟩,
          ⟨_, by fperm hmDecl⟩, hun, htyE,
          Or.inl ⟨hdtag0, bi, ⟨_, by fperm hmDecl⟩, idxp, fidp, hdc⟩⟩
      · have hluEq : lkLctxChainLookup id.hash id (nd :: nodesR) =
            lkLctxChainLookup id.hash id nodesR := by
          conv => lhs; unfold lkLctxChainLookup
          dsimp only [nd]
          by_cases hh : fid.hash = id.hash
          · rw [ite_eq_left hh, ite_eq_right (by simp [beq_false_of_ne hfidEq])]
          · rw [ite_eq_right hh]
        have hvlEq : (∃ e', vLCtxLookupFVar ((some fid, .vlam ty') :: rest) id = some e') ↔
            (∃ e', vLCtxLookupFVar rest id = some e') := by
          simp [vLCtxLookupFVar, beq_false_of_ne hfidEq]
          cases vLCtxLookupFVar rest id <;> simp
        rw [hluEq]; exact ⟨(hsemR id).1.trans hvlEq.symm, (hsemR id).2⟩
    | vlet ty' val' =>
      rcases hch with ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE, u,
        hc, hdc, _, hfid, hun, htyE, hvalE, rfl, _, _, _, _, _, _, _, _, _, hrest⟩
      obtain ⟨nodesR, hchR, hsemR⟩ := ih hnd.2 hrest
      obtain ⟨chdr, F1, _, _, _, hmNode⟩ := liveCtor_sep hinv hc
      rw [array64_cons, array64_cons, array64_nil,
        show head + 8#64 + 8 = head + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [dp, np].length = 2 from rfl,
        show bytes (head + BitVec.ofNat 64 (8 + 2 * 8)) (scalarToBytes i64 fid.hash) =
          cell64 (head + 24#64) fid.hash from rfl] at hmNode
      obtain ⟨dhdr, F2, hdtag, _, _, hmDecl⟩ := liveCtor_sep hinv hdc
      rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
        show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl,
        show dp + 16#64 + 8 = dp + 24#64 by rw [BitVec.add_assoc]; rfl,
        show dp + 24#64 + 8 = dp + 32#64 by rw [BitVec.add_assoc]; rfl,
        show dp + 32#64 + 8 = dp + 40#64 by rw [BitVec.add_assoc]; rfl] at hmDecl
      let nd : LkLctxNode := ⟨dp, fid.hash, fidp, fid⟩
      refine ⟨nd :: nodesR,
        ⟨hc.1, hc.2.1, ⟨_, by fperm hmNode⟩, ⟨_, by fperm hmNode⟩, ⟨_, by fperm hmDecl⟩,
          liveNameIn_to_lkNameMemAt hinv hfid, np, _, by fperm hmNode, hchR⟩, fun id => ?_⟩
      by_cases hfidEq : fid = id
      · subst hfidEq
        have hlu : lkLctxChainLookup fid.hash fid (nd :: nodesR) = dp := by
          simp [lkLctxChainLookup, nd]
        have hdtag1 : dhdr.tag = 1#8 := BitVec.eq_of_toNat_eq hdtag
        refine ⟨by rw [hlu]; simp [hdc.1, vLCtxLookupFVar], fun d hdEq _ => ?_⟩
        rw [hlu] at hdEq; subst hdEq
        exact ⟨dhdr, unp, typ, un, tyE, hdc.2.1, ⟨_, by fperm hmDecl⟩, ⟨_, by fperm hmDecl⟩,
          ⟨_, by fperm hmDecl⟩, hun, htyE,
          Or.inr ⟨hdtag1, valp, valE, ⟨_, by fperm hmDecl⟩, hvalE, idxp, fidp, hdc⟩⟩
      · have hluEq : lkLctxChainLookup id.hash id (nd :: nodesR) =
            lkLctxChainLookup id.hash id nodesR := by
          conv => lhs; unfold lkLctxChainLookup
          dsimp only [nd]
          by_cases hh : fid.hash = id.hash
          · rw [ite_eq_left hh, ite_eq_right (by simp [beq_false_of_ne hfidEq])]
          · rw [ite_eq_right hh]
        have hvlEq : (∃ e', vLCtxLookupFVar ((some fid, .vlet ty' val') :: rest) id = some e') ↔
            (∃ e', vLCtxLookupFVar rest id = some e') := by
          simp [vLCtxLookupFVar, beq_false_of_ne hfidEq]
        rw [hluEq]; exact ⟨(hsemR id).1.trans hvlEq.symm, (hsemR id).2⟩

/-- **Target 3 (`sfa_validateFvars_ok`):** Full read-only `lk_lctx_validate_fvars` spec discharge
on `SfAlgLctxInvAt` with exact `1#32` / `0#32` characterization! -/
theorem sfa_validateFvars_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng H R A F Δ lps k m}
    {num fvars : BitVec 64} {fvPtrs : List (BitVec 64)} {fvEs : List LkExpr} {Rf : Mem 64 → Prop}
    {Q : Post [i32]} {X : XPost}
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H (R, A, F) Δ lps k m)
    (hnum : num ≠ 0#64 → fvars ≠ 0#64 →
      fvPtrs.length = num.toNat ∧ fvPtrs.length * 8 < 2 ^ 64 ∧
      (array64 fvars fvPtrs ⋆ Rf) m ∧ ListRel (LiveExprIn H) fvPtrs fvEs)
    (hQ : ∀ r, (r = 0#32 ∨ r = 1#32) →
      (num = 0#64 → r = 1#32) →
      (num ≠ 0#64 → fvars = 0#64 → r = 0#32) →
      (num ≠ 0#64 → fvars ≠ 0#64 →
        (r = 1#32 ↔ ∀ e ∈ fvEs, ∃ fid e', e = .fvar fid ∧
          vLCtxLookupFVar Δ.entries fid = some e')) →
      Q (r, ()) m) :
    lkLctxValidateFvarsSpec (cfg.base.tc + 8#64, num, fvars, ()) m Q X := by
  have hinv := hm.to_liveHeapInv; have hwfH := hm.to_heapWf
  obtain ⟨dyn, cs, R_pin, ngPfx, ngIdx, hSt⟩ := SfAlgLctxInvAt.unpack hm
  have htc := hSt.2.2.2.2.1
  have hndV := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hch := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmem := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only [lkLctxValidateFvarsSpec]
  rw [ite_eq_right cfg.base.tc8Ne]
  by_cases hnum0 : num = 0#64
  · rw [ite_eq_left hnum0]
    exact hQ 1#32 (Or.inr rfl) (fun _ => rfl) (fun h => absurd hnum0 h) (fun h => absurd hnum0 h)
  · rw [ite_eq_right hnum0]
    by_cases hfv0 : fvars = 0#64
    · rw [ite_eq_left hfv0]
      exact hQ 0#32 (Or.inl rfl) (fun h => absurd h hnum0) (fun _ _ => rfl)
        (fun _ h => absurd hfv0 h)
    · rw [ite_eq_right hfv0]
      obtain ⟨hlen, hfit, harr, hrel⟩ := hnum hnum0 hfv0
      refine ⟨fvPtrs, Rf, hlen, hfit, harr, ?_⟩
      obtain ⟨nodes, hchainAt, hsem⟩ := liveVLCtxChainWfCastB_to_chainAt_full hinv hndV hch
      have hlcMem : ∃ Rctx,
          (lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆ Rctx) m := by
        unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
      obtain ⟨Rctx, hRctx⟩ := hlcMem
      have hnatCompat := lkNatPairCompat_of_liveHeapInv hinv htc.1
      have hnmDet := lkNameMemAt_det_of_wf (m := m) hwfH
      have hmono : ∀ (ps : List (BitVec 64)) (P1 P2 : Post [i32]),
          (∀ r m', P1 r m' → P2 r m') →
          lkLctxValidateFvarsList (cfg.base.tc + 8#64) ps m P1 →
          lkLctxValidateFvarsList (cfg.base.tc + 8#64) ps m P2 := by
        intro ps; induction ps with
        | nil => intro P1 P2 himp h; exact himp _ _ h
        | cons p rest ih =>
          intro P1 P2 himp h
          dsimp only [lkLctxValidateFvarsList, lkLctxFindDeclFvarSpec] at h ⊢
          by_cases hb : cfg.base.tc + 8#64 = 0#64 ∨ p = 0#64 ∨ isTaggedScalar p = true
          · rw [ite_eq_left hb] at h ⊢; rw [ite_eq_left rfl] at h ⊢; exact himp _ _ h
          · rw [ite_eq_right hb] at h ⊢
            rcases h with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
            by_cases ht : hdr.tag ≠ 1#8
            · rw [ite_eq_left ht] at hbr ⊢; rw [ite_eq_left rfl] at hbr ⊢; exact himp _ _ hbr
            · rw [ite_eq_right ht] at hbr ⊢
              rcases hbr with ⟨fid, Rf1, hmF, hfd⟩; refine ⟨fid, Rf1, hmF, ?_⟩
              dsimp only [lkLctxFindDeclSpec] at hfd ⊢
              by_cases hfb : cfg.base.tc + 8#64 = 0#64 ∨ fid = 0#64
              · rw [ite_eq_left hfb] at hfd ⊢; rw [ite_eq_left rfl] at hfd ⊢; exact himp _ _ hfd
              · rw [ite_eq_right hfb] at hfd ⊢
                rcases hfd with ⟨NA, tg, hd, ni, pl, nds, Rc, h1, h2, h3, h4, h5, hk⟩
                refine ⟨NA, tg, hd, ni, pl, nds, Rc, h1, h2, h3, h4, h5, ?_⟩
                by_cases hd0 : lkLctxChainLookup tg.hash tg nds = 0#64
                · rw [ite_eq_left hd0] at hk ⊢; exact himp _ _ hk
                · rw [ite_eq_right hd0] at hk ⊢; exact ih _ _ himp hk
      suffices hlist : ∀ (ps : List (BitVec 64)) (es : List LkExpr),
          ListRel (LiveExprIn H) ps es →
          lkLctxValidateFvarsList (cfg.base.tc + 8#64) ps m
            (fun (r, ()) m' => m' = m ∧ (r = 0#32 ∨ r = 1#32) ∧
              (r = 1#32 ↔ ∀ e ∈ es, ∃ fid e', e = .fvar fid ∧
                vLCtxLookupFVar Δ.entries fid = some e')) from
        hmono fvPtrs _ Q (fun (r, ()) m' ⟨hmEq, hr01, hiff⟩ => hmEq ▸
          hQ r hr01 (fun h => absurd h hnum0) (fun _ h => absurd h hfv0) (fun _ _ => hiff))
          (hlist fvPtrs fvEs hrel)
      intro ps es hrel'
      induction hrel' with
      | nil => exact ⟨rfl, Or.inr rfl, by simp⟩
      | @cons p e ps' es' hp hrest ih =>
        dsimp only [lkLctxValidateFvarsList, lkLctxFindDeclFvarSpec]
        have hpP := liveExpr_ptr_props hp
        have hnotBad : ¬ (cfg.base.tc + 8#64 = 0#64 ∨ p = 0#64 ∨ isTaggedScalar p = true) := by
          intro h; rcases h with h0 | h1 | h2
          · exact cfg.base.tc8Ne h0
          · exact hpP.1 h1
          · rw [hpP.2.1] at h2; cases h2
        rw [ite_eq_right hnotBad]
        cases e with
        | fvar fid =>
          rcases hp with ⟨fidp, hc, hfid⟩
          obtain ⟨hdr, F0, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
          have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
          refine ⟨hdr, _, by fperm hmE, ?_⟩
          rw [ite_eq_right (by rw [htag1]; decide)]
          obtain ⟨F1, hfidCell⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
          refine ⟨fidp, F1, hfidCell, ?_⟩
          dsimp only [lkLctxFindDeclSpec]
          rw [ite_eq_right (fun h => h.elim cfg.base.tc8Ne (liveNameIn_ne_zero_f hfid))]
          refine ⟨LiveNatIn H, fid, dyn.head, dyn.numIdx, cfg.base.pool, nodes, Rctx,
            hnatCompat, hnmDet, liveNameIn_to_lkNameMemAt hinv hfid, hRctx, hchainAt, ?_⟩
          by_cases hd0 : lkLctxChainLookup fid.hash fid nodes = 0#64
          · rw [ite_eq_left hd0]
            refine ⟨rfl, Or.inl rfl, (fun h => by cases h), fun hall => ?_⟩
            obtain ⟨fid', e', hfe, hlu⟩ := hall (.fvar fid) (by simp)
            cases hfe; exact absurd hd0 ((hsem fid).1.mpr ⟨e', hlu⟩)
          · rw [ite_eq_right hd0]
            have hHit : ∃ e', vLCtxLookupFVar Δ.entries fid = some e' := (hsem fid).1.mp hd0
            exact hmono ps' _ _ (fun (r, ()) m' ⟨hmEq, hr01, hiff⟩ =>
              ⟨hmEq, hr01, ⟨fun hr1 e he => (List.mem_cons.mp he).elim
                (fun heq => heq ▸ ⟨fid, hHit.choose, rfl, hHit.choose_spec⟩)
                (hiff.mp hr1 e),
                fun hall => hiff.mpr fun e he => hall e (List.mem_cons_of_mem _ he)⟩⟩) ih
        | bvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
          have hctor : ∃ tag objs sc, tag ≠ 1 ∧
              LkTwoZoneCtor H LkPersistMap.empty p tag objs sc := by
            first
            | (rcases hp with ⟨_, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
            | (rcases hp with ⟨_, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
            | (rcases hp with ⟨_, _, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
            | (rcases hp with ⟨_, _, _, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
          obtain ⟨tag, objs, sc, hne1, hc⟩ := hctor
          obtain ⟨hdr, F0, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
          have htagNe1 : hdr.tag ≠ 1#8 := fun heq => hne1 (by rw [← htag, heq]; rfl)
          refine ⟨hdr, _, by fperm hmE, ?_⟩
          rw [ite_eq_left htagNe1, ite_eq_left rfl]
          refine ⟨rfl, Or.inl rfl, (fun h => by cases h), fun hall => ?_⟩
          obtain ⟨fid', _, hfe, _⟩ := hall _ (List.mem_cons_self); cases hfe

/-- Direct real-C0 `Func.wp` corollary of **Target 3** (`lk_lctx_validate_fvars.body`)! -/
theorem sfa_validateFvars_wp {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng H R A F Δ lps k m}
    {num fvars : BitVec 64} {fvPtrs : List (BitVec 64)} {fvEs : List LkExpr} {Rf : Mem 64 → Prop}
    {Q : Post [i32]} {X : XPost} {Γ : Env}
    (hFindFvar : Γ.Has "lk_lctx_find_decl_fvar" lkLctxFindDeclFvarSpec)
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H (R, A, F) Δ lps k m)
    (hnum : num ≠ 0#64 → fvars ≠ 0#64 →
      fvPtrs.length = num.toNat ∧ fvPtrs.length * 8 < 2 ^ 64 ∧
      (array64 fvars fvPtrs ⋆ Rf) m ∧ ListRel (LiveExprIn H) fvPtrs fvEs)
    (hQ : ∀ r, (r = 0#32 ∨ r = 1#32) →
      (num = 0#64 → r = 1#32) →
      (num ≠ 0#64 → fvars = 0#64 → r = 0#32) →
      (num ≠ 0#64 → fvars ≠ 0#64 →
        (r = 1#32 ↔ ∀ e ∈ fvEs, ∃ fid e', e = .fvar fid ∧
          vLCtxLookupFVar Δ.entries fid = some e')) →
      Q (r, ()) m) :
    Func.wp Γ lk_lctx_validate_fvars.body (cfg.base.tc + 8#64, num, fvars, ()) m Q X :=
  lk_lctx_validate_fvars_wp Γ hFindFvar _ m Q X (sfa_validateFvars_ok hm hnum hQ)

/-- `u64VecMem`-specialized corollary of **Target 3** matching `UnivTcInferCastBWpDefs`
and `UnivTcDefEqStructCastBWpLower.lctxValidateFvars_ok`! -/
theorem sfa_validateFvars_u64Vec_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng H R A P Δ lps k m}
    {fd fs fc : BitVec 64} {fCapB : Nat} {fvPtrs : List (BitVec 64)} {fvEs : List LkExpr}
    {Q : Post [i32]} {X : XPost}
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H
      (R, A, UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P) Δ lps k m)
    (hrel : ListRel (LiveExprIn H) fvPtrs fvEs)
    (hQ : ∀ r, (r = 0#32 ∨ r = 1#32) →
      (fs = 0#64 → r = 1#32) →
      (fs ≠ 0#64 → fd ≠ 0#64 →
        (r = 1#32 ↔ ∀ e ∈ fvEs, ∃ fid e', e = .fvar fid ∧
          vLCtxLookupFVar Δ.entries fid = some e')) →
      Q (r, ()) m) :
    lkLctxValidateFvarsSpec (cfg.base.tc + 8#64, fs, fd, ()) m Q X := by
  have hmU : ∃ Ru, (UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ Ru) m := by
    obtain ⟨_, _, _, _, _, hSt⟩ := SfAlgLctxInvAt.unpack hm
    exact ⟨_, by fperm hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨Ru, hRu⟩ := hmU
  have hvec : fs ≠ 0#64 → fd ≠ 0#64 →
      fvPtrs.length = fs.toNat ∧ fvPtrs.length * 8 < 2 ^ 64 ∧
      ∃ Rf, (array64 fd fvPtrs ⋆ Rf) m := fun hfs0 hfd0 => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hRu
    unfold UnivTcInferCoreWpDefs.u64VecMem at h1
    have hne : fc ≠ 0#64 := fun hc0 => by
      rw [hc0, ite_eq_left rfl] at h1; exact hfs0 h1.2.1
    rw [ite_eq_right hne] at h1
    obtain ⟨_, _, hlen, hle, _, _, _, hcap8, hfit, harr1⟩ := h1
    have hcomb : ((array64 fd fvPtrs ⋆
        region (fd + fs * 8#64) (fCapB - fs.toNat * 8)) ⋆ Ru) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, harr1, h2⟩
    exact ⟨hlen, by omega, _, by fperm hcomb⟩
  by_cases hfs0 : fs = 0#64
  · exact sfa_validateFvars_ok (fvPtrs := fvPtrs) (fvEs := fvEs) (Rf := fun _ => True) hm
      (fun h => absurd hfs0 h)
      (fun r hr01 h1 _ _ => hQ r hr01 h1 fun h => absurd hfs0 h)
  · by_cases hfd0 : fd = 0#64
    · exact sfa_validateFvars_ok (fvPtrs := fvPtrs) (fvEs := fvEs) (Rf := fun _ => True) hm
        (fun _ h => absurd hfd0 h)
        (fun r hr01 h1 _ _ => hQ r hr01 h1 fun _ h => absurd hfd0 h)
    · obtain ⟨hlen, hfit, Rf, harr⟩ := hvec hfs0 hfd0
      exact sfa_validateFvars_ok (fvPtrs := fvPtrs) (fvEs := fvEs) (Rf := Rf) hm
        (fun _ _ => ⟨hlen, hfit, harr, hrel⟩)
        (fun r hr01 h1 _ hiff => hQ r hr01 h1 hiff)

/-! ## 2. Exact `LkLctxScopeExtH` + `LctxPushOwnedC` + `FreshOwnedH` Bridges under `LkAllStuck` -/

/-- Every heap object in `S` is refcount-saturated (`rc = lkRcStuckSt`). -/
@[expose] def LkAllStuckOn (H : LkHeapMap) (S : BitVec 64 → Prop) : Prop :=
  ∀ p o, S p → H p = some o → o.hdr.rc = lkRcStuckSt

/-- Every live heap object in `H` is refcount-saturated (`rc = lkRcStuckSt`). -/
@[expose] def LkAllStuck (H : LkHeapMap) : Prop :=
  LkAllStuckOn H (fun _ => True)

private theorem lkRcStuck_of_ext {H H0 : LkHeapMap} {p : BitVec 64} {o o0 : LkHeapObj}
    (hext : LkHeapExt H H0) (h : H p = some o) (h0 : H0 p = some o0)
    (hsk : o.hdr.rc = lkRcStuckSt) : o0.hdr.rc = lkRcStuckSt := by
  have hgt := hext.2 p o o0 (2 ^ 31) h h0 (Or.inr hsk)
  rcases hgt with ⟨h1, h2⟩ | hsk0
  · omega
  · exact hsk0

private theorem lkDecStep_of_stuck_heapExt {H H0 H1 : LkHeapMap} {S : BitVec 64 → Prop}
    {x : BitVec 64} (hStuck : LkAllStuck H) (hext : LkHeapExt H H0) (hwf0 : LkHeapWf H0)
    (hxLive : LkLiveObjAtH H x) (hst : LkDecStep S x H0 H1) : LkHeapExt H0 H1 := by
  have hall : ∀ p o0, H0 p = some o0 → H1 p = some o0 := by
    intro p o0 hp0
    rcases hxLive with rfl | hsc | ⟨ox, hox⟩
    · refine hst.2.2.1 p o0 hp0 fun hr => ?_
      have hEq0 : ∀ q, HeapReach H0 (fun r => r = 0#64) q → q = 0#64 := fun q hq => by
        induction hq with
        | root h => exact h
        | step _ he ih =>
          subst ih; rcases he with ⟨_, _, _, ⟨h0, _⟩, _⟩ | ⟨_, ⟨h0, _⟩, _⟩ <;> exact (h0 rfl).elim
      exact (hwf0 0#64 o0 (hEq0 p hr ▸ hp0)).1 rfl
    · refine hst.2.2.1 p o0 hp0 fun hr => ?_
      have hEqx : ∀ q, HeapReach H0 (fun r => r = x) q → q = x := fun q hq => by
        induction hq with
        | root h => exact h
        | step _ he ih =>
          subst ih
          rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
            (rw [hns] at hsc; cases hsc)
      have hns := (hwf0 x o0 (hEqx p hr ▸ hp0)).2; rw [hns] at hsc; cases hsc
    · obtain ⟨ox0, hox0, _⟩ := hext.1 x ox trivial hox
      have hsk0 : ox0.hdr.rc = lkRcStuckSt :=
        lkRcStuck_of_ext hext hox hox0 (hStuck x ox trivial hox)
      obtain ⟨hoth, _, _, _⟩ := hst.2.2.2.1 ox0 hox0 (Or.inr hsk0)
      by_cases hpx : p = x
      · subst hpx; rw [hox0] at hp0; cases hp0; exact hst.2.2.2.2 p o0 hox0 hsk0
      · exact hoth p o0 hpx hp0
  refine ⟨fun p o _ hp => ⟨o, hall p o hp, rfl, rfl, rfl, rfl⟩,
    fun p o o' _ hp hp' hgt => by rw [hall p o hp] at hp'; cases hp'; exact hgt⟩

/-- Every list `hs` of live `H`-handles on an `LkAllStuck H` heap is unconditionally
`LkHandlesSafe` in any extension `H0` of `H`, and every `LkDecStep` along `hs` is an `LkHeapExt`! -/
private theorem lkHandlesSafe_of_allStuck {H H0 : LkHeapMap} {S0 : BitVec 64 → Prop}
    (hStuck : LkAllStuck H) (hext : LkHeapExt H H0) :
    ∀ {hs : List (BitVec 64)}, (∀ x ∈ hs, LkLiveObjAtH H x) → LkHandlesSafe H0 S0 hs
  | [], _ => trivial
  | x :: rest, hall => by
    intro H1 hwf1 _ hext1
    have hextH1 : LkHeapExt H H1 := LkHeapExt.trans hext hext1
    have hxLive := hall x (by simp)
    have hdrop : LkDecDropSafe H1 (HeapReach H1 (fun p => S0 p ∨ ∃ y ∈ rest, p = y)) x := by
      rcases hxLive with rfl | hsc | ⟨ox, hox⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · obtain ⟨ox1, hox1, _⟩ := hextH1.1 x ox trivial hox
        exact Or.inr (Or.inr (Or.inl ⟨ox1, hox1,
          Or.inr (lkRcStuck_of_ext hextH1 hox hox1 (hStuck x ox trivial hox))⟩))
    refine ⟨hdrop, fun H2 _ _ hst => ?_⟩
    have hext12 : LkHeapExt H1 H2 := lkDecStep_of_stuck_heapExt hStuck hextH1 hwf1 hxLive hst
    exact lkHandlesSafe_of_allStuck hStuck (LkHeapExt.trans hextH1 hext12)
      fun y hy => hall y (List.mem_cons_of_mem _ hy)

private theorem lkHandlesSafe_prepend_stuck {H H0 : LkHeapMap} {S0 : BitVec 64 → Prop}
    {hs1 hs2 : List (BitVec 64)} (hStuck : LkAllStuck H) (hext : LkHeapExt H H0)
    (h1 : ∀ x ∈ hs1, LkLiveObjAtH H x)
    (h2 : ∀ H1, LkHeapExt H0 H1 → LkHandlesSafe H1 S0 hs2) :
    LkHandlesSafe H0 S0 (hs1 ++ hs2) := by
  induction hs1 generalizing H0 with
  | nil => exact h2 H0 (LkHeapExt.refl H0)
  | cons x rest ih =>
    intro H1 hwf1 _ hext1
    have hextH1 := LkHeapExt.trans hext hext1
    have hxLive := h1 x (by simp)
    have hdrop : LkDecDropSafe H1 (HeapReach H1 (fun p => S0 p ∨ ∃ y ∈ rest ++ hs2, p = y)) x := by
      rcases hxLive with rfl | hsc | ⟨ox, hox⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · obtain ⟨ox1, hox1, _⟩ := hextH1.1 x ox trivial hox
        exact Or.inr (Or.inr (Or.inl ⟨ox1, hox1,
          Or.inr (lkRcStuck_of_ext hextH1 hox hox1 (hStuck x ox trivial hox))⟩))
    refine ⟨hdrop, fun H2 _ _ hst => ?_⟩
    have hext12 := lkDecStep_of_stuck_heapExt hStuck hextH1 hwf1 hxLive hst
    exact ih (LkHeapExt.trans hextH1 hext12) (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
      fun H3 hext3 => h2 H3 (LkHeapExt.trans hext1 (LkHeapExt.trans hext12 hext3))

/-- Invariant tracking that `Hcur` differs from `H0` only on non-stuck nodes reachable from `root`,
with erasures strictly disjoint from `S_prot`. -/
private def FreshModInv (H0 : LkHeapMap) (S_prot : BitVec 64 → Prop) (root : BitVec 64)
    (Hcur : LkHeapMap) : Prop :=
  ∀ p, Hcur p = H0 p ∨
    (HeapReach H0 (fun q => q = root) p ∧
     (∀ o0, H0 p = some o0 → o0.hdr.rc ≠ lkRcStuckSt) ∧
     ((¬ S_prot p ∧ Hcur p = none) ∨
      ∃ o0 o1, H0 p = some o0 ∧ Hcur p = some o1 ∧
        o1.pay = o0.pay ∧ o1.hdr.tag = o0.hdr.tag ∧
        o1.hdr.other = o0.hdr.other ∧ o1.hdr.csSz = o0.hdr.csSz))

private theorem freshModInv_refl (H0 : LkHeapMap) (S_prot : BitVec 64 → Prop) (root : BitVec 64) :
    FreshModInv H0 S_prot root H0 := fun _ => Or.inl rfl

private theorem freshModInv_to_decStep {H0 Hcur : LkHeapMap} {S_prot : BitVec 64 → Prop}
    {root : BitVec 64} {eoR : LkHeapObj} (hR : H0 root = some eoR)
    (hlast : lkRcIsLastRef eoR.hdr.rc = true) (hinv : FreshModInv H0 S_prot root Hcur) :
    LkDecStep S_prot root H0 Hcur := by
  refine ⟨fun p o0 hpS h0 => ?_, fun p o0 o1 h0 h1 => ?_, fun p o0 h0 hnr => ?_,
    fun objA hA hgt => ?_, fun p o0 h0 hsk => ?_⟩
  · rcases hinv p with heq | ⟨_, _, ⟨hns, _⟩ | ⟨o0', o1, h0', h1, hp, ht, ho, hcs⟩⟩
    · exact ⟨o0, heq.trans h0, rfl, rfl, rfl, rfl⟩
    · exact absurd hpS hns
    · rw [h0] at h0'; cases h0'; exact ⟨o1, h1, hp, ht, ho, hcs⟩
  · rcases hinv p with heq | ⟨_, _, ⟨_, hnone⟩ | ⟨o0', o1', h0', h1', hp, _⟩⟩
    · rw [heq, h0] at h1; cases h1; rfl
    · rw [hnone] at h1; cases h1
    · rw [h0] at h0'; cases h0'; rw [h1] at h1'; cases h1'; exact hp
  · rcases hinv p with heq | ⟨hr, _⟩
    · exact heq.trans h0
    · exact absurd hr hnr
  · rw [hR] at hA; cases hA
    rcases hgt with ⟨hlt, hub⟩ | hsk
    · unfold lkRcIsLastRef lkRcLastMt at hlast
      simp only [Bool.or_eq_true, beq_iff_eq] at hlast
      rcases hlast with h1 | hm
      · rw [h1] at hlt; simp at hlt
      · rw [hm] at hub; simp at hub
    · rw [hsk] at hlast; simp [lkRcIsLastRef, lkRcStuckSt, lkRcLastMt] at hlast
  · rcases hinv p with heq | ⟨_, hns, _⟩
    · exact heq.trans h0
    · exact absurd hsk (hns o0 h0)

private theorem freshModInv_erase {H0 Hcur : LkHeapMap} {S_prot : BitVec 64 → Prop}
    {root p : BitVec 64} (hinv : FreshModInv H0 S_prot root Hcur)
    (hr : HeapReach H0 (fun q => q = root) p) (hnp : ¬ S_prot p)
    (hns : ∀ o0, H0 p = some o0 → o0.hdr.rc ≠ lkRcStuckSt) :
    FreshModInv H0 S_prot root (Hcur.erase p) := fun q => by
  by_cases hqp : q = p
  · subst hqp; right; exact ⟨hr, hns, Or.inl ⟨hnp, by simp [LkHeapMap.erase]⟩⟩
  · rw [show (Hcur.erase p) q = Hcur q by simp [LkHeapMap.erase, hqp]]; exact hinv q

private theorem freshModInv_freeze {H0 Hcur : LkHeapMap} {S_prot : BitVec 64 → Prop}
    {root p : BitVec 64} {eo : LkHeapObj} (hinv : FreshModInv H0 S_prot root Hcur)
    (hr : HeapReach H0 (fun q => q = root) p) (hp : Hcur p = some eo)
    (hns : ∀ o0, H0 p = some o0 → o0.hdr.rc ≠ lkRcStuckSt) :
    FreshModInv H0 S_prot root
      (Hcur.insert p { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }) := fun q => by
  by_cases hqp : q = p
  · subst hqp; right
    rcases hinv q with heq | ⟨_, _, ⟨_, hnone⟩ | ⟨o0, o1, h0, h1, hpay, ht, ho, hcs⟩⟩
    · rw [heq] at hp
      exact ⟨hr, hns, Or.inr ⟨eo, { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }, hp,
        by simp [LkHeapMap.insert], rfl, rfl, rfl, rfl⟩⟩
    · rw [hnone] at hp; cases hp
    · rw [h1] at hp; cases hp
      exact ⟨hr, hns, Or.inr ⟨o0, { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }, h0,
        by simp [LkHeapMap.insert], hpay, ht, ho, hcs⟩⟩
  · rw [show (Hcur.insert p { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }) q = Hcur q by
      simp [LkHeapMap.insert, hqp]]
    exact hinv q

private theorem freshModInv_decShared {H0 Hcur : LkHeapMap} {S_prot : BitVec 64 → Prop}
    {root p : BitVec 64} {eo : LkHeapObj} (hinv : FreshModInv H0 S_prot root Hcur)
    (hr : HeapReach H0 (fun q => q = root) p) (hp : Hcur p = some eo) :
    FreshModInv H0 S_prot root (Hcur.decSharedAt p) := fun q => by
  by_cases hqp : q = p
  · subst hqp
    by_cases hsk : eo.hdr.rc = lkRcStuckSt
    · have hEq : (Hcur.decSharedAt q) q = Hcur q := by
        unfold LkHeapMap.decSharedAt; rw [hp]; simp [LkHeapMap.insert, lkDecRc1_stuck_f eo.hdr hsk]
      rw [hEq]; exact hinv q
    · right
      have hDec : (Hcur.decSharedAt q) q = some { eo with hdr := lkDecRc1 eo.hdr } := by
        unfold LkHeapMap.decSharedAt; rw [hp]; simp [LkHeapMap.insert]
      rcases hinv q with heq | ⟨_, hns, ⟨_, hnone⟩ | ⟨o0, o1, h0, h1, hpay, ht, ho, hcs⟩⟩
      · rw [heq] at hp
        exact ⟨hr, fun o0 h0 => by rw [hp] at h0; cases h0; exact hsk,
          Or.inr ⟨eo, _, hp, hDec, rfl, (lkDecRc1_fields_f eo.hdr).1,
            (lkDecRc1_fields_f eo.hdr).2.1, (lkDecRc1_fields_f eo.hdr).2.2⟩⟩
      · rw [hnone] at hp; cases hp
      · rw [h1] at hp; cases hp
        exact ⟨hr, hns, Or.inr ⟨o0, _, h0, hDec, hpay, (lkDecRc1_fields_f eo.hdr).1.trans ht,
          (lkDecRc1_fields_f eo.hdr).2.1.trans ho, (lkDecRc1_fields_f eo.hdr).2.2.trans hcs⟩⟩
  · rw [show (Hcur.decSharedAt p) q = Hcur q by
      unfold LkHeapMap.decSharedAt; rw [hp]; simp [LkHeapMap.insert, hqp]]
    exact hinv q

private theorem heapReach_step_ctor_child {H0 : LkHeapMap} {R : BitVec 64 → Prop} {p c : BitVec 64}
    {eo : LkHeapObj} {objs : List (BitVec 64)} {sc : List UInt8}
    (hwf0 : LkHeapWf H0) (hp : HeapReach H0 R p) (h0 : H0 p = some eo)
    (hpay : eo.pay = .ctor objs sc) (hoth : eo.hdr.other.toNat = objs.length)
    (hc : c ∈ objs) : HeapReach H0 R c := by
  have ⟨hp0, hpNs⟩ := hwf0 p eo h0
  exact TwoZoneReach.step hp (Or.inl ⟨eo.hdr.tag.toNat, objs, sc,
    ⟨hp0, hpNs, Or.inl ⟨eo, h0, rfl, hoth, hpay⟩⟩, hc⟩)

private theorem lkDecChild_of_some {Hcur Hq : LkHeapMap} {Q : List (BitVec 64)} {c : BitVec 64}
    {eo : LkHeapObj} {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hns : ¬ (c = 0#64 ∨ isTaggedScalar c = true)) (hc : Hcur c = some eo)
    (hlast : lkRcIsLastRef eo.hdr.rc = true →
      P (Hcur.erase c) (Q ++ [c]) (Hq.insert c eo) ∧
      P (Hcur.insert c { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }) Q Hq)
    (hnl : lkRcIsLastRef eo.hdr.rc = false → P (Hcur.decSharedAt c) Q Hq) :
    LkDecChildOomPost Hcur Hq LkPersistMap.empty Q c P := by
  dsimp only [LkDecChildOomPost]
  rw [ite_eq_right hns]; simp only [LkPersistMap.empty]; rw [hc]; dsimp only
  by_cases hl : lkRcIsLastRef eo.hdr.rc = true
  · rw [ite_eq_left hl]; exact hlast hl
  · rw [ite_eq_right hl]; exact hnl (Bool.eq_false_iff.mpr hl)

private theorem lkDecChild_noop_stuck {H H0 Hcur Hq : LkHeapMap} {Q : List (BitVec 64)}
    {c : BitVec 64} {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hStuck : LkAllStuck H) (_hext : LkHeapExt H H0)
    (hcurStuck : ∀ p o, H p = some o → o.hdr.rc = lkRcStuckSt → ∃ o', Hcur p = some o' ∧
      o'.hdr.rc = lkRcStuckSt)
    (hc : c = 0#64 ∨ isTaggedScalar c = true ∨ ∃ oc, H c = some oc)
    (hP : P Hcur Q Hq) :
    LkDecChildOomPost Hcur Hq LkPersistMap.empty Q c P := by
  dsimp only [LkDecChildOomPost]
  rcases hc with rfl | hsc | ⟨oc, hoc⟩
  · rw [ite_eq_left (Or.inl rfl)]; exact hP
  · rw [ite_eq_left (Or.inr hsc)]; exact hP
  · by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
    · rw [ite_eq_left hskip]; exact hP
    · rw [ite_eq_right hskip]; simp only [LkPersistMap.empty]
      obtain ⟨oc', hoc', hsk'⟩ := hcurStuck c oc hoc (hStuck c oc trivial hoc)
      rw [hoc']; dsimp only
      have hnl : lkRcIsLastRef oc'.hdr.rc = false := by rw [hsk']; decide
      rw [ite_eq_right (by rw [hnl]; decide)]
      have hEq : Hcur.decSharedAt c = Hcur := by
        funext q; unfold LkHeapMap.decSharedAt; rw [hoc']
        by_cases hqc : q = c
        · subst hqc; simp [LkHeapMap.insert, lkDecRc1_stuck_f oc'.hdr hsk', hoc']
        · simp [LkHeapMap.insert, hqc]
      rwa [hEq]

private theorem lkDecChildren_noop_stuck {H H0 Hcur Hq : LkHeapMap} {Q : List (BitVec 64)}
    {cs : List (BitVec 64)} {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hStuck : LkAllStuck H) (hext : LkHeapExt H H0)
    (hcurStuck : ∀ p o, H p = some o → o.hdr.rc = lkRcStuckSt → ∃ o', Hcur p = some o' ∧
      o'.hdr.rc = lkRcStuckSt)
    (hcs : ∀ c ∈ cs, c = 0#64 ∨ isTaggedScalar c = true ∨ ∃ oc, H c = some oc)
    (hP : P Hcur Q Hq) :
    LkDecChildrenOomPost LkPersistMap.empty Hcur Q Hq cs P := by
  induction cs with
  | nil => exact hP
  | cons c rest ih =>
    exact lkDecChild_noop_stuck hStuck hext hcurStuck (hcs c (by simp))
      (ih fun x hx => hcs x (List.mem_cons_of_mem _ hx))

private theorem fresh_not_in_reach_of_sub {H H0 : LkHeapMap} {S R0 : BitVec 64 → Prop}
    {p : BitVec 64} (hwf0 : LkHeapWf H0) (hfpS : LiveFootprint H S) (hle : LkHeapLeOn S H H0)
    (hsub : ∀ q, R0 q → S q) (hfresh : H p = none) (h0 : ∃ eo, H0 p = some eo) :
    ¬ HeapReach H0 R0 p := by
  intro hr
  have hAllS : ∀ q, HeapReach H0 R0 q → S q := fun q hq => by
    induction hq with
    | root h => exact hsub _ h
    | step _ he ih =>
      rcases he with ⟨tag, objs, sc, hc0, hmem⟩ | ⟨elems, ha0, hmem⟩
      · rcases hc0 with ⟨hp0, hpns, ⟨o0, ho0, ht0, hoth0, hpay0⟩ | ⟨_, hp, _⟩⟩
        · rcases hfpS.1 _ ih with hzero | hsc | ⟨oH, hoH⟩
          · exact False.elim (hp0 hzero)
          · rw [hpns] at hsc; cases hsc
          · obtain ⟨o0', ho0', hpay', ht', hoth', _⟩ := hle _ oH ih hoH
            rw [ho0] at ho0'; cases ho0'
            exact hfpS.2 _ _ ih (Or.inl ⟨tag, objs, sc,
              ⟨hp0, hpns, Or.inl ⟨oH, hoH, (congrArg BitVec.toNat ht').symm.trans ht0,
                (congrArg BitVec.toNat hoth').symm.trans hoth0, hpay'.symm.trans hpay0⟩⟩,
              hmem⟩)
        · cases hp
      · rcases ha0 with ⟨hp0, hpns, ⟨o0, arrCap, ho0, ht0, hpay0⟩ | ⟨_, _, _, hp, _⟩⟩
        · rcases hfpS.1 _ ih with hzero | hsc | ⟨oH, hoH⟩
          · exact False.elim (hp0 hzero)
          · rw [hpns] at hsc; cases hsc
          · obtain ⟨o0', ho0', hpay', ht', _⟩ := hle _ oH ih hoH
            rw [ho0] at ho0'; cases ho0'
            exact hfpS.2 _ _ ih (Or.inr ⟨elems,
              ⟨hp0, hpns, Or.inl ⟨oH, arrCap, hoH, (congrArg BitVec.toNat ht').symm.trans ht0,
                hpay'.symm.trans hpay0⟩⟩, hmem⟩)
        · cases hp
  have hS := hAllS p hr
  obtain ⟨eo, heo⟩ := h0
  rcases hfpS.1 p hS with rfl | hsc | ⟨oH, hoH⟩
  · exact (hwf0 0#64 eo heo).1 rfl
  · rw [(hwf0 p eo heo).2] at hsc; cases hsc
  · rw [hfresh] at hoH; cases hoH

private theorem lkLctxPushGeom_headDropSafe {H H' H0 : LkHeapMap}
    {S S_prot : BitVec 64 → Prop} {head head' dp fv fidp ngPfx ngPfx' idxp boxK : BitVec 64}
    {dpRest : List (BitVec 64)} {scH scD scF : List UInt8}
    (hStuck : LkAllStuck H) (hfpS : LiveFootprint H S) (hSh : S head)
    (hG : LkLctxPushGeom H H' head head' dp fv fidp ngPfx)
    (hNgLive : LkLiveObjAtH H ngPfx) (hIdxSc : isTaggedScalar idxp = true)
    (hDpRest : ∀ c ∈ dpRest, isTaggedScalar c = true ∨ ∃ oc, H c = some oc)
    (hBoxK : isTaggedScalar boxK = true)
    (hwf0 : LkHeapWf H0)
    (hH0Stuck : ∀ p o, H p = some o → o.hdr.rc = lkRcStuckSt →
      ∃ o0, H0 p = some o0 ∧ o0.hdr.rc = lkRcStuckSt)
    (hFreshNotS : ∀ q, H q = none → (∃ eo, H0 q = some eo) → ¬ S_prot q)
    (hHead0 : ∃ eoH0, H0 head' = some eoH0 ∧ eoH0.hdr.other.toNat = 2 ∧
      eoH0.pay = .ctor [dp, head] scH ∧
      (lkRcIsLastRef eoH0.hdr.rc = true ∨ lkRcGt 1 eoH0.hdr.rc))
    (hDp0 : ∃ eoD0, H0 dp = some eoD0 ∧ eoD0.hdr.other.toNat = (idxp :: fidp :: dpRest).length ∧
      eoD0.pay = .ctor (idxp :: fidp :: dpRest) scD)
    (hFid0 : ∃ eoF0, H0 fidp = some eoF0 ∧ eoF0.hdr.other.toNat = 2 ∧
      eoF0.pay = .ctor [ngPfx', boxK] scF)
    (hH0ngRel : ngPfx' = ngPfx ∨ (H ngPfx' = none ∧ ngPfx' ≠ head' ∧ ngPfx' ≠ dp ∧ ngPfx' ≠ fidp ∧
      ∃ onp0 boxM scM, H0 ngPfx' = some onp0 ∧ onp0.hdr.other.toNat = 2 ∧
        onp0.pay = .ctor [ngPfx, boxM] scM ∧ isTaggedScalar boxM = true)) :
    LkDecDropSafe H0 S_prot head' := by
  obtain ⟨eoH0, hH0head, hH0headOth, hH0headPay, hH0headRc⟩ := hHead0
  obtain ⟨eoD0, hH0dp, hH0dpOth, hH0dpPay⟩ := hDp0
  obtain ⟨eoF0, hH0fid, hH0fidOth, hH0fidPay⟩ := hFid0
  rcases hH0headRc with hlastH | hgtH
  · refine Or.inr (Or.inr (Or.inr ⟨eoH0, 3, hH0head, hlastH, ?_⟩))
    have hnsOfLast : ∀ q o0, H0 q = some o0 →
        lkRcIsLastRef o0.hdr.rc = true → o0.hdr.rc ≠ lkRcStuckSt := fun _ _ _ hl hsk => by
      rw [hsk] at hl; simp [lkRcIsLastRef, lkRcStuckSt, lkRcLastMt] at hl
    have hReachHead : HeapReach H0 (fun q => q = head') head' := TwoZoneReach.root rfl
    have hReachDp : HeapReach H0 (fun q => q = head') dp :=
      heapReach_step_ctor_child hwf0 hReachHead hH0head hH0headPay hH0headOth (by simp)
    have hReachFid : HeapReach H0 (fun q => q = head') fidp :=
      heapReach_step_ctor_child hwf0 hReachDp hH0dp hH0dpPay hH0dpOth (by simp)
    have hInv1 := freshModInv_erase (freshModInv_refl H0 S_prot head') hReachHead
      (hFreshNotS head' hG.headFresh ⟨eoH0, hH0head⟩)
      (fun o0 h0 => by rw [hH0head] at h0; cases h0; exact hnsOfLast head' eoH0 hH0head hlastH)
    have hHeadLiveH : head = 0#64 ∨ isTaggedScalar head = true ∨ ∃ oc, H head = some oc :=
      hfpS.1 head hSh
    have hCurStuck : ∀ Hcur, FreshModInv H0 S_prot head' Hcur →
        ∀ p o, H p = some o → o.hdr.rc = lkRcStuckSt →
          ∃ o', Hcur p = some o' ∧ o'.hdr.rc = lkRcStuckSt := fun Hcur hI p o hp hsk => by
      obtain ⟨o0, h0, hsk0⟩ := hH0Stuck p o hp hsk
      rcases hI p with heq | ⟨_, hns, _⟩
      · exact ⟨o0, heq.trans h0, hsk0⟩
      · exact absurd hsk0 (hns o0 h0)
    have hDoneN : ∀ k Hcur, FreshModInv H0 S_prot head' Hcur →
        LkDecChildOomPost Hcur LkHeapMap.empty LkPersistMap.empty [] head
          (fun H1 Q1 Hq1 => (Q1 = [] ∧ Hq1 = LkHeapMap.empty ∧ LkDecStep S_prot head' H0 H1) ∨
            ∃ Q1' nxt o_nxt, Q1 = Q1' ++ [nxt] ∧ Hq1 nxt = some o_nxt ∧
              LkWorklistDropOomSafe LkPersistMap.empty (LkDecStep S_prot head' H0) k nxt o_nxt
                H1 Q1' (Hq1.erase nxt)) := fun _ Hcur hI =>
      lkDecChild_noop_stuck hStuck (LkHeapExt.refl H) (hCurStuck Hcur hI) hHeadLiveH
        (Or.inl ⟨rfl, rfl, freshModInv_to_decStep hH0head hlastH hI⟩)
    have hEmptyErase : ∀ (x : BitVec 64) (ox : LkHeapObj),
        (LkHeapMap.empty.insert x ox).erase x = LkHeapMap.empty := fun x ox => by
      funext q; by_cases hqx : q = x <;>
        simp [LkHeapMap.erase, LkHeapMap.insert, hqx, LkHeapMap.empty]
    -- Step 3 (outer): `eoH0.pay = .ctor [dp, head] scH`
    dsimp only [LkWorklistDropOomSafe]; rw [hH0headPay]
    dsimp only [LkObjPayload.children, LkDecChildrenOomPost]
    have hdpNotSkip : ¬ (dp = 0#64 ∨ isTaggedScalar dp = true) := fun h =>
      h.elim (hwf0 dp eoD0 hH0dp).1 fun hs => by rw [(hwf0 dp eoD0 hH0dp).2] at hs; cases hs
    have hH1dp : (H0.erase head') dp = some eoD0 := by
      simp [LkHeapMap.erase, Ne.symm hG.headNeDp, hH0dp]
    refine lkDecChild_of_some hdpNotSkip hH1dp (fun hlastD => ⟨?_, ?_⟩) (fun _ =>
      hDoneN 2 _ (freshModInv_decShared hInv1 hReachDp hH1dp))
    · -- Step 2: push `dp`, skip `head`, pop `dp`, process `idxp :: fidp :: dpRest`
      have hInv2 := freshModInv_erase hInv1 hReachDp
        (hFreshNotS dp hG.dpFresh ⟨eoD0, hH0dp⟩)
        (fun o0 h0 => by rw [hH0dp] at h0; cases h0; exact hnsOfLast dp eoD0 hH0dp hlastD)
      refine lkDecChild_noop_stuck hStuck (LkHeapExt.refl H) (hCurStuck _ hInv2) hHeadLiveH ?_
      refine Or.inr ⟨[], dp, eoD0, rfl, by simp [LkHeapMap.insert], ?_⟩
      rw [hEmptyErase]; rw [hH0dpPay]
      dsimp only [LkObjPayload.children, LkDecChildrenOomPost]
      refine lkDecChild_noop_stuck hStuck (LkHeapExt.refl H) (hCurStuck _ hInv2)
        (Or.inr (Or.inl hIdxSc)) ?_
      have hH2fid : ((H0.erase head').erase dp) fidp = some eoF0 := by
        simp [LkHeapMap.erase, Ne.symm hG.dpNeFid, Ne.symm hG.headNeFid, hH0fid]
      have hfidNotSkip : ¬ (fidp = 0#64 ∨ isTaggedScalar fidp = true) := fun h =>
        h.elim (hwf0 fidp eoF0 hH0fid).1 fun hs => by
          rw [(hwf0 fidp eoF0 hH0fid).2] at hs; cases hs
      have hRestNoop : ∀ Hcur Q Hq (P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop),
          FreshModInv H0 S_prot head' Hcur → P Hcur Q Hq →
          LkDecChildrenOomPost LkPersistMap.empty Hcur Q Hq dpRest P := fun Hcur Q Hq P hI hP =>
        lkDecChildren_noop_stuck hStuck (LkHeapExt.refl H) (hCurStuck Hcur hI)
          (fun c hc => (hDpRest c hc).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)) hP
      refine lkDecChild_of_some hfidNotSkip hH2fid (fun hlastF => ⟨?_, ?_⟩) (fun _ =>
        let hInv3d := freshModInv_decShared hInv2 hReachFid hH2fid
        hRestNoop _ _ _ _ hInv3d
          (Or.inl ⟨rfl, rfl, freshModInv_to_decStep hH0head hlastH hInv3d⟩))
      · -- Step 1: push `fidp`, skip `dpRest`, pop `fidp`, process `[ngPfx', boxK]`
        have hInv3 := freshModInv_erase hInv2 hReachFid
          (hFreshNotS fidp hG.fidFresh ⟨eoF0, hH0fid⟩)
          (fun o0 h0 => by
            rw [hH0fid] at h0; cases h0; exact hnsOfLast fidp eoF0 hH0fid hlastF)
        refine hRestNoop _ _ _ _ hInv3 ?_
        refine Or.inr ⟨[], fidp, eoF0, rfl, by simp [LkHeapMap.insert], ?_⟩
        rw [hEmptyErase]; rw [hH0fidPay]
        dsimp only [LkObjPayload.children, LkDecChildrenOomPost]
        rcases hH0ngRel with rfl | ⟨hnpFr0, hnpNeH, hnpNeD, hnpNeF, onp0, boxM, scM, hH0np,
            hnpOth, hnpPay, hBoxM⟩
        · refine lkDecChild_noop_stuck hStuck (LkHeapExt.refl H) (hCurStuck _ hInv3)
            hNgLive ?_
          exact lkDecChild_noop_stuck hStuck (LkHeapExt.refl H) (hCurStuck _ hInv3)
            (Or.inr (Or.inl hBoxK))
            (Or.inl ⟨rfl, rfl, freshModInv_to_decStep hH0head hlastH hInv3⟩)
        · have hReachNp : HeapReach H0 (fun q => q = head') ngPfx' :=
            heapReach_step_ctor_child hwf0 hReachFid hH0fid hH0fidPay hH0fidOth (by simp)
          have hnpNotSkip : ¬ (ngPfx' = 0#64 ∨ isTaggedScalar ngPfx' = true) := fun h =>
            h.elim (hwf0 ngPfx' onp0 hH0np).1 fun hs => by
              rw [(hwf0 ngPfx' onp0 hH0np).2] at hs; cases hs
          have hH3np : (((H0.erase head').erase dp).erase fidp) ngPfx' = some onp0 := by
            simp [LkHeapMap.erase, hnpNeF, hnpNeD, hnpNeH, hH0np]
          refine lkDecChild_of_some hnpNotSkip hH3np (fun hlastNp => ⟨?_, ?_⟩) (fun _ =>
            let hInv4d := freshModInv_decShared hInv3 hReachNp hH3np
            lkDecChild_noop_stuck hStuck (LkHeapExt.refl H) (hCurStuck _ hInv4d)
              (Or.inr (Or.inl hBoxK))
              (Or.inl ⟨rfl, rfl, freshModInv_to_decStep hH0head hlastH hInv4d⟩))
          · have hInv4 := freshModInv_erase hInv3 hReachNp
              (hFreshNotS ngPfx' hnpFr0 ⟨onp0, hH0np⟩)
              (fun o0 h0 => by
                rw [hH0np] at h0; cases h0; exact hnsOfLast ngPfx' onp0 hH0np hlastNp)
            refine lkDecChild_noop_stuck hStuck (LkHeapExt.refl H) (hCurStuck _ hInv4)
              (Or.inr (Or.inl hBoxK)) ?_
            refine Or.inr ⟨[], ngPfx', onp0, rfl, by simp [LkHeapMap.insert], ?_⟩
            rw [hEmptyErase]; rw [hnpPay]
            dsimp only [LkObjPayload.children, LkDecChildrenOomPost]
            exact lkDecChild_noop_stuck hStuck (LkHeapExt.refl H) (hCurStuck _ hInv4)
              hNgLive (lkDecChild_noop_stuck hStuck (LkHeapExt.refl H) (hCurStuck _ hInv4)
                (Or.inr (Or.inl hBoxM))
                ⟨rfl, rfl, freshModInv_to_decStep hH0head hlastH hInv4⟩)
          · have hInv4f := freshModInv_freeze hInv3 hReachNp hH3np
              (fun o0 h0 => by
                rw [hH0np] at h0; cases h0; exact hnsOfLast ngPfx' onp0 hH0np hlastNp)
            exact lkDecChild_noop_stuck hStuck (LkHeapExt.refl H) (hCurStuck _ hInv4f)
              (Or.inr (Or.inl hBoxK))
              (Or.inl ⟨rfl, rfl, freshModInv_to_decStep hH0head hlastH hInv4f⟩)
      · have hInv3f := freshModInv_freeze hInv2 hReachFid hH2fid
          (fun o0 h0 => by
            rw [hH0fid] at h0; cases h0; exact hnsOfLast fidp eoF0 hH0fid hlastF)
        exact hRestNoop _ _ _ _ hInv3f
          (Or.inl ⟨rfl, rfl, freshModInv_to_decStep hH0head hlastH hInv3f⟩)
    · exact hDoneN 2 _ (freshModInv_freeze hInv1 hReachDp hH1dp
        (fun o0 h0 => by rw [hH0dp] at h0; cases h0; exact hnsOfLast dp eoD0 hH0dp hlastD))
  · exact Or.inr (Or.inr (Or.inl ⟨eoH0, hH0head, hgtH⟩))

/-- **Master Wave-D Ownership Lift (`lkLctxPushGeom_to_scopeExt_and_pushOwned`):**
On any stuck-base heap (`LkAllStuck H`), `LkLctxPushGeom` (from REAL `lk_lctx_mk_{c,l}decl_fresh`)
unconditionally establishes ALL FOUR Wave-D ownership predicates:
1. `BorrowStepH S H H'`,
2. `LkLctxScopeExtH H' S head head'`,
3. `FreshOwnedH H H' S fv`,
4. `LctxPushOwnedC H H' S head fv head'`! -/
theorem lkLctxPushGeom_to_scopeExt_and_pushOwned {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    {head head' dp fv fidp ngPfx : BitVec 64}
    (hndH : LkHeapNoDanglingH H) (hwf' : LkHeapWf H') (hStuck : LkAllStuck H)
    (hfpS : LiveFootprint H S) (hSh : S head)
    (hG : LkLctxPushGeom H H' head head' dp fv fidp ngPfx)
    (hNgLive : LkLiveObjAtH H ngPfx) :
    BorrowStepH S H H' ∧
    LkLctxScopeExtH H' S head head' ∧
    FreshOwnedH H H' S fv ∧
    LctxPushOwnedC H H' S head fv head' := by
  obtain ⟨eoHead, scH, hH'head, hHeadRc1, hHeadOth, hHeadPay⟩ := hG.headObj
  obtain ⟨eoDp, idxp, dpRest, scD, hH'dp, hDpRc1, hDpOth, hDpPay, hIdxSc, hDpRest⟩ := hG.dpObj
  obtain ⟨eoFv, scFv, hH'fv, hFvRc1, hFvOth, hFvPay⟩ := hG.fvObj
  obtain ⟨eoFid, ngPfx', boxK, scF, hH'fid, hFidRc2, hFidOth, hFidPay, hBoxK, hNgRel⟩ := hG.fidObj
  have hBorrow : BorrowStepH S H H' := borrowStepH_of_heapExt hG.ext
  have hRcNonZero : ∀ {rc : BitVec 32}, lkRcGt 0 rc →
      lkRcIsLastRef rc = true ∨ lkRcGt 1 rc := fun {rc} hgt0 => by
    by_cases hl : lkRcIsLastRef rc = true
    · exact Or.inl hl
    · right
      rcases hgt0 with ⟨hlt, hub⟩ | hsk
      · have hne1 : rc ≠ 1#32 := fun h1 => hl (by simp [lkRcIsLastRef, h1])
        exact Or.inl ⟨by
          have : rc.toNat ≠ 1 := fun ht => hne1 (BitVec.eq_of_toNat_eq ht); omega, hub⟩
      · exact Or.inr hsk
  -- Shared drop-safety of `fv` (finishes in `steps = 0` because `fidp` has `lkRcGt 1`!)
  have hFvDropSafe : ∀ (H0 : LkHeapMap) (S_prot : BitVec 64 → Prop),
      LkHeapWf H0 → LkHeapExt H' H0 → ¬ S_prot fv → LkDecDropSafe H0 S_prot fv := by
    intro H0 S_prot hwf0 hext0 hfvNotS
    obtain ⟨eoFv0, hH0fv, hpayFv0, _, hothFv0, _⟩ := hext0.1 fv eoFv trivial hH'fv
    rcases hRcNonZero (hext0.2 fv eoFv eoFv0 0 hH'fv hH0fv
        (Or.inl (by rw [hFvRc1]; decide))) with hlast | hgt
    · refine Or.inr (Or.inr (Or.inr ⟨eoFv0, 0, hH0fv, hlast, ?_⟩))
      dsimp only [LkWorklistDropOomSafe]; rw [hpayFv0, hFvPay]
      dsimp only [LkObjPayload.children, LkDecChildrenOomPost, LkDecChildOomPost]
      obtain ⟨eoFid0, hH0fid, _⟩ := hext0.1 fidp eoFid trivial hH'fid
      have hFidGt1 : lkRcGt 1 eoFid0.hdr.rc :=
        hext0.2 fidp eoFid eoFid0 1 hH'fid hH0fid (Or.inl (by rw [hFidRc2]; decide))
      have hfidNotSkip : ¬ (fidp = 0#64 ∨ isTaggedScalar fidp = true) := fun h =>
        h.elim (hwf0 fidp eoFid0 hH0fid).1 fun hs => by
          rw [(hwf0 fidp eoFid0 hH0fid).2] at hs; cases hs
      rw [ite_eq_right hfidNotSkip]; simp only [LkPersistMap.empty]
      have hH0eFid : (H0.erase fv) fidp = some eoFid0 := by
        simp [LkHeapMap.erase, Ne.symm hG.fvNeFid, hH0fid]
      rw [hH0eFid]; dsimp only
      have hFidNl : lkRcIsLastRef eoFid0.hdr.rc = false := by
        rcases hFidGt1 with ⟨hlt, hub⟩ | hsk
        · unfold lkRcIsLastRef lkRcLastMt; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨fun h => by rw [h] at hlt; simp at hlt, fun h => by rw [h] at hub; simp at hub⟩
        · rw [hsk]; decide
      rw [ite_eq_right (by rw [hFidNl]; decide)]
      have hnsFv : ∀ o0, H0 fv = some o0 → o0.hdr.rc ≠ lkRcStuckSt := fun o0 h0 hsk => by
        rw [hH0fv] at h0; cases h0; rw [hsk] at hlast
        simp [lkRcIsLastRef, lkRcStuckSt, lkRcLastMt] at hlast
      have hInv1 := freshModInv_erase (freshModInv_refl H0 S_prot fv) (TwoZoneReach.root rfl)
        hfvNotS hnsFv
      have hReachFid : HeapReach H0 (fun q => q = fv) fidp :=
        heapReach_step_ctor_child hwf0 (TwoZoneReach.root rfl) hH0fv
          (hpayFv0.trans hFvPay) (by rw [hothFv0]; exact hFvOth) (by simp)
      have hInv2 := freshModInv_decShared hInv1 hReachFid hH0eFid
      exact ⟨trivial, trivial, freshModInv_to_decStep hH0fv hlast hInv2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨eoFv0, hH0fv, hgt⟩))
  -- Helper: check `head'` drop-safety in any `H0` extending `H'`!
  have hHeadDropFromExt : ∀ (H0 : LkHeapMap) (S_prot : BitVec 64 → Prop),
      LkHeapWf H0 → LkHeapExt H' H0 →
      (∀ q, H q = none → (∃ eo, H0 q = some eo) → ¬ S_prot q) →
      LkDecDropSafe H0 S_prot head' := fun H0 S_prot hwf0 hext0 hFreshNotS => by
    have hextH0 := LkHeapExt.trans hG.ext hext0
    obtain ⟨eoH0, hH0head, hpayH0, _, hothH0, _⟩ := hext0.1 head' eoHead trivial hH'head
    obtain ⟨eoD0, hH0dp, hpayD0, _, hothD0, _⟩ := hext0.1 dp eoDp trivial hH'dp
    obtain ⟨eoF0, hH0fid, hpayF0, _, hothF0, _⟩ := hext0.1 fidp eoFid trivial hH'fid
    exact lkLctxPushGeom_headDropSafe hStuck hfpS hSh hG hNgLive hIdxSc hDpRest hBoxK hwf0
      (fun p o hp hsk => let ⟨o0, ho0, _⟩ := hextH0.1 p o trivial hp
        ⟨o0, ho0, lkRcStuck_of_ext hextH0 hp ho0 hsk⟩)
      hFreshNotS
      ⟨eoH0, hH0head, by rw [hothH0]; exact hHeadOth, hpayH0.trans hHeadPay,
        hRcNonZero (hext0.2 head' eoHead eoH0 0 hH'head hH0head
          (Or.inl (by rw [hHeadRc1]; decide)))⟩
      ⟨eoD0, hH0dp, by rw [hothD0]; exact hDpOth, hpayD0.trans hDpPay⟩
      ⟨eoF0, hH0fid, by rw [hothF0]; exact hFidOth, hpayF0.trans hFidPay⟩
      (hNgRel.imp id fun ⟨h1, h2, h3, _, h5, onp, boxM, scM, hH'np, hnpOth, hnpPay, hBM⟩ =>
        let ⟨onp0, hH0np, hpayNp, _, hothNp, _⟩ := hext0.1 ngPfx' onp trivial hH'np
        ⟨h1, h2, h3, h5, onp0, boxM, scM, hH0np, by rw [hothNp]; exact hnpOth,
          hpayNp.trans hnpPay, hBM⟩)
  -- Helper: `¬ HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ hs, p = x) q` for fresh `q` when `S0, hs ⊆ S`!
  have hNotReachS : ∀ (H0 : LkHeapMap) (S0 : BitVec 64 → Prop) (hs : List (BitVec 64)),
      LkHeapWf H0 → LkHeapLeOn S H H0 →
      (∀ p, S0 p → S p) → (∀ x ∈ hs, S x) →
      ∀ q, H q = none → (∃ eo, H0 q = some eo) →
        ¬ HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ hs, p = x) q :=
    fun H0 S0 hs hwf0 hle0 hS0 hhs q hfr h0 =>
      fresh_not_in_reach_of_sub hwf0 hfpS hle0
        (fun p hp => hp.elim (hS0 p) fun ⟨x, hx, heq⟩ => heq ▸ hhs x hx) hfr h0
  -- Helper: `H0` preserves `LkHeapExt H H0` across `LkDecStep` (every object in `H` is stuck!)
  have hStepPresH : ∀ (H0 H1 : LkHeapMap) (S_prot : BitVec 64 → Prop) (o : BitVec 64),
      LkHeapExt H H0 → LkDecStep S_prot o H0 H1 → LkHeapExt H H1 := fun H0 H1 _ _ hextH0 hst => by
    have hall : ∀ p oH, H p = some oH → ∃ o1, H1 p = some o1 ∧ o1.pay = oH.pay ∧
        o1.hdr.tag = oH.hdr.tag ∧ o1.hdr.other = oH.hdr.other ∧ o1.hdr.csSz = oH.hdr.csSz ∧
        o1.hdr.rc = lkRcStuckSt := fun p oH hp => by
      obtain ⟨o0, ho0, hpay0, ht0, ho0', hcs0⟩ := hextH0.1 p oH trivial hp
      have hsk0 := lkRcStuck_of_ext hextH0 hp ho0 (hStuck p oH trivial hp)
      exact ⟨o0, hst.2.2.2.2 p o0 ho0 hsk0, hpay0, ht0, ho0', hcs0, hsk0⟩
    refine ⟨fun p oH _ hp => let ⟨o1, h1, h2, h3, h4, h5, _⟩ := hall p oH hp
      ⟨o1, h1, h2, h3, h4, h5⟩,
      fun p oH o1 _ hp h1 _ => let ⟨o1', h1', _, _, _, _, hsk⟩ := hall p oH hp
        by rw [h1] at h1'; cases h1'; exact Or.inr hsk⟩
  -- 1. `LkLctxScopeExtH H' S head head'`
  have hHeadNotS : ¬ S head' := fun hSh' => by
    rcases hfpS.1 head' hSh' with h0 | hsc | ⟨oH, hoH⟩
    · exact (hwf' head' eoHead hH'head).1 h0
    · rw [(hwf' head' eoHead hH'head).2] at hsc; cases hsc
    · rw [hG.headFresh] at hoH; cases hoH
  have hScopeExt : LkLctxScopeExtH H' S head head' := by
    refine ⟨Or.inr hHeadNotS, fun S0 hs hS0 hhs _ => ?_⟩
    intro H0 hwf0 _ hext0
    have hextH0 := LkHeapExt.trans hG.ext hext0
    refine ⟨hHeadDropFromExt H0 _ hwf0 hext0 (hNotReachS H0 S0 hs hwf0 hextH0.1.to_on hS0 hhs),
      fun H1 _ _ hst => lkHandlesSafe_of_allStuck hStuck (hStepPresH H0 H1 _ _ hextH0 hst)
        fun x hx => hfpS.1 x (hhs x hx)⟩
  -- 2. `FreshOwnedH H H' S fv`
  have hFvNotS : ¬ S fv := fun hSfv => by
    rcases hfpS.1 fv hSfv with h0 | hsc | ⟨oH, hoH⟩
    · exact (hwf' fv eoFv hH'fv).1 h0
    · rw [(hwf' fv eoFv hH'fv).2] at hsc; cases hsc
    · rw [hG.fvFresh] at hoH; cases hoH
  have hFreshFv : FreshOwnedH H H' S fv := by
    refine ⟨hBorrow, hFvDropSafe H' S hwf' (LkHeapExt.refl H') hFvNotS,
      fun S0 hs1 hs2 _ hS0 hhs _ => ?_⟩
    refine lkHandlesSafe_prepend_stuck hStuck hG.ext
      (fun x hx => hfpS.1 x (hhs x (List.mem_append_left _ hx))) fun H1 hext1 => ?_
    intro H0 hwf0 _ hext0
    have hext'0 := LkHeapExt.trans hext1 hext0
    have hextH0 := LkHeapExt.trans hG.ext hext'0
    refine ⟨hFvDropSafe H0 _ hwf0 hext'0
        (hNotReachS H0 S0 hs2 hwf0 hextH0.1.to_on hS0
          (fun x hx => hhs x (List.mem_append_right _ hx))
          fv hG.fvFresh (let ⟨o0, ho0, _⟩ := hext'0.1 fv eoFv trivial hH'fv; ⟨o0, ho0⟩)),
      fun H2 _ _ hst => lkHandlesSafe_of_allStuck hStuck (hStepPresH H0 H2 _ _ hextH0 hst)
        fun x hx => hfpS.1 x (hhs x (List.mem_append_right _ hx))⟩
  -- 3. `LctxPushOwnedC H H' S head fv head'`
  have hPushOwned : LctxPushOwnedC H H' S head fv head' := by
    refine ⟨hG.ext, fun S0 hs1 hs2 hs3 _ hS0 hhs _ => ?_,
      Or.inr (Or.inr ⟨eoFv, hH'fv⟩), Or.inr (Or.inr ⟨eoHead, hH'head⟩)⟩
    have hhs1 : ∀ x ∈ hs1, S x := fun x hx =>
      hhs x (List.mem_append_left _ (List.mem_append_left _ hx))
    have hhs2 : ∀ x ∈ hs2, S x := fun x hx =>
      hhs x (List.mem_append_left _ (List.mem_append_right _ hx))
    have hhs3 : ∀ x ∈ hs3, S x := fun x hx => hhs x (List.mem_append_right _ hx)
    have hSplit1 : hs1 ++ fv :: hs2 ++ head' :: hs3 = hs1 ++ (fv :: (hs2 ++ head' :: hs3)) := by
      simp [List.append_assoc]
    rw [hSplit1]
    refine lkHandlesSafe_prepend_stuck hStuck hG.ext (fun x hx => hfpS.1 x (hhs1 x hx))
      fun H1 hext1 => ?_
    intro H0 hwf0 _ hext0
    have hext'0 := LkHeapExt.trans hext1 hext0
    have hextH0 := LkHeapExt.trans hG.ext hext'0
    -- Crucial 1: `fv` is NOT reachable from `S0 ∪ hs2 ∪ {head'} ∪ hs3`!
    obtain ⟨eoH0, hH0head, hpayH0, _, hothH0, _⟩ := hext'0.1 head' eoHead trivial hH'head
    obtain ⟨eoD0, hH0dp, hpayD0, _, hothD0, _⟩ := hext'0.1 dp eoDp trivial hH'dp
    obtain ⟨eoF0, hH0fid, hpayF0, _, hothF0, _⟩ := hext'0.1 fidp eoFid trivial hH'fid
    obtain ⟨eoFv0, hH0fv, hpayFv0, _, hothFv0, _⟩ := hext'0.1 fv eoFv trivial hH'fv
    have hEdgeCh : ∀ {p q : BitVec 64} {o0 : LkHeapObj}, H0 p = some o0 →
        TwoZoneEdge H0 LkPersistMap.empty p q → q ∈ o0.pay.children := by
      intro p q o0 ho0 he
      rcases he with ⟨_, objs, _, ⟨_, _, ⟨o1, ho1, _, _, hpay⟩ | ⟨_, hpp, _⟩⟩, hmem⟩ |
          ⟨elems, ⟨_, _, ⟨o1, _, ho1, _, hpay⟩ | ⟨_, _, _, hpp, _⟩⟩, hmem⟩
      · rw [ho0] at ho1; cases ho1; rw [hpay]; exact hmem
      · cases hpp
      · rw [ho0] at ho1; cases ho1; rw [hpay]; exact hmem
      · cases hpp
    let ClosedNoFv : BitVec 64 → Prop := fun p =>
      LkLiveObjAtH H p ∨ p = head' ∨ p = dp ∨ p = fidp ∨ (H ngPfx' = none ∧ p = ngPfx')
    have hClosedNoFv : ∀ p q, ClosedNoFv p → TwoZoneEdge H0 LkPersistMap.empty p q →
        ClosedNoFv q := by
      intro p q hp he
      rcases hp with (h0 | hsc | ⟨oH, hoH⟩) | rfl | rfl | rfl | ⟨hnpFr, rfl⟩
      · rcases he with ⟨_, _, _, ⟨hp0, _⟩, _⟩ | ⟨_, ⟨hp0, _⟩, _⟩ <;> exact False.elim (hp0 h0)
      · rcases he with ⟨_, _, _, ⟨_, hpns, _⟩, _⟩ | ⟨_, ⟨_, hpns, _⟩, _⟩ <;>
          (rw [hpns] at hsc; cases hsc)
      · obtain ⟨o0, ho0, hpay0, _⟩ := hextH0.1 p oH trivial hoH
        exact Or.inl (hndH p oH hoH q (hpay0 ▸ hEdgeCh ho0 he))
      · have hm := hEdgeCh hH0head he; rw [hpayH0, hHeadPay] at hm
        dsimp only [LkObjPayload.children] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hq | hq
        · rw [hq]; exact Or.inr (Or.inr (Or.inl rfl))
        · rw [hq]; exact Or.inl (hfpS.1 head hSh)
      · have hm := hEdgeCh hH0dp he; rw [hpayD0, hDpPay] at hm
        dsimp only [LkObjPayload.children] at hm; simp only [List.mem_cons] at hm
        rcases hm with hq | hq | hrest
        · rw [hq]; exact Or.inl (Or.inr (Or.inl hIdxSc))
        · rw [hq]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inl ((hDpRest q hrest).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr))
      · have hm := hEdgeCh hH0fid he; rw [hpayF0, hFidPay] at hm
        dsimp only [LkObjPayload.children] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hq | hq
        · rw [hq]; rcases hNgRel with hEq | ⟨hnpFr0, _⟩
          · rw [hEq]; exact Or.inl hNgLive
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hnpFr0, rfl⟩)))
        · rw [hq]; exact Or.inl (Or.inr (Or.inl hBoxK))
      · rcases hNgRel with hEq | ⟨_, _, _, _, _, onp, boxM, scM, hH'np, _, hnpPay, hBM⟩
        · rw [hEq] at hnpFr; rcases hNgLive with h0 | hsc | ⟨oH, hoH⟩
          · rcases he with ⟨_, _, _, ⟨hp0, _⟩, _⟩ | ⟨_, ⟨hp0, _⟩, _⟩ <;>
              exact False.elim (hp0 (hEq.trans h0))
          · rcases he with ⟨_, _, _, ⟨_, hpns, _⟩, _⟩ | ⟨_, ⟨_, hpns, _⟩, _⟩ <;>
              (rw [hEq] at hpns; rw [hpns] at hsc; cases hsc)
          · rw [hnpFr] at hoH; cases hoH
        · obtain ⟨onp0, hH0np, hpayNp0, _⟩ := hext'0.1 _ onp trivial hH'np
          have hm := hEdgeCh hH0np he; rw [hpayNp0, hnpPay] at hm
          dsimp only [LkObjPayload.children] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hq | hq
          · rw [hq]; exact Or.inl hNgLive
          · rw [hq]; exact Or.inl (Or.inr (Or.inl hBM))
    have hfvNotReach : ¬ HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ hs2 ++ head' :: hs3, p = x) fv := by
      intro hr
      have hAllC : ∀ p, HeapReach H0 (fun q => S0 q ∨ ∃ x ∈ hs2 ++ head' :: hs3, q = x) p →
          ClosedNoFv p := fun p hp => by
        induction hp with
        | root h =>
          rcases h with hS0p | ⟨x, hx, rfl⟩
          · exact Or.inl (hfpS.1 _ (hS0 _ hS0p))
          · simp only [List.mem_append, List.mem_cons] at hx
            rcases hx with hx2 | rfl | hx3
            · exact Or.inl (hfpS.1 _ (hhs2 _ hx2))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (hfpS.1 _ (hhs3 _ hx3))
        | step _ he ih => exact hClosedNoFv _ _ ih he
      rcases hAllC fv hr with (h0 | hsc | ⟨oH, hoH⟩) | h1 | h2 | h3 | ⟨hnpFr, h4⟩
      · exact (hwf0 fv eoFv0 hH0fv).1 h0
      · rw [(hwf0 fv eoFv0 hH0fv).2] at hsc; cases hsc
      · rw [hG.fvFresh] at hoH; cases hoH
      · exact hG.headNeFv h1.symm
      · exact hG.dpNeFv h2.symm
      · exact hG.fvNeFid h3
      · rcases hNgRel with hEq | ⟨_, _, _, hnpNeFv, _⟩
        · rw [hEq] at hnpFr h4; rcases hNgLive with h0 | hsc | ⟨oH, hoH⟩
          · exact (hwf0 fv eoFv0 hH0fv).1 (h4.trans h0)
          · have hns := (hwf0 fv eoFv0 hH0fv).2; rw [h4] at hns; rw [hns] at hsc; cases hsc
          · rw [hnpFr] at hoH; cases hoH
        · exact hnpNeFv h4.symm
    -- Crucial 2: `head'` is NOT reachable from `fv`!
    let ClosedFv : BitVec 64 → Prop := fun p =>
      LkLiveObjAtH H p ∨ p = fv ∨ p = fidp ∨ (H ngPfx' = none ∧ p = ngPfx')
    have hheadNotFromFv : ¬ HeapReach H0 (fun q => q = fv) head' := by
      intro hr
      have hAllF : ∀ p, HeapReach H0 (fun q => q = fv) p → ClosedFv p := fun p hp => by
        induction hp with
        | root h => subst h; exact Or.inr (Or.inl rfl)
        | step _ he ih =>
          rcases ih with (h0 | hsc | ⟨oH, hoH⟩) | h1 | h2 | ⟨hnpFr, h3⟩
          · rcases he with ⟨_, _, _, ⟨hp0, _⟩, _⟩ | ⟨_, ⟨hp0, _⟩, _⟩ <;> exact False.elim (hp0 h0)
          · rcases he with ⟨_, _, _, ⟨_, hpns, _⟩, _⟩ | ⟨_, ⟨_, hpns, _⟩, _⟩ <;>
              (rw [hpns] at hsc; cases hsc)
          · obtain ⟨o0, ho0, hpay0, _⟩ := hextH0.1 _ oH trivial hoH
            exact Or.inl (hndH _ oH hoH _ (hpay0 ▸ hEdgeCh ho0 he))
          · subst h1; have hm := hEdgeCh hH0fv he; rw [hpayFv0, hFvPay] at hm
            dsimp only [LkObjPayload.children] at hm; simp at hm; rw [hm]
            exact Or.inr (Or.inr (Or.inl rfl))
          · subst h2; have hm := hEdgeCh hH0fid he; rw [hpayF0, hFidPay] at hm
            dsimp only [LkObjPayload.children] at hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with hq | hq
            · rw [hq]; rcases hNgRel with hEq | ⟨hnpFr0, _⟩
              · rw [hEq]; exact Or.inl hNgLive
              · exact Or.inr (Or.inr (Or.inr ⟨hnpFr0, rfl⟩))
            · rw [hq]; exact Or.inl (Or.inr (Or.inl hBoxK))
          · subst h3
            rcases hNgRel with hEq | ⟨_, _, _, _, _, onp, boxM, scM, hH'np, _, hnpPay, hBM⟩
            · rw [hEq] at hnpFr; rcases hNgLive with h0 | hsc | ⟨oH, hoH⟩
              · rcases he with ⟨_, _, _, ⟨hp0, _⟩, _⟩ | ⟨_, ⟨hp0, _⟩, _⟩ <;>
                  exact False.elim (hp0 (hEq.trans h0))
              · rcases he with ⟨_, _, _, ⟨_, hpns, _⟩, _⟩ | ⟨_, ⟨_, hpns, _⟩, _⟩ <;>
                  (rw [hEq] at hpns; rw [hpns] at hsc; cases hsc)
              · rw [hnpFr] at hoH; cases hoH
            · obtain ⟨onp0, hH0np, hpayNp0, _⟩ := hext'0.1 _ onp trivial hH'np
              have hm := hEdgeCh hH0np he; rw [hpayNp0, hnpPay] at hm
              dsimp only [LkObjPayload.children] at hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with hq | hq
              · rw [hq]; exact Or.inl hNgLive
              · rw [hq]; exact Or.inl (Or.inr (Or.inl hBM))
      rcases hAllF head' hr with (h0 | hsc | ⟨oH, hoH⟩) | h1 | h2 | ⟨hnpFr, h3⟩
      · exact (hwf0 head' eoH0 hH0head).1 h0
      · rw [(hwf0 head' eoH0 hH0head).2] at hsc; cases hsc
      · rw [hG.headFresh] at hoH; cases hoH
      · exact hG.headNeFv h1
      · exact hG.headNeFid h2
      · rcases hNgRel with hEq | ⟨_, hnpNeHead, _⟩
        · rw [hEq] at hnpFr h3; rcases hNgLive with h0 | hsc | ⟨oH, hoH⟩
          · exact (hwf0 head' eoH0 hH0head).1 (h3.trans h0)
          · have hns := (hwf0 head' eoH0 hH0head).2; rw [h3] at hns; rw [hns] at hsc; cases hsc
          · rw [hnpFr] at hoH; cases hoH
        · exact hnpNeHead h3.symm
    refine ⟨hFvDropSafe H0 _ hwf0 hext'0 hfvNotReach, fun H2 _ _ hst2 => ?_⟩
    have hextH2 := hStepPresH H0 H2 _ _ hextH0 hst2
    have hH2head : H2 head' = some eoH0 := hst2.2.2.1 head' eoH0 hH0head hheadNotFromFv
    have hProtHead : HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ hs2 ++ head' :: hs3, p = x) head' :=
      TwoZoneReach.root (Or.inr ⟨head', by simp, rfl⟩)
    have hProtDp : HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ hs2 ++ head' :: hs3, p = x) dp :=
      heapReach_step_ctor_child hwf0 hProtHead hH0head (hpayH0.trans hHeadPay)
        (by rw [hothH0]; exact hHeadOth) (by simp)
    have hProtFid : HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ hs2 ++ head' :: hs3, p = x) fidp :=
      heapReach_step_ctor_child hwf0 hProtDp hH0dp (hpayD0.trans hDpPay)
        (by rw [hothD0]; exact hDpOth) (by simp)
    obtain ⟨eoD2, hH2dp, hpayD2, _, hothD2, _⟩ := hst2.1 dp eoD0 hProtDp hH0dp
    obtain ⟨eoF2, hH2fid, hpayF2, _, hothF2, _⟩ := hst2.1 fidp eoF0 hProtFid hH0fid
    refine lkHandlesSafe_prepend_stuck hStuck hextH2 (fun x hx => hfpS.1 x (hhs2 x hx))
      fun H3 hext3 => ?_
    intro H4 hwf4 _ hext4
    have hext24 := LkHeapExt.trans hext3 hext4
    have hextH4 := LkHeapExt.trans hextH2 hext24
    obtain ⟨eoH4, hH4head, hpayH4, _, hothH4, _⟩ := hext24.1 head' eoH0 trivial hH2head
    obtain ⟨eoD4, hH4dp, hpayD4, _, hothD4, _⟩ := hext24.1 dp eoD2 trivial hH2dp
    obtain ⟨eoF4, hH4fid, hpayF4, _, hothF4, _⟩ := hext24.1 fidp eoF2 trivial hH2fid
    have hH4headRc := hRcNonZero (hext24.2 head' eoH0 eoH4 0 hH2head hH4head
      (hext'0.2 head' eoHead eoH0 0 hH'head hH0head (Or.inl (by rw [hHeadRc1]; decide))))
    have hH4ngRel : ngPfx' = ngPfx ∨ (H ngPfx' = none ∧ ngPfx' ≠ head' ∧ ngPfx' ≠ dp ∧
        ngPfx' ≠ fidp ∧ ∃ onp4 boxM scM, H4 ngPfx' = some onp4 ∧ onp4.hdr.other.toNat = 2 ∧
          onp4.pay = .ctor [ngPfx, boxM] scM ∧ isTaggedScalar boxM = true) :=
      hNgRel.imp id fun ⟨h1, h2, h3, _, h5, onp, boxM, scM, hH'np, hnpOth, hnpPay, hBM⟩ => by
        obtain ⟨onp0, hH0np, hpayNp0, _, hothNp0, _⟩ := hext'0.1 ngPfx' onp trivial hH'np
        have hProtNp : HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ hs2 ++ head' :: hs3, p = x) ngPfx' :=
          heapReach_step_ctor_child hwf0 hProtFid hH0fid (hpayF0.trans hFidPay)
            (by rw [hothF0]; exact hFidOth) (by simp)
        obtain ⟨onp2, hH2np, hpayNp2, _, hothNp2, _⟩ := hst2.1 ngPfx' onp0 hProtNp hH0np
        obtain ⟨onp4, hH4np, hpayNp4, _, hothNp4, _⟩ := hext24.1 ngPfx' onp2 trivial hH2np
        exact ⟨h1, h2, h3, h5, onp4, boxM, scM, hH4np,
          by rw [hothNp4, hothNp2, hothNp0]; exact hnpOth,
          hpayNp4.trans (hpayNp2.trans (hpayNp0.trans hnpPay)), hBM⟩
    refine ⟨lkLctxPushGeom_headDropSafe hStuck hfpS hSh hG hNgLive hIdxSc hDpRest hBoxK hwf4
        (fun p o hp hsk => let ⟨o4, ho4, _⟩ := hextH4.1 p o trivial hp
          ⟨o4, ho4, lkRcStuck_of_ext hextH4 hp ho4 hsk⟩)
        (hNotReachS H4 S0 hs3 hwf4 hextH4.1.to_on hS0 hhs3)
        ⟨eoH4, hH4head, by rw [hothH4, hothH0]; exact hHeadOth,
          hpayH4.trans (hpayH0.trans hHeadPay), hH4headRc⟩
        ⟨eoD4, hH4dp, by rw [hothD4, hothD2, hothD0]; exact hDpOth,
          hpayD4.trans (hpayD2.trans (hpayD0.trans hDpPay))⟩
        ⟨eoF4, hH4fid, by rw [hothF4, hothF2, hothF0]; exact hFidOth,
          hpayF4.trans (hpayF2.trans (hpayF0.trans hFidPay))⟩
        hH4ngRel,
      fun H5 _ _ hst5 => lkHandlesSafe_of_allStuck hStuck (hStepPresH H4 H5 _ _ hextH4 hst5)
        fun x hx => hfpS.1 x (hhs3 x hx)⟩
  exact ⟨hBorrow, hScopeExt, hFreshFv, hPushOwned⟩

/-- **Bundled Target 1 + Wave-D `LkLctxScopeExtH` / `LctxPushOwnedC` / `FreshOwnedH` Corollary:**
On any `LkAllStuck H` heap, REAL `lk_lctx_mk_cdecl_fresh` returns exact `BorrowStepH`,
`LkLctxScopeExtH`, `FreshOwnedH`, AND `LctxPushOwnedC` bundled with `SfAlgLctxInvAt`! -/
theorem sfa_mkCdeclFresh_scopeExt_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng H R A F Δ lps k m}
    {S : BitVec 64 → Prop} {bnP dP : BitVec 64} {biW : BitVec 32} {nm : LkName} {dE : LkExpr}
    {bi : LkBinderInfo} {A' : VExpr} {uA : VLevel} {Q : Post [i64]} {X : XPost}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) (hst24 : cfg.base.st + 24#64 ≠ 0#64)
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H (R, A, F) Δ lps k m)
    (hStuck : LkAllStuck H) (hfpS : LiveFootprint H S)
    (hShead : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → S h)
    (hbn : LiveNameIn H bnP nm) (hd : LiveExprIn H dP dE) (hbi : biW = bi.toU8.setWidth 32)
    (hlc : lkExprLC dE)
    (hcoh : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ dE)
    (htr : TrExprS env lkenv lps Δ dE A') (hBu : InBound (uA.eval v))
    (hAT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx A' (.sort uA))
    (hQ : ∀ fv H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      (fv = 0#64 → ∃ ng', (ng' = ng ∨ ng' = (lkNgenNextPure ng).2) ∧
        SfAlgLctxInvAt cfg Ψ fvSt ng' H' (R, A, F) Δ lps k m') →
      (fv ≠ 0#64 → ∃ head head' dp idxp fidp idx,
        let fid := (lkNgenNextPure ng).1
        let fvSt' := fun id => if id = fid then some (.cdecl dE) else fvSt id
        BorrowStepH S H H' ∧ LkLctxScopeExtH H' S head head' ∧
        FreshOwnedH H H' S fv ∧ LctxPushOwnedC H H' S head fv head' ∧
        SfAlgLctxInvAt cfg Ψ fvSt' (lkNgenNextPure ng).2 H' (rcAdd1 R fv, A, F)
          (Δ.pushLam (some fid) A') lps k m' ∧
        LkTwoZoneCtor H' LkPersistMap.empty head' 0 [dp, head] (scalarToBytes i64 fid.hash) ∧
        LkTwoZoneCtor H' LkPersistMap.empty dp 0 [idxp, fidp, bnP, dP] [bi.toU8.toNat.toUInt8] ∧
        LiveNatIn H' idxp idx ∧ LiveNameIn H' fidp fid ∧ LiveNameIn H' bnP nm ∧
        LiveExprIn H' dP dE ∧ LiveExprIn H' fv (.fvar fid) ∧ vLCtxFreshFVar Δ fid ∧
        (∀ avoidP avoid, LiveExprIn H avoidP avoid → lkExprNoFVar fid avoid)) →
      Q (fv, ()) m') :
    lkLctxMkCdeclFreshExtSpec (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64,
      bnP, dP, biW, ()) m Q X := by
  have hndH := hm.to_noDangling
  refine sfa_mkCdeclFresh_ok hMeta hst24 hm hbn hd hbi hlc hcoh htr hBu hAT
    fun fv H' m' hle hOom hOk => hQ fv H' m' hle (fun h0 => (hOom h0).2) fun hfv0 => ?_
  obtain ⟨head, head', dp, idxp, fidp, ngPfx, idx, _, hmHead, _, hG, hNgPfx, hInv', hCH, hCD, hIdx,
    hFid, hBn', hD', hFv', hFr, hAvoid, _⟩ := hOk hfv0
  obtain ⟨hBor, hSc, hFrFv, hPush⟩ := lkLctxPushGeom_to_scopeExt_and_pushOwned hndH
    hInv'.to_heapWf hStuck hfpS (hShead head hmHead) hG (liveNameIn_liveObjAt_f hNgPfx)
  exact ⟨head, head', dp, idxp, fidp, idx, hBor, hSc, hFrFv, hPush, hInv', hCH, hCD, hIdx, hFid,
    hBn', hD', hFv', hFr, hAvoid⟩

/-- **Bundled Target 2 + Wave-D `LkLctxScopeExtH` / `LctxPushOwnedC` / `FreshOwnedH` Corollary:**
On any `LkAllStuck H` heap, REAL `lk_lctx_mk_ldecl_fresh` returns exact `BorrowStepH`,
`LkLctxScopeExtH`, `FreshOwnedH`, AND `LctxPushOwnedC` bundled with `SfAlgLctxInvAt`! -/
theorem sfa_mkLdeclFresh_scopeExt_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng H R A F Δ lps k m}
    {S : BitVec 64 → Prop} {lnP tyP valP : BitVec 64} {nm : LkName} {tyE valE : LkExpr}
    {ty' val' : VExpr} {uTy : VLevel} {Q : Post [i64]} {X : XPost}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) (hst24 : cfg.base.st + 24#64 ≠ 0#64)
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H (R, A, F) Δ lps k m)
    (hStuck : LkAllStuck H) (hfpS : LiveFootprint H S)
    (hShead : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → S h)
    (hln : LiveNameIn H lnP nm) (hty : LiveExprIn H tyP tyE) (hval : LiveExprIn H valP valE)
    (hlcT : lkExprLC tyE) (hlcV : lkExprLC valE)
    (hcohT : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ tyE)
    (hcohV : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ valE)
    (htrT : TrExprS env lkenv lps Δ tyE ty') (htrV : TrExprS env lkenv lps Δ valE val')
    (hBu : InBound (uTy.eval v))
    (hTyS : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort uTy))
    (hValT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx val' ty')
    (hQ : ∀ fv H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      (fv = 0#64 → ∃ ng', (ng' = ng ∨ ng' = (lkNgenNextPure ng).2) ∧
        SfAlgLctxInvAt cfg Ψ fvSt ng' H' (R, A, F) Δ lps k m') →
      (fv ≠ 0#64 → ∃ head head' dp idxp fidp idx,
        let fid := (lkNgenNextPure ng).1
        let fvSt' := fun id => if id = fid then some (.ldecl tyE valE) else fvSt id
        BorrowStepH S H H' ∧ LkLctxScopeExtH H' S head head' ∧
        FreshOwnedH H H' S fv ∧ LctxPushOwnedC H H' S head fv head' ∧
        SfAlgLctxInvAt cfg Ψ fvSt' (lkNgenNextPure ng).2 H' (rcAdd1 R fv, A, F)
          (Δ.pushLet (some fid) ty' val') lps k m' ∧
        LkTwoZoneCtor H' LkPersistMap.empty head' 0 [dp, head] (scalarToBytes i64 fid.hash) ∧
        LkTwoZoneCtor H' LkPersistMap.empty dp 1 [idxp, fidp, lnP, tyP, valP] [] ∧
        LiveNatIn H' idxp idx ∧ LiveNameIn H' fidp fid ∧ LiveNameIn H' lnP nm ∧
        LiveExprIn H' tyP tyE ∧ LiveExprIn H' valP valE ∧ LiveExprIn H' fv (.fvar fid) ∧
        vLCtxFreshFVar Δ fid ∧
        (∀ avoidP avoid, LiveExprIn H avoidP avoid → lkExprNoFVar fid avoid)) →
      Q (fv, ()) m') :
    lkLctxMkLdeclFreshExtSpec (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64,
      lnP, tyP, valP, ()) m Q X := by
  have hndH := hm.to_noDangling
  refine sfa_mkLdeclFresh_ok hMeta hst24 hm hln hty hval hlcT hlcV hcohT hcohV htrT htrV hBu
    hTyS hValT fun fv H' m' hle hOom hOk => hQ fv H' m' hle hOom fun hfv0 => ?_
  obtain ⟨head, head', dp, idxp, fidp, ngPfx, idx, _, hmHead, _, hG, hNgPfx, hInv', hCH, hCD, hIdx,
    hFid, hLn', hTy', hVal', hFv', hFr, hAvoid, _⟩ := hOk hfv0
  obtain ⟨hBor, hSc, hFrFv, hPush⟩ := lkLctxPushGeom_to_scopeExt_and_pushOwned hndH
    hInv'.to_heapWf hStuck hfpS (hShead head hmHead) hG (liveNameIn_liveObjAt_f hNgPfx)
  exact ⟨head, head', dp, idxp, fidp, idx, hBor, hSc, hFrFv, hPush, hInv', hCH, hCD, hIdx, hFid,
    hLn', hTy', hVal', hFv', hFr, hAvoid⟩

/-! ## 3. Candid Non-Stuck Shared Obstruction (`lkLctxScopeExtH_nonstuck_shared_obstruction`) -/

/-- **Candid Machine-Checked Obstruction (`lkLctxScopeExtH_nonstuck_shared_obstruction`):**
On a concrete 2-object non-stuck heap (`uname` at `0x1000#64` with `rc = 2#32`, pushed cons node
`head'` at `0x2000#64` with `rc = 1#32` referencing `0x1000#64`, `head = 1#64`,
`S := {1#64, 0x1000#64}`), `LkHandlesSafe H' S [1#64, 0x1000#64]` holds, yet raw `LkDecStep`-based
`LkLctxScopeExtH H' S 1#64 0x2000#64` is **PROVABLY FALSE**!

Reason: `LkDecStep` does not constrain post-step refcounts on non-stuck shared objects reachable
from an `rc = 1` root, so an adversarial `H''` lowering `0x1000.rc` from `2#32` to `1#32` satisfies
`LkDecStep` while refuting `LkHandlesSafe H'' S [0x1000#64]`. This justifies exact `LkRcInv`
(`sfa_mkCdeclFresh_ok`, `sfa_mkLdeclFresh_ok`) for arbitrary non-stuck refcounts and `LkAllStuck`
for exact `LkLctxScopeExtH` / `LctxPushOwnedC`! -/
theorem lkLctxScopeExtH_nonstuck_shared_obstruction :
    ∃ (H' : LkHeapMap) (S : BitVec 64 → Prop) (head head' : BitVec 64),
      LkHeapWf H' ∧ LkHeapNoDanglingH H' ∧ LiveFootprint H' S ∧ S head ∧
      LkHandlesSafe H' S [head, 0x1000#64] ∧
      ¬ LkLctxScopeExtH H' S head head' := by
  let oU : LkHeapObj := { hdr := { rc := 2#32, csSz := 16#16, other := 0#8, tag := 0#8 },
                          cap := 16, pay := .ctor [] [] }
  let oH : LkHeapObj := { hdr := { rc := 1#32, csSz := 24#16, other := 2#8, tag := 0#8 },
                          cap := 32, pay := .ctor [0x1000#64, 1#64] [] }
  let H' : LkHeapMap := (LkHeapMap.empty.insert 0x1000#64 oU).insert 0x2000#64 oH
  let S : BitVec 64 → Prop := fun p => p = 1#64 ∨ p = 0x1000#64
  have hU : H' 0x1000#64 = some oU := by simp [H', LkHeapMap.insert]
  have hH : H' 0x2000#64 = some oH := by simp [H', LkHeapMap.insert]
  have hwf' : LkHeapWf H' := by
    intro p o hp; dsimp only [H'] at hp
    by_cases h2 : p = 0x2000#64
    · subst h2; exact ⟨by decide, by decide⟩
    · simp only [LkHeapMap.insert, h2, ↓reduceIte] at hp
      by_cases h1 : p = 0x1000#64
      · subst h1; exact ⟨by decide, by decide⟩
      · simp [h1, LkHeapMap.empty] at hp
  have hnd' : LkHeapNoDanglingH H' := by
    intro p o hp c hc; dsimp only [H'] at hp
    by_cases h2 : p = 0x2000#64
    · subst h2; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      simp only [oH, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inr ⟨oU, hU⟩)
      · exact Or.inr (Or.inl (by decide))
    · simp only [LkHeapMap.insert, h2, ↓reduceIte] at hp
      by_cases h1 : p = 0x1000#64
      · subst h1; simp only [↓reduceIte, Option.some.injEq] at hp; subst hp
        simp [oU, LkObjPayload.children] at hc
      · simp [h1, LkHeapMap.empty] at hp
  have hfp' : LiveFootprint H' S := by
    refine ⟨fun p hp => ?_, fun p q hp he => ?_⟩
    · rcases hp with rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨oU, hU⟩)
    · rcases hp with rfl | rfl
      · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
          exact absurd hns (by decide)
      · rcases he with ⟨_, os, _, ⟨_, _, ⟨o1, ho1, _, _, hpay⟩ | ⟨_, hpp, _⟩⟩, hm⟩ |
            ⟨es, ⟨_, _, ⟨o1, _, ho1, _, hpay⟩ | ⟨_, _, _, hpp, _⟩⟩, hm⟩
        · rw [hU] at ho1; cases ho1; dsimp only [oU] at hpay
          injection hpay with hos _; subst hos; cases hm
        · cases hpp
        · rw [hU] at ho1; cases ho1; cases hpay
        · cases hpp
  have hSafe : LkHandlesSafe H' S [1#64, 0x1000#64] := by
    refine lkHandlesSafe_cons_scalar (Or.inr (by decide)) fun H0 _ _ hext0 => ?_
    obtain ⟨oU0, hU0, _⟩ := hext0.1 0x1000#64 oU trivial hU
    exact ⟨Or.inr (Or.inr (Or.inl ⟨oU0, hU0,
      hext0.2 0x1000#64 oU oU0 1 hU hU0 (Or.inl (by decide))⟩)), fun _ _ _ _ => trivial⟩
  refine ⟨H', S, 1#64, 0x2000#64, hwf', hnd', hfp', Or.inl rfl, hSafe, fun hExt => ?_⟩
  have hSafe2 := hExt.2 S [0x1000#64] (fun _ h => h)
    (fun x hx => by simp at hx; subst hx; exact Or.inr rfl) hSafe
  -- Adversarial `H''`: erase `0x2000` and decrement `0x1000.rc` from `2#32` to `1#32`!
  let oU1 : LkHeapObj := { oU with hdr := { oU.hdr with rc := 1#32 } }
  let H'' : LkHeapMap := LkHeapMap.empty.insert 0x1000#64 oU1
  have hU'' : H'' 0x1000#64 = some oU1 := by simp [H'', LkHeapMap.insert]
  have hwf'' : LkHeapWf H'' := fun p o hp => by
    by_cases h1 : p = 0x1000#64
    · subst h1; exact ⟨by decide, by decide⟩
    · simp [H'', LkHeapMap.insert, h1, LkHeapMap.empty] at hp
  have hnd'' : LkHeapNoDanglingH H'' := fun p o hp c hc => by
    by_cases h1 : p = 0x1000#64
    · subst h1; simp only [H'', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      simp [oU1, oU, LkObjPayload.children] at hc
    · simp [H'', LkHeapMap.insert, h1, LkHeapMap.empty] at hp
  have hReachU : HeapReach H' (fun q => q = 0x2000#64) 0x1000#64 :=
    heapReach_step_ctor_child hwf'
      (TwoZoneReach.root (R := fun q => q = 0x2000#64) rfl) hH rfl (by decide) (by simp)
  have hStep : LkDecStep (HeapReach H' (fun p => S p ∨ ∃ x ∈ [0x1000#64], p = x))
      0x2000#64 H' H'' := by
    refine ⟨fun p o0 hpR h0 => ?_, fun p o0 o1 h0 h1 => ?_, fun p o0 h0 hnr => ?_,
      fun objA hA hgt => ?_, fun p o0 h0 hsk => ?_⟩
    · have hAllS : ∀ q, HeapReach H' (fun r => S r ∨ ∃ x ∈ [0x1000#64], r = x) q → S q :=
        fun q hq => by
          induction hq with
          | root hr =>
            rcases hr with h | ⟨_, hx, rfl⟩
            · exact h
            · simp at hx; subst hx; exact Or.inr rfl
          | step _ he ih => exact hfp'.2 _ _ ih he
      rcases hAllS p hpR with rfl | rfl
      · exfalso; exact absurd (hwf' 1#64 o0 h0).2 (by decide)
      · rw [hU] at h0; cases h0; exact ⟨oU1, hU'', rfl, rfl, rfl, rfl⟩
    · by_cases h1p : p = 0x1000#64
      · subst h1p; rw [hU] at h0; cases h0; rw [hU''] at h1; cases h1; rfl
      · simp [H'', LkHeapMap.insert, h1p, LkHeapMap.empty] at h1
    · by_cases h2 : p = 0x2000#64
      · subst h2; exact absurd (TwoZoneReach.root (R := fun q => q = 0x2000#64) rfl) hnr
      · simp only [H', LkHeapMap.insert, h2, ↓reduceIte] at h0
        by_cases h1 : p = 0x1000#64
        · subst h1; exact absurd hReachU hnr
        · simp [h1, LkHeapMap.empty] at h0
    · rw [hH] at hA; cases hA
      rcases hgt with ⟨hlt, _⟩ | hsk <;> simp [oH, lkRcStuckSt] at *
    · by_cases h2 : p = 0x2000#64
      · subst h2; rw [hH] at h0; cases h0; simp [oH, lkRcStuckSt] at hsk
      · simp only [H', LkHeapMap.insert, h2, ↓reduceIte] at h0
        by_cases h1 : p = 0x1000#64
        · subst h1; simp only [↓reduceIte, Option.some.injEq] at h0; subst h0
          simp [oU, lkRcStuckSt] at hsk
        · simp [h1, LkHeapMap.empty] at h0
  have hDropU := ((hSafe2 H' hwf' hnd' (LkHeapExt.refl H')).2 H'' hwf'' hnd'' hStep
    H'' hwf'' hnd'' (LkHeapExt.refl H'')).1
  rcases hDropU with h0 | hsc | ⟨obj, ho, hgt⟩ | ⟨eo, steps, ho, _, hwl⟩
  · exact absurd h0 (by decide)
  · exact absurd hsc (by decide)
  · rw [hU''] at ho; cases ho
    rcases hgt with ⟨hlt, _⟩ | hsk <;> simp [oU1, oU, lkRcStuckSt] at *
  · rw [hU''] at ho; cases ho
    have hEnd : LkDecStep (HeapReach H'' (fun p => S p ∨ ∃ x ∈ ([] : List (BitVec 64)), p = x))
        0x1000#64 H'' (H''.erase 0x1000#64) := by
      cases steps with
      | zero => exact hwl.2.2
      | succ k =>
        rcases hwl with ⟨_, _, hst⟩ | ⟨_, _, _, hq, _⟩
        · exact hst
        · exact absurd (congrArg List.length hq) (by simp)
    obtain ⟨o3, ho3, _⟩ := hEnd.1 0x1000#64 oU1 (TwoZoneReach.root (Or.inl (Or.inr rfl))) hU''
    simp [LkHeapMap.erase] at ho3

end

#assert_std3 liveVLCtxChainWfCastB_to_chainAt_full
#assert_std3 sfa_validateFvars_ok
#assert_std3 sfa_validateFvars_wp
#assert_std3 sfa_validateFvars_u64Vec_ok
#assert_std3 LkAllStuckOn
#assert_std3 LkAllStuck
#assert_std3 lkLctxPushGeom_to_scopeExt_and_pushOwned
#assert_std3 sfa_mkCdeclFresh_scopeExt_ok
#assert_std3 sfa_mkLdeclFresh_scopeExt_ok
#assert_std3 lkLctxScopeExtH_nonstuck_shared_obstruction

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope
