/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuot
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesUnsync
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Lctx
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvMut
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndLast2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Non-Inductive `lk_env_add_decl` Paths on `v2HeapInv`
(`SingleFile/UnivV2LoopAlignPostLeavesNonInd`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Compiled `v2HeapInv` `lk_env_add_decl` Lifter (`v2EnvAddDeclNonIndSpec`,
   `v2AdPost_has_env_add_decl_v2`):**
   lifts real compiled `lk_env_add_decl` inside `foldFnEnv ro Ψ Γ0 lkAddDecl_fns` with 100%
   `v2HeapInv`-aligned specs (`lkDecExtCoreSpec`, `v2ExprCheckStructSpec`, `v2EnvAddConstSpec`,
   `v2EnvUpdateCleanSingleSpec`, `v2EnvEraseSpec`, `v2EnvAddQuotSpec`) and **ZERO**
   `lkDecodeModel.inv` / global `mpAlloc < 2^31` assumptions!
2. **Non-Inductive (`AX`, `DEFN` [safe + unsafe rollback], `THM`, `QUOT`) Aligned Preservation
   (`v2AdAlignRunMem`, `v2AdAlignTc4Safe`, `v2AddDeclNonInd_preserves_align`):**
   discharges `v2EnvAddDeclNonIndSpec Ψ_ad` for ALL `4` non-inductive supported declaration kinds
   over `LkTwoZoneExtInv + v2HeapInv + v2AlignEnvInv + v2AlignTcInv + LkMpzAllocClosedOn`,
   preserving ALL `5` invariants across every success, error, OOM, and rollback path!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesNonInd

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.Quot Env.QuotProofs Env.ProofsEnv Env.ProofsUpstreamBase Env.ProofsDecl
open Env.AddDecl Env.AddDeclProofs
open TypeChecker.EngineWpState hiding SpecMono lkCps lkCps_mono wp_call_m lkFieldGetSpec_mono
open Kernel KernelV2 Wp FullWpCanon FullWpL1Env FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (DecodeSt lkDecodeModel lkDecodeDenNz_mono_on)
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase
open UnivAddIndTotalSafeBase (lkDecodeTcStateData_preserve_on)
open UnivAddDeclIndWp (SfSupportedDecl)
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv UnivDeclStepTotalSafeAddDeclBase
open UnivTcCicEnvWpBase (liveCtor_sep liveStrIn_to_lkStringMemAt)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkDecExtCoreSpec_mono lkTwoZoneExt_to_liveHeapInv)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp heapReach_mono_root)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn lkMpzAllocClosedOn_mono)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_dec)
open UnivV2SimpleIndSafeSpecs (v2ExtFramedSplit v2EnvExtSplit v2EnvExtSplit_of_add
  v2EnvExtSplit_to_extFramed v2EnvAddConstSpec v2EnvEraseSpec v2EnvContainsSpec
  v2ExprCheckStructSpec v2TcCacheBufs)
open UnivV2CapstoneWireInd (v2_envContains_of_local)
open UnivV2CapstoneWireInd2Lctx (sfCanonΓL1_has_v2_expr_check_structural)
open UnivV2CapstoneWireInd2EnvMut (sfCanonΓL1_has_v2_env_erase)
open UnivV2CapstoneWireIndLast2 (v2_envAddConst_of_compiled)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv v2AlignEnvInv_mono v2AlignTcInv_preserve)
open UnivV2LoopAlignPostLeavesBase (v2EnvUpdateCleanSingleSpec
  sfCanonΓL1_has_v2_env_update_clean_single sfCanonΓL1_has_dec_extCore)
open UnivV2LoopAlignPostLeavesQuot (v2EnvAddQuotSpec v2EnvAddQuotSpec_mono
  sfCanonΓL1_has_v2_env_add_quot)
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignPostLeavesNonInd leaked arch imports: {arch.toList}"

/-! ## 1. `v2HeapInv`-Backed `lk_env_add_decl` Specs & Compiled Lifter -/

private theorem ni_guard4_split {rt env decl : BitVec 64} {P Q G : Prop}
    (h : if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then P else Q)
    (h1 : rt = 0#64 → P → G) (h2 : rt ≠ 0#64 → env = 0#64 → P → G)
    (h3 : rt ≠ 0#64 → env ≠ 0#64 → decl = 0#64 → P → G)
    (h4 : rt ≠ 0#64 → env ≠ 0#64 → decl ≠ 0#64 → decl &&& 1#64 ≠ 0#64 → P → G)
    (hok : rt ≠ 0#64 → env ≠ 0#64 → decl ≠ 0#64 → decl &&& 1#64 = 0#64 → Q → G) : G := by
  by_cases hr : rt = 0#64; · exact h1 hr (by rwa [ite_eq_left (Or.inl hr)] at h)
  by_cases he : env = 0#64; · exact h2 hr he (by rwa [ite_eq_left (Or.inr (.inl he))] at h)
  by_cases hd : decl = 0#64
  · exact h3 hr he hd (by rwa [ite_eq_left (Or.inr (.inr (.inl hd)))] at h)
  by_cases hs : isTaggedScalar decl = true
  · exact h4 hr he hd ((isTaggedScalar_iff_and1_ne decl).mp hs)
      (by rwa [ite_eq_left (Or.inr (.inr (.inr hs)))] at h)
  have hnot : ¬ (rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true) := by
    rintro (rfl | rfl | rfl | hs')
    · exact hr rfl
    · exact he rfl
    · exact hd rfl
    · exact hs hs'
  exact hok hr he hd ((isTaggedScalar_false_iff_and1_eq decl).mp (Bool.eq_false_iff.mpr hs))
    (by rwa [ite_eq_right hnot] at h)

local macro "ni_g4" h:ident : tactic =>
  `(tactic|
    (refine ni_guard4_split $h (fun hr hp => by subst hr; sym => fsteps)
       (fun h1 he hp => by subst he; sym => fsteps)
       (fun h1 h2 hd hp => by subst hd; sym => fsteps)
       (fun h1 h2 h3 hand hp => by sym => fsteps) ?_;
     clear $h; intro h1 h2 h3 h4 $h:ident))

local macro "ni_step" h:ident hm:term:max hs:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $h $hm $hs ?_; clear $hs; rintro _ _ $hs))

local macro "ni_try_void" hFn:ident hM:term:max h:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, _, ⟨⟩⟩ _ $h;
             cases ok_; · simp only [↓reduceIte] at $h:ident; sym => fsteps
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))

local macro "ni_try_val" hFn:ident hM:term:max h:ident v:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, $v, _, ⟨⟩⟩ _ $h;
             cases ok_; · simp only [↓reduceIte] at $h:ident; sym => fsteps
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))

private theorem ni_decExt_mono : SpecMono lkDecExtCoreSpec :=
  fun _ _ _ _ _ _ h hi => lkDecExtCoreSpec_mono h hi

private theorem ni_struct_mono : SpecMono v2ExprCheckStructSpec := by
  rintro ⟨rt, e, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, eE, F, h1, h2, h3, h4, h5, h6⟩ hi
  exact ⟨H, ext, R, eE, F, h1, h2, h3, h4, h5, fun rc m' hm' => hi _ _ (h6 rc m' hm')⟩

private theorem ni_addConst_mono : SpecMono v2EnvAddConstSpec := by
  rintro ⟨rt, pool, env, ci, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, ciV, ed, F, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10⟩ hi
  exact ⟨H, ext, R, ciV, ed, F, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    fun rc H' ext' ed' m' a b c d e f g h => hi _ _ (h10 rc H' ext' ed' m' a b c d e f g h)⟩

private theorem ni_updClean_mono : SpecMono v2EnvUpdateCleanSingleSpec := by
  rintro ⟨rt, pool, env, ci, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hrt, H, ext, rest, ed, ciV, F, h1, h2, h3, h4, h5⟩ hi
  exact ⟨hrt, H, ext, rest, ed, ciV, F, h1, h2, h3, h4,
    fun rc ed' m' a b c d => hi _ _ (h5 rc ed' m' a b c d)⟩

private theorem ni_erase_mono : SpecMono v2EnvEraseSpec := by
  rintro ⟨rt, pool, env, nm, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, R, nmV, ed, F, h1, h2, h3, h4, h5, h6, h7,
    h8⟩ hi
  exact ⟨H, ext, R, nmV, ed, F, h1, h2, h3, h4, h5, h6, h7,
    fun rc H' ed' m' a b c d e f g h => hi _ _ (h8 rc H' ed' m' a b c d e f g h)⟩

private theorem ni_chkDup_mono : SpecMono lkCheckDupUnivParamsSpec := by
  rintro ⟨_, l, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckDupUnivParamsSpec] at h ⊢
  by_cases h0 : l = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢; rcases h with ⟨xs, hxs, hq⟩; exact ⟨xs, hxs, hi _ _ hq⟩

private theorem ni_noMf_mono : SpecMono lkCheckNoMVarNoFVarSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckNoMVarNoFVarSpec] at h ⊢
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hb] at h ⊢; rcases h with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    by_cases ht2 : hdr.tag.setWidth 32 = 2#32
    · rw [ite_eq_left ht2] at hbr ⊢; exact hi _ _ hbr
    · rw [ite_eq_right ht2] at hbr ⊢
      by_cases hgt : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
      · rw [ite_eq_left hgt] at hbr ⊢; exact hi _ _ hbr
      · rw [ite_eq_right hgt] at hbr ⊢
        by_cases hlt : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
        · rw [ite_eq_left hlt] at hbr ⊢; exact hi _ _ hbr
        · rw [ite_eq_right hlt] at hbr ⊢; rcases hbr with ⟨d, Rd, hmD, hq⟩
          exact ⟨d, Rd, hmD, hi _ _ hq⟩

private theorem ni_noLb_mono : SpecMono lkCheckNoLooseBVarsSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckNoLooseBVarsSpec] at h ⊢
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hb] at h ⊢; rcases h with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    by_cases ht : hdr.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
    · rw [ite_eq_left ht] at hbr ⊢; exact hi _ _ hbr
    · rw [ite_eq_right ht] at hbr ⊢
      by_cases hlt : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
      · rw [ite_eq_left hlt] at hbr ⊢; exact hi _ _ hbr
      · rw [ite_eq_right hlt] at hbr ⊢; rcases hbr with ⟨d, Rd, hmD, hq⟩
        exact ⟨d, Rd, hmD, hi _ _ hq⟩

private theorem ni_okRc_mono : SpecMono lkExpectOkRcSpec := by
  rintro ⟨_, err, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkExpectOkRcSpec] at h ⊢
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right he] at h ⊢; exact hi _ _ h

public section

/-- `lkDecExtCoreSpec`-backed `callInd` contract for `lean__add_decl_tc_{check,ensure_sort}`. -/
@[expose] def v2TcExprCallSpec (Ψ : CodeSpecEnv) (off : BitVec 64) (fb : BitVec 32) :
    Spec [i64, i64, i64, i32, i64, i64] [.bool, i64, i32] :=
  fun (rt, ops, env, safety, e, a5, ()) m Q _ =>
    ∃ (fnPtr tcCtx : BitVec 64) (oldE : BitVec 32) (R1 : Mem 64 → Prop),
      (cell64 (ops + off) fnPtr ⋆ cell64 (ops + 40#64) tcCtx ⋆
       cell (t := i32) (ops + 48#64) oldE ⋆ R1) m ∧
      ∀ mw, (cell64 (ops + off) fnPtr ⋆ cell64 (ops + 40#64) tcCtx ⋆
          cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) mw →
        ∃ Q0 : Post [i64],
          Ψ fnPtr [i64, i64, i32, i64, i64, i64] [i64]
            (tcCtx, env, safety, e, a5, ops + 48#64, ()) mw Q0 (fun _ _ _ _ => False) ∧
          ∀ (raw : BitVec 64) (m1 : Mem 64), Q0 (raw, ()) m1 →
            ∃ (err : BitVec 32) (R2 : Mem 64 → Prop),
              (cell (t := i32) (ops + 48#64) err ⋆ R2) m1 ∧
              if err ≠ 0#32 ∨ raw = 0#64 then
                let outErr := if err ≠ 0#32 then err else fb
                if raw ≠ 0#64 then
                  lkCps lkDecExtCoreSpec (rt, raw, ())
                    (fun _ m2 => Q (false, 0#64, outErr, ()) m2) m1
                else Q (false, 0#64, outErr, ()) m1
              else Q (true, raw, 0#32, ()) m1

/-- `v2HeapInv`-backed `lean::check_constant_val` spec (`lkDecExtCoreSpec`,
`v2ExprCheckStructSpec`). -/
@[expose] def v2LeanCheckConstantValSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, cval, safety, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true then Q (false, 13#32, ()) m
    else if ops = 0#64 then Q (false, 13#32, ()) m
    else ∃ (chkFn esFn : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 ops chkFn ⋆ cell64 (ops + 8#64) esFn ⋆ R0) m ∧
      if chkFn = 0#64 ∨ esFn = 0#64 then Q (false, 13#32, ()) m
      else lkCps (lkFieldGetSpec 0) (cval, ()) (fun (nm, ()) =>
      lkCps (lkFieldGetSpec 1) (cval, ()) (fun (lps, ()) =>
      lkCps (lkFieldGetSpec 2) (cval, ()) (fun (ty, ()) =>
      lkCps lkCheckNameLocalSpec (pool, env, nm, ()) (fun (e1, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e1, ()) errQ
      (lkCps lkCheckDupUnivParamsSpec (pool, lps, ()) (fun (e2, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e2, ()) errQ
      (lkCps v2ExprCheckStructSpec (rt, ty, ()) (fun (e3s, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e3s, ()) errQ
      (lkCps lkCheckNoMVarNoFVarSpec (ty, ()) (fun (e3, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e3, ()) errQ
      (lkCps lkCheckNoLooseBVarsSpec (ty, ()) (fun (e4, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e4, ()) errQ
      (lkExpValCps (v2TcExprCallSpec Ψ 0#64 13#32) (rt, ops, env, safety, ty, lps, ()) errQ
        fun sortE =>
      lkExpValCps (v2TcExprCallSpec Ψ 8#64 7#32) (rt, ops, env, safety, sortE, ty, ())
        (fun e m' => lkCps lkDecExtCoreSpec (rt, sortE, ()) (fun _ m'' => Q (false, e, ()) m'') m')
        fun ens =>
          lkCps lkDecExtCoreSpec (rt, ens, ()) (fun _ =>
          lkCps lkDecExtCoreSpec (rt, sortE, ())
            (fun _ m'' => Q (true, 0#32, ()) m''))))))))))))))) m

/-- `v2HeapInv`-backed `lean::check_val_has_type` spec (`lkDecExtCoreSpec`,
`v2ExprCheckStructSpec`). -/
@[expose] def v2LeanCheckValHasTypeSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, env, cval, val, safety, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true then Q (false, 13#32, ()) m
    else if ops = 0#64 then Q (false, 13#32, ()) m
    else ∃ (chkFn deqFn : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 ops chkFn ⋆ cell64 (ops + 24#64) deqFn ⋆ R0) m ∧
      if chkFn = 0#64 ∨ deqFn = 0#64 then Q (false, 13#32, ()) m
      else lkCps v2ExprCheckStructSpec (rt, val, ()) (fun (e1s, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e1s, ()) errQ
      (lkCps lkCheckNoMVarNoFVarSpec (val, ()) (fun (e1, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e1, ()) errQ
      (lkCps lkCheckNoLooseBVarsSpec (val, ()) (fun (e2, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e2, ()) errQ
      (lkCps (lkFieldGetSpec 1) (cval, ()) (fun (lps, ()) =>
      lkCps (lkFieldGetSpec 2) (cval, ()) (fun (ty, ()) =>
      lkExpValCps (v2TcExprCallSpec Ψ 0#64 13#32) (rt, ops, env, safety, val, lps, ()) errQ
        fun valTy =>
      lkExpBoolCps (lkTcIsDefEqExtSpec Ψ) (rt, ops, env, safety, valTy, ty, ())
        (fun e m' => lkCps lkDecExtCoreSpec (rt, valTy, ()) (fun _ m'' => Q (false, e, ()) m'') m')
        fun deq =>
          lkCps lkDecExtCoreSpec (rt, valTy, ()) (fun _ m'' =>
            if deq = false then Q (false, 3#32, ()) m'' else Q (true, 0#32, ()) m''))))))))) m

/-- Top-level `v2HeapInv`-backed `lk_env_add_decl` spec for all supported non-inductive +
inductive dispatch paths (`0` `lkDecodeModel.inv`!). -/
@[expose] def v2EnvAddDeclNonIndSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  let S_store := lkEnvStoreConstSpec v2EnvAddConstSpec (fun _ _ _ _ => False)
    v2EnvUpdateCleanSingleSpec
  let S_cv := v2LeanCheckConstantValSpec Ψ
  let S_vt := v2LeanCheckValHasTypeSpec Ψ
  lkCWrapVoidSpec (lkLeanAddDeclExtSpec Ψ v2EnvAddQuotSpec
    (lkLeanAddAxiomGenSpec S_cv S_store)
    (lkLeanAddDefnGenSpec S_cv S_vt S_store v2EnvEraseSpec)
    (lkLeanAddThmGenSpec Ψ S_cv S_vt S_store)
    (fun _ _ _ _ => False)
    (fun _ _ _ _ => False))

end

private theorem v2TcExprCallSpec_mono (Ψ : CodeSpecEnv) (off : BitVec 64) (fb : BitVec 32) :
    SpecMono (v2TcExprCallSpec Ψ off fb) := by
  rintro ⟨rt, ops, env, saf, e, a5, ⟨⟩⟩ m Q1 Q2 _ _ ⟨fn, tc, oe, R1, hm1, hk1⟩ hi
  refine ⟨fn, tc, oe, R1, hm1, fun mw hmw => ?_⟩
  rcases hk1 mw hmw with ⟨Q0, hΨ, hcont⟩
  refine ⟨Q0, hΨ, fun raw m1 hq0 => ?_⟩
  rcases hcont raw m1 hq0 with ⟨err, R2, hm2, hbr⟩
  refine ⟨err, R2, hm2, ?_⟩
  by_cases hb : err ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr ⊢
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr] at hbr ⊢; exact lkCps_mono ni_decExt_mono hbr fun _ _ => hi _ _
    · rw [ite_eq_right hr] at hbr ⊢; exact hi _ _ hbr
  · rw [ite_eq_right hb] at hbr ⊢; exact hi _ _ hbr

private theorem ni_tc_check_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) :
    ∀ xs m Q X, v2TcExprCallSpec Ψ 0#64 13#32 xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_check.body xs m Q X := by
  dsimp [lean__add_decl_tc_check]; rintro ⟨rt, ops, env, safety, e, lps, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_tc_check_body
  rcases h with ⟨chkFn, tcCtx, oldE, R1, hm1, hk1⟩; rw [BitVec.add_zero] at hm1
  sym => fsteps; ftactic =>
  rename_i mw hmw
  rcases hk1 mw (by rw [BitVec.add_zero]; framecalc using hmw) with ⟨Q0, hΨ, hcont⟩
  refine wpRoInd_callInd hΨ ?_
  clear hk1 hm1 hmw R1 oldE; rintro ⟨raw, ⟨⟩⟩ m1 hq0
  rcases hcont raw m1 hq0 with ⟨err, R2, hm2, hbr⟩
  by_cases hb : err ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr; rcases hb with he | rfl
    · by_cases hr : raw ≠ 0#64
      · rw [ite_eq_left hr] at hbr; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec ni_decExt_mono hbr fun _ _ hq => by
            rw [ite_eq_left he] at hq; sym => fsteps
      rw [ite_eq_right hr] at hbr; have hr0 : raw = 0#64 := Classical.not_not.mp hr
      subst hr0; rw [ite_eq_left he] at hbr; sym => fsteps
    · rw [ite_eq_right (by simp : ¬ ((0#64 : BitVec 64) ≠ 0#64))] at hbr
      by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at hbr; sym => fsteps
      have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
      rw [ite_eq_right he] at hbr; sym => fsteps
  rw [ite_eq_right hb] at hbr
  have he0 : err = 0#32 := Classical.not_not.mp fun hx => hb (Or.inl hx)
  have hrne : raw ≠ 0#64 := fun hx => hb (Or.inr hx)
  subst he0; sym => fsteps

private theorem ni_tc_ensure_sort_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) :
    ∀ xs m Q X, v2TcExprCallSpec Ψ 8#64 7#32 xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_ensure_sort.body xs m Q X := by
  dsimp [lean__add_decl_tc_ensure_sort]; rintro ⟨rt, ops, env, safety, se, oe, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_tc_ensure_sort_body
  rcases h with ⟨esFn, tcCtx, oldE, R1, hm1, hk1⟩
  sym => fsteps; ftactic =>
  rename_i mw hmw
  rcases hk1 mw (by framecalc using hmw) with ⟨Q0, hΨ, hcont⟩
  refine wpRoInd_callInd hΨ ?_
  clear hk1 hm1 hmw R1 oldE; rintro ⟨raw, ⟨⟩⟩ m1 hq0
  rcases hcont raw m1 hq0 with ⟨err, R2, hm2, hbr⟩
  by_cases hb : err ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr; rcases hb with he | rfl
    · by_cases hr : raw ≠ 0#64
      · rw [ite_eq_left hr] at hbr; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec ni_decExt_mono hbr fun _ _ hq => by
            rw [ite_eq_left he] at hq; sym => fsteps
      rw [ite_eq_right hr] at hbr; have hr0 : raw = 0#64 := Classical.not_not.mp hr
      subst hr0; rw [ite_eq_left he] at hbr; sym => fsteps
    · rw [ite_eq_right (by simp : ¬ ((0#64 : BitVec 64) ≠ 0#64))] at hbr
      by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at hbr; sym => fsteps
      have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
      rw [ite_eq_right he] at hbr; sym => fsteps
  rw [ite_eq_right hb] at hbr
  have he0 : err = 0#32 := Classical.not_not.mp fun hx => hb (Or.inl hx)
  have hrne : raw ≠ 0#64 := fun hx => hb (Or.inr hx)
  subst he0; sym => fsteps

private theorem v2LeanCheckConstantValSpec_mono (Ψ : CodeSpecEnv) :
    SpecMono (v2LeanCheckConstantValSpec Ψ) := by
  rintro ⟨rt, pool, env, cval, saf, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [v2LeanCheckConstantValSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢
  by_cases ho : ops = 0#64
  · rw [ite_eq_left ho] at h ⊢; exact hi _ _ h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨cF, eF, R0, hm0, hbr⟩
  refine ⟨cF, eF, R0, hm0, ?_⟩
  by_cases hf : cF = 0#64 ∨ eF = 0#64
  · rw [ite_eq_left hf] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hf] at hbr ⊢
  exact lkCps_mono (lkFieldGetSpec_mono 0) hbr fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 2) h fun _ _ h =>
    lkCps_mono lkCheckNameLocalSpec_mono h fun _ _ h =>
    lkExpVoidCps_mono ni_okRc_mono h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono ni_chkDup_mono h fun _ _ h =>
    lkExpVoidCps_mono ni_okRc_mono h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono ni_struct_mono h fun _ _ h =>
    lkExpVoidCps_mono ni_okRc_mono h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono ni_noMf_mono h fun _ _ h =>
    lkExpVoidCps_mono ni_okRc_mono h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono ni_noLb_mono h fun _ _ h =>
    lkExpVoidCps_mono ni_okRc_mono h (fun _ _ => hi _ _) fun _ h =>
    lkExpValCps_mono (v2TcExprCallSpec_mono Ψ 0#64 13#32) h (fun _ _ => hi _ _) fun _ _ h =>
    lkExpValCps_mono (v2TcExprCallSpec_mono Ψ 8#64 7#32) h
      (fun _ _ h => lkCps_mono ni_decExt_mono h fun _ _ => hi _ _)
      fun _ _ h => lkCps_mono ni_decExt_mono h fun _ _ h =>
        lkCps_mono ni_decExt_mono h fun _ _ => hi _ _

private theorem ni_check_constant_val_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hChkNm : Γ.Has "lk_check_name" lkCheckNameLocalSpec)
    (hDup : Γ.Has "lk_check_dup_univ_params" lkCheckDupUnivParamsSpec)
    (hMv : Γ.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" v2ExprCheckStructSpec)
    (hLb : Γ.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec)
    (hOk : Γ.Has "lean__expect_ok_rc" lkExpectOkRcSpec)
    (hChk : Γ.Has "lean__add_decl_tc_check" (v2TcExprCallSpec Ψ 0#64 13#32))
    (hEs : Γ.Has "lean__add_decl_tc_ensure_sort" (v2TcExprCallSpec Ψ 8#64 7#32)) :
    ∀ xs m Q X, v2LeanCheckConstantValSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__check_constant_val.body xs m Q X := by
  dsimp [lean__check_constant_val]; rintro ⟨rt, pool, env, cval, safety, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__check_constant_val_body; dsimp only [v2LeanCheckConstantValSpec] at h
  ni_g4 h
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h; subst ho; sym => fsteps
  rw [ite_eq_right ho] at h; rcases h with ⟨chkFn, esFn, R0, hm0, hbr⟩
  by_cases hfn : chkFn = 0#64 ∨ esFn = 0#64
  · rw [ite_eq_left hfn] at hbr; rcases hfn with rfl | rfl
    · sym => fsteps
    · by_cases h1 : chkFn = 0#64; · subst h1; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hfn] at hbr
  have hcf : chkFn ≠ 0#64 := fun hx => hfn (Or.inl hx)
  have hef : esFn ≠ 0#64 := fun hx => hfn (Or.inr hx)
  sym => fsteps; ftactic =>
  clear hfn R0 hm0
  ni_step hNm (lkFieldGetSpec_mono 0) hbr; ni_step hLps (lkFieldGetSpec_mono 1) hbr
  ni_step hTy (lkFieldGetSpec_mono 2) hbr
  ni_step hChkNm lkCheckNameLocalSpec_mono hbr
  ni_try_void hOk ni_okRc_mono hbr; sym => fsteps; ftactic =>
  ni_step hDup ni_chkDup_mono hbr
  ni_try_void hOk ni_okRc_mono hbr; sym => fsteps; ftactic =>
  ni_step hStruct ni_struct_mono hbr; ni_try_void hOk ni_okRc_mono hbr; sym => fsteps; ftactic =>
  ni_step hMv ni_noMf_mono hbr
  ni_try_void hOk ni_okRc_mono hbr; sym => fsteps; ftactic =>
  ni_step hLb ni_noLb_mono hbr
  ni_try_void hOk ni_okRc_mono hbr; sym => fsteps; ftactic =>
  ni_try_val hChk (v2TcExprCallSpec_mono Ψ 0#64 13#32) hbr sortE; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hEs (v2TcExprCallSpec_mono Ψ 8#64 7#32) hbr ?_; clear hbr
  rintro ⟨ok2, ens, e2, ⟨⟩⟩ _ hbr; cases ok2
  · simp only [↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec ni_decExt_mono hbr fun _ _ _ => by sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
  ni_step hDec ni_decExt_mono hbr
  exact wpRoInd_call_m hDec ni_decExt_mono hbr fun _ _ _ => by sym => fsteps

private theorem v2LeanCheckValHasTypeSpec_mono (Ψ : CodeSpecEnv) :
    SpecMono (v2LeanCheckValHasTypeSpec Ψ) := by
  rintro ⟨rt, env, cval, val, saf, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [v2LeanCheckValHasTypeSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢
  by_cases ho : ops = 0#64
  · rw [ite_eq_left ho] at h ⊢; exact hi _ _ h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨cF, dF, R0, hm0, hbr⟩
  refine ⟨cF, dF, R0, hm0, ?_⟩
  by_cases hf : cF = 0#64 ∨ dF = 0#64
  · rw [ite_eq_left hf] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hf] at hbr ⊢
  exact lkCps_mono ni_struct_mono hbr fun _ _ h =>
    lkExpVoidCps_mono ni_okRc_mono h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono ni_noMf_mono h fun _ _ h =>
    lkExpVoidCps_mono ni_okRc_mono h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono ni_noLb_mono h fun _ _ h =>
    lkExpVoidCps_mono ni_okRc_mono h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 2) h fun _ _ h =>
    lkExpValCps_mono (v2TcExprCallSpec_mono Ψ 0#64 13#32) h (fun _ _ => hi _ _) fun _ _ h =>
    lkExpBoolCps_mono (lkTcIsDefEqExtSpec_mono Ψ) h
      (fun _ _ h => lkCps_mono ni_decExt_mono h fun _ _ => hi _ _)
      fun deq _ h => lkCps_mono ni_decExt_mono h fun _ _ h => by
        cases deq
        · simp only [↓reduceIte] at h ⊢; exact hi _ _ h
        · simp only [Bool.true_eq_false, ↓reduceIte] at h ⊢; exact hi _ _ h

private theorem ni_check_val_has_type_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hMv : Γ.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" v2ExprCheckStructSpec)
    (hLb : Γ.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec)
    (hOk : Γ.Has "lean__expect_ok_rc" lkExpectOkRcSpec)
    (hChk : Γ.Has "lean__add_decl_tc_check" (v2TcExprCallSpec Ψ 0#64 13#32))
    (hDeq : Γ.Has "lean__add_decl_tc_is_def_eq" (lkTcIsDefEqExtSpec Ψ)) :
    ∀ xs m Q X, v2LeanCheckValHasTypeSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__check_val_has_type.body xs m Q X := by
  dsimp [lean__check_val_has_type]; rintro ⟨rt, env, cval, val, safety, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__check_val_has_type_body; dsimp only [v2LeanCheckValHasTypeSpec] at h
  ni_g4 h
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h; subst ho; sym => fsteps
  rw [ite_eq_right ho] at h; rcases h with ⟨chkFn, deqFn, R0, hm0, hbr⟩
  by_cases hfn : chkFn = 0#64 ∨ deqFn = 0#64
  · rw [ite_eq_left hfn] at hbr; rcases hfn with rfl | rfl
    · sym => fsteps
    · by_cases h1 : chkFn = 0#64; · subst h1; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hfn] at hbr
  have hcf : chkFn ≠ 0#64 := fun hx => hfn (Or.inl hx)
  have hdf : deqFn ≠ 0#64 := fun hx => hfn (Or.inr hx)
  sym => fsteps; ftactic =>
  clear hfn R0 hm0
  ni_step hStruct ni_struct_mono hbr; ni_try_void hOk ni_okRc_mono hbr; sym => fsteps; ftactic =>
  ni_step hMv ni_noMf_mono hbr
  ni_try_void hOk ni_okRc_mono hbr; sym => fsteps; ftactic =>
  ni_step hLb ni_noLb_mono hbr
  ni_try_void hOk ni_okRc_mono hbr; sym => fsteps; ftactic =>
  ni_step hLps (lkFieldGetSpec_mono 1) hbr; ni_step hTy (lkFieldGetSpec_mono 2) hbr
  ni_try_val hChk (v2TcExprCallSpec_mono Ψ 0#64 13#32) hbr valTy; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hDeq (lkTcIsDefEqExtSpec_mono Ψ) hbr ?_; clear hbr
  rintro ⟨ok2, deq, e2, ⟨⟩⟩ _ hbr; cases ok2
  · simp only [↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec ni_decExt_mono hbr fun _ _ _ => by sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; cases deq
  · simp only [↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec ni_decExt_mono hbr fun _ _ _ => by sym => fsteps
  · simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec ni_decExt_mono hbr fun _ _ _ => by sym => fsteps

private theorem ni_extendFnEnv_self {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {S : Spec f.as f.rs} (hxf : S.XFree)
    (h : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wpRoInd ro Γ Ψ f.body xs m Q (fun _ _ _ _ => False)) :
    (extendFnEnv ro Ψ Γ f).Has f.name S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
  refine ⟨rfl, rfl, ?_⟩
  exact wpRoInd_mono (fun _ _ hq => hq) (fun _ _ _ _ h => False.elim h) _ _
    (h xs m Q (hxf xs m Q X (fun _ _ _ _ => False) hs))

private theorem ni_extendFnEnv_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {g : Sym} {as bs : List Ty} {S : Spec as bs} (hxb : EnvXFree Γ)
    (hg : Γ.Has g S) (hne : g ≠ f.name) : (extendFnEnv ro Ψ Γ f).Has g S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_right hne]
  exact hxb _ _ _ _ _ _ _ _ (hg xs m Q X hs)

private theorem ni_foldFnEnv_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    {g : Sym} {as bs : List Ty} {S : Spec as bs} (hxb : EnvXFree Γ)
    (hg : Γ.Has g S) (hnin : (fs.map Fn.name).contains g = false) :
    (foldFnEnv ro Ψ Γ fs).Has g S := by
  induction fs generalizing Γ with
  | nil =>
    intro xs m Q X hs
    exact hxb _ _ _ _ _ _ _ _ (hg xs m Q X hs)
  | cons f fs ih =>
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnin
    exact ih (extendFnEnv_xFree ro Ψ Γ f)
      (ni_extendFnEnv_prev hxb hg fun h => hnin.1 h) hnin.2

private theorem ni_specMono_xFree {as bs : List Ty} {S : Spec as bs} (hM : SpecMono S) :
    S.XFree := fun xs m Q X1 X2 h => hM xs m Q Q X1 X2 h fun _ _ hq => hq

private theorem ni_wp_to_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs : List Ty} {body : Func as bs} {xs : Tup Val as} {m : Mem 64}
    {Q : Post bs} (h : Func.wp Γ body xs m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro Γ Ψ body xs m Q (fun _ _ _ _ => False) :=
  func_wp_to_wpRoInd h

private def niAdDeclNames : List Sym := lkAddDecl_fns.map Fn.name

public section

/-- **Compiled `v2HeapInv` `lk_env_add_decl` Lifter (`v2AdPost_has_env_add_decl_v2`):**
for ANY exit-free base environment `Γ0` extending `sfCanonΓL1 lkSfRtLiveMod RoState.empty`, lifts
real compiled `lk_env_add_decl` (`v2EnvAddDeclNonIndSpec Ψ`) directly into
`foldFnEnv ro Ψ Γ0 lkAddDecl_fns` with 100% `v2HeapInv`-backed leaf specs (`0` `lkDecodeModel.inv`)!
-/
theorem v2AdPost_has_env_add_decl_v2 (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0) :
    (foldFnEnv ro Ψ Γ0 lkAddDecl_fns).Has "lk_env_add_decl" (v2EnvAddDeclNonIndSpec Ψ) := by
  have hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1Has : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S → Γ0.Has g S :=
    fun h xs m Q X hs => hL1 _ _ _ xs m Q X (h xs m Q X hs)
  have hFalseM : SpecMono (fun (_ : Tup Val [i64, i64, i64, i64, i32, i64]) (_ : Mem 64)
      (_ : Post [.bool, i32]) (_ : XPost) => False) := fun _ _ _ _ _ _ h _ => False.elim h
  have hStoreM : SpecMono (lkEnvStoreConstSpec v2EnvAddConstSpec (fun _ _ _ _ => False)
      v2EnvUpdateCleanSingleSpec) := by
    rintro ⟨rt, pool, env, ci, check, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkEnvStoreConstSpec] at h ⊢
    by_cases hc : check ≠ 0#32
    · rw [ite_eq_left hc] at h ⊢
      refine lkCps_mono ni_addConst_mono h fun ⟨rc, ⟨⟩⟩ m' hr => ?_
      by_cases hrc : rc ≠ 0#32
      · rw [ite_eq_left hrc] at hr ⊢; exact hi _ _ hr
      · rw [ite_eq_right hrc, ite_eq_left hc] at hr ⊢
        exact lkCps_mono ni_updClean_mono hr fun _ _ => hi _ _
    · rw [ite_eq_right hc] at h ⊢; exact False.elim h
  let S_store := lkEnvStoreConstSpec v2EnvAddConstSpec (fun _ _ _ _ => False)
    v2EnvUpdateCleanSingleSpec
  let S_cv := v2LeanCheckConstantValSpec Ψ
  let S_vt := v2LeanCheckValHasTypeSpec Ψ
  let S_ax := lkLeanAddAxiomGenSpec S_cv S_store
  let S_df := lkLeanAddDefnGenSpec S_cv S_vt S_store v2EnvEraseSpec
  let S_th := lkLeanAddThmGenSpec Ψ S_cv S_vt S_store
  let S_op : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] := fun _ _ _ _ => False
  let S_mu : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] := fun _ _ _ _ => False
  let S_ad := lkLeanAddDeclExtSpec Ψ v2EnvAddQuotSpec S_ax S_df S_th S_op S_mu
  have hCvM := v2LeanCheckConstantValSpec_mono Ψ
  have hVtM := v2LeanCheckValHasTypeSpec_mono Ψ
  have hAxM := lkLeanAddAxiomGenSpec_mono hCvM hStoreM
  have hDfM := lkLeanAddDefnGenSpec_mono hCvM hVtM hStoreM ni_erase_mono
  have hThM := lkLeanAddThmGenSpec_mono Ψ hCvM hVtM hStoreM
  have hAdM := lkLeanAddDeclExtSpec_mono Ψ v2EnvAddQuotSpec_mono hAxM hDfM hThM hFalseM hFalseM
  let pre21 : List Fn :=
    [lk_check_name, lk_check_dup_univ_params, lk_check_no_mvar_no_fvar, lk_check_no_loose_bvars,
     lk_name_list_eq, lk_env_rollback_mutual, lean__add_decl_tc_check,
     lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
     lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const,
     lean__check_constant_val, lean__check_val_has_type, lean__add_axiom, lean__add_defn,
     lean__add_thm, lean__add_opaque, lean__add_mutual, lean__add_decl]
  let skip7 : List Fn :=
    [lk_check_constant_val, lk_check_val_has_type, lk_env_add_axiom,
     lk_env_add_defn, lk_env_add_thm, lk_env_add_opaque, lk_env_add_mutual]
  have hSplit : lkAddDecl_fns = pre21 ++ skip7 ++ [lk_env_add_decl] := by t_kernel_rfl
  let L1Ok (G : Env) : Prop :=
    EnvXFree G ∧
    ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S →
      niAdDeclNames.contains g = false → G.Has g S
  have hL0 : L1Ok Γ0 := ⟨hxb, fun h _ => hL1Has h⟩
  have hStep : ∀ {G : Env} {f : Fn}, L1Ok G →
      niAdDeclNames.contains f.name = true → L1Ok (extendFnEnv ro Ψ G f) :=
    fun hG hf =>
      ⟨extendFnEnv_xFree ro Ψ _ _, fun h hnin =>
        ni_extendFnEnv_prev hG.1 (hG.2 h hnin) (fun heq => by rw [heq, hf] at hnin; cases hnin)⟩
  have hL : ∀ {G : Env} {g as bs} {S : Spec as bs}, L1Ok G →
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S →
      niAdDeclNames.contains g = false → G.Has g S := fun hG h hc => hG.2 h hc
  let Γ1 := extendFnEnv ro Ψ Γ0 lk_check_name
  have hL1' : L1Ok Γ1 := hStep hL0 (by decide)
  have hCn1 : Γ1.Has "lk_check_name" lkCheckNameLocalSpec :=
    ni_extendFnEnv_self (ni_specMono_xFree lkCheckNameLocalSpec_mono) fun xs m Q hs =>
      ni_wp_to_wpRoInd (lk_check_name_local_wp Γ0 (hL hL0
        (sfCanonΓL1_has_env_contains_local RoState.empty hndRt) (by decide)) xs m Q _ hs)
  let Γ2 := extendFnEnv ro Ψ Γ1 lk_check_dup_univ_params
  have hL2 : L1Ok Γ2 := hStep hL1' (by decide)
  have hDup2 : Γ2.Has "lk_check_dup_univ_params" lkCheckDupUnivParamsSpec :=
    ni_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      ni_wp_to_wpRoInd (lk_check_dup_univ_params_wp Γ1
        (hL hL1' (sfCanonΓL1_has_list_head RoState.empty hndRt) (by decide))
        (hL hL1' (sfCanonΓL1_has_list_tail RoState.empty hndRt) (by decide))
        (hL hL1' (UnivArenaDriverWpModeV.sfCanonΓL1_has_name_eq_ro RoState.empty hndRt)
          (by decide)) xs m Q _ hs)
  let Γ3 := extendFnEnv ro Ψ Γ2 lk_check_no_mvar_no_fvar
  have hL3 : L1Ok Γ3 := hStep hL2 (by decide)
  have hNoMf3 : Γ3.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec :=
    ni_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      ni_wp_to_wpRoInd (lk_check_no_mvar_no_fvar_wp Γ2
        (hL hL2 (sfCanonΓL1_has_expr_has_mvar RoState.empty hndRt) (by decide))
        (hL hL2 (sfCanonΓL1_has_expr_has_fvar RoState.empty hndRt) (by decide)) xs m Q _ hs)
  let Γ4 := extendFnEnv ro Ψ Γ3 lk_check_no_loose_bvars
  have hL4 : L1Ok Γ4 := hStep hL3 (by decide)
  have hNoLb4 : Γ4.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec :=
    ni_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      ni_wp_to_wpRoInd (lk_check_no_loose_bvars_wp Γ3
        (hL hL3 (sfCanonΓL1_has_expr_has_loose_bvars RoState.empty hndRt) (by decide)) xs m Q _ hs)
  let Γ5 := extendFnEnv ro Ψ Γ4 lk_name_list_eq
  have hL5 : L1Ok Γ5 := hStep hL4 (by decide)
  let Γ6 := extendFnEnv ro Ψ Γ5 lk_env_rollback_mutual
  have hL6 : L1Ok Γ6 := hStep hL5 (by decide)
  let Γ7 := extendFnEnv ro Ψ Γ6 lean__add_decl_tc_check
  have hL7 : L1Ok Γ7 := hStep hL6 (by decide)
  have hTcChk7 : Γ7.Has "lean__add_decl_tc_check" (v2TcExprCallSpec Ψ 0#64 13#32) :=
    ni_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      ni_tc_check_wp ro Γ6 Ψ
        (hL hL6 (sfCanonΓL1_has_dec_extCore RoState.empty) (by decide)) xs m Q _ hs
  let Γ8 := extendFnEnv ro Ψ Γ7 lean__add_decl_tc_ensure_sort
  have hL8 : L1Ok Γ8 := hStep hL7 (by decide)
  have hTcES8 : Γ8.Has "lean__add_decl_tc_ensure_sort" (v2TcExprCallSpec Ψ 8#64 7#32) :=
    ni_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      ni_tc_ensure_sort_wp ro Γ7 Ψ
        (hL hL7 (sfCanonΓL1_has_dec_extCore RoState.empty) (by decide)) xs m Q _ hs
  let Γ9 := extendFnEnv ro Ψ Γ8 lean__add_decl_tc_is_prop
  have hL9 : L1Ok Γ9 := hStep hL8 (by decide)
  have hTcIP9 : Γ9.Has "lean__add_decl_tc_is_prop" (lkTcIsPropExtSpec Ψ) :=
    ni_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_is_prop_ext_wp ro Γ8 Ψ xs m Q _ hs
  let Γ10 := extendFnEnv ro Ψ Γ9 lean__add_decl_tc_is_def_eq
  have hL10 : L1Ok Γ10 := hStep hL9 (by decide)
  have hTcDE10 : Γ10.Has "lean__add_decl_tc_is_def_eq" (lkTcIsDefEqExtSpec Ψ) :=
    ni_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_is_def_eq_ext_wp ro Γ9 Ψ xs m Q _ hs
  let Γ11 := extendFnEnv ro Ψ Γ10 lean__add_decl_tc_add_inductive
  have hL11 : L1Ok Γ11 := hStep hL10 (by decide)
  have hTcInd11 : Γ11.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveExtSpec Ψ) :=
    ni_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_add_inductive_ext_wp ro Γ10 Ψ xs m Q _ hs
  let Γ12 := extendFnEnv ro Ψ Γ11 lean__expect_ok_rc
  have hL12 : L1Ok Γ12 := hStep hL11 (by decide)
  have hOk12 : Γ12.Has "lean__expect_ok_rc" lkExpectOkRcSpec :=
    ni_extendFnEnv_self (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__expect_ok_rc_wp ro Γ11 Ψ xs m Q _ hs
  let Γ13 := extendFnEnv ro Ψ Γ12 lean__env_store_const
  have hL13 : L1Ok Γ13 := hStep hL12 (by decide)
  have hSto13 : Γ13.Has "lean__env_store_const" S_store :=
    ni_extendFnEnv_self (ni_specMono_xFree hStoreM) fun xs m Q hs =>
      lean__env_store_const_wp ro Γ12 Ψ
        v2EnvAddConstSpec (fun _ _ _ _ => False) v2EnvUpdateCleanSingleSpec
        ni_addConst_mono (fun _ _ _ _ _ _ h _ => False.elim h) ni_updClean_mono
        (hL hL12 (v2_envAddConst_of_compiled RoState.empty hndRt) (by decide))
        (fun _ _ _ _ h => False.elim h)
        (hL hL12 (sfCanonΓL1_has_v2_env_update_clean_single RoState.empty hndRt) (by decide))
        (hL hL12 (sfCanonΓL1_has_env_invalidate_clean RoState.empty hndRt) (by decide))
        (hL hL12 (sfCanonΓL1_has_quot_err_of_env_rc RoState.empty hndRt) (by decide)) xs m Q _ hs
  let Γ14 := extendFnEnv ro Ψ Γ13 lean__check_constant_val
  have hL14 : L1Ok Γ14 := hStep hL13 (by decide)
  have hCv14 : Γ14.Has "lean__check_constant_val" S_cv :=
    ni_extendFnEnv_self (ni_specMono_xFree hCvM) fun xs m Q hs =>
      ni_check_constant_val_wp ro Γ13 Ψ
        (hL hL13 (sfCanonΓL1_has_dec_extCore RoState.empty) (by decide))
        (hL hL13 (sfCanonΓL1_has_cval_name RoState.empty hndRt) (by decide))
        (hL hL13 (sfCanonΓL1_has_cval_lparams RoState.empty hndRt) (by decide))
        (hL hL13 (sfCanonΓL1_has_cval_type RoState.empty hndRt) (by decide))
        (ni_foldFnEnv_prev (fs := [lk_check_dup_univ_params, lk_check_no_mvar_no_fvar,
          lk_check_no_loose_bvars, lk_name_list_eq, lk_env_rollback_mutual,
          lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const]) hL1'.1 hCn1 (by decide))
        (ni_foldFnEnv_prev (fs := [lk_check_no_mvar_no_fvar, lk_check_no_loose_bvars,
          lk_name_list_eq, lk_env_rollback_mutual, lean__add_decl_tc_check,
          lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
          lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const])
          hL2.1 hDup2 (by decide))
        (ni_foldFnEnv_prev (fs := [lk_check_no_loose_bvars, lk_name_list_eq,
          lk_env_rollback_mutual, lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort,
          lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive,
          lean__expect_ok_rc, lean__env_store_const]) hL3.1 hNoMf3 (by decide))
        (hL hL13 (sfCanonΓL1_has_v2_expr_check_structural RoState.empty hndRt) (by decide))
        (ni_foldFnEnv_prev (fs := [lk_name_list_eq, lk_env_rollback_mutual,
          lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const]) hL4.1 hNoLb4 (by decide))
        (ni_extendFnEnv_prev hL12.1 hOk12 (by decide))
        (ni_foldFnEnv_prev (fs := [lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const]) hL7.1 hTcChk7 (by decide))
        (ni_foldFnEnv_prev (fs := [lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
          lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const])
          hL8.1 hTcES8 (by decide)) xs m Q _ hs
  let Γ15 := extendFnEnv ro Ψ Γ14 lean__check_val_has_type
  have hL15 : L1Ok Γ15 := hStep hL14 (by decide)
  have hVt15 : Γ15.Has "lean__check_val_has_type" S_vt :=
    ni_extendFnEnv_self (ni_specMono_xFree hVtM) fun xs m Q hs =>
      ni_check_val_has_type_wp ro Γ14 Ψ
        (hL hL14 (sfCanonΓL1_has_dec_extCore RoState.empty) (by decide))
        (hL hL14 (sfCanonΓL1_has_cval_lparams RoState.empty hndRt) (by decide))
        (hL hL14 (sfCanonΓL1_has_cval_type RoState.empty hndRt) (by decide))
        (ni_foldFnEnv_prev (fs := [lk_check_no_loose_bvars, lk_name_list_eq,
          lk_env_rollback_mutual, lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort,
          lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive,
          lean__expect_ok_rc, lean__env_store_const, lean__check_constant_val])
          hL3.1 hNoMf3 (by decide))
        (hL hL14 (sfCanonΓL1_has_v2_expr_check_structural RoState.empty hndRt) (by decide))
        (ni_foldFnEnv_prev (fs := [lk_name_list_eq, lk_env_rollback_mutual,
          lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const, lean__check_constant_val]) hL4.1 hNoLb4 (by decide))
        (ni_foldFnEnv_prev (fs := [lean__env_store_const, lean__check_constant_val])
          hL12.1 hOk12 (by decide))
        (ni_foldFnEnv_prev (fs := [lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
          lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const, lean__check_constant_val]) hL7.1 hTcChk7 (by decide))
        (ni_foldFnEnv_prev (fs := [lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
          lean__env_store_const, lean__check_constant_val]) hL10.1 hTcDE10 (by decide)) xs m Q _ hs
  let Γ16 := extendFnEnv ro Ψ Γ15 lean__add_axiom
  have hL16 : L1Ok Γ16 := hStep hL15 (by decide)
  have hSto15 : Γ15.Has "lean__env_store_const" S_store :=
    ni_foldFnEnv_prev (fs := [lean__check_constant_val, lean__check_val_has_type])
      hL13.1 hSto13 (by decide)
  have hCv15 : Γ15.Has "lean__check_constant_val" S_cv :=
    ni_extendFnEnv_prev hL14.1 hCv14 (by decide)
  have hAx16 : Γ16.Has "lean__add_axiom" S_ax :=
    ni_extendFnEnv_self (ni_specMono_xFree hAxM) fun xs m Q hs =>
      lean__add_axiom_gen_wp ro Γ15 Ψ hCvM hStoreM
        (hL hL15 (FullWpL1Env.sfCanonΓL1_has_ctor_get RoState.empty hndRt) (by decide))
        (hL hL15 (sfCanonΓL1_has_ax_val_is_unsafe RoState.empty hndRt) (by decide))
        (hL hL15 (sfCanonΓL1_has_decl_kind RoState.empty hndRt) (by decide))
        (hL hL15 (sfCanonΓL1_has_decl_val RoState.empty hndRt) (by decide))
        hSto15 hCv15 xs m Q _ hs
  let Γ17 := extendFnEnv ro Ψ Γ16 lean__add_defn
  have hL17 : L1Ok Γ17 := hStep hL16 (by decide)
  have hSto16 : Γ16.Has "lean__env_store_const" S_store :=
    ni_extendFnEnv_prev hL15.1 hSto15 (by decide)
  have hCv16 : Γ16.Has "lean__check_constant_val" S_cv :=
    ni_extendFnEnv_prev hL15.1 hCv15 (by decide)
  have hVt16 : Γ16.Has "lean__check_val_has_type" S_vt :=
    ni_extendFnEnv_prev hL15.1 hVt15 (by decide)
  have hDf17 : Γ17.Has "lean__add_defn" S_df :=
    ni_extendFnEnv_self (ni_specMono_xFree hDfM) fun xs m Q hs =>
      lean__add_defn_gen_wp ro Γ16 Ψ hCvM hVtM hStoreM ni_erase_mono
        (hL hL16 (FullWpL1Env.sfCanonΓL1_has_ctor_get RoState.empty hndRt) (by decide))
        (hL hL16 (sfCanonΓL1_has_cval_name RoState.empty hndRt) (by decide))
        (hL hL16 (sfCanonΓL1_has_defn_val_value RoState.empty hndRt) (by decide))
        (hL hL16 (sfCanonΓL1_has_defn_val_safety RoState.empty hndRt) (by decide))
        (hL hL16 (sfCanonΓL1_has_decl_kind RoState.empty hndRt) (by decide))
        (hL hL16 (sfCanonΓL1_has_decl_val RoState.empty hndRt) (by decide))
        hSto16
        (hL hL16 (sfCanonΓL1_has_v2_env_erase RoState.empty hndRt) (by decide))
        hCv16 hVt16 xs m Q _ hs
  let Γ18 := extendFnEnv ro Ψ Γ17 lean__add_thm
  have hL18 : L1Ok Γ18 := hStep hL17 (by decide)
  have hSto17 : Γ17.Has "lean__env_store_const" S_store :=
    ni_extendFnEnv_prev hL16.1 hSto16 (by decide)
  have hCv17 : Γ17.Has "lean__check_constant_val" S_cv :=
    ni_extendFnEnv_prev hL16.1 hCv16 (by decide)
  have hVt17 : Γ17.Has "lean__check_val_has_type" S_vt :=
    ni_extendFnEnv_prev hL16.1 hVt16 (by decide)
  have hTh18 : Γ18.Has "lean__add_thm" S_th :=
    ni_extendFnEnv_self (ni_specMono_xFree hThM) fun xs m Q hs =>
      lean__add_thm_gen_wp ro Γ17 Ψ hCvM hVtM hStoreM
        (hL hL17 (FullWpL1Env.sfCanonΓL1_has_ctor_get RoState.empty hndRt) (by decide))
        (hL hL17 (sfCanonΓL1_has_cval_type RoState.empty hndRt) (by decide))
        (hL hL17 (sfCanonΓL1_has_thm_val_value RoState.empty hndRt) (by decide))
        (hL hL17 (sfCanonΓL1_has_decl_kind RoState.empty hndRt) (by decide))
        (hL hL17 (sfCanonΓL1_has_decl_val RoState.empty hndRt) (by decide))
        hSto17
        (ni_foldFnEnv_prev (fs := [lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive,
          lean__expect_ok_rc, lean__env_store_const, lean__check_constant_val,
          lean__check_val_has_type, lean__add_axiom, lean__add_defn]) hL9.1 hTcIP9 (by decide))
        hCv17 hVt17 xs m Q _ hs
  let Γ19 := extendFnEnv ro Ψ Γ18 lean__add_opaque
  have hL19 : L1Ok Γ19 := hStep hL18 (by decide)
  let Γ20 := extendFnEnv ro Ψ Γ19 lean__add_mutual
  have hL20 : L1Ok Γ20 := hStep hL19 (by decide)
  let Γ21 := extendFnEnv ro Ψ Γ20 lean__add_decl
  have hAd21 : Γ21.Has "lean__add_decl" S_ad :=
    ni_extendFnEnv_self (ni_specMono_xFree hAdM) fun xs m Q hs =>
      lean__add_decl_ext_wp ro Γ20 Ψ v2EnvAddQuotSpec_mono hAxM hDfM hThM hFalseM hFalseM
        (hL hL20 (sfCanonΓL1_has_decl_kind RoState.empty hndRt) (by decide))
        (ni_foldFnEnv_prev (fs := [lean__env_store_const, lean__check_constant_val,
          lean__check_val_has_type, lean__add_axiom, lean__add_defn, lean__add_thm,
          lean__add_opaque, lean__add_mutual]) hL12.1 hOk12 (by decide))
        (hL hL20 (sfCanonΓL1_has_v2_env_add_quot RoState.empty hndRt) (by decide))
        (ni_foldFnEnv_prev (fs := [lean__add_defn, lean__add_thm, lean__add_opaque,
          lean__add_mutual]) hL16.1 hAx16 (by decide))
        (ni_foldFnEnv_prev (fs := [lean__add_thm, lean__add_opaque, lean__add_mutual])
          hL17.1 hDf17 (by decide))
        (ni_foldFnEnv_prev (fs := [lean__add_opaque, lean__add_mutual])
          hL18.1 hTh18 (by decide))
        (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
        (ni_foldFnEnv_prev (fs := [lean__expect_ok_rc, lean__env_store_const,
          lean__check_constant_val, lean__check_val_has_type, lean__add_axiom, lean__add_defn,
          lean__add_thm, lean__add_opaque, lean__add_mutual]) hL11.1 hTcInd11 (by decide))
        xs m Q _ hs
  let Γ28 := foldFnEnv ro Ψ Γ21 skip7
  have hAd28 : Γ28.Has "lean__add_decl" S_ad :=
    ni_foldFnEnv_prev (extendFnEnv_xFree ro Ψ Γ20 lean__add_decl) hAd21 (by decide)
  let Γ29 := extendFnEnv ro Ψ Γ28 lk_env_add_decl
  have hEnvAd29 : Γ29.Has "lk_env_add_decl" (v2EnvAddDeclNonIndSpec Ψ) :=
    ni_extendFnEnv_self (ni_specMono_xFree (fun xs m Q1 Q2 _ _ h hi =>
      lkCps_mono hAdM h fun ⟨ok, err, ⟨⟩⟩ m' hq => hi _ _ hq)) fun xs m Q hs =>
      lk_env_add_decl_wp ro Γ28 Ψ S_ad hAdM hAd28 xs m Q _
        (by unfold v2EnvAddDeclNonIndSpec at hs; exact hs)
  rw [hSplit, foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb]
  exact hEnvAd29

/-! ## 2. Aligned `v2HeapInv` Execution Invariant & Non-Inductive Preservation -/

/-- Aligned `v2HeapInv` execution invariant across `lk_env_add_decl` steps: carries `v2AlignEnvInv`,
`v2AlignTcInv`, `v2HeapInv`, `LkMpzAllocClosedOn H (rcSupp hBag)`, exact hook-memory framing
(`q ∈ mH` covering `blk`, `pins`, AND dynamic `mvTc` cache buffers!), and the `LkTwoZoneExtInv` +
`ed.mem` + `td.mem` + `Eq mH` + `ctx` + `ops` memory footprint. -/
@[expose] def v2AdAlignRunMem (rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
    (HookInv : DecodeSt → Bag → Mem 64 → Prop)
    (rest : Bag) (F_out : Mem 64 → Prop)
    (H : LkHeapMap) (ext : AllocMap) (ex hBag : Bag)
    (ed : LkDecodeEnvData) (td : LkDecodeTcStateData) (le errSlot : BitVec 32)
    (m : Mem 64) : Prop :=
  rt ≠ 0#64 ∧ ctxRaw ≠ 0#64 ∧ opsRaw ≠ 0#64 ∧ opsRaw + 48#64 ≠ 0#64 ∧
  v2AlignEnvInv (H, ext) envRaw ed ∧ v2AlignTcInv (H, ext) stRaw envRaw td ∧
  v2HeapInv H (bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest)))) ∧
  ∃ mH : Mem 64, HookInv (H, ext) hBag mH ∧
  (∀ q c, ext q = some c →
    q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
    v2TcCacheBufs td q = some c ∨ q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨
    (∀ mF, F_out mF → q ∈ mF)) ∧
  (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
   ed.mem (H, ext) envRaw ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
   lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
   lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) m

/-- Plain `Prop` `4`-callback indirect-call contract over `v2AdAlignRunMem` (universal over any
`rest` containing `needRoots`, ZERO new `structure`s!). -/
@[expose] def v2AdAlignTc4Safe (Ψ_ad : CodeSpecEnv)
    (rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
    (HookInv : DecodeSt → Bag → Mem 64 → Prop)
    (needRoots : Bag) (F_out : Mem 64 → Prop) : Prop :=
  (∀ (rest : Bag) (e lp : BitVec 64) (eV : LkExpr) (lpsV : List LkName)
      (safety le errSlot : BitVec 32) (H : LkHeapMap) (ext : AllocMap) (ex hBag : Bag)
      (ed : LkDecodeEnvData) (td : LkDecodeTcStateData) (m : Mem 64) (Q : Post [i64]),
    (∀ q, 0 < needRoots q → 0 < rest q) →
    LiveExprIn H e eV → HeapReach H (rcSupp rest) e →
    LiveLpsIn H lp lpsV → HeapReach H (rcSupp rest) lp →
    v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      rest F_out H ext ex hBag ed td le errSlot m →
    (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
        (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (le' errOut : BitVec 32) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      (r ≠ 0#64 → ∃ rV : LkExpr, LiveExprIn H' r rV) →
      v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out
        H' ext' ex' hBag' ed' td' le' errOut m' → Q (r, ()) m') →
    Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
  (∀ (rest : Bag) (se oe : BitVec 64) (seV : LkExpr) (safety le errSlot : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (ex hBag : Bag) (ed : LkDecodeEnvData)
      (td : LkDecodeTcStateData) (m : Mem 64) (Q : Post [i64]),
    (∀ q, 0 < needRoots q → 0 < rest q) →
    LiveExprIn H se seV → HeapReach H (rcSupp rest) se →
    (oe = 0#64 ∨ (∃ oeV : LkExpr, LiveExprIn H oe oeV) ∧ HeapReach H (rcSupp rest) oe) →
    v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      rest F_out H ext ex hBag ed td le errSlot m →
    (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
        (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (le' errOut : BitVec 32) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      (r ≠ 0#64 → ∃ uV : LkLevel, LiveExprIn H' r (.sort uV)) →
      v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out
        H' ext' ex' hBag' ed' td' le' errOut m' → Q (r, ()) m') →
    Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
  (∀ (rest : Bag) (ty : BitVec 64) (tyV : LkExpr) (safety le errSlot : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (ex hBag : Bag) (ed : LkDecodeEnvData)
      (td : LkDecodeTcStateData) (m : Mem 64) (Q : Post [i32]),
    (∀ q, 0 < needRoots q → 0 < rest q) →
    LiveExprIn H ty tyV → HeapReach H (rcSupp rest) ty →
    v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      rest F_out H ext ex hBag ed td le errSlot m →
    (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
        (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (le' errOut : BitVec 32) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' le' errOut m' → Q (res, ()) m') →
    Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
      (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
  (∀ (rest : Bag) (t s : BitVec 64) (tV sV : LkExpr) (safety le errSlot : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (ex hBag : Bag) (ed : LkDecodeEnvData)
      (td : LkDecodeTcStateData) (m : Mem 64) (Q : Post [i32]),
    (∀ q, 0 < needRoots q → 0 < rest q) →
    LiveExprIn H t tV → HeapReach H (rcSupp rest) t →
    LiveExprIn H s sV → HeapReach H (rcSupp rest) s →
    v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      rest F_out H ext ex hBag ed td le errSlot m →
    (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
        (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (le' errOut : BitVec 32) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' le' errOut m' → Q (res, ()) m') →
    Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False))

end

private theorem ni_reach_child {H : LkHeapMap} {S : BitVec 64 → Prop} {p c : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hp : HeapReach H S p) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) (hm : c ∈ objs) :
    HeapReach H S c :=
  TwoZoneReach.step hp (Or.inl ⟨tag, objs, sc, hc, hm⟩)

private theorem ni_liveExpr_ctor_data {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) :
    ∃ (tag : Nat) (objs : List (BitVec 64)) (tail : List UInt8),
      tag ≤ 11 ∧ objs.length ≤ 4 ∧ tail.length ≤ 1 ∧
      LkTwoZoneCtor H LkPersistMap.empty p tag objs (scalarToBytes i64 e.data ++ tail) := by
  cases e with
  | bvar _ =>
    rcases h with ⟨a, hc, _⟩; exact ⟨0, [a], [], by decide, by simp, by decide, by simpa using hc⟩
  | fvar _ =>
    rcases h with ⟨a, hc, _⟩; exact ⟨1, [a], [], by decide, by simp, by decide, by simpa using hc⟩
  | mvar _ =>
    rcases h with ⟨a, hc, _⟩; exact ⟨2, [a], [], by decide, by simp, by decide, by simpa using hc⟩
  | sort _ =>
    rcases h with ⟨a, hc, _⟩; exact ⟨3, [a], [], by decide, by simp, by decide, by simpa using hc⟩
  | const _ _ =>
    rcases h with ⟨a, b, hc, _⟩
    exact ⟨4, [a, b], [], by decide, by simp, by decide, by simpa using hc⟩
  | app _ _ =>
    rcases h with ⟨a, b, hc, _⟩
    exact ⟨5, [a, b], [], by decide, by simp, by decide, by simpa using hc⟩
  | lam _ _ _ bi =>
    rcases h with ⟨a, b, c, hc, _⟩
    exact ⟨6, [a, b, c], [bi.toU8.toNat.toUInt8], by decide, by simp, by simp, hc⟩
  | forallE _ _ _ bi =>
    rcases h with ⟨a, b, c, hc, _⟩
    exact ⟨7, [a, b, c], [bi.toU8.toNat.toUInt8], by decide, by simp, by simp, hc⟩
  | letE _ _ _ _ nd =>
    rcases h with ⟨a, b, c, d, hc, _⟩
    exact ⟨8, [a, b, c, d], [if nd then 1 else 0], by decide, by simp, by simp, hc⟩
  | lit _ =>
    rcases h with ⟨a, hc, _⟩; exact ⟨9, [a], [], by decide, by simp, by decide, by simpa using hc⟩
  | mdata _ _ =>
    rcases h with ⟨a, b, hc, _⟩
    exact ⟨10, [a, b], [], by decide, by simp, by decide, by simpa using hc⟩
  | proj _ _ _ =>
    rcases h with ⟨a, b, c, hc, _⟩
    exact ⟨11, [a, b, c], [], by decide, by simp, by decide, by simpa using hc⟩

private theorem ni_liveHeap_expr_hdr_data {rt e : BitVec 64} {H : LkHeapMap} {eV : LkExpr}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eV) :
    e ≠ 0#64 ∧ isTaggedScalar e = false ∧
    ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop),
      hdr.tag.toNat ≤ 11 ∧ 16 + hdr.other.toNat * 8 ≤ hdr.csSz.toNat ∧
      (LeanObjHdr.bytesRep.atPtr e hdr ⋆
        cell64 (e + 8#64 + (hdr.other.setWidth 64 <<< 3)) eV.data ⋆ F) m := by
  obtain ⟨tag, objs, tail, htagLe, hlenLe, htailLe, hC⟩ := ni_liveExpr_ctor_data he
  rcases hC with ⟨heNe, heNs, ⟨o, ho, htagEq, hothEq, hpay⟩ | ⟨_, hp0, _⟩⟩
  · have hcsWf : LkObjCsSzWf o := by
      rcases hinv with ⟨_, hsep⟩
      obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
      exact (hwf e o ho).2.2.2.2.2.2.1
    have hcs1 := (hcsWf objs (scalarToBytes i64 eV.data ++ tail) hpay).1
    obtain ⟨_, hmC⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hmC; rw [hpay] at hmC; dsimp only [LkObjPayload.atPtr] at hmC
    have h8 : (scalarToBytes i64 eV.data).length = 8 := by
      unfold scalarToBytes; rw [Int.toBytes_length]; rfl
    have hCellEq : bytes (e + BitVec.ofNat 64 (8 + objs.length * 8))
        (scalarToBytes i64 eV.data ++ tail) =
        (cell64 (e + BitVec.ofNat 64 (8 + objs.length * 8)) eV.data ⋆
          bytes (e + BitVec.ofNat 64 (8 + objs.length * 8) + 8#64) tail) :=
      bytes_append_split (e + BitVec.ofNat 64 (8 + objs.length * 8))
        (scalarToBytes i64 eV.data) tail 8 h8 (by rw [List.length_append, h8]; omega)
    have haddr : e + BitVec.ofNat 64 (8 + objs.length * 8) =
        e + 8#64 + (o.hdr.other.setWidth 64 <<< 3) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      have hlt8 : o.hdr.other.toNat < 256 := o.hdr.other.isLt
      wnf; omega
    rw [hCellEq, haddr] at hmC
    rw [List.length_append, h8] at hcs1
    exact ⟨heNe, heNs, o.hdr, _, by omega, by omega, by fperm hmC⟩
  · cases hp0

private theorem ni_checkNoMf {rt e : BitVec 64} {H : LkHeapMap} {eV : LkExpr} {m : Mem 64}
    {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eV)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    lkCheckNoMVarNoFVarSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨heNe, heNs, hdr, F, htagLe, hcs, hF⟩ := ni_liveHeap_expr_hdr_data hinv he
  dsimp only [lkCheckNoMVarNoFVarSpec]
  rw [ite_eq_right (not_or.mpr ⟨heNe, by rw [heNs]; decide⟩)]
  refine ⟨hdr, _, by fperm hF, ?_⟩
  by_cases ht2 : hdr.tag.setWidth 32 = 2#32
  · rw [ite_eq_left ht2]; exact hQ _
  rw [ite_eq_right ht2]
  have hng : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_setWidth,
      show (11#32 : BitVec 32).toNat = 11 from rfl]
    have hlt8 : hdr.tag.toNat < 256 := hdr.tag.isLt
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [hng]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right (by omega : ¬ (hdr.csSz.toNat < 16 + hdr.other.toNat * 8))]
  exact ⟨eV.data, _, by fperm hF, hQ _⟩

private theorem ni_checkNoLb {rt e : BitVec 64} {H : LkHeapMap} {eV : LkExpr} {m : Mem 64}
    {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eV)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    lkCheckNoLooseBVarsSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨heNe, heNs, hdr, F, _, hcs, hF⟩ := ni_liveHeap_expr_hdr_data hinv he
  dsimp only [lkCheckNoLooseBVarsSpec]
  rw [ite_eq_right (not_or.mpr ⟨heNe, by rw [heNs]; decide⟩)]
  refine ⟨hdr, _, by fperm hF, ?_⟩
  by_cases ht0 :
      hdr.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left ht0]; exact hQ _
  rw [ite_eq_right ht0]
  rw [ite_eq_right (by omega : ¬ (hdr.csSz.toNat < 16 + hdr.other.toNat * 8))]
  exact ⟨eV.data, _, by fperm hF, hQ _⟩

private theorem ni_liveCtor_objTag {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (htag : tag < 256) (hQ : Q (BitVec.ofNat 32 tag, ()) m) :
    lkObjTagSpec (p, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hdr, R0, htg, _, _, hmC⟩ := liveCtor_sep hinv hc
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hc.2.1]; decide)]
  refine ⟨hdr, _, by fperm hmC, ?_⟩
  have hEq : hdr.tag.setWidth 32 = BitVec.ofNat 32 tag := by
    apply BitVec.eq_of_toNat_eq; wnf; omega
  rwa [hEq]

private theorem ni_liveCtor_fieldCell {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (i : Nat) (hi : i < objs.length) :
    ∃ R : Mem 64 → Prop, (cell64 (p + BitVec.ofNat 64 (8 + i * 8)) (objs[i]'hi) ⋆ R) m := by
  obtain ⟨hdr, R0, _, _, hfit, hmC⟩ := liveCtor_sep hinv hc
  have hcell := univ_array64_cell_at hi (by omega)
    (R := LeanObjHdr.bytesRep.atPtr p hdr ⋆ bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
      R0) (m := m) (by fperm hmC)
  have haddr : p + BitVec.ofNat 64 (8 + i * 8) = p + 8#64 + BitVec.ofNat 64 (i * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
  exact ⟨_, by rwa [haddr]⟩

private theorem ni_liveCtor_fieldGet {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i64]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (i : Nat) (hi : i < objs.length) (hQ : Q (objs[i]'hi, ()) m) :
    lkFieldGetSpec i (p, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨R, hcell⟩ := ni_liveCtor_fieldCell hinv hc i hi
  exact ⟨objs[i]'hi, R, hcell, hQ⟩

private theorem ni_liveCtor_ctorGet0 {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {a : BitVec 64} {tl : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i64]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag (a :: tl) sc)
    (hQ : Q (a, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨R0, hm0⟩ := ni_liveCtor_fieldCell hinv hc 0 (by simp)
  have hEq : p + BitVec.ofNat 64 (8 + 0 * 8) =
      p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) := by
    rw [BitVec.add_assoc]; rfl
  exact ⟨a, R0, hEq ▸ hm0, hQ⟩

private theorem ni_liveCtor_scalarU8 {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {b0 : UInt8} {tl : List UInt8} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs (b0 :: tl))
    (hQ : Q (b0.toBitVec.setWidth 32, ()) m) :
    lkScalarU8GetSpec (objs.length * 8) (p, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hdr, R0, _, _, hfit, hmC⟩ := liveCtor_sep hinv hc
  have hB : bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) (b0 :: tl) =
      (cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8)) b0.toBitVec ⋆
        bytes (p + BitVec.ofNat 64 (8 + objs.length * 8) + 1#64) tl) := by
    have hsp := bytes_append_split (p + BitVec.ofNat 64 (8 + objs.length * 8)) [b0] tl 1 rfl
      (by simp only [List.cons_append, List.nil_append]; omega)
    rw [show ([b0] : List UInt8) ++ tl = b0 :: tl from rfl] at hsp
    rw [hsp]; congr 1
    rw [FC.cell_i8_eq_bytes, ← Int.toBytes_emod, Int.take, BitVec.toInt_emod_two_pow]
    exact congrArg (bytes _) (toBytes_u8 b0).symm
  rw [hB] at hmC
  exact ⟨b0.toBitVec, _, by fperm hmC, hQ⟩

private theorem ni_array64_upCell64_at :
    ∀ (base : BitVec 64) (ls : List (BitVec 64)) (F : Mem 64 → Prop) (m : Mem 64),
      (array64 base ls ⋆ F) m → ∀ i (hi : i < ls.length),
        Env.ProofsUpstreamBase.UpCell64 m (base + BitVec.ofNat 64 (i * 8)) (ls[i]'hi)
  | _, [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | base, x :: xs, F, m, hm, 0, _ => by
    rw [array64_cons] at hm
    have h0 : base + BitVec.ofNat 64 (0 * 8) = base := by simp
    rw [h0]; exact ⟨_, by fperm hm⟩
  | base, x :: xs, F, m, hm, i + 1, hi => by
    rw [array64_cons] at hm
    have ih := ni_array64_upCell64_at (base + 8#64) xs (cell64 base x ⋆ F) m (by fperm hm) i
      (Nat.lt_of_succ_lt_succ hi)
    have hEq : base + BitVec.ofNat 64 ((i + 1) * 8) = base + 8#64 + BitVec.ofNat 64 (i * 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
    rw [hEq]; exact ih

private theorem ni_liveNat_to_upNatAt {rt p : BitVec 64} {H : LkHeapMap} {R_bag : Bag}
    {m : Mem 64} {n : Nat}
    (hInv : v2HeapInv H R_bag) (hinv : LkLiveHeapInv rt H m)
    (hpR : HeapReach H (rcSupp R_bag) p) (hn : LiveNatIn H p n) :
    Env.ProofsUpstreamBase.UpNatAt m p n := by
  unfold Env.ProofsUpstreamBase.UpNatAt
  rcases hn with (⟨hle, rfl⟩ | ⟨hgt, eo, mpA, mpS, mpD, limbs, lcap, ho, _, hpay, hdNe,
      hszEq, hpos, htop, hval⟩) | ⟨_, _, _, _, hp, _⟩
  · rw [ite_eq_left hle]
  · rw [ite_eq_right (by omega)]
    have hwf := hInv.1.1 p eo ho
    have hlt := hInv.2.2 p eo mpA mpS mpD limbs lcap hpR ho hpay
    obtain ⟨F, hF⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF
    dsimp only [LkObjPayload.atPtr] at hF; rw [ite_eq_right hdNe] at hF
    have hmpSEq : mpS = BitVec.ofNat 32 limbs.length := by
      apply BitVec.eq_of_toNat_eq
      rw [hszEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hmpSEq] at hF
    refine ⟨hwf.1, hwf.2, limbs, mpD, hpos, Nat.lt_trans hlt (by decide), htop, hval,
      ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩,
      ni_array64_upCell64_at mpD limbs _ m (by fperm hF)⟩
  · cases hp

private theorem ni_bytes_u64_at24 (p h : BitVec 64) :
    bytes (p + BitVec.ofNat 64 (8 + 2 * 8)) (scalarToBytes i64 h) = cell64 (p + 24#64) h := rfl

private theorem ni_liveName_to_upNameAt {rt : BitVec 64} {H : LkHeapMap} {R_bag : Bag} {m : Mem 64}
    (hInv : v2HeapInv H R_bag) (hinv : LkLiveHeapInv rt H m) :
    ∀ {p : BitVec 64} {nm : LkName},
      HeapReach H (rcSupp R_bag) p → LiveNameIn H p nm → Env.ProofsUpstreamBase.UpNameAt m p nm
  | _, .anonymous, _, h => h
  | p, .str pre bs, hpR, ⟨pp, sp, hc, hpre, hs⟩ => by
    have hppR := ni_reach_child hpR hc List.mem_cons_self
    rcases hc with ⟨hpNe, hpNs, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · obtain ⟨F, hF⟩ := lkLiveHeapInv_obj_sep hinv ho
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [show ([pp, sp] : List (BitVec 64)).length = 2 from rfl,
        ni_bytes_u64_at24, array64_cons, array64_cons, array64_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at hF
      exact ⟨hpNe, hpNs, ⟨o.hdr, BitVec.eq_of_toNat_eq htag, _, by fperm hF⟩, pp, sp,
        ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩,
        ni_liveName_to_upNameAt hInv hinv hppR hpre, liveStrIn_to_lkStringMemAt hinv hs⟩
    · cases hp0
  | p, .num pre n, hpR, ⟨pp, np, hc, hpre, hn⟩ => by
    have hppR := ni_reach_child hpR hc List.mem_cons_self
    have hnpR := ni_reach_child hpR hc (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases hc with ⟨hpNe, hpNs, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · obtain ⟨F, hF⟩ := lkLiveHeapInv_obj_sep hinv ho
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [show ([pp, np] : List (BitVec 64)).length = 2 from rfl,
        ni_bytes_u64_at24, array64_cons, array64_cons, array64_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at hF
      exact ⟨hpNe, hpNs, ⟨o.hdr, BitVec.eq_of_toNat_eq htag, _, by fperm hF⟩, pp, np,
        ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩,
        ni_liveName_to_upNameAt hInv hinv hppR hpre, ni_liveNat_to_upNatAt hInv hinv hnpR hn⟩
    · cases hp0

private theorem ni_liveLps_to_upNameListAt {rt : BitVec 64} {H : LkHeapMap} {R_bag : Bag}
    {m : Mem 64} (hInv : v2HeapInv H R_bag) (hinv : LkLiveHeapInv rt H m) :
    ∀ {p : BitVec 64} {xs : List LkName},
      HeapReach H (rcSupp R_bag) p → LiveLpsIn H p xs → lkUpNameListAt m xs p
  | _, [], _, h => by rw [LiveLpsIn, LkListRealizes] at h; subst h; unfold lkUpNameListAt; decide
  | p, x :: xs, hpR, ⟨hp, tp, hc, hx, htl⟩ => by
    obtain ⟨R1, h1⟩ := ni_liveCtor_fieldCell hinv hc 0 (by simp)
    obtain ⟨R2, h2⟩ := ni_liveCtor_fieldCell hinv hc 1 (by simp)
    exact ⟨hc.2.1, hp, tp, R1, R2, h1, h2,
      ni_liveName_to_upNameAt hInv hinv (ni_reach_child hpR hc List.mem_cons_self) hx,
      ni_liveLps_to_upNameListAt hInv hinv
        (ni_reach_child hpR hc (List.mem_cons_of_mem _ List.mem_cons_self)) htl⟩

private theorem ni_tcCacheBufs_mem {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64}
    {td : LkDecodeTcStateData} (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) :
    LkExtFramed (v2TcCacheBufs td) (td.mem (H, ext) stRaw rt pool envRaw) := by
  intro q c hq mT hmT
  obtain ⟨hCsWf, hBufEq, _, hmCs⟩ :=
    UnivSafeSnapTcTotalBase.sfSafeTcInv_to_sfTcCaches hTc hmT
  have hq' : (UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).bufLive q = some c := by
    rw [hBufEq]; exact hq
  exact sep_mem_of_left
    (by fperm hmCs : ((UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).mem stRaw ⋆ _) mT)
    fun _ hC => UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := stRaw) hCsWf q c hq' _ hC

private theorem ni_tcMem_preserve {HA HB : LkHeapMap} {extA extB : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData} {mT : Mem 64}
    (hKeep : ∀ q c, q ∈ mT → extA q = some c → extB q = some c)
    (hm : td.mem (HA, extA) stRaw rt pool envRaw mT) :
    td.mem (HB, extB) stRaw rt pool envRaw mT :=
  lkDecodeTcStateData_preserve_on hm fun q _ tk hq hl => ⟨hKeep q tk hq hl.1, hl.2⟩

private theorem ni_sep_tighten {P Q : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q) m) :
    ∃ mP, (Eq mP ⋆ Q) m ∧ P mP := by
  obtain ⟨mP, mQ, hu, hd, hP, hQ⟩ := sep_iff.mp h
  exact ⟨mP, sep_iff.mpr ⟨mP, mQ, hu, hd, rfl, hQ⟩, hP⟩

private theorem ni_ctxMem_base {ctx st hooks mrd fuel : BitVec 64} {le pad : BitVec 32}
    {m : Mem 64} (h : lkSfCtxMem ctx st hooks mrd fuel le pad m) : ctx ∈ m := by
  unfold lkSfCtxMem at h
  exact sep_mem_of_left (by fperm h : (cell64 ctx st ⋆ _) m) fun _ hc =>
    region_mem_base (by decide) (cell_to_region (b := 8) hc)

private theorem ni_opsMem_base {ops f0 f1 f2 f3 f4 f5 : BitVec 64} {e0 e1 : BitVec 32}
    {m : Mem 64} (h : lkAddDeclTcOpsMem ops f0 f1 f2 f3 f4 f5 e0 e1 m) : ops ∈ m := by
  unfold lkAddDeclTcOpsMem at h
  exact sep_mem_of_left (by fperm h : (cell64 ops f0 ⋆ _) m) fun _ hc =>
    region_mem_base (by decide) (cell_to_region (b := 8) hc)

private theorem ni_tcMem_base {H : LkHeapMap} {ext : AllocMap} {stRaw rt pool envRaw : BitVec 64}
    {td : LkDecodeTcStateData} {m : Mem 64} (h : td.mem (H, ext) stRaw rt pool envRaw m) :
    stRaw ∈ m := by
  unfold LkDecodeTcStateData.mem at h
  exact sep_mem_of_left (by fperm h : (cell64 stRaw rt ⋆ _) m) fun _ hc =>
    region_mem_base (by decide) (cell_to_region (b := 8) hc)

private theorem ni_extSplit_to_envSplit {ext : AllocMap}
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {F_out : Mem 64 → Prop} {H : LkHeapMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {mT mH : Mem 64}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hT : td.mem (H, ext) stRaw rt 0#64 envRaw mT)
    (hSp : ∀ q c, ext q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
      v2TcCacheBufs td q = some c ∨ q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, F_out mF → q ∈ mF)) :
    v2EnvExtSplit ext envRaw ed
      (Eq mT ⋆ Eq mH ⋆ lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) := by
  intro q c hq
  rcases hSp q c hq with hEq | hEq | hEs | hBuf | hk | hEq | hEq | hF
  · rw [hEq]
    exact Or.inr (Or.inr fun _ hm => sep_mem_of_left
      (by fperm hm : (Eq mT ⋆ (Eq mH ⋆ lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) _)
      fun _ he => he ▸ ni_tcMem_base hT)
  · exact Or.inl hEq
  · exact Or.inr (Or.inl hEs)
  · exact Or.inr (Or.inr fun _ hm => sep_mem_of_left
      (by fperm hm : (Eq mT ⋆ (Eq mH ⋆ lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) _)
      fun _ he => he ▸ ni_tcCacheBufs_mem hTc q c hBuf mT hT)
  · exact Or.inr (Or.inr fun _ hm => sep_mem_of_left
      (by fperm hm : (Eq mH ⋆ (Eq mT ⋆ lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) _)
      fun _ he => he ▸ hk)
  · rw [hEq]
    exact Or.inr (Or.inr fun _ hm => sep_mem_of_left
      (by fperm hm : (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
        (Eq mT ⋆ Eq mH ⋆ lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
          F_out)) _)
      fun _ hc => ni_ctxMem_base hc)
  · rw [hEq]
    exact Or.inr (Or.inr fun _ hm => sep_mem_of_left
      (by fperm hm : (lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
        (Eq mT ⋆ Eq mH ⋆ lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ F_out)) _)
      fun _ ho => ni_opsMem_base ho)
  · exact Or.inr (Or.inr fun _ hm => sep_mem_of_left
      (by fperm hm : (F_out ⋆ (Eq mT ⋆ Eq mH ⋆ lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32)) _) hF)

private theorem ni_extSplit_of_add {ext ext' : AllocMap}
    {envRaw stRaw ctxRaw opsRaw : BitVec 64} {mH : Mem 64}
    {F_out : Mem 64 → Prop} {ed ed' : LkDecodeEnvData} {td : LkDecodeTcStateData}
    (hSp : ∀ q c, ext q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
      v2TcCacheBufs td q = some c ∨ q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, F_out mF → q ∈ mF))
    (hNew : ∀ q c, ext' q = some c → (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨
      ((ed.es ≠ 0#64 → q ≠ ed.es) ∧ ext q = some c)) :
    ∀ q c, ext' q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨
      v2TcCacheBufs td q = some c ∨ q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, F_out mF → q ∈ mF) := fun q c hq => by
  rcases hNew q c hq with hEs' | ⟨hNe, hOld⟩
  · exact Or.inr (Or.inr (Or.inl hEs'))
  · rcases hSp q c hOld with h1 | h2 | ⟨hne, rfl⟩ | h4 | h5 | h6 | h7 | h8
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact absurd rfl (hNe hne)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h8))))))

private theorem ni_extSplit_to_extFramed {ext : AllocMap}
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {F_out : Mem 64 → Prop} {H : LkHeapMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {mH : Mem 64}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hSp : ∀ q c, ext q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
      v2TcCacheBufs td q = some c ∨ q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, F_out mF → q ∈ mF)) :
    LkExtFramed ext (ed.mem (H, ext) envRaw ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
      Eq mH ⋆ lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) := by
  intro q c hq mx hmx
  obtain ⟨mT, hm1, hT⟩ :=
    ni_sep_tighten (by fperm hmx : (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) mx)
  have hEnvSp := ni_extSplit_to_envSplit (rt := rt) (hooks := hooks) (ctxRaw := ctxRaw)
    (opsRaw := opsRaw) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI)
    (le := le) (errSlot := errSlot) hTc hT hSp
  exact v2EnvExtSplit_to_extFramed hEnvSp q c hq mx (by fperm hm1)

private theorem ni_alignTcInv_mono {H H' : LkHeapMap} {ext ext' : AllocMap}
    {stRaw envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hTc : v2AlignTcInv (H, ext) stRaw envRaw td)
    (hle : LkHeapLeOn (HeapReach H (rcSupp td.bag)) H H') :
    v2AlignTcInv (H', ext') stRaw envRaw td :=
  v2AlignTcInv_preserve hTc
    ⟨fun _ _ hq hv => lkDecodeDenNz_mono_on hle (heapClosed_reach _ _) (TwoZoneReach.root hq) hv,
     fun _ _ _ h => False.elim h⟩

private theorem ni_envMem_heap_irrel {HA HB : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {d : LkDecodeEnvData} {m : Mem 64} (hm : d.mem (HA, ext) envRaw m) :
    d.mem (HB, ext) envRaw m := by
  unfold LkDecodeEnvData.mem at hm ⊢
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm ⊢; exact hm
  · rw [ite_eq_right hes] at hm ⊢
    revert hm; cases d.tokEs <;> exact fun h => h

private theorem ni_tcMem_heap_irrel {HA HB : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData} {m : Mem 64}
    (hm : td.mem (HA, ext) stRaw rt pool envRaw m) :
    td.mem (HB, ext) stRaw rt pool envRaw m :=
  ni_tcMem_preserve (fun _ _ _ h => h) hm

private theorem ni_liveName_ne_zero {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ | num _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

private theorem ni_liveLps_ne_zero {H : LkHeapMap} {p : BitVec 64} {xs : List LkName}
    (h : LiveLpsIn H p xs) : p ≠ 0#64 := by
  cases xs with
  | nil => rw [LiveLpsIn, LkListRealizes] at h; rw [h]; decide
  | cons _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact hc.1

private theorem ni_ctor_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hle : LkHeapLeOn S H H') (hp : S p)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H' LkPersistMap.empty p tag objs sc :=
  ⟨hc.1, hc.2.1, hc.2.2.imp (fun ⟨o, ho, ht, hot, hpay⟩ => by
    obtain ⟨o', ho', hp', ht', hot', _⟩ := hle p o hp ho
    exact ⟨o', ho', ht' ▸ ht, hot' ▸ hot, hp'.trans hpay⟩) id⟩

private theorem ni_liveDefnVal_monoOn {H H' : LkHeapMap} {S : BitVec 64 → Prop} {p : BitVec 64}
    {dv : LkDefinitionVal} (hle : LkHeapLeOn (HeapReach H S) H H') (hp : HeapReach H S p)
    (hdv : dv.Realizes H LkPersistMap.empty p) : dv.Realizes H' LkPersistMap.empty p := by
  rcases dv with ⟨cv, val, hints, safety, all⟩
  rcases hdv with ⟨cvp, valp, hp0, ap, hvC, hcv, hval, hhi, hall⟩
  have hcl := heapClosed_reach H S
  refine ⟨cvp, valp, hp0, ap, ni_ctor_mono_on hle hp hvC,
    liveCValIn_mono_on hle hcl (ni_reach_child hp hvC (by simp)) hcv,
    liveExprIn_mono_on hle hcl (ni_reach_child hp hvC (by simp)) hval,
    ?_, liveLpsIn_mono_on hle hcl (ni_reach_child hp hvC (by simp)) hall⟩
  cases hints with
  | opaqueHint | abbrevHint => exact hhi
  | regularHint _ => exact ni_ctor_mono_on hle (ni_reach_child hp hvC (by simp)) hhi

private theorem ni_liveThmVal_monoOn {H H' : LkHeapMap} {S : BitVec 64 → Prop} {p : BitVec 64}
    {tv : LkTheoremVal} (hle : LkHeapLeOn (HeapReach H S) H H') (hp : HeapReach H S p)
    (htv : tv.Realizes H LkPersistMap.empty p) : tv.Realizes H' LkPersistMap.empty p := by
  rcases tv with ⟨cv, val, all⟩
  rcases htv with ⟨cvp, valp, ap, hvC, hcv, hval, hall⟩
  have hcl := heapClosed_reach H S
  exact ⟨cvp, valp, ap, ni_ctor_mono_on hle hp hvC,
    liveCValIn_mono_on hle hcl (ni_reach_child hp hvC (by simp)) hcv,
    liveExprIn_mono_on hle hcl (ni_reach_child hp hvC (by simp)) hval,
    liveLpsIn_mono_on hle hcl (ni_reach_child hp hvC (by simp)) hall⟩

private theorem ni_decPtr_step {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI ptr :
    BitVec 64} {HookInv : DecodeSt → Bag → Mem 64 → Prop}
    {needRoots rest ex hBag : Bag} {F_out : Mem 64 → Prop} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {H : LkHeapMap} {ext : AllocMap}
    {m : Mem 64} {Q : Post [i32]}
    (hHookMono : ∀ {HA HB : LkHeapMap} {extA extB : AllocMap} {hB : Bag} {mH : Mem 64},
      LkHeapLeOn (HeapReach HA (rcSupp (bagAdd hB needRoots))) HA HB →
      (∀ q c, (q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨ q = stRaw ∨ q = envRaw) →
        extA q = some c → extB q = some c) →
      (∀ q c, q ∈ mH → extB q = some c → extA q = some c) →
      HookInv (HA, extA) hB mH → HookInv (HB, extB) hB mH)
    (hNeed : ∀ q, 0 < needRoots q → 0 < rest q)
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      (bagAdd (bagSingle ptr) rest) F_out H ext ex hBag ed td le errSlot m)
    (hCont : ∀ (rc : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext ex hBag ed td le errSlot m' → Q (rc, ()) m') :
    lkDecExtCoreSpec (rt, ptr, ()) m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH, hH, hSp, hm⟩
  let Rkeep := bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest)))
  have hInv1 : v2HeapInv H (rcAdd1 Rkeep ptr) :=
    v2HeapInv_weaken (fun q => by
      dsimp only [Rkeep, bagAdd, bagSingle, rcAdd1]; split <;> omega) hInv
  have hFr := ni_extSplit_to_extFramed (rt := rt) (hooks := hooks) (pChk := pChk) (pES := pES)
    (pIP := pIP) (pDE := pDE) (pAI := pAI) (le := le) (errSlot := errSlot) hTc.1 hSp
  refine v2HeapInv_dec hFr hInv1 (by fperm hm) fun rc H' m' hle _ hInv' hm' => ?_
  have hleE : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H' :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
  have hleT : LkHeapLeOn (HeapReach H (rcSupp td.bag)) H H' :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
  have hleHN : LkHeapLeOn (HeapReach H (rcSupp (bagAdd hBag needRoots))) H H' :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [Rkeep, rcSupp, bagAdd] at hq ⊢
      by_cases h1 : 0 < hBag q; · omega
      · have h2 := hNeed q (by omega); omega
  have hleR : LkHeapLeOn (HeapReach H (rcSupp rest)) H H' :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
  have hm1 := sep_mono (P := ed.mem (H, ext) envRaw)
    (fun _ hx => ni_envMem_heap_irrel (HB := H') hx) (by fperm hm')
  have hm2 := sep_mono (P := td.mem (H, ext) stRaw rt 0#64 envRaw)
    (fun _ hx => ni_tcMem_heap_irrel (HB := H') hx) (by fperm hm1)
  exact hCont rc H' m' hleR
    ⟨hrtNe, hctxNe, hopsNe, hops48, v2AlignEnvInv_mono hEnv hInv'.1.1 hleE,
     ni_alignTcInv_mono hTc hleT, hInv',
     mH, hHookMono hleHN (fun _ _ _ h => h) (fun _ _ _ h => h) hH, hSp, by fperm hm2⟩

private theorem ni_envStoreConst_step {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI ci :
    BitVec 64} {HookInv : DecodeSt → Bag → Mem 64 → Prop}
    {needRoots rest ex hBag : Bag} {F_out : Mem 64 → Prop} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {ciV : LkConstInfo}
    {H : LkHeapMap} {ext : AllocMap} {m : Mem 64} {Q : Post [.bool, i32]}
    (hHookMono : ∀ {HA HB : LkHeapMap} {extA extB : AllocMap} {hB : Bag} {mH : Mem 64},
      LkHeapLeOn (HeapReach HA (rcSupp (bagAdd hB needRoots))) HA HB →
      (∀ q c, (q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨ q = stRaw ∨ q = envRaw) →
        extA q = some c → extB q = some c) →
      (∀ q c, q ∈ mH → extB q = some c → extA q = some c) →
      HookInv (HA, extA) hB mH → HookInv (HB, extB) hB mH)
    (hNotRec : ∀ rv, ciV ≠ .recInfo rv)
    (hCi : LiveCInfoIn H ci ciV) (hCiR : HeapReach H (rcSupp rest) ci)
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      rest F_out H ext ex hBag ed td le errSlot m)
    (hCont : ∀ (ok : Bool) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (ed' : LkDecodeEnvData) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex hBag ed' td le errSlot m' → Q (ok, err, ()) m') :
    lkEnvStoreConstSpec v2EnvAddConstSpec (fun _ _ _ _ => False) v2EnvUpdateCleanSingleSpec
      (rt, 0#64, envRaw, ci, 1#32, ()) m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH, hH, hSp, hm⟩
  dsimp only [lkEnvStoreConstSpec]; rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  obtain ⟨mT, hm1, hT⟩ := ni_sep_tighten (by fperm hm :
    (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) m)
  let RestF := lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out
  let RnoE := bagAdd ex (bagAdd td.bag (bagAdd hBag rest))
  have hInvB : v2HeapInv H (bagAdd ed.bag RnoE) :=
    v2HeapInv_weaken (fun q => by dsimp only [RnoE, bagAdd]; omega) hInv
  have hCiRB : HeapReach H (rcSupp RnoE) ci :=
    heapReach_mono_roots (fun q hq => by dsimp only [RnoE, rcSupp, bagAdd] at hq ⊢; omega) hCiR
  have hEnvSp := ni_extSplit_to_envSplit (rt := rt) (hooks := hooks) (ctxRaw := ctxRaw)
    (opsRaw := opsRaw) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI)
    (le := le) (errSlot := errSlot) hTc.1 hT hSp
  dsimp only [lkCps, v2EnvAddConstSpec]
  refine ⟨H, ext, RnoE, ciV, ed,
    Eq mT ⋆ Eq mH ⋆ lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out,
    hrtNe, hEnv.1, hEnv.2,
    fun rv h => absurd h (hNotRec rv), hCi, hCiRB, hInvB, hEnvSp, by fperm hm1,
    fun rc H1 ext1 ed1 m1 hsub hKeep hNew hE1 hE2 hInv1 _ hm1' => ?_⟩
  have hKeepT : ∀ q c, q ∈ mT → ext q = some c → ext1 q = some c := fun q c hq hqc =>
    hKeep q c (Or.inr fun _ hF => sep_mem_of_left
      (by fperm hF : (Eq mT ⋆ (Eq mH ⋆ RestF)) _) fun _ he => he ▸ hq) hqc
  have hKeepH : ∀ q c, (q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨ q = stRaw ∨ q = envRaw) →
      ext q = some c → ext1 q = some c :=
    fun q c hq hqc => by
      rcases hq with hq | rfl | rfl | rfl | rfl
      · exact hKeep q c (Or.inr fun _ hF => sep_mem_of_left
          (by fperm hF : (Eq mH ⋆ (Eq mT ⋆ RestF)) _) fun _ he => he ▸ hq) hqc
      · exact hKeep q c (Or.inr fun _ hF => sep_mem_of_left
          (by fperm hF : (lkSfCtxMem q stRaw hooks 64#64 128#64 le 0#32 ⋆ (Eq mT ⋆ Eq mH ⋆
            lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI q errSlot 0#32 ⋆ F_out)) _)
          fun _ hc => ni_ctxMem_base hc) hqc
      · exact hKeep q c (Or.inr fun _ hF => sep_mem_of_left
          (by fperm hF : (lkAddDeclTcOpsMem q pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
            (Eq mT ⋆ Eq mH ⋆ lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ F_out)) _)
          fun _ ho => ni_opsMem_base ho) hqc
      · exact hKeepT q c (by
          unfold LkDecodeTcStateData.mem at hT
          exact sep_mem_of_left (by fperm hT : (cell64 q rt ⋆ _) _) fun _ hc =>
            region_mem_base (by decide) (cell_to_region (b := 8) hc)) hqc
      · exact hKeep q c (Or.inl rfl) hqc
  have hBackH : ∀ q c, q ∈ mH → ext1 q = some c → ext q = some c := fun q c hq hqc => by
    rcases hNew q c hqc with ⟨hneE, rfl⟩ | ⟨_, hOld⟩
    · exfalso
      obtain ⟨mE1, mR1, _, hd1, hE1m, hR1m⟩ := sep_iff.mp (by fperm hm1' :
        (ed1.mem (H1, ext1) envRaw ⋆ (Eq mH ⋆ _)) m1)
      have h1m : ed1.es ∈ mE1 := by
        unfold LkDecodeEnvData.mem at hE1m; rw [ite_eq_right hneE] at hE1m
        cases ht : ed1.tokEs with
        | none => rw [ht] at hE1m; exact False.elim hE1m
        | some c0 =>
          rw [ht] at hE1m; obtain ⟨hsl, hraw, hsp⟩ := hE1m
          exact sep_mem_of_left (by fperm hsp :
            ((lkEnvSlots ed1.es ed1.slots ⋆
              lkDecodeModel.rawSlack ed1.es (ed1.cap.toNat * 32) c0) ⋆ _) mE1) fun _ hS => by
            cases hs : ed1.slots with
            | nil =>
              have hc0 : ed1.cap.toNat = 0 := by rw [← hsl, hs]; rfl
              rw [hs, hc0] at hS; simp only [lkEnvSlots, Nat.zero_mul] at hS
              dsimp only [lkDecodeModel, UnivDecodeBridgeWpBase.lkDecodeRawSlack] at hS
              simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hS
              exact region_mem_base (by have := hraw.2.2.2.1; omega) hS
            | cons s _ =>
              rw [hs] at hS; unfold lkEnvSlots LkEnvSlot.atPtr at hS
              exact sep_mem_of_left (by fperm hS : (cell64 ed1.es s.name ⋆ _) _) fun _ hc =>
                region_mem_base (by decide) (cell_to_region (b := 8) hc)
      have h2m : ed1.es ∈ mR1 := sep_mem_of_left hR1m fun _ he => he ▸ hq
      have := ExtHashMap.mem_inter_iff.mpr ⟨h1m, h2m⟩
      rw [← ExtHashMap.inter_eq, hd1] at this; exact ExtHashMap.not_mem_empty this
    · exact hOld
  have hT1 : td.mem (H1, ext1) stRaw rt 0#64 envRaw mT := ni_tcMem_preserve hKeepT hT
  have hH1 : HookInv (H1, ext1) hBag mH := hHookMono hsub.to_on hKeepH hBackH hH
  have hTc1 : v2AlignTcInv (H1, ext1) stRaw envRaw td := ni_alignTcInv_mono hTc hsub.to_on
  have hSp1 := ni_extSplit_of_add hSp hNew
  have hm1a : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ ed1.mem (H1, ext1) envRaw ⋆
      td.mem (H1, ext1) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆ RestF) m1 := by
    have h1 := sep_mono (P := Eq mT) (fun _ he => he ▸ hT1) (by fperm hm1')
    fperm h1
  have hInv1' : v2HeapInv H1 (bagAdd ex (bagAdd ed1.bag (bagAdd td.bag (bagAdd hBag rest)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [RnoE, bagAdd]; omega) hInv1
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]
    exact hCont false (lkQuotErrOfEnvRc rc) H1 ext1 ed1 m1 hsub.to_on
      ⟨hrtNe, hctxNe, hopsNe, hops48, ⟨hE1, hE2⟩, hTc1, hInv1', mH, hH1, hSp1,
       by dsimp only [RestF] at hm1a; fperm hm1a⟩
  · rw [ite_eq_right hrc, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    dsimp only [v2EnvUpdateCleanSingleSpec]
    refine ⟨hrtNe, H1, ext1, RnoE, ed1, ciV, td.mem (H1, ext1) stRaw rt 0#64 envRaw ⋆
      Eq mH ⋆ RestF, ⟨hE1, hE2⟩, liveCInfoIn_mono hsub hCi, hInv1,
      by fperm hm1a, fun _ ed2 m2 hbag2 hes2 hEnv2 hm2' => ?_⟩
    have hInv2 : v2HeapInv H1 (bagAdd ex (bagAdd ed2.bag (bagAdd td.bag (bagAdd hBag rest)))) := by
      rw [hbag2]; exact hInv1'
    have hSp2 := ni_extSplit_of_add hSp1 (fun q c hq => by
      by_cases h : ed2.es ≠ 0#64 ∧ q = ed2.es
      · exact Or.inl h
      · exact Or.inr ⟨fun hne heq => h ⟨hes2 ▸ hne, hes2 ▸ heq⟩, hq⟩)
    exact hCont true 0#32 H1 ext1 ed2 m2 hsub.to_on
      ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv2, hTc1, hInv2, mH, hH1, hSp2,
       by dsimp only [RestF] at hm2'; fperm hm2'⟩

private theorem ni_envErase_step {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI nmPtr :
    BitVec 64} {HookInv : DecodeSt → Bag → Mem 64 → Prop}
    {needRoots rest ex hBag : Bag} {F_out : Mem 64 → Prop} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {nm : LkName}
    {H : LkHeapMap} {ext : AllocMap} {m : Mem 64} {Q : Post [i32]}
    (hHookMono : ∀ {HA HB : LkHeapMap} {extA extB : AllocMap} {hB : Bag} {mH : Mem 64},
      LkHeapLeOn (HeapReach HA (rcSupp (bagAdd hB needRoots))) HA HB →
      (∀ q c, (q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨ q = stRaw ∨ q = envRaw) →
        extA q = some c → extB q = some c) →
      (∀ q c, q ∈ mH → extB q = some c → extA q = some c) →
      HookInv (HA, extA) hB mH → HookInv (HB, extB) hB mH)
    (hNeed : ∀ q, 0 < needRoots q → 0 < rest q)
    (hNm : LiveNameIn H nmPtr nm) (hNmR : HeapReach H (rcSupp rest) nmPtr)
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      rest F_out H ext ex hBag ed td le errSlot m)
    (hCont : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ed' : LkDecodeEnvData) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext ex hBag ed' td le errSlot m' → Q (rc, ()) m') :
    v2EnvEraseSpec (rt, 0#64, envRaw, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH, hH, hSp, hm⟩
  let RnoE := bagAdd ex (bagAdd td.bag (bagAdd hBag rest))
  have hInvB : v2HeapInv H (bagAdd ed.bag RnoE) :=
    v2HeapInv_weaken (fun q => by dsimp only [RnoE, bagAdd]; omega) hInv
  have hNmRB : HeapReach H (rcSupp RnoE) nmPtr :=
    heapReach_mono_roots (fun q hq => by dsimp only [RnoE, rcSupp, bagAdd] at hq ⊢; omega) hNmR
  have hFr : LkExtFramed ext (ed.mem (H, ext) envRaw ⋆ (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
      Eq mH ⋆ lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) := by
    have h1 := ni_extSplit_to_extFramed (rt := rt) (hooks := hooks) (pChk := pChk) (pES := pES)
      (pIP := pIP) (pDE := pDE) (pAI := pAI) (le := le) (errSlot := errSlot) hTc.1 hSp
    intro q c hqc mx hmx; exact h1 q c hqc mx (by fperm hmx)
  dsimp only [v2EnvEraseSpec]
  refine ⟨H, ext, RnoE, nm, ed, td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
    lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out,
    hEnv.1, hEnv.2, hNm, hNmRB, hInvB, hFr, by fperm hm,
    fun rc H1 ed1 m1 hle _ hesEq hE1 hE2 hInv1 _ hm1 => ?_⟩
  have hleT : LkHeapLeOn (HeapReach H (rcSupp td.bag)) H H1 :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [RnoE, rcSupp, bagAdd] at hq ⊢; omega
  have hleHN : LkHeapLeOn (HeapReach H (rcSupp (bagAdd hBag needRoots))) H H1 :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [RnoE, rcSupp, bagAdd] at hq ⊢
      by_cases h1 : 0 < hBag q; · omega
      · have h2 := hNeed q (by omega); omega
  have hleR : LkHeapLeOn (HeapReach H (rcSupp rest)) H H1 :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [RnoE, rcSupp, bagAdd] at hq ⊢; omega
  have hm1a := sep_mono (P := td.mem (H, ext) stRaw rt 0#64 envRaw)
    (fun _ hx => ni_tcMem_heap_irrel (HB := H1) hx) (by fperm hm1)
  have hInv1' : v2HeapInv H1 (bagAdd ex (bagAdd ed1.bag (bagAdd td.bag (bagAdd hBag rest)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [RnoE, bagAdd]; omega) hInv1
  exact hCont rc H1 ed1 m1 hleR
    ⟨hrtNe, hctxNe, hopsNe, hops48, ⟨hE1, hE2⟩, ni_alignTcInv_mono hTc hleT, hInv1',
     mH, hHookMono hleHN (fun _ _ _ h => h) (fun _ _ _ h => h) hH, hesEq ▸ hSp,
     by fperm hm1a⟩

private theorem ni_tcExprCall_step {Ψ_ad : CodeSpecEnv}
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI off fnPtr e a5 : BitVec 64}
    {fb safety le errSlot : BitVec 32}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop}
    {needRoots rest ex hBag : Bag} {F_out : Mem 64 → Prop} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {H : LkHeapMap} {ext : AllocMap} {m : Mem 64}
    {Q : Post [.bool, i64, i32]} {LiveR : LkHeapMap → BitVec 64 → Prop}
    (hHookMono : ∀ {HA HB : LkHeapMap} {extA extB : AllocMap} {hB : Bag} {mH : Mem 64},
      LkHeapLeOn (HeapReach HA (rcSupp (bagAdd hB needRoots))) HA HB →
      (∀ q c, (q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨ q = stRaw ∨ q = envRaw) →
        extA q = some c → extB q = some c) →
      (∀ q c, q ∈ mH → extB q = some c → extA q = some c) →
      HookInv (HA, extA) hB mH → HookInv (HB, extB) hB mH)
    (hNeed : ∀ q, 0 < needRoots q → 0 < rest q)
    (hOff : (off = 0#64 ∧ fnPtr = pChk) ∨ (off = 8#64 ∧ fnPtr = pES))
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      rest F_out H ext ex hBag ed td le errSlot m)
    (hCall : ∀ (mw : Mem 64),
      v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H ext ex hBag ed td le 0#32 mw →
      Ψ_ad fnPtr [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, a5, opsRaw + 48#64, ()) mw
        (fun (r, ()) m1 =>
          ∃ (H1 : LkHeapMap) (ext1 : AllocMap) (ex1 hBag1 : Bag) (ed1 : LkDecodeEnvData)
            (td1 : LkDecodeTcStateData) (le1 err1 : BitVec 32),
            LkHeapLeOn (HeapReach H (rcSupp rest)) H H1 ∧
            (r ≠ 0#64 → LiveR H1 r) ∧
            v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
              (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out
              H1 ext1 ex1 hBag1 ed1 td1 le1 err1 m1)
        (fun _ _ _ _ => False))
    (hCont : ∀ (ok : Bool) (r : BitVec 64) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (ex' hBag' : Bag) (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (le' es' : BitVec 32)
        (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      (ok = true → r ≠ 0#64 ∧ LiveR H' r) →
      v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if ok then bagAdd (bagSingle r) rest else rest) F_out
        H' ext' ex' hBag' ed' td' le' es' m' → Q (ok, r, err, ()) m') :
    v2TcExprCallSpec Ψ_ad off fb (rt, opsRaw, envRaw, safety, e, a5, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hRun with ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH, hH, hSp, hm⟩
  have hCell : ∃ R1, (cell64 (opsRaw + off) fnPtr ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
      cell (t := i32) (opsRaw + 48#64) errSlot ⋆ R1) m ∧
      ∀ mw, (cell64 (opsRaw + off) fnPtr ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
        cell (t := i32) (opsRaw + 48#64) 0#32 ⋆ R1) mw →
      v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H ext ex hBag ed td le 0#32 mw := by
    rcases hOff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆
        td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
        lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
        cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
        cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
        cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out,
        by unfold lkAddDeclTcOpsMem at hm; rw [BitVec.add_zero]; fperm hm,
        fun mw hmw => ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH, hH, hSp,
          by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw; fperm hmw⟩⟩
    · refine ⟨LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆
        td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
        lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
        cell64 opsRaw pChk ⋆ cell64 (opsRaw + 16#64) pIP ⋆
        cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
        cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out,
        by unfold lkAddDeclTcOpsMem at hm; fperm hm,
        fun mw hmw => ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH, hH, hSp,
          by unfold lkAddDeclTcOpsMem; fperm hmw⟩⟩
  obtain ⟨R1, hm1, hPack⟩ := hCell
  refine ⟨fnPtr, ctxRaw, errSlot, R1, hm1, fun mw hmw => ⟨_, hCall mw (hPack mw hmw), ?_⟩⟩
  rintro raw m1 ⟨H1, ext1, ex1, hBag1, ed1, td1, le1, err1, hle1, hLive1, hRun1⟩
  obtain ⟨_, _, _, hm1'⟩ := hRun1.2.2.2.2.2.2.2
  refine ⟨err1, _, by unfold lkAddDeclTcOpsMem at hm1'; fperm hm1', ?_⟩
  by_cases hb : err1 ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]; rw [ite_eq_right hr] at hRun1
      exact ni_decPtr_step hHookMono hNeed hRun1 fun _ H2 m2 hle2 hRun2 =>
        hCont false 0#64 _ H2 ext1 ex1 hBag1 ed1 td1 le1 err1 m2
          (lkHeapLeOn_reach_trans hle1 hle2) (fun h => by cases h) hRun2
    · rw [ite_eq_right hr]; have hr0 : raw = 0#64 := Classical.not_not.mp hr
      rw [ite_eq_left hr0] at hRun1
      exact hCont false 0#64 _ H1 ext1 ex1 hBag1 ed1 td1 le1 err1 m1 hle1 (fun h =>
        by cases h) hRun1
  · rw [ite_eq_right hb]
    have hrne : raw ≠ 0#64 := fun hx => hb (Or.inr hx)
    rw [ite_eq_right hrne] at hRun1
    exact hCont true raw 0#32 H1 ext1 ex1 hBag1 ed1 td1 le1 err1 m1 hle1 (fun _ => ⟨hrne,
      hLive1 hrne⟩)
      hRun1

private theorem ni_checkConstantVal_step {Ψ_ad : CodeSpecEnv}
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvp : BitVec 64}
    {safety le errSlot : BitVec 32} {cv : LkConstantVal}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop}
    {needRoots rest ex hBag : Bag} {F_out : Mem 64 → Prop} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {H : LkHeapMap} {ext : AllocMap} {m : Mem 64}
    {Q : Post [.bool, i32]}
    (hHookMono : ∀ {HA HB : LkHeapMap} {extA extB : AllocMap} {hB : Bag} {mH : Mem 64},
      LkHeapLeOn (HeapReach HA (rcSupp (bagAdd hB needRoots))) HA HB →
      (∀ q c, (q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨ q = stRaw ∨ q = envRaw) →
        extA q = some c → extB q = some c) →
      (∀ q c, q ∈ mH → extB q = some c → extA q = some c) →
      HookInv (HA, extA) hB mH → HookInv (HB, extB) hB mH)
    (hNeed : ∀ q, 0 < needRoots q → 0 < rest q)
    (hTc4 : v2AdAlignTc4Safe Ψ_ad rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      needRoots F_out)
    (hcv : cv.Realizes H LkPersistMap.empty cvp) (hcvR : HeapReach H (rcSupp rest) cvp)
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      rest F_out H ext ex hBag ed td le errSlot m)
    (hCont : ∀ (ok : Bool) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (ex' hBag' : Bag) (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (le' es' : BitVec 32)
        (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' le' es' m' → Q (ok, err, ()) m') :
    v2LeanCheckConstantValSpec Ψ_ad (rt, 0#64, envRaw, cvp, safety, opsRaw, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩
  have hnpR := ni_reach_child (c := np) hcvR hcvC (by simp)
  have hlpR := ni_reach_child (c := lp) hcvR hcvC (by simp)
  have htpR := ni_reach_child (c := tp) hcvR hcvC (by simp)
  rcases hRun with ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH, hH, hSp, hm⟩
  have hRun0 : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      rest F_out H ext ex hBag ed td le errSlot m :=
    ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH, hH, hSp, hm⟩
  dsimp only [v2LeanCheckConstantValSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨hEnv.1.1, not_or.mpr ⟨hcvC.1,
    by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  refine ⟨pChk, pES, _, by unfold lkAddDeclTcOpsMem at hm; fperm hm, ?_⟩
  by_cases hfn : pChk = 0#64 ∨ pES = 0#64
  · rw [ite_eq_left hfn]
    exact hCont false 13#32 H ext ex hBag ed td le errSlot m (LkHeapLeOn.refl _ H) hRun0
  rw [ite_eq_right hfn]
  have hinv := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  dsimp only [lkCps]
  refine ni_liveCtor_fieldGet hinv hcvC 0 (by simp) ?_
  refine ni_liveCtor_fieldGet hinv hcvC 1 (by simp) ?_
  refine ni_liveCtor_fieldGet hinv hcvC 2 (by simp) ?_
  -- `lk_check_name` via `v2_envContains_of_local`!
  dsimp only [lkCps, lkCheckNameLocalSpec, List.getElem_cons_zero, List.getElem_cons_succ]
  rw [ite_eq_right (not_or.mpr ⟨hEnv.1.1, ni_liveName_ne_zero hnm⟩)]
  let RnoE := bagAdd ex (bagAdd td.bag (bagAdd hBag rest))
  have hInvB : v2HeapInv H (bagAdd ed.bag RnoE) :=
    v2HeapInv_weaken (fun q => by dsimp only [RnoE, bagAdd]; omega) hInv
  have hnpRB : HeapReach H (rcSupp RnoE) np :=
    heapReach_mono_roots (fun q hq => by dsimp only [RnoE, rcSupp, bagAdd] at hq ⊢; omega) hnpR
  refine v2_envContains_of_local ⟨rt, H, ext, RnoE, nm, ed,
    td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
    lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out,
    hEnv.1, hnm, hnpRB, hInvB, by fperm hm, fun c => ?_⟩
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases hc : (if c ≠ 0#32 then 2#32 else 0#32) ≠ 0#32
  · rw [ite_eq_left hc]; simp only [↓reduceIte]
    exact hCont false _ H ext ex hBag ed td le errSlot m (LkHeapLeOn.refl _ H) hRun0
  rw [ite_eq_right hc]; simp only [Bool.true_eq_false, ↓reduceIte]
  -- `lk_check_dup_univ_params`
  dsimp only [lkCheckDupUnivParamsSpec]; rw [ite_eq_right (ni_liveLps_ne_zero hlps)]
  refine ⟨lps, ni_liveLps_to_upNameListAt hInv hinv
    (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hlpR)
    hlps, ?_⟩
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases hnd : (if lps.Nodup then 0#32 else 13#32) ≠ 0#32
  · rw [ite_eq_left hnd]; simp only [↓reduceIte]
    exact hCont false _ H ext ex hBag ed td le errSlot m (LkHeapLeOn.refl _ H) hRun0
  rw [ite_eq_right hnd]; simp only [Bool.true_eq_false, ↓reduceIte]
  -- `v2ExprCheckStructSpec`
  dsimp only [v2ExprCheckStructSpec]
  refine ⟨H, ext, bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest))), ty,
    ed.mem (H, ext) envRaw ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
    lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out,
    hInv, hty,
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega) htpR,
    ni_extSplit_to_extFramed (rt := rt) (hooks := hooks) (pChk := pChk) (pES := pES)
      (pIP := pIP) (pDE := pDE) (pAI := pAI) (le := le) (errSlot := errSlot) hTc.1 hSp,
    by fperm hm, fun rcS m1 hm1 => ?_⟩
  have hRun1 : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      rest F_out H ext ex hBag ed td le errSlot m1 :=
    ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH, hH, hSp, by fperm hm1⟩
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases hrs : rcS ≠ 0#32
  · rw [ite_eq_left hrs]; simp only [↓reduceIte]
    exact hCont false _ H ext ex hBag ed td le errSlot m1 (LkHeapLeOn.refl _ H) hRun1
  rw [ite_eq_right hrs]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hinv1 := lkTwoZoneExt_to_liveHeapInv (by fperm hm1) hInv.1.2.2.2.2.2.1
  refine ni_checkNoMf hinv1 hty fun rcM => ?_
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases hrm : rcM ≠ 0#32
  · rw [ite_eq_left hrm]; simp only [↓reduceIte]
    exact hCont false _ H ext ex hBag ed td le errSlot m1 (LkHeapLeOn.refl _ H) hRun1
  rw [ite_eq_right hrm]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine ni_checkNoLb hinv1 hty fun rcL => ?_
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases hrl : rcL ≠ 0#32
  · rw [ite_eq_left hrl]; simp only [↓reduceIte]
    exact hCont false _ H ext ex hBag ed td le errSlot m1 (LkHeapLeOn.refl _ H) hRun1
  rw [ite_eq_right hrl]; simp only [Bool.true_eq_false, ↓reduceIte]
  -- `pChk` then `pES` + `lk_dec`!
  dsimp only [lkExpValCps, lkCps]
  refine ni_tcExprCall_step (LiveR := fun Hx r => ∃ rV, LiveExprIn Hx r rV)
    hHookMono hNeed (Or.inl ⟨rfl, rfl⟩) hRun1
    (fun mw hmw => hTc4.1 rest tp lp ty lps safety le 0#32 H ext ex hBag ed td mw _
      hNeed hty htpR hlps hlpR hmw
      fun r H2 ext2 ex2 hBag2 ed2 td2 le2 err2 m2 hle2 hLive2 hRun2 =>
        ⟨H2, ext2, ex2, hBag2, ed2, td2, le2, err2, hle2, hLive2, hRun2⟩)
    fun ok1 sortE err1 H2 ext2 ex2 hBag2 ed2 td2 le2 es2 m2 hle2 hLive2 hRun2 => ?_
  dsimp only; cases ok1
  · simp only [↓reduceIte]
    exact hCont false err1 H2 ext2 ex2 hBag2 ed2 td2 le2 es2 m2 hle2 hRun2
  simp only [Bool.true_eq_false, ↓reduceIte]
  simp only [↓reduceIte] at hRun2
  obtain ⟨_, sortV, hSortV⟩ := hLive2 rfl
  have hNeed2 : ∀ q, 0 < needRoots q → 0 < bagAdd (bagSingle sortE) rest q :=
    fun q hq => bagAdd_pos_right (hNeed q hq)
  have hSortR : HeapReach H2 (rcSupp (bagAdd (bagSingle sortE) rest)) sortE :=
    TwoZoneReach.root (by dsimp only [rcSupp, bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  have hTy2 : LiveExprIn H2 tp ty := liveExprIn_mono_on hle2 (heapClosed_reach _ _) htpR hty
  have hTpR2 : HeapReach H2 (rcSupp (bagAdd (bagSingle sortE) rest)) tp :=
    heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle2
        (fun _ hq => TwoZoneReach.root hq) tp htpR)
  refine ni_tcExprCall_step (LiveR := fun Hx r => ∃ uV, LiveExprIn Hx r (.sort uV))
    hHookMono hNeed2 (Or.inr ⟨rfl, rfl⟩) hRun2
    (fun mw hmw => hTc4.2.1 (bagAdd (bagSingle sortE) rest) sortE tp sortV safety le2 0#32
      H2 ext2 ex2 hBag2 ed2 td2 mw _ hNeed2 hSortV hSortR (Or.inr ⟨⟨ty, hTy2⟩, hTpR2⟩) hmw
      fun r H3 ext3 ex3 hBag3 ed3 td3 le3 err3 m3 hle3 hLive3 hRun3 =>
        ⟨H3, ext3, ex3, hBag3, ed3, td3, le3, err3, hle3, hLive3, hRun3⟩)
    fun ok2 ens err2 H3 ext3 ex3 hBag3 ed3 td3 le3 es3 m3 hle3 _ hRun3 => ?_
  have hle03 := lkHeapLeOn_reach_trans hle2 (hle3.anti fun _ => heapReach_mono_roots fun _ =>
    bagAdd_pos_right)
  dsimp only; cases ok2
  · simp only [↓reduceIte]
    exact ni_decPtr_step hHookMono hNeed hRun3 fun _ H4 m4 hle4 hRun4 =>
      hCont false err2 H4 ext3 ex3 hBag3 ed3 td3 le3 es3 m4
        (lkHeapLeOn_reach_trans hle03 hle4) hRun4
  simp only [Bool.true_eq_false, ↓reduceIte]
  refine ni_decPtr_step hHookMono hNeed2 hRun3 fun _ H4 m4 hle4 hRun4 =>
    ni_decPtr_step hHookMono hNeed hRun4 fun _ H5 m5 hle5 hRun5 =>
      hCont true 0#32 H5 ext3 ex3 hBag3 ed3 td3 le3 es3 m5
        (lkHeapLeOn_reach_trans hle03 (lkHeapLeOn_reach_trans
          (hle4.anti fun _ => heapReach_mono_roots fun _ => bagAdd_pos_right) hle5)) hRun5

private theorem ni_checkValHasType_step {Ψ_ad : CodeSpecEnv}
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvp valp : BitVec 64}
    {safety le errSlot : BitVec 32} {cv : LkConstantVal} {valV : LkExpr}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop}
    {needRoots rest ex hBag : Bag} {F_out : Mem 64 → Prop} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {H : LkHeapMap} {ext : AllocMap} {m : Mem 64}
    {Q : Post [.bool, i32]}
    (hHookMono : ∀ {HA HB : LkHeapMap} {extA extB : AllocMap} {hB : Bag} {mH : Mem 64},
      LkHeapLeOn (HeapReach HA (rcSupp (bagAdd hB needRoots))) HA HB →
      (∀ q c, (q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨ q = stRaw ∨ q = envRaw) →
        extA q = some c → extB q = some c) →
      (∀ q c, q ∈ mH → extB q = some c → extA q = some c) →
      HookInv (HA, extA) hB mH → HookInv (HB, extB) hB mH)
    (hNeed : ∀ q, 0 < needRoots q → 0 < rest q)
    (hTc4 : v2AdAlignTc4Safe Ψ_ad rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      needRoots F_out)
    (hcv : cv.Realizes H LkPersistMap.empty cvp) (hcvR : HeapReach H (rcSupp rest) cvp)
    (hval : LiveExprIn H valp valV) (hvalR : HeapReach H (rcSupp rest) valp)
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      rest F_out H ext ex hBag ed td le errSlot m)
    (hCont : ∀ (ok : Bool) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (ex' hBag' : Bag) (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (le' es' : BitVec 32)
        (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' le' es' m' → Q (ok, err, ()) m') :
    v2LeanCheckValHasTypeSpec Ψ_ad (rt, envRaw, cvp, valp, safety, opsRaw, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np, lp, tp, hcvC, _, hlps, hty⟩
  have hlpR := ni_reach_child (c := lp) hcvR hcvC (by simp)
  have htpR := ni_reach_child (c := tp) hcvR hcvC (by simp)
  rcases hRun with ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH, hH, hSp, hm⟩
  have hRun0 : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      rest F_out H ext ex hBag ed td le errSlot m :=
    ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH, hH, hSp, hm⟩
  dsimp only [v2LeanCheckValHasTypeSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨hEnv.1.1, not_or.mpr ⟨hcvC.1,
    by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  refine ⟨pChk, pDE, _, by unfold lkAddDeclTcOpsMem at hm; fperm hm, ?_⟩
  by_cases hfn : pChk = 0#64 ∨ pDE = 0#64
  · rw [ite_eq_left hfn]
    exact hCont false 13#32 H ext ex hBag ed td le errSlot m (LkHeapLeOn.refl _ H) hRun0
  rw [ite_eq_right hfn]
  dsimp only [lkCps, v2ExprCheckStructSpec]
  refine ⟨H, ext, bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest))), valV,
    ed.mem (H, ext) envRaw ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
    lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out,
    hInv, hval,
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hvalR,
    ni_extSplit_to_extFramed (rt := rt) (hooks := hooks) (pChk := pChk) (pES := pES)
      (pIP := pIP) (pDE := pDE) (pAI := pAI) (le := le) (errSlot := errSlot) hTc.1 hSp,
    by fperm hm, fun rcS m1 hm1 => ?_⟩
  have hRun1 : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      rest F_out H ext ex hBag ed td le errSlot m1 :=
    ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH, hH, hSp, by fperm hm1⟩
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases hrs : rcS ≠ 0#32
  · rw [ite_eq_left hrs]; simp only [↓reduceIte]
    exact hCont false _ H ext ex hBag ed td le errSlot m1 (LkHeapLeOn.refl _ H) hRun1
  rw [ite_eq_right hrs]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hinv1 := lkTwoZoneExt_to_liveHeapInv (by fperm hm1) hInv.1.2.2.2.2.2.1
  refine ni_checkNoMf hinv1 hval fun rcM => ?_
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases hrm : rcM ≠ 0#32
  · rw [ite_eq_left hrm]; simp only [↓reduceIte]
    exact hCont false _ H ext ex hBag ed td le errSlot m1 (LkHeapLeOn.refl _ H) hRun1
  rw [ite_eq_right hrm]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine ni_checkNoLb hinv1 hval fun rcL => ?_
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases hrl : rcL ≠ 0#32
  · rw [ite_eq_left hrl]; simp only [↓reduceIte]
    exact hCont false _ H ext ex hBag ed td le errSlot m1 (LkHeapLeOn.refl _ H) hRun1
  rw [ite_eq_right hrl]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine ni_liveCtor_fieldGet hinv1 hcvC 1 (by simp) ?_
  refine ni_liveCtor_fieldGet hinv1 hcvC 2 (by simp) ?_
  dsimp only [lkExpValCps, lkCps, List.getElem_cons_zero, List.getElem_cons_succ]
  refine ni_tcExprCall_step (LiveR := fun Hx r => ∃ rV, LiveExprIn Hx r rV)
    hHookMono hNeed (Or.inl ⟨rfl, rfl⟩) hRun1
    (fun mw hmw => hTc4.1 rest valp lp valV lps safety le 0#32 H ext ex hBag ed td mw _
      hNeed hval hvalR hlps hlpR hmw
      fun r H2 ext2 ex2 hBag2 ed2 td2 le2 err2 m2 hle2 hLive2 hRun2 =>
        ⟨H2, ext2, ex2, hBag2, ed2, td2, le2, err2, hle2, hLive2, hRun2⟩)
    fun ok1 valTy err1 H2 ext2 ex2 hBag2 ed2 td2 le2 es2 m2 hle2 hLive2 hRun2 => ?_
  dsimp only; cases ok1
  · simp only [↓reduceIte]
    exact hCont false err1 H2 ext2 ex2 hBag2 ed2 td2 le2 es2 m2 hle2 hRun2
  simp only [Bool.true_eq_false, ↓reduceIte]
  simp only [↓reduceIte] at hRun2
  obtain ⟨_, valTyV, hValTy2⟩ := hLive2 rfl
  have hNeed2 : ∀ q, 0 < needRoots q → 0 < bagAdd (bagSingle valTy) rest q :=
    fun q hq => bagAdd_pos_right (hNeed q hq)
  have hVtR2 : HeapReach H2 (rcSupp (bagAdd (bagSingle valTy) rest)) valTy :=
    TwoZoneReach.root (by dsimp only [rcSupp, bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  have hTy2 : LiveExprIn H2 tp ty := liveExprIn_mono_on hle2 (heapClosed_reach _ _) htpR hty
  have hTpR2 : HeapReach H2 (rcSupp (bagAdd (bagSingle valTy) rest)) tp :=
    heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle2
        (fun _ hq => TwoZoneReach.root hq) tp htpR)
  dsimp only [lkExpBoolCps, lkCps, lkTcIsDefEqExtSpec]
  obtain ⟨mH2, hH2, hSp2, hm2⟩ := hRun2.2.2.2.2.2.2.2
  refine ⟨pDE, ctxRaw, es2, _, by unfold lkAddDeclTcOpsMem at hm2; fperm hm2, fun mw hmw => ?_⟩
  have hRun2w : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      (bagAdd (bagSingle valTy) rest) F_out H2 ext2 ex2 hBag2 ed2 td2 le2 0#32 mw :=
    ⟨hRun2.1, hRun2.2.1, hRun2.2.2.1, hRun2.2.2.2.1, hRun2.2.2.2.2.1, hRun2.2.2.2.2.2.1,
     hRun2.2.2.2.2.2.2.1, mH2, hH2, hSp2,
     by unfold lkAddDeclTcOpsMem; fperm hmw⟩
  refine ⟨fun (res, ()) m3 =>
    ∃ (H3 : LkHeapMap) (ext3 : AllocMap) (ex3 hBag3 : Bag) (ed3 : LkDecodeEnvData)
      (td3 : LkDecodeTcStateData) (le3 err3 : BitVec 32),
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (bagSingle valTy) rest))) H2 H3 ∧
      v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (bagAdd (bagSingle valTy) rest) F_out H3 ext3 ex3 hBag3 ed3 td3 le3 err3 m3,
    hTc4.2.2.2 (bagAdd (bagSingle valTy) rest) valTy tp valTyV ty safety le2 0#32
      H2 ext2 ex2 hBag2 ed2 td2 mw _ hNeed2 hValTy2 hVtR2 hTy2 hTpR2 hRun2w
      (fun _ H3 ext3 ex3 hBag3 ed3 td3 le3 err3 m3 hle3 hRun3 =>
        ⟨H3, ext3, ex3, hBag3, ed3, td3, le3, err3, hle3, hRun3⟩), ?_⟩
  rintro res m3 ⟨H3, ext3, ex3, hBag3, ed3, td3, le3, err3, hle3, hRun3⟩
  have hle03 := lkHeapLeOn_reach_trans hle2 (hle3.anti fun _ => heapReach_mono_roots fun _ =>
    bagAdd_pos_right)
  obtain ⟨_, _, _, hm3⟩ := hRun3.2.2.2.2.2.2.2
  refine ⟨err3, _, by unfold lkAddDeclTcOpsMem at hm3; fperm hm3, ?_⟩
  by_cases he3 : err3 ≠ 0#32
  · rw [ite_eq_left he3]; simp only [↓reduceIte]
    exact ni_decPtr_step hHookMono hNeed hRun3 fun _ H4 m4 hle4 hRun4 =>
      hCont false err3 H4 ext3 ex3 hBag3 ed3 td3 le3 err3 m4
        (lkHeapLeOn_reach_trans hle03 hle4) hRun4
  rw [ite_eq_right he3]; simp only [Bool.true_eq_false, ↓reduceIte]
  cases decide (res ≠ 0#32)
  · simp only [↓reduceIte]
    exact ni_decPtr_step hHookMono hNeed hRun3 fun _ H4 m4 hle4 hRun4 =>
      hCont false 3#32 H4 ext3 ex3 hBag3 ed3 td3 le3 err3 m4
        (lkHeapLeOn_reach_trans hle03 hle4) hRun4
  · simp only [Bool.true_eq_false, ↓reduceIte]
    exact ni_decPtr_step hHookMono hNeed hRun3 fun _ H4 m4 hle4 hRun4 =>
      hCont true 0#32 H4 ext3 ex3 hBag3 ed3 td3 le3 err3 m4
        (lkHeapLeOn_reach_trans hle03 hle4) hRun4

public section

/-- **Master Non-Inductive (`AX`, `DEFN` [safe + unsafe rollback], `THM`, `QUOT`) Aligned
`v2HeapInv` Preservation Theorem (`v2AddDeclNonInd_preserves_align`):**
discharges `v2EnvAddDeclNonIndSpec Ψ_ad` for ALL `4` non-inductive supported declaration kinds
over `v2AdAlignRunMem`, preserving `v2AlignEnvInv`, `v2AlignTcInv`, `v2HeapInv`, `ext`-framing,
AND `LkMpzAllocClosedOn`, leaving ONLY `v2AdAlignTc4Safe` and the `inductDecl` dispatch hook! -/
theorem v2AddDeclNonInd_preserves_align {Ψ_ad : CodeSpecEnv}
    {rt hooks envRaw stRaw declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {d : LkDecl} {H : LkHeapMap} {ext : AllocMap} {needRoots restRoots ex hBag : Bag}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32}
    {F_out : Mem 64 → Prop} {m : Mem 64}
    (hHookMono : ∀ {HA HB : LkHeapMap} {extA extB : AllocMap} {hB : Bag} {mH : Mem 64},
      LkHeapLeOn (HeapReach HA (rcSupp (bagAdd hB needRoots))) HA HB →
      (∀ q c, (q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨ q = stRaw ∨ q = envRaw) →
        extA q = some c → extB q = some c) →
      (∀ q c, q ∈ mH → extB q = some c → extA q = some c) →
      HookInv (HA, extA) hB mH → HookInv (HB, extB) hB mH)
    (hSup : SfSupportedDecl d)
    (hNeed : ∀ q, 0 < needRoots q → 0 < restRoots q)
    (hden : declPtr ≠ 0#64 ∧ d.Realizes H LkPersistMap.empty declPtr)
    (hrootD : 0 < restRoots declPtr)
    (hTc4 : v2AdAlignTc4Safe Ψ_ad rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      needRoots F_out)
    (hIndSafe : ∀ lps nP tys isU, d = .inductDecl lps nP tys isU →
      lkTcAddInductiveExtSpec Ψ_ad (rt, opsRaw, 0#64, envRaw, declPtr, ()) m
        (fun (_ok, _err, ()) m' =>
          ∃ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
            (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (le' es' : BitVec 32),
            LkHeapLeOn (HeapReach H (rcSupp restRoots)) H H' ∧
            v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
              restRoots F_out H' ext' ex' hBag' ed' td' le' es' m')
        (fun _ _ _ _ => False))
    (hRun0 : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      restRoots F_out H ext ex hBag ed td le errSlot m) :
    v2EnvAddDeclNonIndSpec Ψ_ad (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m
      (fun (_rc, ()) m' =>
        ∃ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
          (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (le' es' : BitVec 32),
          LkHeapLeOn (HeapReach H (rcSupp restRoots)) H H' ∧
          v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
            restRoots F_out H' ext' ex' hBag' ed' td' le' es' m')
      (fun _ _ _ _ => False) := by
  have hrtNe := hRun0.1
  have henvNe := hRun0.2.2.2.2.1.1.1
  have hDeclR : HeapReach H (rcSupp restRoots) declPtr := TwoZoneReach.root hrootD
  have hinv0 : LkLiveHeapInv rt H m := by
    obtain ⟨_, _, _, hm0⟩ := hRun0.2.2.2.2.2.2.2
    exact lkTwoZoneExt_to_liveHeapInv (by fperm hm0) hRun0.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  dsimp only [v2EnvAddDeclNonIndSpec, lkCWrapVoidSpec, lkLeanAddDeclExtSpec, lkCps]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe, hden.1⟩⟩)]
  cases d with
  | opaqueDecl _ | mutualDefnDecl _ => exact False.elim hSup
  | axDecl av =>
    rcases av with ⟨cv, isU⟩
    rcases hden.2 with ⟨vp, hdeclC, cvp, hvC, hcv⟩
    have hvpR := ni_reach_child (c := vp) hDeclR hdeclC (by simp)
    have hcvR := ni_reach_child (c := cvp) hvpR hvC (by simp)
    refine ni_liveCtor_objTag hinv0 hdeclC (by decide) ?_
    dsimp only; rw [ite_eq_right (by decide : (0#32 : BitVec 32) ≠ 4#32),
      ite_eq_right (by rw [hdeclC.2.1]; decide), ite_eq_left rfl]
    dsimp only [lkLeanAddAxiomGenSpec]
    rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
      not_or.mpr ⟨hden.1, by rw [hdeclC.2.1]; decide⟩⟩⟩)]
    refine ni_liveCtor_objTag hinv0 hdeclC (by decide) ?_
    dsimp only; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    refine ni_liveCtor_fieldGet hinv0 hdeclC 0 (by simp) ?_
    dsimp only; rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    refine ni_liveCtor_ctorGet0 hinv0 hvC ?_
    refine ni_liveCtor_scalarU8 hinv0 hvC ?_
    dsimp only [lkExpVoidCps, lkCps]
    refine ni_checkConstantVal_step hHookMono hNeed hTc4 hcv hcvR hRun0
      fun ok _ H1 ext1 ex1 hBag1 ed1 td1 le1 es1 m1 hle1 hRun1 => ?_
    dsimp only; cases ok
    · simp only [↓reduceIte]; exact ⟨H1, ext1, ex1, hBag1, ed1, td1, le1, es1, hle1, hRun1⟩
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hCi1 : LiveCInfoIn H1 declPtr (.axInfo ⟨cv, isU⟩) :=
      ⟨vp, ni_ctor_mono_on hle1 hDeclR hdeclC,
       cvp, ni_ctor_mono_on hle1 hvpR hvC,
       liveCValIn_mono_on hle1 (heapClosed_reach _ _) hcvR hcv⟩
    have hDeclR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1
      (fun _ hq => TwoZoneReach.root hq) declPtr hDeclR
    exact ni_envStoreConst_step hHookMono (fun _ h => by cases h) hCi1 hDeclR1 hRun1
      fun _ _ H2 ext2 ed2 m2 hle2 hRun2 =>
        ⟨H2, ext2, ex1, hBag1, ed2, td1, le1, es1, lkHeapLeOn_reach_trans hle1 hle2, hRun2⟩
  | defnDecl dv =>
    rcases dv with ⟨cv, val, hints, safety, all⟩
    rcases hden.2 with ⟨vp, hdeclC, cvp, valp, hp, ap, hvC, hcv, hval, hhi, hall⟩
    have hvpR := ni_reach_child (c := vp) hDeclR hdeclC (by simp)
    have hcvR := ni_reach_child (c := cvp) hvpR hvC (by simp)
    have hvalR := ni_reach_child (c := valp) hvpR hvC (by simp)
    refine ni_liveCtor_objTag hinv0 hdeclC (by decide) ?_
    dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 4#32),
      ite_eq_right (by rw [hdeclC.2.1]; decide),
      ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_left rfl]
    dsimp only [lkLeanAddDefnGenSpec]
    rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
      not_or.mpr ⟨hden.1, by rw [hdeclC.2.1]; decide⟩⟩⟩)]
    refine ni_liveCtor_objTag hinv0 hdeclC (by decide) ?_
    dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
    refine ni_liveCtor_fieldGet hinv0 hdeclC 0 (by simp) ?_
    refine ni_liveCtor_ctorGet0 hinv0 hvC ?_
    refine ni_liveCtor_fieldGet hinv0 hvC 1 (by simp) ?_
    refine ni_liveCtor_scalarU8 hinv0 hvC ?_
    dsimp only; by_cases hsaf0 : (safety.toU8.toNat.toUInt8.toBitVec.setWidth 32) = 0#32
    · rw [ite_eq_left hsaf0, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      dsimp only [lkExpVoidCps, lkCps]
      refine ni_checkConstantVal_step hHookMono hNeed hTc4 hcv hcvR hRun0
        fun ok1 _ H1 ext1 ex1 hBag1 ed1 td1 le1 es1 m1 hle1 hRun1 => ?_
      dsimp only; cases ok1
      · simp only [↓reduceIte]; exact ⟨H1, ext1, ex1, hBag1, ed1, td1, le1, es1, hle1, hRun1⟩
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hCi1 : LiveCInfoIn H1 declPtr (.defnInfo ⟨cv, val, hints, safety, all⟩) :=
        ⟨vp, ni_ctor_mono_on hle1 hDeclR hdeclC,
         ni_liveDefnVal_monoOn hle1 hvpR ⟨cvp, valp, hp, ap, hvC, hcv, hval, hhi, hall⟩⟩
      have hDeclR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1
        (fun _ hq => TwoZoneReach.root hq) declPtr hDeclR
      refine ni_envStoreConst_step hHookMono (fun _ h => by cases h) hCi1 hDeclR1 hRun1
        fun ok2 _ H2 ext2 ed2 m2 hle2 hRun2 => ?_
      have hle02 := lkHeapLeOn_reach_trans hle1 hle2
      dsimp only; cases ok2
      · simp only [↓reduceIte]; exact ⟨H2, ext2, ex1, hBag1, ed2, td1, le1, es1, hle02, hRun2⟩
      simp only [Bool.true_eq_false, ↓reduceIte,
        ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      have hcv2 := liveCValIn_mono_on hle02 (heapClosed_reach _ _) hcvR hcv
      have hval2 := liveExprIn_mono_on hle02 (heapClosed_reach _ _) hvalR hval
      have hcvR2 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle02
        (fun _ hq => TwoZoneReach.root hq) cvp hcvR
      have hvalR2 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle02
        (fun _ hq => TwoZoneReach.root hq) valp hvalR
      refine ni_checkValHasType_step hHookMono hNeed hTc4 hcv2 hcvR2 hval2 hvalR2 hRun2
        fun ok3 _ H3 ext3 ex3 hBag3 ed3 td3 le3 es3 m3 hle3 hRun3 => ?_
      have hle03 := lkHeapLeOn_reach_trans hle02 hle3
      dsimp only; cases ok3
      · simp only [↓reduceIte]
        rcases cv with ⟨nm, lps, ty⟩
        rcases hcv with ⟨np, lp, tp, hcvC, hnm, _, _⟩
        have hnpR := ni_reach_child (c := np) hcvR hcvC (by simp)
        have hinv3 : LkLiveHeapInv rt H3 m3 := by
          obtain ⟨_, _, _, hm3⟩ := hRun3.2.2.2.2.2.2.2
          exact lkTwoZoneExt_to_liveHeapInv (by fperm hm3) hRun3.2.2.2.2.2.2.1.1.2.2.2.2.2.1
        refine ni_liveCtor_fieldGet hinv3 (ni_ctor_mono_on hle03 hcvR hcvC)
          0 (by simp) ?_
        have hnm3 := liveNameIn_mono_on hle03 (heapClosed_reach _ _) hnpR hnm
        have hnpR3 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle03
          (fun _ hq => TwoZoneReach.root hq) np hnpR
        exact ni_envErase_step hHookMono hNeed hnm3 hnpR3 hRun3
          fun _ H4 ed4 m4 hle4 hRun4 =>
            ⟨H4, ext3, ex3, hBag3, ed4, td3, le3, es3, lkHeapLeOn_reach_trans hle03 hle4, hRun4⟩
      · simp only [Bool.true_eq_false, ↓reduceIte]
        exact ⟨H3, ext3, ex3, hBag3, ed3, td3, le3, es3, hle03, hRun3⟩
    · rw [ite_eq_right hsaf0, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      dsimp only [lkExpVoidCps, lkCps]
      refine ni_checkConstantVal_step hHookMono hNeed hTc4 hcv hcvR hRun0
        fun ok1 _ H1 ext1 ex1 hBag1 ed1 td1 le1 es1 m1 hle1 hRun1 => ?_
      dsimp only; cases ok1
      · simp only [↓reduceIte]; exact ⟨H1, ext1, ex1, hBag1, ed1, td1, le1, es1, hle1, hRun1⟩
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hcv1 := liveCValIn_mono_on hle1 (heapClosed_reach _ _) hcvR hcv
      have hval1 := liveExprIn_mono_on hle1 (heapClosed_reach _ _) hvalR hval
      have hcvR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1
        (fun _ hq => TwoZoneReach.root hq) cvp hcvR
      have hvalR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1
        (fun _ hq => TwoZoneReach.root hq) valp hvalR
      refine ni_checkValHasType_step hHookMono hNeed hTc4 hcv1 hcvR1 hval1 hvalR1 hRun1
        fun ok2 _ H2 ext2 ex2 hBag2 ed2 td2 le2 es2 m2 hle2 hRun2 => ?_
      have hle02 := lkHeapLeOn_reach_trans hle1 hle2
      dsimp only; cases ok2
      · simp only [↓reduceIte]; exact ⟨H2, ext2, ex2, hBag2, ed2, td2, le2, es2, hle02, hRun2⟩
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hCi2 : LiveCInfoIn H2 declPtr (.defnInfo ⟨cv, val, hints, safety, all⟩) :=
        ⟨vp, ni_ctor_mono_on hle02 hDeclR hdeclC,
         ni_liveDefnVal_monoOn hle02 hvpR ⟨cvp, valp, hp, ap, hvC, hcv, hval, hhi, hall⟩⟩
      have hDeclR2 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle02
        (fun _ hq => TwoZoneReach.root hq) declPtr hDeclR
      exact ni_envStoreConst_step hHookMono (fun _ h => by cases h) hCi2 hDeclR2 hRun2
        fun _ _ H3 ext3 ed3 m3 hle3 hRun3 =>
          ⟨H3, ext3, ex2, hBag2, ed3, td2, le2, es2, lkHeapLeOn_reach_trans hle02 hle3, hRun3⟩
  | thmDecl tv =>
    rcases tv with ⟨cv, val, all⟩
    rcases hden.2 with ⟨vp, hdeclC, cvp, valp, ap, hvC, hcv, hval, hall⟩
    have hvpR := ni_reach_child (c := vp) hDeclR hdeclC (by simp)
    have hcvR := ni_reach_child (c := cvp) hvpR hvC (by simp)
    have hvalR := ni_reach_child (c := valp) hvpR hvC (by simp)
    refine ni_liveCtor_objTag hinv0 hdeclC (by decide) ?_
    dsimp only; rw [ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 4#32),
      ite_eq_right (by rw [hdeclC.2.1]; decide),
      ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 0#32),
      ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 1#32), ite_eq_left rfl]
    dsimp only [lkLeanAddThmGenSpec]
    rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
      not_or.mpr ⟨hden.1, by rw [hdeclC.2.1]; decide⟩⟩⟩)]
    refine ni_liveCtor_objTag hinv0 hdeclC (by decide) ?_
    dsimp only; rw [ite_eq_right (by decide : ¬ (2#32 : BitVec 32) ≠ 2#32)]
    refine ni_liveCtor_fieldGet hinv0 hdeclC 0 (by simp) ?_
    dsimp only; rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_right hRun0.2.2.1]
    obtain ⟨_, _, _, hm0⟩ := hRun0.2.2.2.2.2.2.2
    refine ⟨pIP, _, by unfold lkAddDeclTcOpsMem at hm0; fperm hm0, ?_⟩
    by_cases hip : pIP = 0#64
    · rw [ite_eq_left hip]
      exact ⟨H, ext, ex, hBag, ed, td, le, errSlot, LkHeapLeOn.refl _ H, hRun0⟩
    rw [ite_eq_right hip]
    refine ni_liveCtor_ctorGet0 hinv0 hvC ?_
    rcases cv with ⟨nm, lps, ty⟩
    rcases hcv with ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩
    have htpR := ni_reach_child (c := tp) hcvR hcvC (by simp)
    refine ni_liveCtor_fieldGet hinv0 hcvC 2 (by simp) ?_
    refine ni_liveCtor_fieldGet hinv0 hvC 1 (by simp) ?_
    dsimp only [lkExpVoidCps, lkCps]
    refine ni_checkConstantVal_step (cv := ⟨nm, lps, ty⟩) hHookMono hNeed hTc4
      ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩ hcvR hRun0
      fun ok1 _ H1 ext1 ex1 hBag1 ed1 td1 le1 es1 m1 hle1 hRun1 => ?_
    dsimp only; cases ok1
    · simp only [↓reduceIte]; exact ⟨H1, ext1, ex1, hBag1, ed1, td1, le1, es1, hle1, hRun1⟩
    simp only [Bool.true_eq_false, ↓reduceIte]
    dsimp only [lkExpBoolCps, lkCps, lkTcIsPropExtSpec]
    have hty1 := liveExprIn_mono_on hle1 (heapClosed_reach _ _) htpR hty
    have htpR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1
      (fun _ hq => TwoZoneReach.root hq) tp htpR
    obtain ⟨mH1, hH1, hSp1, hm1⟩ := hRun1.2.2.2.2.2.2.2
    refine ⟨pIP, ctxRaw, es1, _, by unfold lkAddDeclTcOpsMem at hm1; fperm hm1, fun mw hmw => ?_⟩
    have hRun1w : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        restRoots F_out H1 ext1 ex1 hBag1 ed1 td1 le1 0#32 mw :=
      ⟨hRun1.1, hRun1.2.1, hRun1.2.2.1, hRun1.2.2.2.1, hRun1.2.2.2.2.1, hRun1.2.2.2.2.2.1,
       hRun1.2.2.2.2.2.2.1, mH1, hH1, hSp1,
       by unfold lkAddDeclTcOpsMem; fperm hmw⟩
    refine ⟨fun (res, ()) m2 =>
      ∃ (H2 : LkHeapMap) (ext2 : AllocMap) (ex2 hBag2 : Bag) (ed2 : LkDecodeEnvData)
        (td2 : LkDecodeTcStateData) (le2 err2 : BitVec 32),
        LkHeapLeOn (HeapReach H1 (rcSupp restRoots)) H1 H2 ∧
        v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          restRoots F_out H2 ext2 ex2 hBag2 ed2 td2 le2 err2 m2,
      hTc4.2.2.1 restRoots tp ty 1#32 le1 0#32 H1 ext1 ex1 hBag1 ed1 td1 mw _
        hNeed hty1 htpR1 hRun1w
        (fun _ H2 ext2 ex2 hBag2 ed2 td2 le2 err2 m2 hle2 hRun2 =>
          ⟨H2, ext2, ex2, hBag2, ed2, td2, le2, err2, hle2, hRun2⟩), ?_⟩
    rintro res m2 ⟨H2, ext2, ex2, hBag2, ed2, td2, le2, err2, hle2, hRun2⟩
    have hle02 := lkHeapLeOn_reach_trans hle1 hle2
    obtain ⟨_, _, _, hm2⟩ := hRun2.2.2.2.2.2.2.2
    refine ⟨err2, _, by unfold lkAddDeclTcOpsMem at hm2; fperm hm2, ?_⟩
    by_cases he2 : err2 ≠ 0#32
    · rw [ite_eq_left he2]; simp only [↓reduceIte]
      exact ⟨H2, ext2, ex2, hBag2, ed2, td2, le2, err2, hle02, hRun2⟩
    rw [ite_eq_right he2]; simp only [Bool.true_eq_false, ↓reduceIte]
    cases decide (res ≠ 0#32)
    · simp only [↓reduceIte]; exact ⟨H2, ext2, ex2, hBag2, ed2, td2, le2, err2, hle02, hRun2⟩
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hcv2 : LkConstantVal.Realizes H2 LkPersistMap.empty ⟨nm, lps, ty⟩ cvp :=
      liveCValIn_mono_on hle02 (heapClosed_reach _ _) hcvR
        ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩
    have hval2 := liveExprIn_mono_on hle02 (heapClosed_reach _ _) hvalR hval
    have hcvR2 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle02
      (fun _ hq => TwoZoneReach.root hq) cvp hcvR
    have hvalR2 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle02
      (fun _ hq => TwoZoneReach.root hq) valp hvalR
    refine ni_checkValHasType_step hHookMono hNeed hTc4 hcv2 hcvR2 hval2 hvalR2 hRun2
      fun ok3 _ H3 ext3 ex3 hBag3 ed3 td3 le3 es3 m3 hle3 hRun3 => ?_
    have hle03 := lkHeapLeOn_reach_trans hle02 hle3
    dsimp only; cases ok3
    · simp only [↓reduceIte]; exact ⟨H3, ext3, ex3, hBag3, ed3, td3, le3, es3, hle03, hRun3⟩
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hCi3 : LiveCInfoIn H3 declPtr (.thmInfo ⟨⟨nm, lps, ty⟩, val, all⟩) :=
      ⟨vp, ni_ctor_mono_on hle03 hDeclR hdeclC,
       ni_liveThmVal_monoOn hle03 hvpR
         ⟨cvp, valp, ap, hvC, ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩, hval, hall⟩⟩
    have hDeclR3 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle03
      (fun _ hq => TwoZoneReach.root hq) declPtr hDeclR
    exact ni_envStoreConst_step hHookMono (fun _ h => by cases h) hCi3 hDeclR3 hRun3
      fun _ _ H4 ext4 ed4 m4 hle4 hRun4 =>
        ⟨H4, ext4, ex3, hBag3, ed4, td3, le3, es3, lkHeapLeOn_reach_trans hle03 hle4, hRun4⟩
  | quotDecl =>
    have hd9 : declPtr = 9#64 := hden.2
    subst hd9
    dsimp only [lkObjTagSpec]; rw [ite_eq_left (by decide)]
    have h4eq : (lkUnbox 9#64).setWidth 32 = 4#32 := by decide
    rw [h4eq, ite_eq_left rfl, ite_eq_right (by decide : ¬ (9#64 : BitVec 64) ≠ 9#64)]
    rcases hRun0 with ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH, hH, hSp, hm⟩
    dsimp only [v2EnvAddQuotSpec]; rw [ite_eq_right (not_or.mpr ⟨hrtNe, hEnv.1.1⟩)]
    obtain ⟨mT, hm1, hT⟩ := ni_sep_tighten (by fperm hm :
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) m)
    let RestF := lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out
    let RnoE := bagAdd ex (bagAdd td.bag (bagAdd hBag restRoots))
    have hInvB : v2HeapInv H (bagAdd ed.bag RnoE) :=
      v2HeapInv_weaken (fun q => by dsimp only [RnoE, bagAdd]; omega) hInv
    have hEnvSp := ni_extSplit_to_envSplit (rt := rt) (hooks := hooks) (ctxRaw := ctxRaw)
      (opsRaw := opsRaw) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI)
      (le := le) (errSlot := errSlot) hTc.1 hT hSp
    refine ⟨H, ext, RnoE, ed,
      Eq mT ⋆ Eq mH ⋆ lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out,
      hEnv, hInvB, hEnvSp, by fperm hm1,
      fun rc H1 ext1 ed1 m1 hle1 hKeep hNew _ hEnv1 hInv1 hm1' => ?_⟩
    have hKeepT : ∀ q c, q ∈ mT → ext q = some c → ext1 q = some c := fun q c hq hqc =>
      hKeep q c (Or.inr fun _ hF => sep_mem_of_left
        (by fperm hF : (Eq mT ⋆ (Eq mH ⋆ RestF)) _) fun _ he => he ▸ hq) hqc
    have hKeepH : ∀ q c, (q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨ q = stRaw ∨ q = envRaw) →
        ext q = some c → ext1 q = some c :=
      fun q c hq hqc => by
        rcases hq with hq | rfl | rfl | rfl | rfl
        · exact hKeep q c (Or.inr fun _ hF => sep_mem_of_left
            (by fperm hF : (Eq mH ⋆ (Eq mT ⋆ RestF)) _) fun _ he => he ▸ hq) hqc
        · exact hKeep q c (Or.inr fun _ hF => sep_mem_of_left
            (by fperm hF : (lkSfCtxMem q stRaw hooks 64#64 128#64 le 0#32 ⋆ (Eq mT ⋆ Eq mH ⋆
              lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI q errSlot 0#32 ⋆ F_out)) _)
            fun _ hc => ni_ctxMem_base hc) hqc
        · exact hKeep q c (Or.inr fun _ hF => sep_mem_of_left
            (by fperm hF : (lkAddDeclTcOpsMem q pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
              (Eq mT ⋆ Eq mH ⋆ lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ F_out)) _)
            fun _ ho => ni_opsMem_base ho) hqc
        · exact hKeepT q c (by
            unfold LkDecodeTcStateData.mem at hT
            exact sep_mem_of_left (by fperm hT : (cell64 q rt ⋆ _) _) fun _ hc =>
              region_mem_base (by decide) (cell_to_region (b := 8) hc)) hqc
        · exact hKeep q c (Or.inl rfl) hqc
    have hleT : LkHeapLeOn (HeapReach H (rcSupp td.bag)) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [RnoE, rcSupp, bagAdd] at hq ⊢; omega
    have hleHN : LkHeapLeOn (HeapReach H (rcSupp (bagAdd hBag needRoots))) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [RnoE, rcSupp, bagAdd] at hq ⊢
        by_cases h1 : 0 < hBag q; · omega
        · have h2 := hNeed q (by omega); omega
    have hleR : LkHeapLeOn (HeapReach H (rcSupp restRoots)) H H1 :=
      hle1.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [RnoE, rcSupp, bagAdd] at hq ⊢; omega
    have hBackH : ∀ q c, q ∈ mH → ext1 q = some c → ext q = some c := fun q c hq hqc => by
      rcases hNew q c hqc with ⟨hneE, rfl⟩ | ⟨_, hOld⟩
      · exfalso
        obtain ⟨mE1, mR1, _, hd1, hE1m, hR1m⟩ := sep_iff.mp (by fperm hm1' :
          (ed1.mem (H1, ext1) envRaw ⋆ (Eq mH ⋆ _)) m1)
        have h1m : ed1.es ∈ mE1 := by
          unfold LkDecodeEnvData.mem at hE1m; rw [ite_eq_right hneE] at hE1m
          cases ht : ed1.tokEs with
          | none => rw [ht] at hE1m; exact False.elim hE1m
          | some c0 =>
            rw [ht] at hE1m; obtain ⟨hsl, hraw, hsp⟩ := hE1m
            exact sep_mem_of_left (by fperm hsp :
              ((lkEnvSlots ed1.es ed1.slots ⋆
                lkDecodeModel.rawSlack ed1.es (ed1.cap.toNat * 32) c0) ⋆ _) mE1) fun _ hS => by
              cases hs : ed1.slots with
              | nil =>
                have hc0 : ed1.cap.toNat = 0 := by rw [← hsl, hs]; rfl
                rw [hs, hc0] at hS; simp only [lkEnvSlots, Nat.zero_mul] at hS
                dsimp only [lkDecodeModel, UnivDecodeBridgeWpBase.lkDecodeRawSlack] at hS
                simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hS
                exact region_mem_base (by have := hraw.2.2.2.1; omega) hS
              | cons s _ =>
                rw [hs] at hS; unfold lkEnvSlots LkEnvSlot.atPtr at hS
                exact sep_mem_of_left (by fperm hS : (cell64 ed1.es s.name ⋆ _) _) fun _ hc =>
                  region_mem_base (by decide) (cell_to_region (b := 8) hc)
        have h2m : ed1.es ∈ mR1 := sep_mem_of_left hR1m fun _ he => he ▸ hq
        have := ExtHashMap.mem_inter_iff.mpr ⟨h1m, h2m⟩
        rw [← ExtHashMap.inter_eq, hd1] at this; exact ExtHashMap.not_mem_empty this
      · exact hOld
    have hT1 := ni_tcMem_preserve (HB := H1) hKeepT hT
    have hH1 := hHookMono hleHN hKeepH hBackH hH
    have hm1a : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ ed1.mem (H1, ext1) envRaw ⋆
        td.mem (H1, ext1) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆ RestF) m1 := by
      have h1 := sep_mono (P := Eq mT) (fun _ he => he ▸ hT1) (by fperm hm1')
      fperm h1
    have hInv1' :
        v2HeapInv H1 (bagAdd ex (bagAdd ed1.bag (bagAdd td.bag (bagAdd hBag restRoots)))) :=
      v2HeapInv_weaken (fun q => by dsimp only [RnoE, bagAdd]; omega) hInv1
    dsimp only [lkCps, lkExpectOkRcSpec]
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc]
      exact ⟨H1, ext1, ex, hBag, ed1, td, le, errSlot, hleR,
        ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv1, ni_alignTcInv_mono hTc hleT, hInv1',
         mH, hH1, ni_extSplit_of_add hSp hNew,
         by dsimp only [RestF] at hm1a; fperm hm1a⟩⟩
    · rw [ite_eq_right hrc]
      exact ⟨H1, ext1, ex, hBag, ed1, td, le, errSlot, hleR,
        ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv1, ni_alignTcInv_mono hTc hleT, hInv1',
         mH, hH1, ni_extSplit_of_add hSp hNew,
         by dsimp only [RestF] at hm1a; fperm hm1a⟩⟩
  | inductDecl lps nP tys isU =>
    rcases hden.2 with ⟨_, _, _, hdeclC, _⟩
    refine ni_liveCtor_objTag hinv0 hdeclC (by decide) ?_
    dsimp only; rw [ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 4#32),
      ite_eq_right (by rw [hdeclC.2.1]; decide),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 0#32),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 1#32),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 2#32),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 3#32),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 5#32), ite_eq_left rfl]
    exact hIndSafe lps nP tys isU rfl

/-- Monotonicity of `v2EnvAddDeclNonIndSpec Ψ` in its postcondition (`SpecMono`). -/
theorem v2EnvAddDeclNonIndSpec_mono {Ψ : CodeSpecEnv} : SpecMono (v2EnvAddDeclNonIndSpec Ψ) := by
  have hFalseM : SpecMono (fun (_ : Tup Val [i64, i64, i64, i64, i32, i64]) (_ : Mem 64)
      (_ : Post [.bool, i32]) (_ : XPost) => False) := fun _ _ _ _ _ _ h _ => False.elim h
  have hStoreM : SpecMono (lkEnvStoreConstSpec v2EnvAddConstSpec (fun _ _ _ _ => False)
      v2EnvUpdateCleanSingleSpec) := by
    rintro ⟨rt, pool, env, ci, check, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkEnvStoreConstSpec] at h ⊢
    by_cases hc : check ≠ 0#32
    · rw [ite_eq_left hc] at h ⊢
      refine lkCps_mono ni_addConst_mono h fun ⟨rc, ⟨⟩⟩ m' hr => ?_
      by_cases hrc : rc ≠ 0#32
      · rw [ite_eq_left hrc] at hr ⊢; exact hi _ _ hr
      · rw [ite_eq_right hrc, ite_eq_left hc] at hr ⊢
        exact lkCps_mono ni_updClean_mono hr fun _ _ => hi _ _
    · rw [ite_eq_right hc] at h ⊢; exact False.elim h
  have hCvM := v2LeanCheckConstantValSpec_mono Ψ
  have hVtM := v2LeanCheckValHasTypeSpec_mono Ψ
  have hAdM := lkLeanAddDeclExtSpec_mono Ψ v2EnvAddQuotSpec_mono
    (lkLeanAddAxiomGenSpec_mono hCvM hStoreM)
    (lkLeanAddDefnGenSpec_mono hCvM hVtM hStoreM ni_erase_mono)
    (lkLeanAddThmGenSpec_mono Ψ hCvM hVtM hStoreM) hFalseM hFalseM
  rintro xs m Q1 Q2 X1 X2 h hi
  exact hAdM xs m _ _ X1 X2 h fun ⟨ok, err, ⟨⟩⟩ m' hr => by
    dsimp only at hr ⊢; cases ok <;> exact hi _ _ hr

end

#assert_std3 v2TcExprCallSpec
#assert_std3 v2LeanCheckConstantValSpec
#assert_std3 v2LeanCheckValHasTypeSpec
#assert_std3 v2EnvAddDeclNonIndSpec
#assert_std3 v2EnvAddDeclNonIndSpec_mono
#assert_std3 v2AdPost_has_env_add_decl_v2
#assert_std3 v2AdAlignRunMem
#assert_std3 v2AdAlignTc4Safe
#assert_std3 v2AddDeclNonInd_preserves_align

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesNonInd
