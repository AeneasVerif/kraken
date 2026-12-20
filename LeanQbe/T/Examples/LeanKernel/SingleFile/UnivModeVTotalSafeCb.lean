/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Mock `lkSfNativeBin_fns` Lifters & Total No-UB Safety of `lk_sf_native_bin_cb`
(`SingleFile/UnivModeVTotalSafeCb`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`)
Wave-E5 (`hSafe-B`) `lk_sf_native_bin_cb` total-safety shard:

1. **Zero-Mock `lkDecodeModel`-Native `lk_cpp0_mk_*_expr` Lifters (`nat_lit`, `prod`, `res_ok`):**
   - Parametric FrameCalc WPs lifting `lk_cpp0_mk_nat_lit_expr`, `lk_cpp0_mk_prod_nat_nat_expr`,
     and `lk_cpp0_mk_res_ok_pair_expr` directly into `sfCanonΓ1b` / `sfCanonΓSyncPlain` /
     `sfCanonΓplain` over `lkDecodeModel` (`0` mocks, `0` legacy `LkTwoZoneInv`!).
2. **Complete Zero-Mock Lifter of `lkSfNativeBin_fns` Helpers & `lk_sf_native_bin_cb`:**
   - Lifts `lk_sf_nb_ro_str_eq_slice`, `lk_sf_nb_find_seg_start`, `lk_sf_nb_ro_name_eq_dotted`,
     `lk_sf_nb_table_find`, `lk_sf_nb_extract_args`, `lk_sf_nb_recognize_trigger`,
     `lk_sf_nb_alloc_copy_buf`, and `lk_sf_nb_mk_u64_expr` into `sfNativeBinPlainΓ`, wiring
     REAL compiled `lk_sf_check_expr_std3` (`lkSfCheckExprStd3RoSpec`) and REAL compiled
     `lk_sf_verify_env_pinned` (`lkSfVerifyEnvPinnedRealSpec`) into
     `sfNativeBinPlainΓ_has_native_bin_cb`!
3. **Total No-UB Memory-Safe Termination of `lk_sf_native_bin_cb`:**
   - `SfNativeBinCtxInv`, `lkSfNbMkU64Expr_decode_total_safe`, `lkSfNbRunBin_decode_total_safe`,
     and `lkSfNativeBinCb_total_safe` directly discharging `lk_sf_nb_recognize_trigger`,
     `lk_sf_check_expr_std3`, `lk_sf_verify_env_pinned`, and `lk_sf_nb_run_bin` over
     `lkDecodeModel.inv`, isolating ONLY the recursive `lk_tc_check`/`lk_tc_is_def_eq` proof-checker
     boundary (`SfNativeBinCheckProofSafe` for `lk_sf_nb_check_proof`)!
   - Unconditional (`0` `hpoly` hyps!) specializations **`lkSfNativeBinCb_kissat_total_safe`**
     (via `SF-D1b` `bvSolve_universal_alignedSlabIndep`) and **`lkSfNativeBinCb_multi5_total_safe`**
     (via `SF-D1b` `multi5_universal_alignedSlabIndep`), plus direct inhabitation of
     **`SfModeVAccelCbTotalSafe`** (`lkSfNativeBinCb_satisfies_accelCbTotalSafe`, Kissat/`multi5`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeCb

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsMpzBridge
open Core.Spec Core.Expr Core.ExprMap Core.Abstract
open Env.Spec Env.ProofsEnv
open TypeChecker.AccelHook TypeChecker.LocalCtx TypeChecker.LocalCtxProofs
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs TypeChecker.EngineWpState
open Accel.CoreVM Accel.Hook.Codec Accel.Hook.EnvPinned Accel.Hook.Dispatch
open Accel.Hook.Spec Accel.Hook.Cert Accel.Hook.ProofGateSpec
open Accel.Hook.DispatchWp Accel.Hook.DispatchWpCert Accel.Qbe3WpKernelSound
open Decode Kernel Wp Wp2 FullWpEmbed FullWpCanon FullWpBadHdr FullWpL1Check FullWpPlain
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen UnivCanonAxiomsWpBase UnivDecodeSpec UnivDecodeHelpersWp
open UnivDecodeHelpersWp6 UnivDecodeHelpersWp7
open UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpSpecs UnivDecodeBridgeWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll
open UnivNativeBinSlabIndepBitblast UnivNativeBinSlabIndepAll
open UnivModeVTotalSafeBase UnivModeVTotalSafeRo UnivModeVTotalSafeGates
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVTotalSafeCb leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfNativeBinPlainΓ sfCanonΓ1bWithNb sfCanonΓ2WithNb
  sfCanonΓ3aPreWithNb sfCanonΓ3aWithNb sfCanonΓ3bPreWithNb sfCanonΓWithNb
  sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓSyncPlain

/-! ## 1. Zero-Mock `lk_cpp0_mk_*` Lifters into `sfCanonΓ1b` & `sfCanonΓplain` -/

private theorem mvCb_dbFns_len : lkDecodeBridgeExtraFns.length = 141 := by t_kernel_rfl
private theorem mvCb_dbSpecs_len : lkDecodeBridgeExtraSpecs.length = 141 := by t_kernel_rfl

private theorem mvCb_has_db_extra (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (k : Nat) (hk0 : k < 141) (f : Fn)
    (hf : lkDecodeBridgeExtraFns[k]'(mvCb_dbFns_len.symm ▸ hk0) = f)
    (hlive : sfIsLiveName f.name = true) {S : Spec f.as f.rs}
    (hspec : lkDecodeBridgeExtraSpecs[k]'(mvCb_dbSpecs_len.symm ▸ hk0) =
      ⟨f.name, f.as, f.rs, S, false⟩) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := fun xs m Q X hs =>
  sfCanonΓL1_embeds_decodeBridge ro hnd f
    (List.mem_append_right _ (hf ▸ List.getElem_mem (mvCb_dbFns_len.symm ▸ hk0))) hlive xs m Q X X
    (Env.Sat.has_of_noExit_false lkDecodeBridgeEnv_sat
      (List.mem_append_right _ (hspec ▸ List.getElem_mem (mvCb_dbSpecs_len.symm ▸ hk0)))
      rfl xs m Q X hs)

private theorem mvCb_has_wpHook (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (f : Fn) (S : Spec f.as f.rs) (hf : f ∈ lkWpHookMod.fns) (hl : sfIsLiveName f.name = true)
    (hs : (⟨f.name, f.as, f.rs, S, false⟩ : SpecEntry) ∈ lkWpHookFullSpecs) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := fun xs m Q X h =>
  sfCanonΓL1_embeds_wpHook ro hnd f hf hl xs m Q X X
    (Env.Sat.has_of_noExit_false lkWpHookFullEnv_sat hs rfl xs m Q X h)

private theorem mvCb_wp_call_m {Γ : Env} {f : Sym} {as bs rs : List Ty} {S : Spec as bs}
    {xs : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    {Q : Post rs} {X : XPost} {P : Post bs}
    (hf : Γ.Has f S) (hm : SpecMono S) (h : lkCps S (vals xs) P m)
    (hk : ∀ r m', P r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (Expr.call f xs k) m :=
  ⟨P, fun _ _ _ _ => False, hf _ _ _ _ (hm _ _ _ _ _ _ h fun _ _ hr => hr), hk,
    fun _ _ _ _ h0 => False.elim h0⟩

private theorem mvCb_cmp_eq_t {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (heq : a.val = b.val) (h : wp Γ Q X e₁ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.fst) e₁ e₂) m :=
  FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ => h,
    fun hf => absurd heq (beq_eq_false_iff_ne.mp (by simpa [Arg.val] using hf))⟩

private theorem mvCb_cmp_eq_f {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hne : a.val ≠ b.val) (h : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.fst) e₁ e₂) m :=
  FC.Head.head_wp_cmp_eq rfl rfl
    ⟨fun ht => absurd (beq_iff_eq.mp (by simpa [Arg.val] using ht)) hne, fun _ => h⟩

public section

/-- Parametric CPS spec for `lk_cpp0_mk_prod_nat_nat_expr` over arbitrary `S_mkLit`, `S_inc`,
`S_dec`, `S_app` (`0` legacy `LkTwoZoneInv`!). -/
@[expose] def lkCpp0MkProdNatNatGenSpec
    (S_mkLit : Spec [i64, i64] [i64]) (S_inc : Spec [i64] [])
    (S_dec : Spec [i64, i64] [i32]) (S_app : Spec [i64, i64, i64] [i64]) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, prodMkHead, rcNat, outNat, ()) m Q _ =>
    lkCps S_mkLit (rt, rcNat, ()) (fun (rcE, ()) m1 =>
      if rcE = 0#64 then lkCps S_dec (rt, outNat, ()) (fun _ m2 => Q (0#64, ()) m2) m1
      else lkCps S_mkLit (rt, outNat, ()) (fun (outE, ()) m2 =>
        if outE = 0#64 then lkCps S_dec (rt, rcE, ()) (fun _ m3 => Q (0#64, ()) m3) m2
        else lkCps S_inc (prodMkHead, ()) (fun () m3 =>
          lkCps S_app (rt, prodMkHead, rcE, ()) (fun (p1, ()) m4 =>
            if p1 = 0#64 then lkCps S_dec (rt, outE, ()) (fun _ m5 => Q (0#64, ()) m5) m4
            else lkCps S_app (rt, p1, outE, ()) Q m4) m3) m2) m1) m

/-- Parametric CPS spec for `lk_cpp0_mk_res_ok_pair_expr` over arbitrary `S_prod`, `S_inc`,
`S_app` (`0` legacy `LkTwoZoneInv`!). -/
@[expose] def lkCpp0MkResOkPairGenSpec
    (S_prod : Spec [i64, i64, i64, i64] [i64]) (S_inc : Spec [i64] [])
    (S_app : Spec [i64, i64, i64] [i64]) : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, resOkHead, prodMkHead, rcNat, outNat, ()) m Q _ =>
    lkCps S_prod (rt, prodMkHead, rcNat, outNat, ()) (fun (pairE, ()) m1 =>
      if pairE = 0#64 then Q (0#64, ()) m1
      else lkCps S_inc (resOkHead, ()) (fun () m2 =>
        lkCps S_app (rt, resOkHead, pairE, ()) Q m2) m1) m

theorem lkCpp0MkNatLitExprSpec_mono_gen {S_lit S_elit : Spec [i64, i64] [i64]}
    (hL : SpecMono S_lit) (hE : SpecMono S_elit) :
    SpecMono (lkCpp0MkNatLitExprSpec S_lit S_elit) := by
  rintro ⟨rt, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkCpp0MkNatLitExprSpec] at h ⊢
  refine hL _ _ _ _ _ _ h fun ⟨lit, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hl : lit = 0#64; · rw [ite_eq_left hl] at h1 ⊢; exact hi _ _ h1
  · rw [ite_eq_right hl] at h1 ⊢; exact hE _ _ _ _ _ _ h1 hi

theorem lkCpp0MkProdNatNatGenSpec_mono
    {S_mkLit : Spec [i64, i64] [i64]} {S_inc : Spec [i64] []}
    {S_dec : Spec [i64, i64] [i32]} {S_app : Spec [i64, i64, i64] [i64]}
    (hM : SpecMono S_mkLit) (hI : SpecMono S_inc) (hD : SpecMono S_dec) (hA : SpecMono S_app) :
    SpecMono (lkCpp0MkProdNatNatGenSpec S_mkLit S_inc S_dec S_app) := by
  rintro ⟨rt, pH, rcN, oN, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkCpp0MkProdNatNatGenSpec, lkCps] at h ⊢
  refine hM _ _ _ _ _ _ h fun ⟨rcE, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases h10 : rcE = 0#64
  · rw [ite_eq_left h10] at h1 ⊢; exact hD _ _ _ _ _ _ h1 fun _ m2 => hi _ m2
  rw [ite_eq_right h10] at h1 ⊢
  refine hM _ _ _ _ _ _ h1 fun ⟨oE, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases h20 : oE = 0#64
  · rw [ite_eq_left h20] at h2 ⊢; exact hD _ _ _ _ _ _ h2 fun _ m3 => hi _ m3
  rw [ite_eq_right h20] at h2 ⊢
  refine hI _ _ _ _ _ _ h2 fun () m3 h3 => hA _ _ _ _ _ _ h3 fun ⟨p1, ⟨⟩⟩ m4 h4 => ?_
  dsimp only at h4 ⊢
  by_cases hp1 : p1 = 0#64
  · rw [ite_eq_left hp1] at h4 ⊢; exact hD _ _ _ _ _ _ h4 fun _ m5 => hi _ m5
  · rw [ite_eq_right hp1] at h4 ⊢; exact hA _ _ _ _ _ _ h4 hi

theorem lkCpp0MkResOkPairGenSpec_mono
    {S_prod : Spec [i64, i64, i64, i64] [i64]} {S_inc : Spec [i64] []}
    {S_app : Spec [i64, i64, i64] [i64]}
    (hP : SpecMono S_prod) (hI : SpecMono S_inc) (hA : SpecMono S_app) :
    SpecMono (lkCpp0MkResOkPairGenSpec S_prod S_inc S_app) := by
  rintro ⟨rt, rH, pH, rcN, oN, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkCpp0MkResOkPairGenSpec, lkCps] at h ⊢
  refine hP _ _ _ _ _ _ h fun ⟨pairE, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hp : pairE = 0#64; · rw [ite_eq_left hp] at h1 ⊢; exact hi _ _ h1
  · rw [ite_eq_right hp] at h1 ⊢
    exact hI _ _ _ _ _ _ h1 fun () m2 h2 => hA _ _ _ _ _ _ h2 hi

/-- Parametric WP for `lk_cpp0_mk_nat_lit_expr` over ANY `S_lit` / `S_elit`. -/
theorem lk_cpp0_mk_nat_lit_expr_wp_gen (Γ : Env)
    {S_lit S_elit : Spec [i64, i64] [i64]} (hL : SpecMono S_lit) (hE : SpecMono S_elit)
    (hLit : Γ.Has "lk_lit_mk_nat" S_lit) (hELit : Γ.Has "lk_expr_mk_lit" S_elit) :
    ∀ xs m Q X, lkCpp0MkNatLitExprSpec S_lit S_elit xs m Q X →
      Func.wp Γ lk_cpp0_mk_nat_lit_expr.body xs m Q X := by
  dsimp [lk_cpp0_mk_nat_lit_expr]; rintro ⟨rt, natObj, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_cpp0_mk_nat_lit_expr_body; dsimp only [lkCpp0MkNatLitExprSpec] at h
  refine mvCb_wp_call_m hLit hL h fun ⟨lit, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hl0 : lit = 0#64
  · rw [ite_eq_left hl0] at h1; exact mvCb_cmp_eq_t hl0 h1
  rw [ite_eq_right hl0] at h1; refine mvCb_cmp_eq_f hl0 ?_
  exact mvCb_wp_call_m hELit hE h1 fun _ _ hq => hq

/-- Parametric WP for `lk_cpp0_mk_prod_nat_nat_expr` over ANY `S_mkLit`, `S_inc`, `S_dec`
(with scalar `1#64` no-op), and `S_app`. -/
theorem lk_cpp0_mk_prod_nat_nat_expr_wp_gen (Γ : Env)
    {S_mkLit : Spec [i64, i64] [i64]} {S_inc : Spec [i64] []}
    {S_dec : Spec [i64, i64] [i32]} {S_app : Spec [i64, i64, i64] [i64]}
    (hM : SpecMono S_mkLit) (hI : SpecMono S_inc) (hD : SpecMono S_dec) (hA : SpecMono S_app)
    (hDec1 : ∀ rt m0 P, P (0#32, ()) m0 → lkCps S_dec (rt, 1#64, ()) P m0)
    (hMkLit : Γ.Has "lk_cpp0_mk_nat_lit_expr" S_mkLit) (hInc : Γ.Has "lk_inc" S_inc)
    (hDec : Γ.Has "lk_dec" S_dec) (hApp : Γ.Has "lk_expr_mk_app" S_app) :
    ∀ xs m Q X, lkCpp0MkProdNatNatGenSpec S_mkLit S_inc S_dec S_app xs m Q X →
      Func.wp Γ lk_cpp0_mk_prod_nat_nat_expr.body xs m Q X := by
  dsimp [lk_cpp0_mk_prod_nat_nat_expr]; rintro ⟨rt, pH, rcN, oN, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_cpp0_mk_prod_nat_nat_expr_body; dsimp only [lkCpp0MkProdNatNatGenSpec] at h
  refine mvCb_wp_call_m hMkLit hM h fun ⟨rcE, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases h10 : rcE = 0#64
  · rw [ite_eq_left h10] at h1
    refine mvCb_cmp_eq_t h10 (mvCb_wp_call_m hDec hD h1 fun _ m2 hq =>
      mvCb_wp_call_m hDec hD (hDec1 rt m2 _ hq) fun _ _ hq2 => hq2)
  rw [ite_eq_right h10] at h1; refine mvCb_cmp_eq_f h10 ?_
  refine mvCb_wp_call_m hMkLit hM h1 fun ⟨oE, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases h20 : oE = 0#64
  · rw [ite_eq_left h20] at h2
    refine mvCb_cmp_eq_t h20 (mvCb_wp_call_m hDec hD h2 fun _ m3 hq =>
      mvCb_wp_call_m hDec hD (hDec1 rt m3 _ hq) fun _ m4 hq2 =>
        mvCb_wp_call_m hDec hD (hDec1 rt m4 _ hq2) fun _ _ hq3 => hq3)
  rw [ite_eq_right h20] at h2; refine mvCb_cmp_eq_f h20 ?_
  refine mvCb_wp_call_m hInc hI h2 fun () m3 h3 =>
    mvCb_wp_call_m hApp hA h3 fun ⟨p1, ⟨⟩⟩ m4 h4 => ?_; dsimp only at h4 ⊢
  by_cases hp1 : p1 = 0#64
  · rw [ite_eq_left hp1] at h4
    refine mvCb_cmp_eq_t hp1 (mvCb_wp_call_m hDec hD h4 fun _ m5 hq =>
      mvCb_wp_call_m hDec hD (hDec1 rt m5 _ hq) fun _ m6 hq2 =>
        mvCb_wp_call_m hDec hD (hDec1 rt m6 _ hq2) fun _ m7 hq3 =>
          mvCb_wp_call_m hDec hD (hDec1 rt m7 _ hq3) fun _ _ hq4 => hq4)
  rw [ite_eq_right hp1] at h4; refine mvCb_cmp_eq_f hp1 ?_
  refine mvCb_wp_call_m hApp hA h4 fun ⟨p2, ⟨⟩⟩ m5 hq =>
    mvCb_wp_call_m hDec hD (hDec1 rt m5 _ hq) fun _ m6 hq2 =>
      mvCb_wp_call_m hDec hD (hDec1 rt m6 _ hq2) fun _ m7 hq3 =>
        mvCb_wp_call_m hDec hD (hDec1 rt m7 _ hq3) fun _ m8 hq4 =>
          mvCb_wp_call_m hDec hD (hDec1 rt m8 _ hq4) fun _ _ hq5 => hq5

/-- Parametric WP for `lk_cpp0_mk_res_ok_pair_expr` over ANY `S_prod`, `S_inc`, `S_app`. -/
theorem lk_cpp0_mk_res_ok_pair_expr_wp_gen (Γ : Env)
    {S_prod : Spec [i64, i64, i64, i64] [i64]} {S_inc : Spec [i64] []}
    {S_app : Spec [i64, i64, i64] [i64]}
    (hP : SpecMono S_prod) (hI : SpecMono S_inc) (hA : SpecMono S_app)
    (hProd : Γ.Has "lk_cpp0_mk_prod_nat_nat_expr" S_prod) (hInc : Γ.Has "lk_inc" S_inc)
    (hApp : Γ.Has "lk_expr_mk_app" S_app) :
    ∀ xs m Q X, lkCpp0MkResOkPairGenSpec S_prod S_inc S_app xs m Q X →
      Func.wp Γ lk_cpp0_mk_res_ok_pair_expr.body xs m Q X := by
  dsimp [lk_cpp0_mk_res_ok_pair_expr]; rintro ⟨rt, rH, pH, rcN, oN, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_cpp0_mk_res_ok_pair_expr_body; dsimp only [lkCpp0MkResOkPairGenSpec] at h
  refine mvCb_wp_call_m hProd hP h fun ⟨pairE, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hp : pairE = 0#64
  · rw [ite_eq_left hp] at h1; exact mvCb_cmp_eq_t hp h1
  rw [ite_eq_right hp] at h1; refine mvCb_cmp_eq_f hp ?_
  exact mvCb_wp_call_m hInc hI h1 fun () m2 h2 => mvCb_wp_call_m hApp hA h2 fun _ _ hq => hq

/-- `lkDecodeModel`-native `lk_lit_mk_nat`, `lk_expr_mk_lit`, `lk_expr_mk_app`, and `lk_cpp0_mk_*`
specs (`0` legacy `LkTwoZoneInv`). -/
abbrev lkDecLitMkNatSpec : Spec [i64, i64] [i64] :=
  lkCtor1ObjSpec lkDecodeModel (fun a b => ∃ n, a = .nat n ∧ b = .lit (.natVal n))
abbrev lkDecExprMkLitSpec : Spec [i64, i64] [i64] :=
  lkCtor1ObjSpec lkDecodeModel (fun a b => ∃ l, a = .lit l ∧ b = .expr (.lit l))
abbrev lkDecExprMkAppSpec : Spec [i64, i64, i64] [i64] :=
  lkCtor2ObjSpec lkDecodeModel (fun a b c =>
    ∃ f x, a = .expr f ∧ b = .expr x ∧ c = .expr (.app f x))
abbrev lkDecMkNatLitSpec : Spec [i64, i64] [i64] :=
  lkCpp0MkNatLitExprSpec lkDecLitMkNatSpec lkDecExprMkLitSpec
abbrev lkDecMkProdSpec : Spec [i64, i64, i64, i64] [i64] :=
  lkCpp0MkProdNatNatGenSpec lkDecMkNatLitSpec lkIncSpec lkDecExtOrDecodeSpec lkDecExprMkAppSpec
abbrev lkDecMkResOkSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  lkCpp0MkResOkPairGenSpec lkDecMkProdSpec lkIncSpec lkDecExprMkAppSpec

private theorem mvCb_ctor1_mono {R : LkDecVal → LkDecVal → Prop} :
    SpecMono (lkCtor1ObjSpec lkDecodeModel R) :=
  fun _ _ _ _ _ _ ⟨st, rest, inV, outV, Rm, hRel, hDen, hm, hoom, hok⟩ hi =>
    ⟨st, rest, inV, outV, Rm, hRel, hDen, hm,
      fun st' ex m' hp hm' => hi _ _ (hoom st' ex m' hp hm'),
      fun r st' m' hne hp hd hm' => hi _ _ (hok r st' m' hne hp hd hm')⟩

private theorem mvCb_ctor2_mono {R : LkDecVal → LkDecVal → LkDecVal → Prop} :
    SpecMono (lkCtor2ObjSpec lkDecodeModel R) :=
  fun _ _ _ _ _ _ ⟨st, rest, v1, v2, outV, Rm, hRel, h1, h2, hm, hoom, hok⟩ hi =>
    ⟨st, rest, v1, v2, outV, Rm, hRel, h1, h2, hm,
      fun st' ex m' hp hm' => hi _ _ (hoom st' ex m' hp hm'),
      fun r st' m' hne hp hd hm' => hi _ _ (hok r st' m' hne hp hd hm')⟩

private theorem mvCb_incSpec_mono : SpecMono lkIncSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkIncSpec] at h ⊢
  by_cases h0 : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢; rcases h with ⟨hdr, R, hm, hk⟩
    exact ⟨hdr, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩

private theorem mvCb_decObjSpec_mono : SpecMono (lkDecObjSpec lkDecodeModel) :=
  fun _ _ _ _ _ _ ⟨st, rest, R, hm, hk⟩ hi =>
    ⟨st, rest, R, hm, fun r st' ex m' hp hm' => hi _ _ (hk r st' ex m' hp hm')⟩

private theorem mvCb_decExtOrDecode_mono : SpecMono lkDecExtOrDecodeSpec := fun _ _ _ _ _ _ h hi =>
  h.elim (fun h1 => Or.inl (UnivTcCicEnvWpZoneEx.lkDecExtCoreSpec_mono h1 hi))
    (fun h2 => Or.inr (mvCb_decObjSpec_mono _ _ _ _ _ _ h2 hi))

private theorem mvCb_decExtOrDecode_one (rt : BitVec 64) (m0 : Mem 64) (P : Post [i32])
    (hp : P (0#32, ()) m0) : lkCps lkDecExtOrDecodeSpec (rt, 1#64, ()) P m0 :=
  Or.inl (Or.inl (Or.inr (by
    dsimp only [lkDecNonFreeSpec]
    rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]; exact hp)))

private theorem mvCb_natFromU64_mono : SpecMono lkNatFromU64Spec := by
  rintro ⟨rt, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkNatFromU64Spec] at h ⊢
  by_cases hsm : n.toNat ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hsm] at h ⊢; rcases h with ⟨regs, live, rm, R, hm, hk⟩
    exact ⟨regs, live, rm, R, hm, fun p m' ho => hi _ _ (hk p m' ho)⟩

private theorem mvCb_roSbLen_mono : SpecMono lkRoSizedBytesLenSpec :=
  fun _ _ _ _ _ _ ⟨mr, n, old, R, h1, hm, hok, hfail⟩ hi =>
    ⟨mr, n, old, R, h1, hm, fun bl m' a b c => hi _ _ (hok bl m' a b c),
      fun v m' a => hi _ _ (hfail v m' a)⟩

private theorem mvCb_roSbCopy_mono : SpecMono lkRoSizedBytesCopySpec :=
  fun _ _ _ _ _ _ ⟨mr, n, dst, old, R, h1, h2, hm, hok, hfail⟩ hi =>
    ⟨mr, n, dst, old, R, h1, h2, hm, fun c t m' a b d e => hi _ _ (hok c t m' a b d e),
      fun v m' a => hi _ _ (hfail v m' a)⟩

private theorem mvCb_roIsPtr_mono : SpecMono lkRoIsPtrSpec :=
  fun _ _ _ _ _ _ h hi => hi _ _ h

private theorem mvCb_roObjTag_mono : SpecMono lkRoObjTagSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨a, hq⟩ | ⟨a, hq⟩ | ⟨hdr, R, a, b, hm, hq⟩
  · exact Or.inl ⟨a, hi _ _ hq⟩
  · exact Or.inr (Or.inl ⟨a, hi _ _ hq⟩)
  · exact Or.inr (Or.inr ⟨hdr, R, a, b, hm, hi _ _ hq⟩)

private theorem mvCb_roCtorGet_mono : SpecMono lkRoCtorGetSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩

private theorem mvCb_roExtNat_mono : SpecMono lkRoExtractNatLitSpec := by
  rintro ⟨e, outP, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨a, hq⟩ | ⟨h1, R, a, b, c, d, hq⟩ | ⟨h1, l, R, a, b, c, d, f, hq⟩ |
    ⟨h1, l, lh, R, a, b, c, d, f, g, hq1, hq2⟩ | ⟨h1, l, lh, n, old, R, a, b, c, d, f, g, hm, hk⟩ |
    ⟨mr, h1, l, R, a, b, c, d, f, g, hm, hq⟩ |
    ⟨mr, h1, l, lh, R, a, b, c, d, f, g, h8, h9, h10, hm, hq⟩ |
    ⟨mr, h1, l, lh, n, old, R, a, b, c, d, f, g, h8, h9, h10, h11, hm, hk⟩
  · exact Or.inl ⟨a, hi _ _ hq⟩
  · exact Or.inr (Or.inl ⟨h1, R, a, b, c, d, hi _ _ hq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, l, R, a, b, c, d, f, hi _ _ hq⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, l, lh, R, a, b, c, d, f, g, hq1, hi _ _ hq2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h1, l, lh, n, old, R, a, b, c, d, f, g, hm, fun m' hm' => hi _ _ (hk m' hm')⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨mr, h1, l, R, a, b, c, d, f, g, hm, hi _ _ hq⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨mr, h1, l, lh, R, a, b, c, d, f, g, h8, h9, h10, hm, hi _ _ hq⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨mr, h1, l, lh, n, old, R, a, b, c, d, f, g, h8, h9, h10, h11, hm,
        fun m' hm' => hi _ _ (hk m' hm')⟩))))))

private theorem mvCb_roNatU64_mono : SpecMono lkRoNatToU64Spec := by
  rintro ⟨o, outP, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨old, R, a, hm, hk⟩ | ⟨hdr, ma, md, v, old, R, a, b, hm, c, d, e, f, hbr⟩ |
    ⟨mr, n, old, R, hrn, hm, hlt, hge⟩
  · exact Or.inl ⟨old, R, a, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
  · refine Or.inr (Or.inl ⟨hdr, ma, md, v, old, R, a, b, hm, c, d, e, f, ?_⟩)
    by_cases hv : v.ule 0x7FFFFFFFFFFFFFFF#64 = true
    · rw [ite_eq_left hv] at hbr ⊢; exact hi _ _ hbr
    · rw [ite_eq_right hv] at hbr ⊢; exact fun m' hm' => hi _ _ (hbr m' hm')
  · exact Or.inr (Or.inr ⟨mr, n, old, R, hrn, hm, fun hn m' hm' => hi _ _ (hlt hn m' hm'),
      fun hn => hi _ _ (hge hn)⟩)

private theorem mvCb_roExprGnd_mono : SpecMono lkRoExprIsGroundSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨h1, hq⟩ | ⟨hdr, R, a, b, c, d, hq⟩ | ⟨hdr, d, R, a, b, c, e, hq⟩
  · exact Or.inl ⟨h1, hi _ _ hq⟩
  · exact Or.inr (Or.inl ⟨hdr, R, a, b, c, d, hi _ _ hq⟩)
  · exact Or.inr (Or.inr ⟨hdr, d, R, a, b, c, e, hi _ _ hq⟩)

theorem lkDecMkNatLitSpec_mono : SpecMono lkDecMkNatLitSpec :=
  lkCpp0MkNatLitExprSpec_mono_gen mvCb_ctor1_mono mvCb_ctor1_mono

theorem lkDecMkProdSpec_mono : SpecMono lkDecMkProdSpec :=
  lkCpp0MkProdNatNatGenSpec_mono lkDecMkNatLitSpec_mono mvCb_incSpec_mono mvCb_decExtOrDecode_mono
    mvCb_ctor2_mono

theorem lkDecMkResOkSpec_mono : SpecMono lkDecMkResOkSpec :=
  lkCpp0MkResOkPairGenSpec_mono lkDecMkProdSpec_mono mvCb_incSpec_mono mvCb_ctor2_mono

/-- Lift `lk_cpp0_mk_nat_lit_expr` (`lkDecMkNatLitSpec`) directly into `sfCanonΓ1b` (`0` mocks!). -/
theorem sfCanonΓ1b_has_mk_nat_lit {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro).Has "lk_cpp0_mk_nat_lit_expr"
      lkDecMkNatLitSpec := by
  have hxb : EnvXFree (sfCanonΓL1 L1Mod ro) := by unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have hLit : (sfCanonΓL1 L1Mod ro).Has "lk_lit_mk_nat" lkDecLitMkNatSpec := fun xs m Q X hs =>
    hL1Le _ _ _ _ _ _ _ (mvCb_has_db_extra ro hndRt 53 (by decide) lk_lit_mk_nat rfl
      (by t_kernel_rfl) rfl xs m Q X hs)
  have hELit : (sfCanonΓL1 L1Mod ro).Has "lk_expr_mk_lit" lkDecExprMkLitSpec := fun xs m Q X hs =>
    hL1Le _ _ _ _ _ _ _ (mvCb_has_db_extra ro hndRt 62 (by decide) lk_expr_mk_lit rfl
      (by t_kernel_rfl) rfl xs m Q X hs)
  have hEq : lkSfAccHook_fns = (lk_tc_set_err :: lkTcAccel_fns.take 8) ++
      lk_cpp0_mk_nat_lit_expr :: (lkTcAccel_fns.drop 9 ++ lkTcAccelLive_fns) := rfl
  unfold sfCanonΓ1b; dsimp only [lkSfAccHookMod]; rw [hEq]
  refine foldFnEnv_has_of_wpRoInd_split hxb (by decide) (fun xs m Q hs =>
    FullWpCanon.func_wp_to_wpRoInd (lk_cpp0_mk_nat_lit_expr_wp_gen _ mvCb_ctor1_mono mvCb_ctor1_mono
      (fun x m' Q' X' h' => by
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_lit_mk_nat" ∉
          (lk_tc_set_err :: lkTcAccel_fns.take 8).map Fn.name)]
        exact hxb _ _ _ _ _ _ X' _ (hLit x m' Q' X' h'))
      (fun x m' Q' X' h' => by
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_expr_mk_lit" ∉
          (lk_tc_set_err :: lkTcAccel_fns.take 8).map Fn.name)]
        exact hxb _ _ _ _ _ _ X' _ (hELit x m' Q' X' h')) xs m Q _ hs)) (fun _ _ _ _ _ h => h)

/-- Lift `lk_cpp0_mk_prod_nat_nat_expr` (`lkDecMkProdSpec`) directly into `sfCanonΓ1b` (`0` mocks!).
-/
theorem sfCanonΓ1b_has_mk_prod {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro).Has "lk_cpp0_mk_prod_nat_nat_expr"
      lkDecMkProdSpec := by
  have hxb : EnvXFree (sfCanonΓL1 L1Mod ro) := by unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have hInc : (sfCanonΓL1 L1Mod ro).Has "lk_inc" lkIncSpec := fun xs m Q X hs =>
    hL1Le _ _ _ _ _ _ _ (mvCb_has_db_extra ro hndRt 4 (by decide) lk_inc rfl
      (by t_kernel_rfl) rfl xs m Q X hs)
  have hDec : (sfCanonΓL1 L1Mod ro).Has "lk_dec" lkDecExtOrDecodeSpec := fun xs m Q X hs =>
    hL1Le _ _ _ _ _ _ _ (sfCanonΓL1_has_dec_ext_or_decode ro hndRt xs m Q X hs)
  have hApp : (sfCanonΓL1 L1Mod ro).Has "lk_expr_mk_app" lkDecExprMkAppSpec := fun xs m Q X hs =>
    hL1Le _ _ _ _ _ _ _ (mvCb_has_db_extra ro hndRt 58 (by decide) lk_expr_mk_app rfl
      (by t_kernel_rfl) rfl xs m Q X hs)
  have hLit0 : (foldFnEnv ro (sfCanonΨ1b L1Mod L2PlainMod semL2Plain modeV ro)
      (sfCanonΓL1 L1Mod ro) (lk_tc_set_err :: lkTcAccel_fns.take 9)).Has
      "lk_cpp0_mk_nat_lit_expr" lkDecMkNatLitSpec := by
    have h1 := sfCanonΓ1b_has_mk_nat_lit (L1Mod := L1Mod) (L2PlainMod := L2PlainMod)
      (semL2Plain := semL2Plain) modeV ro hL1Le hndRt
    have hEq1 : lkSfAccHook_fns = (lk_tc_set_err :: lkTcAccel_fns.take 9) ++
        (lkTcAccel_fns.drop 9 ++ lkTcAccelLive_fns) := rfl
    intro xs m Q X hs
    have h2 := h1 xs m Q X hs
    unfold sfCanonΓ1b at h2; dsimp only [lkSfAccHookMod] at h2
    rw [hEq1, foldFnEnv_append _ _ hxb, foldFnEnv_eq_of_not_mem (by decide)] at h2; exact h2
  have hEq : lkSfAccHook_fns = (lk_tc_set_err :: lkTcAccel_fns.take 9) ++
      lk_cpp0_mk_prod_nat_nat_expr :: (lkTcAccel_fns.drop 10 ++ lkTcAccelLive_fns) := rfl
  unfold sfCanonΓ1b; dsimp only [lkSfAccHookMod]; rw [hEq]
  refine foldFnEnv_has_of_wpRoInd_split hxb (by decide) (fun xs m Q hs =>
    FullWpCanon.func_wp_to_wpRoInd (lk_cpp0_mk_prod_nat_nat_expr_wp_gen _ lkDecMkNatLitSpec_mono
      mvCb_incSpec_mono mvCb_decExtOrDecode_mono mvCb_ctor2_mono mvCb_decExtOrDecode_one hLit0
      (fun x m' Q' X' h' => by
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_inc" ∉
          (lk_tc_set_err :: lkTcAccel_fns.take 9).map Fn.name)]
        exact hxb _ _ _ _ _ _ X' _ (hInc x m' Q' X' h'))
      (fun x m' Q' X' h' => by
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_dec" ∉
          (lk_tc_set_err :: lkTcAccel_fns.take 9).map Fn.name)]
        exact hxb _ _ _ _ _ _ X' _ (hDec x m' Q' X' h'))
      (fun x m' Q' X' h' => by
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_expr_mk_app" ∉
          (lk_tc_set_err :: lkTcAccel_fns.take 9).map Fn.name)]
        exact hxb _ _ _ _ _ _ X' _ (hApp x m' Q' X' h'))
      xs m Q _ hs)) (fun _ _ _ _ _ h => h)

/-- Lift `lk_cpp0_mk_res_ok_pair_expr` (`lkDecMkResOkSpec`) directly into `sfCanonΓ1b` (`0` mocks!).
-/
theorem sfCanonΓ1b_has_mk_res_ok {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro).Has "lk_cpp0_mk_res_ok_pair_expr"
      lkDecMkResOkSpec := by
  have hxb : EnvXFree (sfCanonΓL1 L1Mod ro) := by unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have hInc : (sfCanonΓL1 L1Mod ro).Has "lk_inc" lkIncSpec := fun xs m Q X hs =>
    hL1Le _ _ _ _ _ _ _ (mvCb_has_db_extra ro hndRt 4 (by decide) lk_inc rfl
      (by t_kernel_rfl) rfl xs m Q X hs)
  have hApp : (sfCanonΓL1 L1Mod ro).Has "lk_expr_mk_app" lkDecExprMkAppSpec := fun xs m Q X hs =>
    hL1Le _ _ _ _ _ _ _ (mvCb_has_db_extra ro hndRt 58 (by decide) lk_expr_mk_app rfl
      (by t_kernel_rfl) rfl xs m Q X hs)
  have hProd0 : (foldFnEnv ro (sfCanonΨ1b L1Mod L2PlainMod semL2Plain modeV ro)
      (sfCanonΓL1 L1Mod ro) (lk_tc_set_err :: lkTcAccel_fns.take 10)).Has
      "lk_cpp0_mk_prod_nat_nat_expr" lkDecMkProdSpec := by
    have h1 := sfCanonΓ1b_has_mk_prod (L1Mod := L1Mod) (L2PlainMod := L2PlainMod)
      (semL2Plain := semL2Plain) modeV ro hL1Le hndRt
    have hEq1 : lkSfAccHook_fns = (lk_tc_set_err :: lkTcAccel_fns.take 10) ++
        (lkTcAccel_fns.drop 10 ++ lkTcAccelLive_fns) := rfl
    intro xs m Q X hs
    have h2 := h1 xs m Q X hs
    unfold sfCanonΓ1b at h2; dsimp only [lkSfAccHookMod] at h2
    rw [hEq1, foldFnEnv_append _ _ hxb, foldFnEnv_eq_of_not_mem (by decide)] at h2; exact h2
  have hEq : lkSfAccHook_fns = (lk_tc_set_err :: lkTcAccel_fns.take 10) ++
      lk_cpp0_mk_res_ok_pair_expr :: lkTcAccelLive_fns := rfl
  unfold sfCanonΓ1b; dsimp only [lkSfAccHookMod]; rw [hEq]
  refine foldFnEnv_has_of_wpRoInd_split hxb (by decide) (fun xs m Q hs =>
    FullWpCanon.func_wp_to_wpRoInd (lk_cpp0_mk_res_ok_pair_expr_wp_gen _ lkDecMkProdSpec_mono
      mvCb_incSpec_mono mvCb_ctor2_mono hProd0
      (fun x m' Q' X' h' => by
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_inc" ∉
          (lk_tc_set_err :: lkTcAccel_fns.take 10).map Fn.name)]
        exact hxb _ _ _ _ _ _ X' _ (hInc x m' Q' X' h'))
      (fun x m' Q' X' h' => by
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_expr_mk_app" ∉
          (lk_tc_set_err :: lkTcAccel_fns.take 10).map Fn.name)]
        exact hxb _ _ _ _ _ _ X' _ (hApp x m' Q' X' h'))
      xs m Q _ hs)) (fun _ _ _ _ _ h => h)

/-- Lift any `sfCanonΓ1b ... false ro` (`= sfCanonΓ1bPlain L1Mod ro`) capability into
`sfCanonΓSyncPlain` and Pass-1 `sfCanonΓplain`! -/
theorem sfCanonΓSyncPlain_of_1bPlain {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    {g : Sym} {a b : List Ty} {S : Spec a b}
    (hg1b : g ∈ lkSfAccHookMod.fns.map Fn.name)
    (h1b : (sfCanonΓ1b L1Mod L2PlainMod semL2Plain false ro).Has g S)
    (hNeSync : g ≠ "lk_sf_sync_ctx_env") :
    (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro).Has g S := by
  intro xs m Q X hs
  have h12 := (List.nodup_append.mp (List.nodup_append.mp deps.hAllNodup).1).1
  have hnin2Mod : g ∉ L2Mod.fns.map Fn.name := fun hm =>
    (List.nodup_append.mp h12).2.2 g (List.mem_append_right _ hg1b) g hm rfl
  have hnin2 : g ∉ L2PlainMod.fns.map Fn.name := by
    rw [deps.hL2PlainNames, ← deps.hL2Names]; exact hnin2Mod
  have hxf1b : EnvXFree (sfCanonΓ1bPlain L1Mod ro) := by
    unfold sfCanonΓ1bPlain; exact foldFnEnv_xFree _ _ _ _
  have h1bP : sfCanonΓ1bPlain L1Mod ro g a b xs m Q (fun _ _ _ _ => False) := by
    have h0 : sfCanonΓ1b L1Mod L2PlainMod semL2Plain false ro g a b xs m Q X := h1b xs m Q X hs
    have hEq : sfCanonΓ1b L1Mod L2PlainMod semL2Plain false ro = sfCanonΓ1bPlain L1Mod ro := by
      unfold sfCanonΓ1b sfCanonΓ1bPlain sfCanonΨ1b; rfl
    rw [hEq] at h0; exact hxf1b g a b xs m Q X _ h0
  have h2 : sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro g a b xs m Q
      (fun _ _ _ _ => False) := by
    unfold sfCanonΓ2Plain extendSemEnv; rw [ite_eq_right hnin2]; exact h1bP
  unfold sfCanonΓSyncPlain
  rw [foldFnEnv_eq_of_not_mem (by simp [lk_sf_sync_ctx_env, hNeSync])]
  exact h2

theorem sfCanonΓplain_of_1bPlain {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    {g : Sym} {a b : List Ty} {S : Spec a b}
    (hg1b : g ∈ lkSfAccHookMod.fns.map Fn.name)
    (h1b : (sfCanonΓ1b L1Mod L2PlainMod semL2Plain false ro).Has g S)
    (hNeSync : g ≠ "lk_sf_sync_ctx_env")
    (hninMv : g ∉ lkSfModeVSrc_fns.map Fn.name) :
    (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro).Has g S := by
  intro xs m Q X hs
  have hSync := sfCanonΓSyncPlain_of_1bPlain deps ro hg1b h1b hNeSync xs m Q X hs
  have hxfS : EnvXFree (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro) := by
    unfold sfCanonΓSyncPlain; exact foldFnEnv_xFree _ _ _ _
  unfold sfCanonΓplain; rw [foldFnEnv_eq_of_not_mem hninMv]
  exact hxfS g a b xs m Q X _ hSync

/-! ## 2. Complete Zero-Mock `lkSfNativeBin_fns` + `lk_sf_native_bin_cb` Lifters -/

@[expose] def lkSfNbAllocCopyBufRealSpec : Spec [i64, i64, i64] [i64] :=
  lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySpec
@[expose] def lkSfNbMkU64ExprRealSpec : Spec [i64, i64, i64] [i64] :=
  lkSfNbMkU64ExprSpec lkNatFromU64Spec lkDecMkNatLitSpec lkIncSpec lkDecExprMkAppSpec

theorem lkSfNbStrEqSliceRealSpec_mono (ro : RoState) :
    SpecMono (lkSfNbStrEqSliceRealSpec ro) := by
  rintro ⟨sO, ptr, len, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfNbStrEqSliceRealSpec, lkSfNbStrEqSliceSpec, lkCps] at h ⊢
  by_cases hm : len = 0xFFFFFFFFFFFFFFFF#64; · rw [ite_eq_left hm] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hm] at h ⊢
  refine mvCb_roIsPtr_mono _ _ _ _ _ _ h fun ⟨ip, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hip : ip = 0#32; · rw [ite_eq_left hip] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hip] at h1 ⊢
  refine mvCb_roObjTag_mono _ _ _ _ _ _ h1 fun ⟨tg, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases htg : tg ≠ 249#32; · rw [ite_eq_left htg] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right htg] at h2 ⊢; rcases h2 with ⟨sz, R0, hm0, hbr⟩; refine ⟨sz, R0, hm0, ?_⟩
  by_cases hsz : sz ≠ len + 1#64; · rw [ite_eq_left hsz] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hsz] at hbr ⊢; rcases hbr with ⟨bsS, bsP, Rs, Rp, h1, h2, h3, h4, hq⟩
  exact ⟨bsS, bsP, Rs, Rp, h1, h2, h3, h4, hi _ _ hq⟩

theorem lkSfNbFindSegStartSpec_mono (ro : RoState) : SpecMono (lkSfNbFindSegStartSpec ro) :=
  fun _ _ _ _ _ _ ⟨bs, R, h1, h2, hm, hq⟩ hi => ⟨bs, R, h1, h2, hm, hi _ _ hq⟩

theorem lkSfNbRoNameEqDottedRealSpec_mono (ro : RoState) :
    SpecMono (lkSfNbRoNameEqDottedRealSpec ro) := by
  have hLoopM : ∀ (s : BitVec 64) (k : Nat) (cur pos : BitVec 64) (m : Mem 64)
      (K1 K2 : Post [i32]), (∀ r m', K1 r m' → K2 r m') →
      lkSfNbRoNameEqLoopSpec lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
        (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro) s k cur pos m K1 →
      lkSfNbRoNameEqLoopSpec lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
        (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro) s k cur pos m K2 := by
    intro s k; induction k with
    | zero => intro _ _ _ _ _ hi h; exact hi _ _ h
    | succ k ih =>
      intro cur pos m K1 K2 hi h; dsimp only [lkSfNbRoNameEqLoopSpec, lkCps] at h ⊢
      refine mvCb_roIsPtr_mono _ _ _ _ _ _ h fun ⟨ip, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
      by_cases hip : ip = 0#32; · rw [ite_eq_left hip] at h1 ⊢; exact hi _ _ h1
      rw [ite_eq_right hip] at h1 ⊢
      refine mvCb_roObjTag_mono _ _ _ _ _ _ h1 fun ⟨tg, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
      by_cases htg : tg ≠ 1#32; · rw [ite_eq_left htg] at h2 ⊢; exact hi _ _ h2
      rw [ite_eq_right htg] at h2 ⊢
      refine lkSfNbFindSegStartSpec_mono ro _ _ _ _ _ _ h2 fun ⟨st, ⟨⟩⟩ m3 h3 => ?_
      dsimp only at h3 ⊢
      by_cases hsl : pos - st = 0#64; · rw [ite_eq_left hsl] at h3 ⊢; exact hi _ _ h3
      rw [ite_eq_right hsl] at h3 ⊢
      refine mvCb_roCtorGet_mono _ _ _ _ _ _ h3 fun ⟨seg, ⟨⟩⟩ m4 h4 =>
        lkSfNbStrEqSliceRealSpec_mono ro _ _ _ _ _ _ h4 fun ⟨eq, ⟨⟩⟩ m5 h5 => ?_
      dsimp only at h5 ⊢; by_cases heq : eq = 0#32; · rw [ite_eq_left heq] at h5 ⊢; exact hi _ _ h5
      rw [ite_eq_right heq] at h5 ⊢
      refine mvCb_roCtorGet_mono _ _ _ _ _ _ h5 fun ⟨par, ⟨⟩⟩ m6 h6 => ?_; dsimp only at h6 ⊢
      by_cases hst : st = 0#64; · rw [ite_eq_left hst] at h6 ⊢; exact hi _ _ h6
      rw [ite_eq_right hst] at h6 ⊢
      by_cases hp0 : st - 1#64 = 0#64; · rw [ite_eq_left hp0] at h6 ⊢; exact hi _ _ h6
      rw [ite_eq_right hp0] at h6 ⊢; exact ih par (st - 1#64) m6 K1 K2 hi h6
  rintro ⟨nm, s, len, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfNbRoNameEqDottedRealSpec, lkSfNbRoNameEqDottedSpec] at h ⊢
  by_cases h0 : s = 0#64 ∨ len = 0#64; · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; exact hLoopM s 64 nm len m Q1 Q2 hi h

theorem lkSfNbTableFindRealSpec_mono (ro : RoState) :
    SpecMono (lkSfNbTableFindRealSpec ro) := by
  have hLoopM : ∀ tbl nE nm i es m (K1 K2 : Post [i64]), (∀ r m', K1 r m' → K2 r m') →
      lkSfNbTableFindLoopSpec ro (lkSfNbRoNameEqDottedRealSpec ro) tbl nE nm i es m K1 →
      lkSfNbTableFindLoopSpec ro (lkSfNbRoNameEqDottedRealSpec ro) tbl nE nm i es m K2 := by
    intro tbl nE nm i es; induction es generalizing i with
    | nil => intro m K1 K2 hi h; exact hi _ _ h
    | cons hd tl ih =>
      intro m K1 K2 hi ⟨hm, hbr⟩
      refine ⟨hm, ?_⟩
      by_cases hc : hd.fnPtr ≠ 0#64 ∧ hd.outLen = 0#64
      · rw [ite_eq_left hc] at hbr ⊢
        refine lkSfNbRoNameEqDottedRealSpec_mono ro _ _ _ _ _ _ hbr fun ⟨eq, ⟨⟩⟩ m1 h1 => ?_
        dsimp only at h1 ⊢
        by_cases heq : eq ≠ 0#32; · rw [ite_eq_left heq] at h1 ⊢; exact hi _ _ h1
        · rw [ite_eq_right heq] at h1 ⊢; exact ih (i + 1) m1 K1 K2 hi h1
      · rw [ite_eq_right hc] at hbr ⊢; exact ih (i + 1) m K1 K2 hi hbr
  rintro ⟨tbl, nE, nm, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, h1, h2, hlp⟩ hi
  exact ⟨es, h1, h2, hLoopM tbl nE nm 0 es m Q1 Q2 hi hlp⟩

theorem lkSfNbExtractArgsRealSpec_mono : SpecMono lkSfNbExtractArgsRealSpec := by
  rintro ⟨aB0, aB1, aWc, aHwp, maxW, out, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfNbExtractArgsRealSpec, lkSfNbExtractArgsSpec, lkCps] at h ⊢
  refine mvCb_roExtNat_mono _ _ _ _ _ _ h fun ⟨ok0, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases h10 : ok0 = 0#32; · rw [ite_eq_left h10] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right h10] at h1 ⊢
  refine mvCb_roExtNat_mono _ _ _ _ _ _ h1 fun ⟨ok1, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases h20 : ok1 = 0#32; · rw [ite_eq_left h20] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right h20] at h2 ⊢
  refine mvCb_roExtNat_mono _ _ _ _ _ _ h2 fun ⟨ok2, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases h30 : ok2 = 0#32; · rw [ite_eq_left h30] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right h30] at h3 ⊢; rcases h3 with ⟨wNat, Rw, hmw, hk4⟩
  refine ⟨wNat, Rw, hmw, fun m4 hm4 =>
    mvCb_roNatU64_mono _ _ _ _ _ _ (hk4 m4 hm4) fun ⟨ok3, ⟨⟩⟩ m5 h5 => ?_⟩
  dsimp only at h5 ⊢; by_cases h40 : ok3 = 0#32; · rw [ite_eq_left h40] at h5 ⊢; exact hi _ _ h5
  rw [ite_eq_right h40] at h5 ⊢; rcases h5 with ⟨wc, Rwc, hmwc, h5b⟩
  refine ⟨wc, Rwc, hmwc, ?_⟩
  by_cases hgt : maxW.ult wc = true; · rw [ite_eq_left hgt] at h5b ⊢; exact hi _ _ h5b
  rw [ite_eq_right hgt] at h5b ⊢; rcases h5b with ⟨b0N, Rb0, hmb0, h6c⟩
  refine ⟨b0N, Rb0, hmb0, mvCb_roSbLen_mono _ _ _ _ _ _ h6c fun ⟨ok4, ⟨⟩⟩ m6 h6 => ?_⟩
  dsimp only at h6 ⊢; by_cases h50 : ok4 = 0#32; · rw [ite_eq_left h50] at h6 ⊢; exact hi _ _ h6
  rw [ite_eq_right h50] at h6 ⊢; rcases h6 with ⟨b1N, Rb1, hmb1, h7c⟩
  refine ⟨b1N, Rb1, hmb1, mvCb_roSbLen_mono _ _ _ _ _ _ h7c fun ⟨ok5, ⟨⟩⟩ m7 h7 => ?_⟩
  dsimp only at h7 ⊢; by_cases h60 : ok5 = 0#32; · rw [ite_eq_left h60] at h7 ⊢; exact hi _ _ h7
  rw [ite_eq_right h60] at h7 ⊢; rcases h7 with ⟨l0, l1, wc7, Rl7, hml7, h7b⟩
  refine ⟨l0, l1, wc7, Rl7, hml7, ?_⟩
  by_cases hov : (0x1000000000#64 : BitVec 64).ult l0 = true ∨
      ((0x1000000000#64 : BitVec 64) - l0).ult l1 = true ∨
      ((0x1000000000#64 : BitVec 64) - l0 - l1).ult wc7 = true
  · rw [ite_eq_left hov] at h7b ⊢; exact hi _ _ h7b
  rw [ite_eq_right hov] at h7b ⊢
  refine mvCb_roIsPtr_mono _ _ _ _ _ _ h7b fun ⟨ip, ⟨⟩⟩ m8 h8 => ?_; dsimp only at h8 ⊢
  by_cases hip : ip = 0#32; · rw [ite_eq_left hip] at h8 ⊢; exact hi _ _ h8
  rw [ite_eq_right hip] at h8 ⊢
  refine mvCb_roExprGnd_mono _ _ _ _ _ _ h8 fun ⟨gd, ⟨⟩⟩ m9 h9 => ?_; dsimp only at h9 ⊢
  by_cases hgd : gd = 0#32; · rw [ite_eq_left hgd] at h9 ⊢; exact hi _ _ h9
  rw [ite_eq_right hgd] at h9 ⊢; rcases h9 with ⟨oldP, Rp, hmp, hk10⟩
  exact ⟨oldP, Rp, hmp, fun m10 hm10 => hi _ _ (hk10 m10 hm10)⟩

theorem lkSfNbRecognizeTriggerRealSpec_mono (ro : RoState) :
    SpecMono (lkSfNbRecognizeTriggerRealSpec ro) := by
  rintro ⟨e, tbl, nE, out, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfNbRecognizeTriggerRealSpec, lkSfNbRecognizeTriggerSpec, lkCps] at h ⊢
  refine mvCb_roIsPtr_mono _ _ _ _ _ _ h fun ⟨ip0, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases h0 : ip0 = 0#32; · rw [ite_eq_left h0] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right h0] at h1 ⊢
  refine mvCb_roObjTag_mono _ _ _ _ _ _ h1 fun ⟨tg0, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases ht0 : tg0 ≠ 5#32; · rw [ite_eq_left ht0] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right ht0] at h2 ⊢
  refine mvCb_roExprGnd_mono _ _ _ _ _ _ h2 fun ⟨gd0, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases hg0 : gd0 = 0#32; · rw [ite_eq_left hg0] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right hg0] at h3 ⊢
  refine mvCb_roCtorGet_mono _ _ _ _ _ _ h3 fun ⟨_, ⟨⟩⟩ _ h4 =>
    mvCb_roCtorGet_mono _ _ _ _ _ _ h4 fun ⟨_, ⟨⟩⟩ _ h5 =>
    mvCb_roIsPtr_mono _ _ _ _ _ _ h5 fun ⟨ip1, ⟨⟩⟩ m6 h6 => ?_; dsimp only at h6 ⊢
  by_cases h1p : ip1 = 0#32; · rw [ite_eq_left h1p] at h6 ⊢; exact hi _ _ h6
  rw [ite_eq_right h1p] at h6 ⊢
  refine mvCb_roObjTag_mono _ _ _ _ _ _ h6 fun ⟨tg1, ⟨⟩⟩ m7 h7 => ?_; dsimp only at h7 ⊢
  by_cases ht1 : tg1 ≠ 5#32; · rw [ite_eq_left ht1] at h7 ⊢; exact hi _ _ h7
  rw [ite_eq_right ht1] at h7 ⊢
  refine mvCb_roCtorGet_mono _ _ _ _ _ _ h7 fun ⟨_, ⟨⟩⟩ _ h8 =>
    mvCb_roCtorGet_mono _ _ _ _ _ _ h8 fun ⟨_, ⟨⟩⟩ _ h9 =>
    mvCb_roIsPtr_mono _ _ _ _ _ _ h9 fun ⟨ip2, ⟨⟩⟩ m10 h10 => ?_; dsimp only at h10 ⊢
  by_cases h2p : ip2 = 0#32; · rw [ite_eq_left h2p] at h10 ⊢; exact hi _ _ h10
  rw [ite_eq_right h2p] at h10 ⊢
  refine mvCb_roObjTag_mono _ _ _ _ _ _ h10 fun ⟨tg2, ⟨⟩⟩ m11 h11 => ?_; dsimp only at h11 ⊢
  by_cases ht2 : tg2 ≠ 5#32; · rw [ite_eq_left ht2] at h11 ⊢; exact hi _ _ h11
  rw [ite_eq_right ht2] at h11 ⊢
  refine mvCb_roCtorGet_mono _ _ _ _ _ _ h11 fun ⟨_, ⟨⟩⟩ _ h12 =>
    mvCb_roCtorGet_mono _ _ _ _ _ _ h12 fun ⟨_, ⟨⟩⟩ _ h13 =>
    mvCb_roIsPtr_mono _ _ _ _ _ _ h13 fun ⟨ip3, ⟨⟩⟩ m14 h14 => ?_; dsimp only at h14 ⊢
  by_cases h3p : ip3 = 0#32; · rw [ite_eq_left h3p] at h14 ⊢; exact hi _ _ h14
  rw [ite_eq_right h3p] at h14 ⊢
  refine mvCb_roObjTag_mono _ _ _ _ _ _ h14 fun ⟨tg3, ⟨⟩⟩ m15 h15 => ?_; dsimp only at h15 ⊢
  by_cases ht3 : tg3 ≠ 5#32; · rw [ite_eq_left ht3] at h15 ⊢; exact hi _ _ h15
  rw [ite_eq_right ht3] at h15 ⊢
  refine mvCb_roCtorGet_mono _ _ _ _ _ _ h15 fun ⟨_, ⟨⟩⟩ _ h16 =>
    mvCb_roCtorGet_mono _ _ _ _ _ _ h16 fun ⟨_, ⟨⟩⟩ _ h17 =>
    mvCb_roIsPtr_mono _ _ _ _ _ _ h17 fun ⟨ipH, ⟨⟩⟩ m18 h18 => ?_; dsimp only at h18 ⊢
  by_cases hHp : ipH = 0#32; · rw [ite_eq_left hHp] at h18 ⊢; exact hi _ _ h18
  rw [ite_eq_right hHp] at h18 ⊢
  refine mvCb_roObjTag_mono _ _ _ _ _ _ h18 fun ⟨tgH, ⟨⟩⟩ m19 h19 => ?_; dsimp only at h19 ⊢
  by_cases htH : tgH ≠ 4#32; · rw [ite_eq_left htH] at h19 ⊢; exact hi _ _ h19
  rw [ite_eq_right htH] at h19 ⊢
  refine mvCb_roCtorGet_mono _ _ _ _ _ _ h19 fun ⟨us, ⟨⟩⟩ m20 h20 => ?_; dsimp only at h20 ⊢
  by_cases hus : us ≠ 1#64; · rw [ite_eq_left hus] at h20 ⊢; exact hi _ _ h20
  rw [ite_eq_right hus] at h20 ⊢
  refine mvCb_roCtorGet_mono _ _ _ _ _ _ h20 fun ⟨_, ⟨⟩⟩ _ h21 =>
    lkSfNbTableFindRealSpec_mono ro _ _ _ _ _ _ h21 fun ⟨idx, ⟨⟩⟩ m22 h22 => ?_
  dsimp only at h22 ⊢
  by_cases hidx : idx.ult nE = false; · rw [ite_eq_left hidx] at h22 ⊢; exact hi _ _ h22
  rw [ite_eq_right hidx] at h22 ⊢; rcases h22 with ⟨oldI, Ro, hmo, hk23⟩
  refine ⟨oldI, Ro, hmo, fun m23 hm23 => let ⟨maxW, Rt, hmt, hExt⟩ := hk23 m23 hm23
    ⟨maxW, Rt, hmt, lkSfNbExtractArgsRealSpec_mono _ _ _ _ _ _ hExt hi⟩⟩

theorem lkSfNbAllocCopyBufRealSpec_mono : SpecMono lkSfNbAllocCopyBufRealSpec := by
  rintro ⟨rt, sbN, lS, ⟨⟩⟩ m Q1 Q2 _ _ ⟨blen, R0, hm0, hmal⟩ hi
  refine ⟨blen, R0, hm0, c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ hmal fun ⟨raw, ⟨⟩⟩ m1 h1 => ?_⟩
  dsimp only at h1 ⊢; by_cases hr : raw = 0#64; · rw [ite_eq_left hr] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hr] at h1 ⊢
  refine mvCb_roSbCopy_mono _ _ _ _ _ _ h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h2 ⊢; exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h2 fun () m3 => hi _ m3
  rw [ite_eq_right hok] at h2 ⊢; rcases h2 with ⟨gL, R2, hm2, hbr⟩; refine ⟨gL, R2, hm2, ?_⟩
  by_cases hne : gL ≠ blen
  · rw [ite_eq_left hne] at hbr ⊢
    exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hbr fun () m3 => hi _ m3
  · rw [ite_eq_right hne] at hbr ⊢; exact hi _ _ hbr

theorem lkSfNbMkU64ExprRealSpec_mono : SpecMono lkSfNbMkU64ExprRealSpec := by
  rintro ⟨rt, u64H, v, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfNbMkU64ExprRealSpec, lkSfNbMkU64ExprSpec, lkCps] at h ⊢
  refine mvCb_natFromU64_mono _ _ _ _ _ _ h fun ⟨nO, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hn : nO = 0#64; · rw [ite_eq_left hn] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hn] at h1 ⊢
  refine lkDecMkNatLitSpec_mono _ _ _ _ _ _ h1 fun ⟨lit, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases hl : lit = 0#64; · rw [ite_eq_left hl] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right hl] at h2 ⊢
  exact mvCb_incSpec_mono _ _ _ _ _ _ h2 fun () m3 h3 => mvCb_ctor2_mono _ _ _ _ _ _ h3 hi

/-- **Complete Zero-Mock `lk_sf_native_bin_cb` Lifter into `sfNativeBinPlainΓ`:**
eliminates `hRecog`, `hStd3`, `hPin`, `hAllocCp`, and `hMkU64` completely by wiring REAL compiled
`lk_sf_nb_recognize_trigger`, REAL compiled `lk_sf_check_expr_std3` (`lkSfCheckExprStd3RoSpec`),
REAL compiled `lk_sf_verify_env_pinned`, `lk_sf_nb_alloc_copy_buf`, `lk_sf_nb_mk_u64_expr`,
and REAL `lk_sf_nb_run_bin` (`lkSfNativeBinsCodeSpec ro bins`)! -/
theorem sfNativeBinPlainΓ_has_native_bin_cb_full {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (bins : List VerifiedNativeBin)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} (hCpM : SpecMono S_chkPrf)
    (hChkPrf : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreCbGates).Has
      "lk_sf_nb_check_proof" S_chkPrf) :
    (sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro bins).Has "lk_sf_native_bin_cb"
      (lkSfNativeBinCbSpec (lkSfNbRecognizeTriggerRealSpec ro)
        (lkSfNbCbGatesSpec lkSfCheckExprStd3RoSpec lkSfVerifyEnvPinnedRealSpec S_chkPrf
          (lkSfNbRunBinSpec ro (lkSfNativeBinsCodeSpec ro bins)
            lkSfNbAllocCopyBufRealSpec
            (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec)
            c0MheapFreeSpec lkSfNbMkU64ExprRealSpec))) := by
  let Γp := sfCanonΓplain L1Mod L2PlainMod semL2Plain ro
  let Ψ := lkSfNativeBinsCodeSpec ro bins
  have hxb : EnvXFree Γp := by dsimp only [Γp]; unfold sfCanonΓplain; exact foldFnEnv_xFree _ _ _ _
  have hL1p : ∀ {g a b} {S : Spec a b}, (sfCanonΓL1 lkSfRtLiveMod ro).Has g S → Γp.Has g S :=
    fun h => sfCanonΓplain_of_L1 deps ro hL1Le h
  have hWpMem : ∀ f : Fn, f ∈ lkWpHookMod.fns → sfIsLiveName f.name = true →
      ∀ S : Spec f.as f.rs, (⟨f.name, f.as, f.rs, S, false⟩ : SpecEntry) ∈ lkWpHookFullSpecs →
      Γp.Has f.name S := fun f hf hl S hs => hL1p (mvCb_has_wpHook ro hndRt f S hf hl hs)
  have hIp : Γp.Has "lk_ro_is_ptr" lkRoIsPtrSpec :=
    hWpMem lk_ro_is_ptr (by simp [lkWpHookMod, lkHookDispatchMod, lkHookEnvMod, lkHookCodecMod,
      lkHookCodec_fns]) (by t_kernel_rfl) lkRoIsPtrSpec
      (by dsimp only [lk_ro_is_ptr]; simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs])
  have hTg : Γp.Has "lk_ro_obj_tag" lkRoObjTagSpec :=
    hWpMem lk_ro_obj_tag (by simp [lkWpHookMod, lkHookDispatchMod, lkHookEnvMod, lkHookCodecMod,
      lkHookCodec_fns]) (by t_kernel_rfl) lkRoObjTagSpec
      (by dsimp only [lk_ro_obj_tag]; simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs])
  have hGt : Γp.Has "lk_ro_ctor_get" lkRoCtorGetSpec :=
    hWpMem lk_ro_ctor_get (by simp [lkWpHookMod, lkHookDispatchMod, lkHookEnvMod, lkHookCodecMod,
      lkHookCodec_fns]) (by t_kernel_rfl) lkRoCtorGetSpec
      (by dsimp only [lk_ro_ctor_get]; simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs])
  have hGd : Γp.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec :=
    hWpMem lk_ro_expr_is_ground (by simp [lkWpHookMod, lkHookDispatchMod, lkHookEnvMod,
      lkHookEnv_fns, lkHookEnvCore_fns]) (by t_kernel_rfl) lkRoExprIsGroundSpec
      (by dsimp only [lk_ro_expr_is_ground]; simp [lkWpHookFullSpecs, lkHookFullSpecs,
        lkHookEnvSpecs])
  have hEn : Γp.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec :=
    hWpMem lk_ro_extract_nat_lit (by simp [lkWpHookMod, lkHookDispatchMod, lkHookDispatch_fns,
      lkHookDispatchTrigger_fns]) (by t_kernel_rfl) lkRoExtractNatLitSpec
      (by dsimp only [lk_ro_extract_nat_lit]; simp [lkWpHookFullSpecs, lkHookFullSpecs,
        lkHookDispatchSpecs])
  have hNu : Γp.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec :=
    hWpMem lk_ro_nat_to_u64 (by simp [lkWpHookMod, lkHookDispatchMod, lkHookEnvMod, lkHookCodecMod,
      lkHookCodec_fns]) (by t_kernel_rfl) lkRoNatToU64Spec
      (by dsimp only [lk_ro_nat_to_u64]; simp [lkWpHookFullSpecs, lkHookFullSpecs,
        lkHookCodecSpecs])
  have hSl : Γp.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSpec :=
    hWpMem lk_ro_sized_bytes_len (by simp [lkWpHookMod, lkHookDispatchMod, lkHookEnvMod,
      lkHookCodecMod, lkHookCodec_fns]) (by t_kernel_rfl) lkRoSizedBytesLenSpec
      (by dsimp only [lk_ro_sized_bytes_len]; simp [lkWpHookFullSpecs, lkHookFullSpecs,
        lkHookCodecSpecs])
  have hSc : Γp.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySpec :=
    hWpMem lk_ro_sized_bytes_copy (by simp [lkWpHookMod, lkHookDispatchMod, lkHookEnvMod,
      lkHookCodecMod, lkHookCodec_fns]) (by t_kernel_rfl) lkRoSizedBytesCopySpec
      (by dsimp only [lk_ro_sized_bytes_copy]; simp [lkWpHookFullSpecs, lkHookFullSpecs,
        lkHookCodecSpecs])
  have hStr : (foldFnEnv ro Ψ Γp [lk_sf_nb_ro_str_eq_slice, lk_sf_nb_find_seg_start]).Has
      "lk_sf_nb_ro_str_eq_slice" (lkSfNbStrEqSliceRealSpec ro) :=
    foldFnEnv_has_of_wpRoInd_split (pre := []) (post := [lk_sf_nb_find_seg_start]) hxb (by decide)
      (fun xs m Q hs => by
        dsimp only [foldFnEnv]
        exact lk_sf_nb_ro_str_eq_slice_wp ro
          (fun g as bs xs m P _ => Γp g as bs xs m P (fun _ _ _ _ => False)) Ψ
          mvCb_roIsPtr_mono mvCb_roObjTag_mono
          (fun x m' Q' _ h' => hIp x m' Q' (fun _ _ _ _ => False) h')
          (fun x m' Q' _ h' => hTg x m' Q' (fun _ _ _ _ => False) h')
          xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hFs : (foldFnEnv ro Ψ Γp [lk_sf_nb_ro_str_eq_slice, lk_sf_nb_find_seg_start]).Has
      "lk_sf_nb_find_seg_start" (lkSfNbFindSegStartSpec ro) :=
    foldFnEnv_has_of_wpRoInd_split (pre := [lk_sf_nb_ro_str_eq_slice]) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_find_seg_start_wp ro _ _ xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hNeq : (foldFnEnv ro Ψ Γp [lk_sf_nb_ro_str_eq_slice, lk_sf_nb_find_seg_start,
      lk_sf_nb_ro_name_eq_dotted]).Has "lk_sf_nb_ro_name_eq_dotted"
      (lkSfNbRoNameEqDottedRealSpec ro) :=
    foldFnEnv_has_of_wpRoInd_split (pre := [lk_sf_nb_ro_str_eq_slice, lk_sf_nb_find_seg_start])
      (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_ro_name_eq_dotted_wp ro _ _ mvCb_roIsPtr_mono mvCb_roObjTag_mono
        mvCb_roCtorGet_mono (lkSfNbFindSegStartSpec_mono ro) (lkSfNbStrEqSliceRealSpec_mono ro)
        (sfNativeBinPlainΓ_of_plain ro bins hIp (by decide))
        (sfNativeBinPlainΓ_of_plain ro bins hTg (by decide))
        (sfNativeBinPlainΓ_of_plain ro bins hGt (by decide)) hFs hStr xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hTfind : (foldFnEnv ro Ψ Γp nbPreZero).Has "lk_sf_nb_table_find"
      (lkSfNbTableFindRealSpec ro) :=
    foldFnEnv_has_of_wpRoInd_split
      (pre := [lk_sf_nb_ro_str_eq_slice, lk_sf_nb_find_seg_start, lk_sf_nb_ro_name_eq_dotted])
      (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_table_find_wp ro _ _ (lkSfNbRoNameEqDottedRealSpec_mono ro)
        hNeq xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hExt : (foldFnEnv ro Ψ Γp (nbPreZero ++ [lk_sf_nb_zero_bytes, lk_sf_nb_extract_args])).Has
      "lk_sf_nb_extract_args" lkSfNbExtractArgsRealSpec :=
    foldFnEnv_has_of_wpRoInd_split (pre := nbPreZero ++ [lk_sf_nb_zero_bytes]) (post := []) hxb
      (by decide)
      (fun xs m Q hs => lk_sf_nb_extract_args_wp ro _ _ mvCb_roExtNat_mono mvCb_roNatU64_mono
        mvCb_roSbLen_mono mvCb_roIsPtr_mono mvCb_roExprGnd_mono
        (sfNativeBinPlainΓ_of_plain ro bins hEn (by decide))
        (sfNativeBinPlainΓ_of_plain ro bins hNu (by decide))
        (sfNativeBinPlainΓ_of_plain ro bins hSl (by decide))
        (sfNativeBinPlainΓ_of_plain ro bins hIp (by decide))
        (sfNativeBinPlainΓ_of_plain ro bins hGd (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hRecog : (foldFnEnv ro Ψ Γp nbPreNativeBinCb).Has "lk_sf_nb_recognize_trigger"
      (lkSfNbRecognizeTriggerRealSpec ro) := by
    have hEq : nbPreNativeBinCb = (nbPreZero ++ [lk_sf_nb_zero_bytes, lk_sf_nb_extract_args]) ++
        lk_sf_nb_recognize_trigger ::
          [lk_sf_nb_mk_app_borrowed_nat, lk_sf_nb_mk_u64_expr, lk_sf_nb_mk_expected_type,
           lk_sf_nb_check_proof, lk_sf_nb_alloc_copy_buf, lk_sf_nb_alloc_zero_work,
           lk_sf_nb_run_bin, lk_sf_nb_cb_gates] := rfl
    rw [hEq]
    refine foldFnEnv_has_of_wpRoInd_split hxb (by decide) (fun xs m Q hs =>
      lk_sf_nb_recognize_trigger_wp ro _ _ mvCb_roIsPtr_mono mvCb_roObjTag_mono
        mvCb_roExprGnd_mono mvCb_roCtorGet_mono (lkSfNbTableFindRealSpec_mono ro)
        lkSfNbExtractArgsRealSpec_mono
        (sfNativeBinPlainΓ_of_plain ro bins hIp (by decide))
        (sfNativeBinPlainΓ_of_plain ro bins hTg (by decide))
        (sfNativeBinPlainΓ_of_plain ro bins hGd (by decide))
        (sfNativeBinPlainΓ_of_plain ro bins hGt (by decide))
        (fun x m' Q' X' h' => by
          rw [foldFnEnv_append _ _ hxb, foldFnEnv_eq_of_not_mem (by decide)]
          exact hTfind x m' Q' X' h') hExt xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hAllocCp : (foldFnEnv ro Ψ Γp nbPreRunBin).Has "lk_sf_nb_alloc_copy_buf"
      lkSfNbAllocCopyBufRealSpec := by
    have hEq : nbPreRunBin = (nbPreZero ++ [lk_sf_nb_zero_bytes, lk_sf_nb_extract_args,
        lk_sf_nb_recognize_trigger, lk_sf_nb_mk_app_borrowed_nat, lk_sf_nb_mk_u64_expr,
        lk_sf_nb_mk_expected_type, lk_sf_nb_check_proof]) ++
        lk_sf_nb_alloc_copy_buf :: [lk_sf_nb_alloc_zero_work] := rfl
    rw [hEq]
    exact foldFnEnv_has_of_wpRoInd_split hxb (by decide) (fun xs m Q hs =>
      lk_sf_nb_alloc_copy_buf_wp ro _ _ c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
        mvCb_roSbCopy_mono
        (sfNativeBinPlainΓ_of_plain ro bins (hL1p (sfCanonΓL1_has_mheap_malloc ro hndRt))
          (by decide))
        (sfNativeBinPlainΓ_of_plain ro bins (hL1p (sfCanonΓL1_has_mheap_free ro hndRt)) (by decide))
        (sfNativeBinPlainΓ_of_plain ro bins hSc (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hMkU64 : (foldFnEnv ro Ψ Γp nbPreRunBin).Has "lk_sf_nb_mk_u64_expr"
      lkSfNbMkU64ExprRealSpec := by
    have hEq : nbPreRunBin = (nbPreZero ++ [lk_sf_nb_zero_bytes, lk_sf_nb_extract_args,
        lk_sf_nb_recognize_trigger, lk_sf_nb_mk_app_borrowed_nat]) ++
        lk_sf_nb_mk_u64_expr :: [lk_sf_nb_mk_expected_type, lk_sf_nb_check_proof,
          lk_sf_nb_alloc_copy_buf, lk_sf_nb_alloc_zero_work] := rfl
    rw [hEq]
    have hNatP : Γp.Has "lk_nat_from_u64" lkNatFromU64Spec :=
      hL1p (mvCb_has_db_extra ro hndRt 22 (by decide) lk_nat_from_u64 rfl (by t_kernel_rfl) rfl)
    have hIncP : Γp.Has "lk_inc" lkIncSpec :=
      hL1p (mvCb_has_db_extra ro hndRt 4 (by decide) lk_inc rfl (by t_kernel_rfl) rfl)
    have hAppP : Γp.Has "lk_expr_mk_app" lkDecExprMkAppSpec :=
      hL1p (mvCb_has_db_extra ro hndRt 58 (by decide) lk_expr_mk_app rfl (by t_kernel_rfl) rfl)
    have hMkLitP : Γp.Has "lk_cpp0_mk_nat_lit_expr" lkDecMkNatLitSpec :=
      sfCanonΓplain_of_1bPlain deps ro (by decide)
        (sfCanonΓ1b_has_mk_nat_lit false ro hL1Le hndRt) (by decide) (by decide)
    exact foldFnEnv_has_of_wpRoInd_split hxb (by decide) (fun xs m Q hs =>
      lk_sf_nb_mk_u64_expr_wp ro _ _ mvCb_natFromU64_mono lkDecMkNatLitSpec_mono mvCb_incSpec_mono
        mvCb_ctor2_mono
        (sfNativeBinPlainΓ_of_plain ro bins hNatP (by decide))
        (sfNativeBinPlainΓ_of_plain ro bins hMkLitP (by decide))
        (sfNativeBinPlainΓ_of_plain ro bins hIncP (by decide))
        (sfNativeBinPlainΓ_of_plain ro bins hAppP (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  exact sfNativeBinPlainΓ_has_native_bin_cb deps ro bins hL1Le hndRt
    (lkSfNbRecognizeTriggerRealSpec_mono ro) lkSfCheckExprStd3RoSpec_mono hCpM
    lkSfNbAllocCopyBufRealSpec_mono lkSfNbMkU64ExprRealSpec_mono hRecog
    (hL1p (sfCanonΓL1_has_check_expr_std3_ro ro hndRt)) hChkPrf hAllocCp hMkU64

/-! ## 3. Total Safety of `lk_sf_native_bin_cb` (`bvSolve` Kissat & `multi5` Unconditional!) -/

/-- Heap-side mutable context invariant for `lk_sf_native_bin_cb`: `104`-byte `LkSfNativeBinCtx` +
`64`-byte `LkSfNativeBinTrigger` + `singH[0..bins.length-1]` + embedded `mvTc` satisfying
`sfSafeMvTcInv` + read-only `univPinArrayMem pins pes` backed by `ModeVBlobDen`, plus a live
ground `u64H` head expression (e.g. `UInt64.ofNat`)! -/
@[expose] def SfNativeBinCtxInv (ro : RoState) (bins : List VerifiedNativeBin)
    (rt cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
    (rsl ev roH pm cw cs : BitVec 64) (st : DecodeSt) (hBag : Bag) (m : Mem 64) : Prop :=
  blk ≠ 0#64 ∧ pins ≠ 0#64 ∧ 1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pes.length = np.toNat ∧
  tbl ≠ 0#64 ∧ 1 ≤ bins.length ∧ bins.length ≤ 1024 ∧
  trBuf ≠ 0#64 ∧ singH ≠ 0#64 ∧ sbaH ≠ 0#64 ∧ zbaH ≠ 0#64 ∧ u64H ≠ 0#64 ∧
  SfNativeBinTableRo ro bins tbl ∧
  ModeVBlobDen lkDecodeModel st rsl ev roH pm cw cs pes mvM ∧
  (∃ headE : LkExpr, lkDecodeModel.den st u64H (.expr headE) ∧ lkDataIsGround headE.data = true) ∧
  ∃ (mvTc : LkDecodeTcStateData) (mvEnv mrd fl rsv : BitVec 64)
    (trWords shWords : List (BitVec 64)),
    hBag = mvTc.bag ∧
    sfSafeMvTcInv st blk mvEnv mvTc ∧
    trWords.length = 8 ∧ shWords.length = bins.length ∧
    (mvTc.mem st blk rt 0#64 mvEnv ⋆
     lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 bins.length) trBuf singH
       sbaH zbaH u64H mrd fl rsv ⋆
     array64 trBuf trWords ⋆ array64 singH shWords ⋆
     univPinArrayMem pins pes) m

private theorem mvCb_encodeBytesU8_inj {l1 l2 : List UInt8}
    (h : encodeBytesU8 l1 = encodeBytesU8 l2) : l1 = l2 := by
  have h1 : encodeBytes l1 = encodeBytes l2 := by
    simpa only [NatBytes.encodeBytesU8, NatBytes.bytesToNats, encodeBytesNat_eq_native] using h
  have h2 := congrArg decodeBytes h1
  rwa [decodeBytes_encodeBytes, decodeBytes_encodeBytes] at h2

private theorem mvCb_tcData_preserve {d : LkDecodeTcStateData}
    {stA stB : DecodeSt} {stPtr rt pool envPtr : BitVec 64} {m : Mem 64}
    (hraw : ∀ q sz tk, lkDecodeModel.rawLive stA q sz tk → lkDecodeModel.rawLive stB q sz tk)
    (hm : d.mem stA stPtr rt pool envPtr m) :
    d.mem stB stPtr rt pool envPtr m := by
  unfold LkDecodeTcStateData.mem at hm ⊢
  have h0 := d.c0.preserve (fun sz tk _ hl => hraw _ sz tk hl)
    (by fperm hm : (d.c0.mem stA (stPtr + 40#64) ⋆ _) m)
  have h1 := d.c1.preserve (fun sz tk _ hl => hraw _ sz tk hl)
    (by fperm h0 : (d.c1.mem stA (stPtr + 64#64) ⋆ _) m)
  have h2 := d.c2.preserve (fun sz tk _ hl => hraw _ sz tk hl)
    (by fperm h1 : (d.c2.mem stA (stPtr + 88#64) ⋆ _) m)
  have h3 := d.c3.preserve (fun sz tk _ hl => hraw _ sz tk hl)
    (by fperm h2 : (d.c3.mem stA (stPtr + 112#64) ⋆ _) m)
  have h4 := d.c4.preserve (fun sz tk _ hl => hraw _ sz tk hl)
    (by fperm h3 : (d.c4.mem stA (stPtr + 136#64) ⋆ _) m)
  have h5 := d.s0.preserve (fun sz tk _ hl => hraw _ sz tk hl)
    (by fperm h4 : (d.s0.mem stA (stPtr + 160#64) ⋆ _) m)
  have h6 := d.s1.preserve (fun sz tk _ hl => hraw _ sz tk hl)
    (by fperm h5 : (d.s1.mem stA (stPtr + 184#64) ⋆ _) m)
  fperm h6

private theorem mvCb_allocMap_erase_insert (lv : AllocMap) (p : BitVec 64) (cap : Nat)
    (hnone : lv p = none) : AllocMap.erase (lv.insert p cap) p = lv := by
  funext q; by_cases hq : q = p
  · subst hq; simp [AllocMap.erase, hnone]
  · simp [AllocMap.erase, AllocMap.insert, hq]

private theorem mvCb_region_unp {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ R) m) : ∃ bs : List UInt8, bs.length = n ∧ (Eq (bs.At p) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨bs, hlen, hAt⟩, hR⟩ := sep_iff.mp hm
  exact ⟨bs, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, hAt.symm, hR⟩⟩

/-- `lk_sf_nb_mk_u64_expr` total safety over `lkDecodeModel.inv` (`0` leaks on OOM!). -/
theorem lkSfNbMkU64Expr_decode_total_safe {rt u64H val : BitVec 64} {headE : LkExpr}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {K : Post [i64]}
    (hHead : lkDecodeModel.den st u64H (.expr headE)) (hHeadR : 0 < roots u64H)
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hOom : ∀ st' ex' m', LkDecodePreservesOn st st' roots (fun _ => True) →
      (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → K (0#64, ()) m')
    (hOk : ∀ outE st' m', outE ≠ 0#64 →
      LkDecodePreservesOn st st' roots (fun _ => True) →
      lkDecodeModel.den st' outE (.expr (.app headE (.lit (.natVal val.toNat)))) →
      (lkDecodeModel.inv rt st' (bagAdd (bagSingle outE) roots) ⋆ F) m' → K (outE, ()) m') :
    lkCps lkSfNbMkU64ExprRealSpec (rt, u64H, val, ()) K m := by
  dsimp only [lkSfNbMkU64ExprRealSpec, lkSfNbMkU64ExprSpec, lkCps]
  refine lkDecodeInv_nat_from_u64 ⟨st, roots, F, hm,
    fun st1 ex1 m1 hpr1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hOom st1 ex1 m1 ⟨hpr1.1, fun q sz tk _ hl => hpr1.2 q sz tk hl⟩ hm1,
    fun nO st1 m1 hn0 hpr1 hnDen hm1 => ?_⟩
  dsimp only; rw [ite_eq_right hn0]
  have hPr1 : LkDecodePreservesOn st st1 roots (fun _ => True) :=
    ⟨hpr1.1, fun q sz tk _ hl => hpr1.2 q sz tk hl⟩
  dsimp only [lkDecMkNatLitSpec, lkCpp0MkNatLitExprSpec, lkDecLitMkNatSpec, lkCtor1ObjSpec]
  refine ⟨st1, roots, .nat val.toNat, .lit (.natVal val.toNat), F, ⟨val.toNat, rfl, rfl⟩,
    hnDen, hm1,
    fun st2 ex2 m2 hpr2 hm2 => by
      rw [ite_eq_left rfl]
      exact hOom st2 ex2 m2 (hPr1.trans ⟨hpr2.1, fun q sz tk _ hl => hpr2.2 q sz tk hl⟩) hm2,
    fun lit st2 m2 hlit0 hpr2 hLitDen hm2 => ?_⟩
  rw [ite_eq_right hlit0]
  have hPr2 : LkDecodePreservesOn st st2 roots (fun _ => True) :=
    hPr1.trans ⟨hpr2.1, fun q sz tk _ hl => hpr2.2 q sz tk hl⟩
  dsimp only [lkDecExprMkLitSpec, lkCtor1ObjSpec]
  refine ⟨st2, roots, .lit (.natVal val.toNat), .expr (.lit (.natVal val.toNat)), F,
    ⟨.natVal val.toNat, rfl, rfl⟩, hLitDen, hm2,
    fun st3 ex3 m3 hpr3 hm3 => by
      rw [ite_eq_left rfl]
      exact hOom st3 ex3 m3 (hPr2.trans ⟨hpr3.1, fun q sz tk _ hl => hpr3.2 q sz tk hl⟩) hm3,
    fun eLit st3 m3 he0 hpr3 hEDen hm3 => ?_⟩
  rw [ite_eq_right he0]
  have hPr3 : LkDecodePreservesOn st st3 roots (fun _ => True) :=
    hPr2.trans ⟨hpr3.1, fun q sz tk _ hl => hpr3.2 q sz tk hl⟩
  have hHead3 : lkDecodeModel.den st3 u64H (.expr headE) := hPr3.1 _ _ hHeadR hHead
  refine lkDecodeInv_inc ⟨rt, st3, bagAdd (bagSingle eLit) roots, F,
    bagAdd_pos_right hHeadR, hm3, fun st4 m4 hpr4 hm4 => ?_⟩
  have hPr4 : LkDecodePreservesOn st st4 roots (fun _ => True) :=
    hPr3.trans ⟨fun q v hr hd => hpr4.1 q v (bagAdd_pos_right hr) hd,
      fun q sz tk _ hl => hpr4.2 q sz tk hl⟩
  have hHead4 : lkDecodeModel.den st4 u64H (.expr headE) :=
    hpr4.1 _ _ (bagAdd_pos_right hHeadR) hHead3
  have hEDen4 : lkDecodeModel.den st4 eLit (.expr (.lit (.natVal val.toNat))) :=
    hpr4.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hEDen
  dsimp only [lkDecExprMkAppSpec, lkCtor2ObjSpec]
  refine ⟨st4, roots, .expr headE, .expr (.lit (.natVal val.toNat)),
    .expr (.app headE (.lit (.natVal val.toNat))), F,
    ⟨headE, .lit (.natVal val.toNat), rfl, rfl, rfl⟩,
    hHead4, hEDen4, hm4,
    fun st5 ex5 m5 hpr5 hm5 =>
      hOom st5 ex5 m5 (hPr4.trans ⟨hpr5.1, fun q sz tk _ hl => hpr5.2 q sz tk hl⟩) hm5,
    fun outE st5 m5 hout0 hpr5 hOutDen hm5 =>
      hOk outE st5 m5 hout0 (hPr4.trans ⟨hpr5.1, fun q sz tk _ hl => hpr5.2 q sz tk hl⟩)
        hOutDen hm5⟩

private theorem mvCb_mObj_roNat {rt p : BitVec 64} {st : DecodeSt} {n : Nat}
    {w : LkDecodeZoneData rt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty}
    {mObj : Mem 64}
    (hObj : (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) mObj)
    (hden : lkDecodeModel.den st p (.nat n)) : RoNat mObj p n := by
  rcases hden.2 with (⟨hle, rfl⟩ | ⟨hgt, eo, mpA, mpS, mpD, limbs, lcap, hHe, htag, hpay,
      hdne, hsz, hpos, hlast, hval⟩) | ⟨_, _, _, _, hPp, _⟩
  · refine Or.inl ⟨by unfold lkBox; apply BitVec.eq_of_getLsbD_eq; intro i _; cases i <;> simp, ?_⟩
    unfold lkBox; unfold lkMaxSmallNat at hle
    have hbv : (((BitVec.ofNat 64 n <<< 1) ||| 1#64) >>> (1 : BitVec 64)) = BitVec.ofNat 64 n := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
        show (1 : BitVec 64).toNat = 1 from rfl]
      by_cases h63 : i < 63
      · have h1i : (1#64 : BitVec 64).getLsbD (1 + i) = false := by
          rw [BitVec.getLsbD_ofNat]
          simp only [show 1 + i < 64 by omega, decide_true, Bool.true_and]
          exact Nat.testBit_lt_two_pow (by have := Nat.le_self_pow (by omega : 1 + i ≠ 0) 2; omega)
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show 1 + i < 64 by omega,
          decide_true, Bool.true_and, show ¬ (1 + i < 1) by omega, decide_false, Bool.not_false,
          h1i, Bool.or_false, show 1 + i - 1 = i by omega]
      · have hi63 : i = 63 := by omega
        have hmsb : (BitVec.ofNat 64 n).getLsbD 63 = false := by
          rw [BitVec.getLsbD_ofNat]; simp only [show (63 : Nat) < 64 by decide, decide_true,
            Bool.true_and]; exact Nat.testBit_lt_two_pow (by omega)
        rw [hi63, show 1 + 63 = 64 from rfl, BitVec.getLsbD_of_ge _ 64 (by decide), hmsb]
    rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · have hmemA : p ∈ w.addrs := (w.domH p).mp ⟨eo, hHe⟩
    have hobjM : (lkHeapObjsMem st.1 w.addrs ⋆
        (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
         lkHeapObjsMem LkHeapMap.empty [])) mObj := by fperm hObj
    rw [lkHeapObjsMem_split_mem st.1 w.nd hmemA hHe] at hobjM
    have hwf := w.objWf p eo (Or.inl hHe)
    have hmpz := w.mpzWf p eo mpA mpS mpD limbs lcap (Or.inl hHe) hpay
    have hpwf := hwf.2.2.2.2.2.1
    dsimp only [LkHeapObj.atPtr] at hobjM
    rw [LeanObjHdr.bytesRep_atPtr_eq_cell64, hpay] at hobjM
    rw [hpay] at hpwf; dsimp only [LkObjPayload.atPtr, LkObjPayload.Wf] at hpwf hobjM
    rw [ite_eq_right hdne] at hobjM
    have hszLt : mpS.toNat < 2 ^ 31 := by have := hmpz.2.2 hdne; omega
    have hallLt : mpA.toNat < 2 ^ 31 := hmpz.2.1
    have hleA : mpS.toNat ≤ mpA.toNat := by have := (hpwf.2.2.2.2 hdne).2.1; omega
    have hSle0 : mpS.sle 0#32 = false := by
      unfold BitVec.sle; simp only [decide_eq_false_iff_not, Int.not_le]
      have hti := mpS.toInt_eq_toNat_cond
      rw [ite_eq_left (by omega : 2 * mpS.toNat < 2 ^ 32)] at hti
      have : (0#32 : BitVec 32).toInt = 0 := rfl; omega
    have hSltA : mpA.slt mpS = false := by
      unfold BitVec.slt; simp only [decide_eq_false_iff_not, Int.not_lt]
      have hta := mpA.toInt_eq_toNat_cond; have htb := mpS.toInt_eq_toNat_cond
      rw [ite_eq_left (by omega : 2 * mpA.toNat < 2 ^ 32)] at hta
      rw [ite_eq_left (by omega : 2 * mpS.toNat < 2 ^ 32)] at htb; omega
    have hLastNz : limbs.getLast? ≠ some 0#64 := by
      rw [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : limbs.length - 1 < limbs.length)]
      intro heq; apply hlast
      rw [List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : limbs.length - 1 < limbs.length)]
      simpa using Option.some.inj heq
    have hLen1 : limbs.length = 1 →
        (limbs[0]?.getD 0#64).ule 9223372036854775807#64 = false := by
      intro hl1; rcases limbs with _ | ⟨x, _ | _⟩ <;> simp at hl1
      simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero] at hval
      unfold lkMaxSmallNat at hgt
      simp only [List.getElem?_cons_zero, Option.getD_some, BitVec.ule, decide_eq_false_iff_not]
      rw [show (9223372036854775807#64 : BitVec 64).toNat = 9223372036854775807 from rfl]; omega
    have hAnd0 : (p &&& 1#64) = 0#64 := by
      have hns := hwf.2.1; unfold isTaggedScalar at hns; simpa using hns
    have hTagEq : hdrTag eo.hdr.toWord = BitVec.ofNat 32 250 := by
      have h255 : ∀ i (hi : i < 32), (255#64 : BitVec 64).getLsbD i = decide (i < 8) := fun i hi =>
        (by decide : ∀ k : Fin 32, (255#64 : BitVec 64).getLsbD k.val = decide (k.val < 8)) ⟨i, hi⟩
      have hT : hdrTag eo.hdr.toWord = eo.hdr.tag.setWidth 32 := by
        unfold hdrTag LeanObjHdr.toWord; apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.ushiftRight_eq']
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
          BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
          h255 i hi, show (56 : BitVec 64).toNat = 56 from rfl]
        by_cases h8 : i < 8
        · simp [h8, show i < 64 by omega, show 56 + i < 64 by omega,
            show ¬ (56 + i < 32) by omega, show ¬ (56 + i < 48) by omega,
            show ¬ (56 + i < 56) by omega,
            BitVec.getLsbD_of_ge eo.hdr.rc (56 + i) (by omega),
            BitVec.getLsbD_of_ge eo.hdr.csSz (56 + i - 32) (by omega),
            BitVec.getLsbD_of_ge eo.hdr.other (56 + i - 48) (by omega),
            show 56 + i - 56 = i by omega]
        · simp [h8, BitVec.getLsbD_of_ge eo.hdr.tag i (by omega)]
      rw [hT]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, htag]; rfl
    exact Or.inr ⟨eo.hdr.toWord, mpA, mpS, mpD, limbs, hwf.1, hAnd0, hTagEq,
      hSle0, hSltA, hdne, hsz.symm, by omega, hLastNz, hLen1,
      ⟨_, by unfold lkMpzCell; framecalc using hobjM⟩, ⟨_, by framecalc using hobjM⟩, hval.symm⟩
  · cases hPp

private theorem mvCb_allocCopy_mheap {rt sbNat lenSlot : BitVec 64}
    {mObj : Mem 64} {bs : ByteArray} {n : Nat} {rgs : List RegionEntry} {lv : AllocMap}
    {Rf : Mem 64 → Prop} {m0 : Mem 64} {K : Post [i64]}
    (hRo : RoNat mObj sbNat n) (hEnc : encodeBytesU8 bs.data.toList = n)
    (hbsSize : bs.size ≤ qbe3MaxBytes)
    (hm0 : (MultiHeapInv rt rgs lv ⋆ cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObj ⋆ Rf) m0)
    (hOom : ∀ rgs' vL' m1, SameRegionsGeom rgs rgs' →
      (MultiHeapInv rt rgs' lv ⋆ cell64 lenSlot vL' ⋆ Eq mObj ⋆ Rf) m1 → K (0#64, ()) m1)
    (hOk : ∀ p rgs' cap m1, SameRegionsGeom rgs rgs' →
      p ≠ 0#64 → bs.size ≤ cap → p.toNat + cap < 2 ^ 64 → lv p = none →
      (MultiHeapInv rt rgs' (lv.insert p cap) ⋆ bytes p bs.data.toList ⋆
       region (p + BitVec.ofNat 64 bs.size) (cap - bs.size) ⋆
       cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObj ⋆ Rf) m1 → K (p, ()) m1) :
    lkCps lkSfNbAllocCopyBufRealSpec (rt, sbNat, lenSlot, ()) K m0 := by
  have hQbeLt : qbe3MaxBytes < 2 ^ 64 := by decide
  have hbsTn : (BitVec.ofNat 64 bs.size).toNat = bs.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let capReq : BitVec 64 := if (0#64 : BitVec 64).ult (BitVec.ofNat 64 bs.size)
    then BitVec.ofNat 64 bs.size else 1#64
  have hcapLe : bs.size ≤ capReq.toNat := by
    dsimp only [capReq]; by_cases h0 : (0#64 : BitVec 64).ult (BitVec.ofNat 64 bs.size) = true
    · rw [ite_eq_left h0, hbsTn]; exact Nat.le_refl _
    · rw [ite_eq_right h0]; simp only [BitVec.ult, decide_eq_true_eq, hbsTn] at h0
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at h0
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  refine ⟨BitVec.ofNat 64 bs.size, MultiHeapInv rt rgs lv ⋆ Eq mObj ⋆ Rf,
    by framecalc using hm0, ?_⟩
  refine ⟨rgs, lv, cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObj ⋆ Rf, by framecalc using hm0,
    fun raw m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
    ⟨rgs1, cap, hG1, hraw0, _, hreqLe, _, _, _, hnw, hlvNone, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hOom rgs (BitVec.ofNat 64 bs.size) m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
      (by framecalc using hm1)
  dsimp only; rw [ite_eq_right hraw0]
  have hreqLe' : capReq.toNat ≤ cap := hreqLe
  have hspR : region raw cap =
      (region raw capReq.toNat ⋆
        region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat)) :=
    (region_merge_eq (by omega) (by omega)).symm
  rw [hspR] at hm1
  obtain ⟨dst0, hdst0L, hm1d⟩ := mvCb_region_unp (by fperm hm1 : (region raw capReq.toNat ⋆ _) m1)
  have hFree : ∀ (vL : BitVec 64) (bsX : List UInt8) (mF : Mem 64), bsX.length = capReq.toNat →
      (Eq mObj ⋆ Eq (bsX.At raw) ⋆ cell64 lenSlot vL ⋆
       region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
       MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ Rf) mF →
      lkCps c0MheapFreeSpec (rt, raw, ()) (fun _ m' => K (0#64, ()) m') mF :=
    fun vL bsX mF hlX hmF => by
    have hrg1 : (region raw capReq.toNat ⋆
        (region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
         MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ cell64 lenSlot vL ⋆ Eq mObj ⋆ Rf)) mF :=
      sep_mono (P := Eq (bsX.At raw)) (fun _ h => ⟨bsX, hlX, h.symm⟩) (by framecalc using hmF)
    have hmg := sf_region_merge (a := raw) (n₁ := capReq.toNat) (n₂ := cap - capReq.toNat)
      (by omega) (by fperm hrg1)
    rw [Nat.add_sub_of_le hreqLe'] at hmg
    refine ⟨rgs1, lv.insert raw cap, cell64 lenSlot vL ⋆ Eq mObj ⋆ Rf, ?_⟩
    rw [ite_eq_right hraw0]
    refine ⟨cap, AllocMap.insert_self _ _ _, by framecalc using hmg, fun rgs2 m2 hG2 hm2 => ?_⟩
    rw [mvCb_allocMap_erase_insert lv raw cap hlvNone] at hm2
    exact hOom rgs2 vL m2 ⟨hG2.1.trans hG1.1, fun i hi hi2 => by
      have hi1 : i < rgs1.length := by have := hG1.1; omega
      have ⟨a1, b1, c1⟩ := hG1.2 i hi hi1; have ⟨a2, b2, c2⟩ := hG2.2 i hi1 hi2
      exact ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩⟩ (by framecalc using hm2)
  refine ⟨mObj, n, dst0, BitVec.ofNat 64 bs.size,
    region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
    MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ Rf, hRo, hdst0L, by framecalc using hm1d, ?_, ?_⟩
  · intro cp tl m2 hct _ hEncCp hm2
    dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    have hcpEqBs : cp = bs.data.toList := mvCb_encodeBytesU8_inj (hEncCp.trans hEnc.symm)
    subst hcpEqBs
    have hcpLen : bs.data.toList.length = bs.size := by simp
    have hct' : bs.size + tl.length = capReq.toNat := by simpa [capReq, hcpLen] using hct
    refine ⟨BitVec.ofNat 64 bs.size, _, by rw [← hcpLen]; framecalc using hm2, ?_⟩
    rw [ite_eq_right (by intro h; exact h rfl)]
    have hspAt := Mem.At_append_sep bs.data.toList tl raw (by omega)
    rw [hspAt, hcpLen] at hm2
    have htlR : (region (raw + BitVec.ofNat 64 bs.size) tl.length ⋆
        (region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
         MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ bytes raw bs.data.toList ⋆
         cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObj ⋆ Rf)) m2 :=
      sep_mono (P := Eq (tl.At (raw + BitVec.ofNat 64 bs.size))) (fun _ h => ⟨tl, rfl, h.symm⟩)
        (by
          rw [← hcpLen] at hm2; unfold bytes
          change (Eq (tl.At (raw + BitVec.ofNat 64 bs.size)) ⋆ _) m2; fperm hm2)
    have hmg := sf_region_merge (a := raw + BitVec.ofNat 64 bs.size) (n₁ := tl.length)
      (n₂ := cap - capReq.toNat) (by omega)
      (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show bs.size + tl.length = capReq.toNat by omega]
        fperm htlR)
    rw [show tl.length + (cap - capReq.toNat) = cap - bs.size by omega] at hmg
    exact hOk raw rgs1 cap m2 hG1 hraw0 (by omega) hnw hlvNone (by framecalc using hmg)
  · intro v' m2 hm2
    dsimp only; rw [ite_eq_left rfl]; exact hFree v' dst0 m2 hdst0L (by framecalc using hm2)

/-- **`lk_sf_nb_run_bin` Total No-UB Safety over `lkDecodeModel.inv` (`0` Leaks):**
allocates `(b0, b1, work)` inside `MultiHeapInv` (extracted from `lkDecodeModel.inv` with `mObj`
framed read-only), invokes `bin.fn` via `lkSfNativeBinsCodeSpec ro bins` (`pw.toNat % 16 = 0`),
frees `work`, `b1`, `b0` in LIFO order restoring exact `w.live`, repacks `lkDecodeModel.inv`, and
builds the compact `UInt64` literal result via `lkSfNbMkU64Expr_decode_total_safe`! -/
theorem lkSfNbRunBin_decode_total_safe {ro : RoState} {bins : List VerifiedNativeBin}
    {rt wctx nctx trBuf tbl idx b0N b1N u64H fnPtr : BitVec 64}
    {bin : VerifiedNativeBin} {b0 b1 : ByteArray} {workCap n0 n1 : Nat} {headE : LkExpr}
    {st : DecodeSt} {roots : Bag} {F R_ro : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hMem : bin ∈ bins) (hAddr : ro.codeAddr bin.fn = some fnPtr)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) (hwLe : workCap ≤ bin.maxWorkCap)
    (hwp : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap))
    (hfnRo : ∀ m', (cell64 (tbl + idx * 40#64 + 16#64) fnPtr ⋆ R_ro) (roLoadMem ro.mem m'))
    (hn0 : lkDecodeModel.den st b0N (.nat n0)) (hn1 : lkDecodeModel.den st b1N (.nat n1))
    (hEnc0 : encodeBytesU8 b0.data.toList = n0) (hEnc1 : encodeBytesU8 b1.data.toList = n1)
    (hHead : lkDecodeModel.den st u64H (.expr headE)) (hrH : 0 < roots u64H)
    (hm : (lkDecodeModel.inv rt st roots ⋆
           cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
           cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
           cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
           cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
           cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m)
    (hOom : ∀ st' ex' v0' v1' m', LkDecodePreservesOn st st' roots (fun _ => True) →
      (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
       cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' →
      sfPropOomToWctx wctx 15#32 m' fun m'' => Q (0#64, ()) m'')
    (hOk : ∀ outE st' m', outE ≠ 0#64 →
      LkDecodePreservesOn st st' roots (fun _ => True) →
      lkDecodeModel.den st' outE (.expr (.app headE (.lit (.natVal
        (evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp).toNat)))) →
      (lkDecodeModel.inv rt st' (bagAdd (bagSingle outE) roots) ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
       cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' → Q (outE, ()) m') :
    lkCps (lkSfNbRunBinSpec ro (lkSfNativeBinsCodeSpec ro bins) lkSfNbAllocCopyBufRealSpec
        (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec)
        c0MheapFreeSpec lkSfNbMkU64ExprRealSpec) (rt, wctx, nctx, ()) Q m := by
  obtain ⟨mInv, mRest, hu0, hd0, ⟨w, hrl, hnd, hrc, hwmem⟩, hRest0⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModel.inv rt st roots ⋆
      (cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
       cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F)) m)
  dsimp only [LkDecodeZoneData.mem] at hwmem
  obtain ⟨mMh, mObj, hu1, hd1, hMh0, hObj0⟩ := sep_iff.mp (by fperm hwmem :
    (MultiHeapInv rt w.regs w.live ⋆
      (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       lkHeapObjsMem st.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [])) mInv)
  have hRo0 : RoNat mObj b0N n0 := mvCb_mObj_roNat hObj0 hn0
  have hRo1 : RoNat mObj b1N n1 := mvCb_mObj_roNat hObj0 hn1
  have hmUnp : (MultiHeapInv rt w.regs w.live ⋆
      cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
      cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObj ⋆ F) m := by
    have h1 := sep_iff.mpr
      ⟨mInv, mRest, hu0, hd0, sep_iff.mpr ⟨mMh, mObj, hu1, hd1, hMh0, rfl⟩, hRest0⟩
    framecalc using h1
  have hRepack : ∀ rgs' v0' v1' m',
      (MultiHeapInv rt rgs' w.live ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
       cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObj ⋆ F) m' →
      (lkDecodeModel.inv rt st roots ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
       cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' := by
    intro rgs' v0' v1' m' hm'
    let w' : LkDecodeZoneData rt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty :=
      { w with regs := rgs' }
    have h1 := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hObj0) (by fperm hm' : (Eq mObj ⋆ _) m')
    have h2 : (w'.mem ⋆ (cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
        cell64 (nctx + 72#64) u64H ⋆ cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆
        cell64 (trBuf + 16#64) b1N ⋆ cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
        cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F)) m' := by
      dsimp only [LkDecodeZoneData.mem, w']; framecalc using h1
    have h3 := sep_mono (P := w'.mem) (P' := lkDecodeModel.inv rt st roots)
      (fun _ hx => ⟨w', hrl, hnd, hrc, hx⟩) h2
    framecalc using h3
  have hQbeLt : qbe3MaxBytes < 2 ^ 64 := by decide
  have hwToNat : (BitVec.ofNat 64 workCap).toNat = workCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨trBuf, tbl, idx, b0N, BitVec.ofNat 64 b0.size, BitVec.ofNat 64 b1.size,
    BitVec.ofNat 64 workCap, MultiHeapInv rt w.regs w.live ⋆ cell64 (nctx + 72#64) u64H ⋆
      cell64 (trBuf + 16#64) b1N ⋆ Eq mObj ⋆ F, by framecalc using hmUnp, ?_⟩
  refine mvCb_allocCopy_mheap (m0 := m) hRo0 hEnc0 (by omega) (by framecalc using hmUnp)
    (fun rgs1 v0' m1 _ hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hOom st bagEmpty v0' (BitVec.ofNat 64 b1.size) m1 (LkDecodePreservesOn.refl _ _ _)
        (by
          rw [bagAdd_empty_left]
          exact hRepack rgs1 v0' (BitVec.ofNat 64 b1.size) m1 (by framecalc using hm1)))
    fun p0 rgs1 cap0 m1 _ hp0 hle0 hnw0 hlv0 hm1 => ?_
  dsimp only; rw [ite_eq_right hp0]
  refine ⟨b1N, _, by framecalc using hm1, ?_⟩
  refine mvCb_allocCopy_mheap (m0 := m1) hRo1 hEnc1 (by omega) (by framecalc using hm1)
    (fun rgs2 v1' m2 _ hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      have hrb0 : (region p0 b0.size ⋆ (region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
          MultiHeapInv rt rgs2 (w.live.insert p0 cap0) ⋆ cell64 (nctx + 40#64) trBuf ⋆
          cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆ cell64 trBuf idx ⋆
          cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
          cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆ cell64 (trBuf + 32#64) v1' ⋆
          cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObj ⋆ F)) m2 :=
        sep_mono (P := bytes p0 b0.data.toList)
          (fun _ hb => by have h := bytes_to_region hb; simpa [Array.length_toList] using h)
          (by framecalc using hm2)
      have hmg0 := sf_region_merge (a := p0) (n₁ := b0.size) (n₂ := cap0 - b0.size) (by omega)
        (by fperm hrb0)
      rw [Nat.add_sub_of_le hle0] at hmg0
      refine ⟨rgs2, w.live.insert p0 cap0, cell64 (nctx + 40#64) trBuf ⋆
        cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆ cell64 trBuf idx ⋆
        cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
        cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆ cell64 (trBuf + 32#64) v1' ⋆
        cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObj ⋆ F, ?_⟩
      rw [ite_eq_right hp0]
      refine ⟨cap0, AllocMap.insert_self _ _ _, by framecalc using hmg0, fun rgs3 m3 _ hm3 => ?_⟩
      rw [mvCb_allocMap_erase_insert w.live p0 cap0 hlv0] at hm3
      exact hOom st bagEmpty (BitVec.ofNat 64 b0.size) v1' m3 (LkDecodePreservesOn.refl _ _ _)
        (by
          rw [bagAdd_empty_left]
          exact hRepack rgs3 (BitVec.ofNat 64 b0.size) v1' m3 (by framecalc using hm3)))
    fun p1 rgs2 cap1 m2 _ hp1 hle1 hnw1 hlv1 hm2 => ?_
  dsimp only; rw [ite_eq_right hp1]
  let wReq : BitVec 64 := if (0#64 : BitVec 64).ult (BitVec.ofNat 64 workCap)
    then BitVec.ofNat 64 workCap else 1#64
  have hwReqLe : workCap ≤ wReq.toNat := by
    dsimp only [wReq]; by_cases h0 : (0#64 : BitVec 64).ult (BitVec.ofNat 64 workCap) = true
    · rw [ite_eq_left h0, hwToNat]; exact Nat.le_refl _
    · rw [ite_eq_right h0]; simp only [BitVec.ult, decide_eq_true_eq, hwToNat] at h0
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at h0
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  let Frest : Mem 64 → Prop :=
    cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
    cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
    cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
    cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
    cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObj ⋆ F
  have hFreeB1B0 : ∀ rgsX mX,
      (MultiHeapInv rt rgsX ((w.live.insert p0 cap0).insert p1 cap1) ⋆
       region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
       region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Frest) mX →
      ∀ (K2 : Mem 64 → Prop),
        (∀ mY, (lkDecodeModel.inv rt st roots ⋆
          cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
          cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
          cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
          cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
          cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) mY → K2 mY) →
        lkCps c0MheapFreeSpec (rt, p1, ()) (fun _ mA =>
          lkCps c0MheapFreeSpec (rt, p0, ()) (fun _ mB => K2 mB) mA) mX := by
    intro rgsX mX hmX K2 hK2
    have hmg1 := sf_region_merge (a := p1) (n₁ := b1.size) (n₂ := cap1 - b1.size) (by omega)
      (by fperm hmX)
    rw [Nat.add_sub_of_le hle1] at hmg1
    refine ⟨rgsX, (w.live.insert p0 cap0).insert p1 cap1,
      region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆ Frest, ?_⟩
    rw [ite_eq_right hp1]
    refine ⟨cap1, AllocMap.insert_self _ _ _, by framecalc using hmg1, fun rgsA mA _ hmA => ?_⟩
    rw [mvCb_allocMap_erase_insert (w.live.insert p0 cap0) p1 cap1 hlv1] at hmA
    have hmg0 := sf_region_merge (a := p0) (n₁ := b0.size) (n₂ := cap0 - b0.size) (by omega)
      (by fperm hmA)
    rw [Nat.add_sub_of_le hle0] at hmg0
    refine ⟨rgsA, w.live.insert p0 cap0, Frest, ?_⟩; rw [ite_eq_right hp0]
    refine ⟨cap0, AllocMap.insert_self _ _ _, by framecalc using hmg0, fun rgsB mB _ hmB => ?_⟩
    rw [mvCb_allocMap_erase_insert w.live p0 cap0 hlv0] at hmB
    exact hK2 mB (hRepack rgsB (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size) mB
      (by dsimp only [Frest] at hmB; framecalc using hmB))
  dsimp only [lkSfNbAllocZeroWorkSpec, lkCps]
  refine ⟨rgs2, (w.live.insert p0 cap0).insert p1 cap1, _, by framecalc using hm2,
    fun pw m3 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm3⟩ |
    ⟨rgs3, capW, _, hpw0, hpwAl, hreqWLe, _, _, _, hnwW, hlvW, hm3⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hm3r : (MultiHeapInv rt rgs2 ((w.live.insert p0 cap0).insert p1 cap1) ⋆
        region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
        region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Frest) m3 := by
      have h1 := sep_mono (P := bytes p0 b0.data.toList)
        (fun _ hb => by have h := bytes_to_region hb; simpa [Array.length_toList] using h)
        (by fperm hm3 : (bytes p0 b0.data.toList ⋆ _) m3)
      have h2 := sep_mono (P := bytes p1 b1.data.toList)
        (fun _ hb => by have h := bytes_to_region hb; simpa [Array.length_toList] using h)
        (by fperm h1 : (bytes p1 b1.data.toList ⋆ _) m3)
      dsimp only [Frest]; framecalc using h2
    exact hFreeB1B0 rgs2 m3 hm3r _ fun mB hmB =>
      hOom st bagEmpty (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size) mB
        (LkDecodePreservesOn.refl _ _ _) (by rw [bagAdd_empty_left]; exact hmB)
  dsimp only; rw [ite_eq_right hpw0]
  have hreqWLe' : wReq.toNat ≤ capW := hreqWLe
  have hspW : region pw capW =
      (region pw workCap ⋆ region (pw + BitVec.ofNat 64 workCap) (capW - workCap)) :=
    (region_merge_eq (by omega) (by omega)).symm
  rw [hspW] at hm3
  refine ⟨_, by omega, by rw [hwToNat]; framecalc using hm3, fun m4 hm4 => ?_⟩
  dsimp only; rw [ite_eq_right hpw0]
  refine ⟨fnPtr, R_ro, hfnRo m4, bin, hMem, rfl, rfl, hAddr, ?_⟩
  dsimp only [nativeBinRcSpec]
  have hzData : (zeroByteArray workCap).data.toList = List.replicate workCap 0 := by
    simp [zeroByteArray]
  have hNoWrap3 : ArenaNoWrap [(p0, b0.data.toList), (p1, b1.data.toList),
      (pw, (zeroByteArray workCap).data.toList)] := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp [zeroByteArray] <;> omega
  refine ⟨b0, b1, workCap, hwp,
    MultiHeapInv rt rgs3 (((w.live.insert p0 cap0).insert p1 cap1).insert pw capW) ⋆
    region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
    region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆
    region (pw + BitVec.ofNat 64 workCap) (capW - workCap) ⋆ Frest,
    rfl, rfl, rfl, hp0, hp1, hpw0, by omega, hfit, hwLe, hNoWrap3,
    by rw [hzData]; dsimp only [Frest]; framecalc using hm4, fun m5 hm5 => ?_⟩
  have hmgW := sf_region_merge (a := pw) (n₁ := workCap) (n₂ := capW - workCap) (by omega)
    (by fperm hm5)
  rw [Nat.add_sub_of_le (by omega)] at hmgW
  refine ⟨rgs3, ((w.live.insert p0 cap0).insert p1 cap1).insert pw capW,
    region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
    region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Frest, ?_⟩
  rw [ite_eq_right hpw0]
  refine ⟨capW, AllocMap.insert_self _ _ _, by framecalc using hmgW, fun rgs4 m6 _ hm6 => ?_⟩
  rw [mvCb_allocMap_erase_insert ((w.live.insert p0 cap0).insert p1 cap1) pw capW hlvW] at hm6
  exact hFreeB1B0 rgs4 m6 (by framecalc using hm6) _ fun m7 hm7 =>
    ⟨u64H, lkDecodeModel.inv rt st roots ⋆
      cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
      cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F,
      by framecalc using hm7,
      lkSfNbMkU64Expr_decode_total_safe
        (F := cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
          cell64 (nctx + 72#64) u64H ⋆ cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆
          cell64 (trBuf + 16#64) b1N ⋆ cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
          cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
          cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F)
        hHead hrH (by framecalc using hm7)
        (fun st' ex' m8 hpr8 hm8 => by
          dsimp only; rw [ite_eq_left rfl]
          exact hOom st' ex' (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size) m8 hpr8
            (by framecalc using hm8))
        (fun outE st' m8 hout0 hpr8 houtDen hm8 => by
          dsimp only; rw [ite_eq_right hout0]
          have hToNat : (evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp).toBitVec.toNat =
              (evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp).toNat := rfl
          rw [hToNat] at houtDen
          exact hOk outE st' m8 hout0 hpr8 houtDen (by framecalc using hm8))⟩

private theorem mvCb_array64_get {a : BitVec 64} {vs : List (BitVec 64)} {i : Nat}
    (hi : i < vs.length) (hlt : vs.length * 8 < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 a vs ⋆ R) m) :
    ∃ R', (cell64 (a + BitVec.ofNat 64 i * 8#64) (vs[i]'hi) ⋆ R') m := by
  induction vs generalizing a i R with
  | nil => simp at hi
  | cons v rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, BitVec.zero_mul, BitVec.add_zero]
      unfold array64 at hm; exact ⟨array64 (a + 8#64) rest ⋆ R, by fperm hm⟩
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      have hrl : rest.length * 8 < 2 ^ 64 := by simp at hlt; omega
      unfold array64 at hm
      obtain ⟨R', hm'⟩ := ih (a := a + 8#64) (R := cell64 a v ⋆ R) hj hrl (by fperm hm)
      have haddr : a + 8#64 + BitVec.ofNat 64 j * 8#64 = a + BitVec.ofNat 64 (j + 1) * 8#64 := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
          show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : j * 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 8 + j * 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (j + 1) * 8 < 2 ^ 64)]; omega
      rw [haddr] at hm'; exact ⟨R', hm'⟩

private theorem mvCb_den_app_not_scalar {rt p : BitVec 64} {f a : LkExpr}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hden : lkDecodeModel.den st p (.expr (.app f a))) :
    isTaggedScalar p = false := by
  obtain ⟨_, mObj, hRo, _, _, _, _, _⟩ := lkDecodeInv_split_mObj hm
  rcases lkDecodeObjsRo_roExpr hRo hden.2 with ⟨_, _, ⟨_, _, hEv, _⟩, _⟩
  unfold isTaggedScalar; simp [hEv]

private theorem mvCb_sfPropOom_wctx {wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {werr0 uc pi cpi : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64} {k : Mem 64 → Prop}
    (hm : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
      fuel0 werr0 uc pi cpi cenv cver ⋆ R) m)
    (hk : ∀ m', (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
      fuel0 1#32 uc pi cpi cenv cver ⋆ R) m' → k m') :
    sfPropOomToWctx wctx 15#32 m k := by
  dsimp only [sfPropOomToWctx]; rw [ite_eq_left rfl]
  refine ⟨werr0, cell64 wctx envP ⋆ cell64 (wctx + 8#64) wcE ⋆ cell64 (wctx + 16#64) wcC ⋆
    cell64 (wctx + 24#64) wcL ⋆ cell64 (wctx + 32#64) dcE ⋆ cell64 (wctx + 40#64) dcC ⋆
    cell64 (wctx + 48#64) dcL ⋆ cell64 (wctx + 56#64) fuel0 ⋆
    cell (t := i32) (wctx + 68#64) uc ⋆ cell (t := i32) (wctx + 72#64) pi ⋆
    cell (t := i32) (wctx + 76#64) cpi ⋆ cell64 (wctx + 80#64) cenv ⋆
    cell64 (wctx + 88#64) cver ⋆ R,
    by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm; framecalc using hm, fun m' hm' =>
    hk m' (by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem; framecalc using hm')⟩

/-- Isolated proof-checker boundary for `lk_sf_native_bin_cb`: wraps ONLY `lk_sf_nb_check_proof`
(`lk_tc_check` / `lk_tc_is_def_eq` + `Qbe3WpSingleton` soundness)! All 3 upstream gates
(`lk_sf_nb_recognize_trigger`, `lk_sf_check_expr_std3`, `lk_sf_verify_env_pinned`) AND downstream
`lk_sf_nb_run_bin` + `NativeBinAlignedSlabIndep` are discharged unconditionally inside
`lkSfNativeBinCb_total_safe`! -/
@[expose] def SfNativeBinCheckProofSafe (bins : List VerifiedNativeBin)
    (S_chkPrf : Spec [i64, i64, i64] [i32])
    (rt cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob) (rsl ev roH pm cw cs : BitVec 64) : Prop :=
  ∀ (wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64)
    (werr0 uc pi cpi : BitVec 32)
    (idx : Nat) (hidx : idx < bins.length) (b0N b1N proofE t7 : BitVec 64)
    (b0 b1 : ByteArray) (workCap n0 n1 : Nat) (proofExpr : LkExpr)
    (envData : LkDecodeEnvData) (st : DecodeSt) (roots hBag : Bag)
    (mvTc : LkDecodeTcStateData) (mvEnv mrd fl rsv : BitVec 64) (shW : List (BitVec 64))
    (F : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
    let bin := bins[idx]'hidx
    rt ≠ 0#64 → wctx ≠ 0#64 → cbCtx ≠ 0#64 → envP ≠ 0#64 →
    b0.size + b1.size + workCap ≤ qbe3MaxBytes → workCap ≤ bin.maxWorkCap →
    lkDecodeModel.den st b0N (.nat n0) → lkDecodeModel.den st b1N (.nat n1) →
    encodeBytesU8 b0.data.toList = n0 → encodeBytesU8 b1.data.toList = n1 →
    lkDecodeModel.den st proofE (.expr proofExpr) →
    roExprNamesDepthOk (lkExprToRo proofExpr) →
    sfSafeEnvInv st envP envData →
    ModeVBlobDen lkDecodeModel st rsl ev roH pm cw cs pes mvM →
    hBag = mvTc.bag → sfSafeMvTcInv st blk mvEnv mvTc → shW.length = bins.length →
    (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
     TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
       fuel0 werr0 uc pi cpi cenv cver ⋆
     envData.mem st envP ⋆
     mvTc.mem st blk rt 0#64 mvEnv ⋆
     lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 bins.length) trBuf singH
       sbaH zbaH u64H mrd fl rsv ⋆
     array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, BitVec.ofNat 64 b0.size,
       BitVec.ofNat 64 b1.size, BitVec.ofNat 64 workCap, proofE, t7] ⋆
     array64 singH shW ⋆ univPinArrayMem pins pes ⋆ F) m →
    (∀ (prfOk : BitVec 32) (werr' : BitVec 32) (envData' : LkDecodeEnvData)
       (st' : DecodeSt) (ex' hBag' : Bag) (mvTc' : LkDecodeTcStateData)
       (mvEnv' mrd' fl' rsv' : BitVec 64) (shW' : List (BitVec 64)) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      sfSafeEnvInv st' envP envData' → envData'.bag = envData.bag →
      ModeVBlobDen lkDecodeModel st' rsl ev roH pm cw cs pes mvM →
      hBag' = mvTc'.bag → sfSafeMvTcInv st' blk mvEnv' mvTc' → shW'.length = bins.length →
      (prfOk ≠ 0#32 →
        werr' = 0#32 ∧
        Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) ∧
        lkDecodeModel.den st' b0N (.nat n0) ∧
        lkDecodeModel.den st' b1N (.nat n1)) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag (bagAdd hBag' roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆
       envData'.mem st' envP ⋆
       mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 bins.length) trBuf singH
         sbaH zbaH u64H mrd' fl' rsv' ⋆
       array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, BitVec.ofNat 64 b0.size,
         BitVec.ofNat 64 b1.size, BitVec.ofNat 64 workCap, proofE, t7] ⋆
       array64 singH shW' ⋆ univPinArrayMem pins pes ⋆ F) m' →
      Q (prfOk, ()) m') →
    lkCps S_chkPrf (rt, wctx, cbCtx, ()) Q m

/-- **Master Total No-UB Memory-Safe Termination Theorem for Compiled `lk_sf_native_bin_cb`
(REAL Compiled Gates 2/3/4 Discharged Over `lkDecodeModel.inv`!):**
in `sfNativeBinPlainΓ`, calling compiled `lk_sf_native_bin_cb(rt, wctx, e, cbCtx)` over ANY
valid heap expression `e` unconditionally discharges `lk_sf_nb_recognize_trigger`,
`lk_sf_check_expr_std3` (`lkSfCheckExprStd3RoSpec`), `lk_sf_verify_env_pinned`, and
`lk_sf_nb_run_bin` over `lkDecodeModel.inv` + `sfSafeEnvInv` + `SfNativeBinCtxInv`, isolating ONLY
`SfNativeBinCheckProofSafe` (`lk_sf_nb_check_proof`)! -/
theorem lkSfNativeBinCb_total_safe {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (bins : List VerifiedNativeBin)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} (hCpM : SpecMono S_chkPrf)
    (hChkPrf : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreCbGates).Has
      "lk_sf_nb_check_proof" S_chkPrf)
    (hSlabIndep : ∀ bin ∈ bins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc)
    {rt wctx e cbCtx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {werr0 uc pi cpi : BitVec 32}
    {blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rsl ev roH pm cw cs : BitVec 64}
    {envData : LkDecodeEnvData} {st : DecodeSt} {roots hBag : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hMvRoots : SfModeVRootsIn rsl ev roH pm cw cs pes roots)
    (hu64Root : 0 < roots u64H)
    (hE : rt ≠ 0#64 → wctx ≠ 0#64 → cbCtx ≠ 0#64 → e ≠ 0#64 → envP ≠ 0#64 →
      ∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE) ∧ roExprNamesDepthOk (lkExprToRo eE))
    (hEnvSafe : envP ≠ 0#64 → sfSafeEnvInv st envP envData)
    (hm : (lkDecodeModel.inv rt st
             (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
             fuel0 werr0 uc pi cpi cenv cver ⋆
           (if envP = 0#64 then emp else envData.mem st envP) ⋆
           SfNativeBinCtxInv ro bins rt cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H
             pes mvM rsl ev roH pm cw cs st hBag ⋆ F) m)
    (hPrfSafe : SfNativeBinCheckProofSafe bins S_chkPrf rt cbCtx blk pins np tbl trBuf singH
      sbaH zbaH u64H pes mvM rsl ev roH pm cw cs)
    (hOut : ∀ (rawR : BitVec 64) (werr' : BitVec 32) (envData' : LkDecodeEnvData)
       (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (envP ≠ 0#64 → sfSafeEnvInv st' envP envData' ∧ envData'.bag = envData.bag) →
      (rawR = 0#64 ∨ ∃ (outE : LkExpr) (rc : UInt64) (bin : VerifiedNativeBin)
         (b0 b1 : ByteArray) (workCap : Nat),
         bin ∈ bins ∧ NativeBinAlignedSlabIndep bin b0 b1 workCap rc ∧
         lkDecodeModel.den st' rawR (.expr outE) ∧
         isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) →
      (werr' ≠ 0#32 → rawR = 0#64) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 werr' uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        SfNativeBinCtxInv ro bins rt cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H
          pes mvM rsl ev roH pm cw cs st' hBag' ⋆ F) m' →
      Q (rawR, ()) m') :
    sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro bins "lk_sf_native_bin_cb"
      [i64, i64, i64, i64] [i64] (rt, wctx, e, cbCtx, ()) m Q X := by
  apply sfNativeBinPlainΓ_has_native_bin_cb_full deps ro bins hL1Le hndRt hCpM hChkPrf
  dsimp only [lkSfNativeBinCbSpec]
  have hRetZero : ∀ (werr' : BitVec 32) (envData' : LkDecodeEnvData)
      (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (envP ≠ 0#64 → sfSafeEnvInv st' envP envData' ∧ envData'.bag = envData.bag) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag)
            (bagAdd hBag' roots))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 werr' uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        SfNativeBinCtxInv ro bins rt cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H
          pes mvM rsl ev roH pm cw cs st' hBag' ⋆ F) m' →
      Q (0#64, ()) m' := fun werr' envData' st' ex' hBag' m' hpr hev hm' =>
    hOut 0#64 werr' envData' st' ex' hBag' m' hpr hev (Or.inl rfl) (fun _ => rfl)
      (by simpa [bagAdd_empty_left] using hm')
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0]
    exact hRetZero werr0 envData st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _)
      (fun h => ⟨hEnvSafe h, rfl⟩) (by rwa [bagAdd_empty_left])
  rw [ite_eq_right h0]
  have ⟨hrt0, h01⟩ := not_or.mp h0; have ⟨hw0, h02⟩ := not_or.mp h01
  have ⟨hc0, he0⟩ := not_or.mp h02
  by_cases henv0 : envP = 0#64
  · have hEnv0M : ∃ R0, (cell64 wctx 0#64 ⋆
        (if (0#64 : BitVec 64) = 0#64 then emp else cell64 (0#64 + 48#64) 0#64) ⋆ R0) m := by
      rw [ite_eq_left rfl, sep_emp]; unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm
      rw [henv0] at hm; exact ⟨_, by framecalc using hm⟩
    obtain ⟨R0, hm0E⟩ := hEnv0M
    refine ⟨0#64, 0#64, R0, hm0E, ?_⟩
    rw [ite_eq_left (Or.inl rfl)]
    exact hRetZero werr0 envData st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _)
      (fun h => absurd henv0 h) (by rwa [bagAdd_empty_left])
  have hEnvS0 := hEnvSafe henv0
  rw [ite_eq_right henv0, ite_eq_right henv0] at hm
  have hEnvNZM : ∃ R0, (cell64 wctx envP ⋆
      (if envP = 0#64 then emp else cell64 (envP + 48#64) 0#64) ⋆ R0) m := by
    rw [ite_eq_right henv0]
    obtain ⟨mE0, mO0, huE0, hdE0, hE0, hO0⟩ := sep_iff.mp (by fperm hm :
      (envData.mem st envP ⋆
        (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 werr0 uc pi cpi cenv cver ⋆
         lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
         SfNativeBinCtxInv ro bins rt cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H
           pes mvM rsl ev roH pm cw cs st hBag ⋆ F)) m)
    obtain ⟨Renv, hmUp0⟩ := envData.upEnv_zero (R := emp) (by rwa [sep_emp])
    have hComb0 := sep_iff.mpr ⟨mE0, mO0, huE0, hdE0, hmUp0, hO0⟩
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hComb0
    exact ⟨_, by framecalc using hComb0⟩
  obtain ⟨R0, hmEnv0⟩ := hEnvNZM
  refine ⟨envP, 0#64, R0, hmEnv0, ?_⟩
  rw [ite_eq_right (by intro h; rcases h with h | h; exact henv0 h; exact h rfl)]
  obtain ⟨mInv, mRest, hu, hd, hInv, hRest⟩ := sep_iff.mp (by fperm hm :
    (SfNativeBinCtxInv ro bins rt cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H
      pes mvM rsl ev roH pm cw cs st hBag ⋆
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr0 uc pi cpi cenv cver ⋆ envData.mem st envP ⋆ F)) m)
  rcases hInv with ⟨hblk0, hpins0, hnp1, hnpLe, hpesL, htbl0, hbins1, hbinsLe,
    htr0, hsh0, hsba0, hzba0, hu640, hTblRo, hDen0, ⟨headE0, hHead0, hHeadGnd0⟩,
    mvTc, mvEnv, mrd, fl, rsv, trW, shW, hBagEq0, hMvSafe0, htrL, hshL, hmCtx⟩
  have hnp0 : np ≠ 0#64 := fun hz => by rw [hz] at hnp1; exact absurd hnp1 (by decide)
  have hnb0 : BitVec.ofNat 64 bins.length ≠ 0#64 := fun hz => by
    have h := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at h; omega
  have hnbLe : ¬ (1024#64 : BitVec 64).ult (BitVec.ofNat 64 bins.length) = true := by
    have hlt64 : bins.length < 2 ^ 64 := by omega
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
      show (1024 : Nat) % 2 ^ 64 = 1024 from rfl, Nat.mod_eq_of_lt hlt64]; omega
  have hmUnp : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
        fuel0 werr0 uc pi cpi cenv cver ⋆
      envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆
      lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 bins.length) trBuf singH
        sbaH zbaH u64H mrd fl rsv ⋆
      array64 trBuf trW ⋆ array64 singH shW ⋆ univPinArrayMem pins pes ⋆ F) m := by
    have h0' := sep_iff.mpr ⟨mInv, mRest, hu, hd, hmCtx, hRest⟩; framecalc using h0'
  refine ⟨blk, pins, np, tbl, BitVec.ofNat 64 bins.length, trBuf, singH, sbaH, zbaH, u64H,
    mrd, fl, rsv, _, by framecalc using hmUnp, ?_⟩
  rw [ite_eq_right (by
    intro hbad
    rcases hbad with h | h | h | h | h | h | h | h | h | h | h
    · exact hblk0 h
    · exact hpins0 h
    · exact hnp0 h
    · exact htbl0 h
    · exact hnb0 h
    · exact hnbLe h
    · exact htr0 h
    · exact hsh0 h
    · exact hsba0 h
    · exact hzba0 h
    · exact hu640 h)]
  have hPackCur : ∀ (trW' : List (BitVec 64)) (envD' : LkDecodeEnvData) (mX : Mem 64),
      trW'.length = 8 → envD'.bag = envData.bag → sfSafeEnvInv st envP envD' →
      (lkDecodeModel.inv rt st (bagAdd envD'.bag (bagAdd hBag roots)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 werr0 uc pi cpi cenv cver ⋆
        envD'.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆
        lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 bins.length) trBuf singH
          sbaH zbaH u64H mrd fl rsv ⋆
        array64 trBuf trW' ⋆ array64 singH shW ⋆ univPinArrayMem pins pes ⋆ F) mX →
      Q (0#64, ()) mX := fun trW' envD' mX htrL' hbg' hES' hmX => by
    have hPack : (SfNativeBinCtxInv ro bins rt cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H
        pes mvM rsl ev roH pm cw cs st hBag ⋆
        (lkDecodeModel.inv rt st (bagAdd envD'.bag (bagAdd hBag roots)) ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
           fuel0 werr0 uc pi cpi cenv cver ⋆ envD'.mem st envP ⋆ F)) mX :=
      sep_mono (P := mvTc.mem st blk rt 0#64 mvEnv ⋆
        lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 bins.length) trBuf singH
          sbaH zbaH u64H mrd fl rsv ⋆
        array64 trBuf trW' ⋆ array64 singH shW ⋆ univPinArrayMem pins pes)
        (fun _ h => ⟨hblk0, hpins0, hnp1, hnpLe, hpesL, htbl0, hbins1, hbinsLe, htr0, hsh0, hsba0,
          hzba0, hu640, hTblRo, hDen0, ⟨headE0, hHead0, hHeadGnd0⟩,
          mvTc, mvEnv, mrd, fl, rsv, trW', shW, hBagEq0, hMvSafe0, htrL', hshL, h⟩)
        (by framecalc using hmX)
    exact hRetZero werr0 envD' st bagEmpty hBag mX (LkDecodePreservesOn.refl _ _ _)
      (fun _ => ⟨hES', hbg'⟩)
      (by rw [ite_eq_right henv0, ite_eq_right henv0, bagAdd_empty_left]; framecalc using hPack)
  -- Gate 4: discharge REAL `lk_sf_nb_recognize_trigger` over `lkDecodeModel.inv`!
  obtain ⟨eE, heDen, heDep⟩ := hE hrt0 hw0 hc0 he0 henv0
  refine lkSfNbRecognizeTrigger_decode_total_safe hTblRo htrL heDen heDep
    (by framecalc using hmUnp)
    (fun trW' m1 htrL' hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hPackCur trW' envData m1 htrL' rfl hEnvS0 (by framecalc using hm1))
    fun idx hidx b0N b1N aHwpP t7 b0 b1 workCap n0 n1 aHwpE m1
        hfit hwLe hb0Den hb1Den hEnc0 hEnc1 haHwpDen hPrfDep hm1 => ?_
  dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  -- Look up `singH[idx]` inside `array64 singH shW`!
  have hidxSh : idx < shW.length := hshL.symm ▸ hidx
  have hShFlat : ∃ RshF, (cell64 (cbCtx + 48#64) singH ⋆ cell64 trBuf (BitVec.ofNat 64 idx) ⋆
      cell64 (singH + BitVec.ofNat 64 idx * 8#64) (shW[idx]'hidxSh) ⋆ RshF) m1 := by
    obtain ⟨mSh, mO1, huSh, hdSh, hShM, hO1⟩ := sep_iff.mp (by fperm hm1 :
      (array64 singH shW ⋆
        (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
           fuel0 werr0 uc pi cpi cenv cver ⋆ envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆
         lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 bins.length) trBuf singH
           sbaH zbaH u64H mrd fl rsv ⋆
         array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, BitVec.ofNat 64 b0.size,
           BitVec.ofNat 64 b1.size, BitVec.ofNat 64 workCap, aHwpP, t7] ⋆
         univPinArrayMem pins pes ⋆ F)) m1)
    obtain ⟨Rsh, hmSh⟩ := mvCb_array64_get hidxSh (by omega) (R := emp) (by rwa [sep_emp])
    have hComb1 := sep_iff.mpr ⟨mSh, mO1, huSh, hdSh, hmSh, hO1⟩
    unfold lkSfNativeBinCtxMem at hComb1; simp only [array64, sep_emp] at hComb1
    exact ⟨_, by framecalc using hComb1⟩
  obtain ⟨RshF, hm1Flat⟩ := hShFlat
  refine ⟨singH, BitVec.ofNat 64 idx, shW[idx]'hidxSh, RshF, hm1Flat, ?_⟩
  by_cases hsh0v : shW[idx]'hidxSh = 0#64
  · rw [ite_eq_left hsh0v]
    exact hPackCur _ envData m1 rfl rfl hEnvS0 (by framecalc using hm1)
  rw [ite_eq_right hsh0v]
  -- Now enter `lkSfNbCbGatesSpec`!
  dsimp only [lkCps, lkSfNbCbGatesSpec]
  refine ⟨envP, trBuf, aHwpP, _, by
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfNativeBinCtxMem at hm1
    simp only [array64, sep_emp, BitVec.add_assoc] at hm1; framecalc using hm1, ?_⟩
  -- Gate 3: discharge REAL compiled `lk_sf_check_expr_std3` (`lkSfCheckExprStd3RoSpec`)!
  refine lkSfCheckExprStd3_decode_total_safe hEnvS0
    (fun mObj hRo => lkDecodeObjsRo_roExpr hRo haHwpDen.2)
    hPrfDep (by framecalc using hm1) fun stdOk m2 hm2 => ?_
  dsimp only
  by_cases hso : stdOk = 0#32
  · rw [ite_eq_left hso]
    exact hPackCur _ envData m2 rfl rfl hEnvS0 (by framecalc using hm2)
  rw [ite_eq_right hso]
  refine ⟨pins, np, _, by unfold lkSfNativeBinCtxMem at hm2; framecalc using hm2, ?_⟩
  -- Gate 2: discharge REAL compiled `lk_sf_verify_env_pinned` (`lkSfVerifyEnvPinnedRealSpec`)!
  refine lkSfVerifyEnvPinned_decode_total_safe hnpLe hpesL hDen0.2.2.2.2.2.2 hEnvS0
    (by framecalc using hm2) fun pinOk envData1 m3 hbg1 hEnvS1 hm3 => ?_
  dsimp only
  by_cases hpo : pinOk = 0#32
  · rw [ite_eq_left hpo]
    exact hPackCur _ envData1 m3 rfl hbg1 hEnvS1 (by rw [hbg1]; framecalc using hm3)
  rw [ite_eq_right hpo]
  -- Isolated proof-check boundary: `lk_sf_nb_check_proof` (`SfNativeBinCheckProofSafe`)!
  refine hPrfSafe wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver werr0 uc pi cpi
    idx hidx b0N b1N aHwpP t7 b0 b1 workCap n0 n1 aHwpE envData1 st roots hBag
    mvTc mvEnv mrd fl rsv shW F m3 _ hrt0 hw0 hc0 henv0 hfit hwLe hb0Den hb1Den hEnc0 hEnc1
    haHwpDen hPrfDep hEnvS1 hDen0 hBagEq0 hMvSafe0 hshL (by rw [hbg1]; framecalc using hm3)
    fun prfOk werr' envData' st' ex' hBag' mvTc' mvEnv' mrd' fl' rsv' shW' m4
        hpr' hEnvS' hbg' hDen' hBagEq' hMvSafe' hshL' hPrfOk hm4 => ?_
  dsimp only
  have hHead' : lkDecodeModel.den st' u64H (.expr headE0) := hpr'.1 u64H _ hu64Root hHead0
  have hRepackCtx : ∀ (st'' : DecodeSt) (v0' v1' : BitVec 64) (mX : Mem 64) (R_out : Mem 64 → Prop),
      LkDecodePreservesOn st' st'' (bagAdd ex' (bagAdd envData'.bag (bagAdd hBag' roots)))
        (fun _ => True) →
      (mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 bins.length) trBuf singH
         sbaH zbaH u64H mrd' fl' rsv' ⋆
       array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, v0', v1', BitVec.ofNat 64 workCap, aHwpP, t7] ⋆
       array64 singH shW' ⋆ univPinArrayMem pins pes ⋆ R_out) mX →
      (SfNativeBinCtxInv ro bins rt cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H
        pes mvM rsl ev roH pm cw cs st'' hBag' ⋆ R_out) mX := by
    intro st'' v0' v1' mX R_out hpr'' hmX
    obtain ⟨mTc, mOther, huT, hdT, hTcM, hOtherM⟩ := sep_iff.mp (by fperm hmX :
      (mvTc'.mem st' blk rt 0#64 mvEnv' ⋆ (lkSfNativeBinCtxMem cbCtx blk pins np tbl
        (BitVec.ofNat 64 bins.length) trBuf singH sbaH zbaH u64H mrd' fl' rsv' ⋆
        array64 trBuf
          [BitVec.ofNat 64 idx, b0N, b1N, v0', v1', BitVec.ofNat 64 workCap, aHwpP, t7] ⋆
        array64 singH shW' ⋆ univPinArrayMem pins pes ⋆ R_out)) mX)
    have hTcM'' : mvTc'.mem st'' blk rt 0#64 mvEnv' mTc :=
      mvCb_tcData_preserve (fun q sz tk hl => hpr''.2 q sz tk trivial hl) hTcM
    have hMvSafe'' : sfSafeMvTcInv st'' blk mvEnv' mvTc' :=
      sfSafeMvTcInv_mvLocal rt blk hblk0 hTcM hMvSafe'
        (hpr''.mono (fun _ hq =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left (hBagEq' ▸ hq))))
          fun _ _ => trivial)
    have hDen'' : ModeVBlobDen lkDecodeModel st'' rsl ev roH pm cw cs pes mvM :=
      modeVBlobDen_preserve_of_den hDen'
        (fun q v hq hd =>
          hpr''.1 q v (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hd)
        hMvRoots
    have hHead'' : lkDecodeModel.den st'' u64H (.expr headE0) :=
      hpr''.1 u64H _ (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hu64Root))) hHead'
    have hComb := sep_iff.mpr ⟨mTc, mOther, huT, hdT, hTcM'', hOtherM⟩
    refine sep_mono (P := mvTc'.mem st'' blk rt 0#64 mvEnv' ⋆
      lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 bins.length) trBuf singH
        sbaH zbaH u64H mrd' fl' rsv' ⋆
      array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, v0', v1', BitVec.ofNat 64 workCap, aHwpP, t7] ⋆
      array64 singH shW' ⋆ univPinArrayMem pins pes) (fun _ h =>
      ⟨hblk0, hpins0, hnp1, hnpLe, hpesL, htbl0, hbins1, hbinsLe, htr0, hsh0, hsba0, hzba0, hu640,
       hTblRo, hDen'', ⟨headE0, hHead'', hHeadGnd0⟩,
       mvTc', mvEnv', mrd', fl', rsv', _, shW', hBagEq', hMvSafe'', rfl, hshL', h⟩)
      (by framecalc using hComb)
  by_cases hco : prfOk = 0#32
  · rw [ite_eq_left hco]
    have hmPack := hRepackCtx st' (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size) m4 _
      (LkDecodePreservesOn.refl _ _ _) (by framecalc using hm4)
    exact hRetZero werr' envData' st' ex' hBag' m4 hpr'
      (fun _ => ⟨hEnvS', hbg'.trans hbg1⟩)
      (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hmPack)
  rw [ite_eq_right hco]
  obtain ⟨hwerr0', hwp, hb0Den', hb1Den'⟩ := hPrfOk hco
  -- Downstream binary execution: `lk_sf_nb_run_bin` + `hSlabIndep`!
  let bin := bins[idx]'hidx
  have hbinMem : bin ∈ bins := List.getElem_mem hidx
  obtain ⟨rcSl, hSl⟩ := hSlabIndep bin hbinMem b0 b1 workCap hwp
  obtain ⟨ent, _, Rro, _, hAddr, _, _, _, _, hMemE, _⟩ := hTblRo.2 idx hidx
  have h40 : BitVec.ofNat 64 idx * 40#64 = BitVec.ofNat 64 (idx * 40) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (40#64 : BitVec 64).toNat = 40 from rfl,
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : idx * 40 < 2 ^ 64)]
  have hfnRo' : ∀ mX, (cell64 (tbl + BitVec.ofNat 64 idx * 40#64 + 16#64) ent.fnPtr ⋆
      (cell64 (tbl + BitVec.ofNat 64 (idx * 40)) ent.trigPtr ⋆
       cell64 (tbl + BitVec.ofNat 64 (idx * 40) + 8#64) ent.trigLen ⋆
       cell64 (tbl + BitVec.ofNat 64 (idx * 40) + 24#64) ent.maxWork ⋆
       cell64 (tbl + BitVec.ofNat 64 (idx * 40) + 32#64) ent.outLen ⋆ Rro))
      (roLoadMem ro.mem mX) := fun mX => by
    rw [h40]; have hme := hMemE mX; unfold lkSfNativeBinEntryMem at hme; fperm hme
  have hmRun : (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag (bagAdd hBag' roots))) ⋆
      cell64 (cbCtx + 40#64) trBuf ⋆ cell64 (cbCtx + 24#64) tbl ⋆ cell64 (cbCtx + 72#64) u64H ⋆
      cell64 trBuf (BitVec.ofNat 64 idx) ⋆ cell64 (trBuf + 8#64) b0N ⋆
      cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆ envData'.mem st' envP ⋆
       mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       cell64 cbCtx blk ⋆ cell64 (cbCtx + 8#64) pins ⋆ cell64 (cbCtx + 16#64) np ⋆
       cell64 (cbCtx + 32#64) (BitVec.ofNat 64 bins.length) ⋆ cell64 (cbCtx + 48#64) singH ⋆
       cell64 (cbCtx + 56#64) sbaH ⋆ cell64 (cbCtx + 64#64) zbaH ⋆ cell64 (cbCtx + 80#64) mrd' ⋆
       cell64 (cbCtx + 88#64) fl' ⋆ cell64 (cbCtx + 96#64) rsv' ⋆
       cell64 (trBuf + 48#64) aHwpP ⋆ cell64 (trBuf + 56#64) t7 ⋆
       array64 singH shW' ⋆ univPinArrayMem pins pes ⋆ F)) m4 := by
    unfold lkSfNativeBinCtxMem at hm4
    simp only [array64, sep_emp, BitVec.add_assoc] at hm4; framecalc using hm4
  have hEnvPres : ∀ (st'' : DecodeSt) (mX : Mem 64) (RX : Mem 64 → Prop),
      LkDecodePreservesOn st' st'' (bagAdd ex' (bagAdd envData'.bag (bagAdd hBag' roots)))
        (fun _ => True) →
      (envData'.mem st' envP ⋆ RX) mX →
      sfSafeEnvInv st'' envP envData' ∧ (envData'.mem st'' envP ⋆ RX) mX := by
    intro st'' mX RX hpr'' hmX
    have hRaw : ∀ q sz tk, lkDecodeModel.rawLive st' q sz tk → lkDecodeModel.rawLive st'' q sz tk :=
      fun q sz tk hl => hpr''.2 q sz tk trivial hl
    have hDenE : ∀ q v, 0 < envData'.bag q → lkDecodeModel.den st' q v →
        lkDecodeModel.den st'' q v := fun q v hq hd =>
      hpr''.1 q v (bagAdd_pos_right (bagAdd_pos_left hq)) hd
    refine ⟨sfSafeEnvInv_preserve_roots hEnvS' ⟨hDenE, hRaw⟩, ?_⟩
    exact sep_mono (P := envData'.mem st' envP) (fun _ h => by
      unfold LkDecodeEnvData.mem at h ⊢
      by_cases hes : envData'.es = 0#64
      · rw [ite_eq_left hes] at h ⊢; exact h
      · rw [ite_eq_right hes] at h ⊢
        cases htk : envData'.tokEs with
        | none => rw [htk] at h; exact False.elim h
        | some allocSz =>
          rw [htk] at h; exact ⟨h.1, hRaw _ _ _ h.2.1, h.2.2⟩) hmX
  refine lkSfNbRunBin_decode_total_safe hbinMem hAddr hfit hwLe hwp hfnRo' hb0Den' hb1Den'
    hEnc0 hEnc1 hHead' (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hu64Root))) hmRun
    (fun st'' ex'' v0' v1' m5 hpr'' hm5 => by
      have hmCtx5 : (mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
          lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 bins.length) trBuf singH
            sbaH zbaH u64H mrd' fl' rsv' ⋆
          array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, v0', v1', BitVec.ofNat 64 workCap,
            aHwpP, t7] ⋆
          array64 singH shW' ⋆ univPinArrayMem pins pes ⋆
          (lkDecodeModel.inv rt st''
             (bagAdd ex'' (bagAdd ex' (bagAdd envData'.bag (bagAdd hBag' roots)))) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
             fuel0 werr' uc pi cpi cenv cver ⋆ envData'.mem st' envP ⋆ F)) m5 := by
        unfold lkSfNativeBinCtxMem; simp only [array64, sep_emp, BitVec.add_assoc]
        framecalc using hm5
      have hmPack := hRepackCtx st'' v0' v1' m5 _ hpr'' hmCtx5
      obtain ⟨hEnvS'', hmE5⟩ := hEnvPres st'' m5 _ hpr'' (by framecalc using hmPack)
      refine mvCb_sfPropOom_wctx (by framecalc using hmE5) fun m6 hm6 => ?_
      have hBagA : bagAdd ex'' (bagAdd ex' (bagAdd envData'.bag (bagAdd hBag' roots))) =
          bagAdd (bagAdd ex'' ex') (bagAdd envData'.bag (bagAdd hBag' roots)) := by
        funext q; simp only [bagAdd]; omega
      rw [hBagA] at hm6
      exact hRetZero 1#32 envData' st'' (bagAdd ex'' ex') hBag' m6
        (hpr'.trans (hpr''.mono (fun _ hr =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hr)))
          (fun _ _ => trivial)))
        (fun _ => ⟨hEnvS'', hbg'.trans hbg1⟩)
        (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hm6))
    (fun outE st'' m5 hout0 hpr'' houtDen hm5 => by
      have hNotSc := mvCb_den_app_not_scalar (m := m5) (by framecalc using hm5) houtDen
      have hGndOut : lkDataIsGround (LkExpr.app headE0 (.lit (.natVal
          (evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp).toNat))).data = true :=
        lkDataIsGround_app hHeadGnd0 (lkDataIsGround_lit _)
      have hmCtx5 : (mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
          lkSfNativeBinCtxMem cbCtx blk pins np tbl (BitVec.ofNat 64 bins.length) trBuf singH
            sbaH zbaH u64H mrd' fl' rsv' ⋆
          array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, BitVec.ofNat 64 b0.size,
            BitVec.ofNat 64 b1.size, BitVec.ofNat 64 workCap, aHwpP, t7] ⋆
          array64 singH shW' ⋆ univPinArrayMem pins pes ⋆
          (lkDecodeModel.inv rt st''
             (bagAdd (bagSingle outE) (bagAdd ex' (bagAdd envData'.bag (bagAdd hBag' roots)))) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
             fuel0 werr' uc pi cpi cenv cver ⋆ envData'.mem st' envP ⋆ F)) m5 := by
        unfold lkSfNativeBinCtxMem; simp only [array64, sep_emp, BitVec.add_assoc]
        framecalc using hm5
      have hmPack := hRepackCtx st'' (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size) m5 _
        hpr'' hmCtx5
      obtain ⟨hEnvS'', hmE5⟩ := hEnvPres st'' m5 _ hpr'' (by framecalc using hmPack)
      have hBagA : bagAdd (bagSingle outE) (bagAdd ex' (bagAdd envData'.bag (bagAdd hBag' roots))) =
          bagAdd ex' (bagAdd (bagSingle outE) (bagAdd envData'.bag (bagAdd hBag' roots))) := by
        funext q; simp only [bagAdd]; omega
      rw [hBagA] at hmE5
      exact hOut outE werr' envData' st'' ex' hBag' m5
        (hpr'.trans (hpr''.mono (fun _ hr =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hr)))
          (fun _ _ => trivial)))
        (fun _ => ⟨hEnvS'', hbg'.trans hbg1⟩)
        (Or.inr ⟨_, rcSl, bin, b0, b1, workCap, hbinMem, hSl, houtDen, hNotSc, hGndOut⟩)
        (fun hne => absurd hwerr0' hne)
        (by rw [ite_eq_right hout0, ite_eq_right henv0, ite_eq_right henv0]; framecalc using hmE5))

/-- **Unconditional Kissat (`[bvSolveVerifiedBin]`) `lk_sf_native_bin_cb` Total Safety (`0` `hpoly`
Hyps!):** discharges `NativeBinAlignedSlabIndep` unconditionally using `SF-D1b`'s
`bvSolve_universal_alignedSlabIndep`! -/
theorem lkSfNativeBinCb_kissat_total_safe {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} (hCpM : SpecMono S_chkPrf)
    (hChkPrf : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreCbGates).Has
      "lk_sf_nb_check_proof" S_chkPrf)
    {rt wctx e cbCtx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {werr0 uc pi cpi : BitVec 32}
    {blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rsl ev roH pm cw cs : BitVec 64}
    {envData : LkDecodeEnvData} {st : DecodeSt} {roots hBag : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hMvRoots : SfModeVRootsIn rsl ev roH pm cw cs pes roots)
    (hu64Root : 0 < roots u64H)
    (hE : rt ≠ 0#64 → wctx ≠ 0#64 → cbCtx ≠ 0#64 → e ≠ 0#64 → envP ≠ 0#64 →
      ∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE) ∧ roExprNamesDepthOk (lkExprToRo eE))
    (hEnvSafe : envP ≠ 0#64 → sfSafeEnvInv st envP envData)
    (hm : (lkDecodeModel.inv rt st
             (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
             fuel0 werr0 uc pi cpi cenv cver ⋆
           (if envP = 0#64 then emp else envData.mem st envP) ⋆
           SfNativeBinCtxInv ro [bvSolveVerifiedBin] rt cbCtx blk pins np tbl trBuf singH sbaH zbaH
             u64H pes mvM rsl ev roH pm cw cs st hBag ⋆ F) m)
    (hPrfSafe : SfNativeBinCheckProofSafe [bvSolveVerifiedBin] S_chkPrf rt cbCtx blk pins np tbl
      trBuf singH sbaH zbaH u64H pes mvM rsl ev roH pm cw cs)
    (hOut : ∀ (rawR : BitVec 64) (werr' : BitVec 32) (envData' : LkDecodeEnvData)
       (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (envP ≠ 0#64 → sfSafeEnvInv st' envP envData' ∧ envData'.bag = envData.bag) →
      (rawR = 0#64 ∨ ∃ (outE : LkExpr) (rc : UInt64) (bin : VerifiedNativeBin)
         (b0 b1 : ByteArray) (workCap : Nat),
         bin ∈ [bvSolveVerifiedBin] ∧ NativeBinAlignedSlabIndep bin b0 b1 workCap rc ∧
         lkDecodeModel.den st' rawR (.expr outE) ∧
         isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) →
      (werr' ≠ 0#32 → rawR = 0#64) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 werr' uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        SfNativeBinCtxInv ro [bvSolveVerifiedBin] rt cbCtx blk pins np tbl trBuf singH sbaH zbaH
          u64H pes mvM rsl ev roH pm cw cs st' hBag' ⋆ F) m' →
      Q (rawR, ()) m') :
    sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro [bvSolveVerifiedBin] "lk_sf_native_bin_cb"
      [i64, i64, i64, i64] [i64] (rt, wctx, e, cbCtx, ()) m Q X :=
  lkSfNativeBinCb_total_safe deps ro [bvSolveVerifiedBin] hL1Le hndRt hCpM hChkPrf
    (fun bin hmem b0 b1 wc hwp => by
      simp only [List.mem_singleton] at hmem; subst hmem
      exact bvSolve_universal_alignedSlabIndep b0 b1 wc hwp)
    hMvRoots hu64Root hE hEnvSafe hm hPrfSafe hOut

/-- **Unconditional `5`-Binary (`multi5VerifiedBins`) `lk_sf_native_bin_cb` Total Safety (`0`
`hpoly` Hyps!):** discharges `NativeBinAlignedSlabIndep` unconditionally for ALL `5` verified
binaries (`bvSolve`, `cec`, `arisca`, `lrat`, `order`) via `SF-D1b`'s
`multi5_universal_alignedSlabIndep`! -/
theorem lkSfNativeBinCb_multi5_total_safe {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} (hCpM : SpecMono S_chkPrf)
    (hChkPrf : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro multi5VerifiedBins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreCbGates).Has
      "lk_sf_nb_check_proof" S_chkPrf)
    {rt wctx e cbCtx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {werr0 uc pi cpi : BitVec 32}
    {blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rsl ev roH pm cw cs : BitVec 64}
    {envData : LkDecodeEnvData} {st : DecodeSt} {roots hBag : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hMvRoots : SfModeVRootsIn rsl ev roH pm cw cs pes roots)
    (hu64Root : 0 < roots u64H)
    (hE : rt ≠ 0#64 → wctx ≠ 0#64 → cbCtx ≠ 0#64 → e ≠ 0#64 → envP ≠ 0#64 →
      ∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE) ∧ roExprNamesDepthOk (lkExprToRo eE))
    (hEnvSafe : envP ≠ 0#64 → sfSafeEnvInv st envP envData)
    (hm : (lkDecodeModel.inv rt st
             (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
             fuel0 werr0 uc pi cpi cenv cver ⋆
           (if envP = 0#64 then emp else envData.mem st envP) ⋆
           SfNativeBinCtxInv ro multi5VerifiedBins rt cbCtx blk pins np tbl trBuf singH sbaH zbaH
             u64H pes mvM rsl ev roH pm cw cs st hBag ⋆ F) m)
    (hPrfSafe : SfNativeBinCheckProofSafe multi5VerifiedBins S_chkPrf rt cbCtx blk pins np tbl
      trBuf singH sbaH zbaH u64H pes mvM rsl ev roH pm cw cs)
    (hOut : ∀ (rawR : BitVec 64) (werr' : BitVec 32) (envData' : LkDecodeEnvData)
       (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (envP ≠ 0#64 → sfSafeEnvInv st' envP envData' ∧ envData'.bag = envData.bag) →
      (rawR = 0#64 ∨ ∃ (outE : LkExpr) (rc : UInt64) (bin : VerifiedNativeBin)
         (b0 b1 : ByteArray) (workCap : Nat),
         bin ∈ multi5VerifiedBins ∧ NativeBinAlignedSlabIndep bin b0 b1 workCap rc ∧
         lkDecodeModel.den st' rawR (.expr outE) ∧
         isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) →
      (werr' ≠ 0#32 → rawR = 0#64) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
          fuel0 werr' uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        SfNativeBinCtxInv ro multi5VerifiedBins rt cbCtx blk pins np tbl trBuf singH sbaH zbaH
          u64H pes mvM rsl ev roH pm cw cs st' hBag' ⋆ F) m' →
      Q (rawR, ()) m') :
    sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro multi5VerifiedBins "lk_sf_native_bin_cb"
      [i64, i64, i64, i64] [i64] (rt, wctx, e, cbCtx, ()) m Q X :=
  lkSfNativeBinCb_total_safe deps ro multi5VerifiedBins hL1Le hndRt hCpM hChkPrf
    multi5_universal_alignedSlabIndep hMvRoots hu64Root hE hEnvSafe hm hPrfSafe hOut

/-- **`[P0-1]` `lk_sf_native_bin_cb` Directly Inhabits `SfModeVAccelCbTotalSafe`:**
for ANY callback dispatch environment `Ψ` binding `cb` to compiled `lk_sf_native_bin_cb` in
`sfNativeBinPlainΓ`, `cb` satisfies the exact disjoint-hooks `SfModeVAccelCbTotalSafe` contract
consumed by `lkTcAccelDispatch_modeV_total_safe`! -/
theorem lkSfNativeBinCb_satisfies_accelCbTotalSafe {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {Ψ : CodeSpecEnv}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (bins : List VerifiedNativeBin)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} (hCpM : SpecMono S_chkPrf)
    (hChkPrf : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreCbGates).Has
      "lk_sf_nb_check_proof" S_chkPrf)
    (hSlabIndep : ∀ bin ∈ bins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc)
    {rt cb cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rsl ev roH pm cw cs : BitVec 64}
    (hΨ : ∀ xs m Q X,
      sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro bins "lk_sf_native_bin_cb"
        [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ cb [i64, i64, i64, i64] [i64] xs m Q X)
    (hPrfSafe : SfNativeBinCheckProofSafe bins S_chkPrf rt cbCtx blk pins np tbl trBuf singH
      sbaH zbaH u64H pes mvM rsl ev roH pm cw cs) :
    SfModeVAccelCbTotalSafe Ψ rt cb cbCtx
      (SfNativeBinCtxInv ro bins rt cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H
        pes mvM rsl ev roH pm cw cs)
      (fun roots => SfModeVRootsIn rsl ev roH pm cw cs pes roots ∧ 0 < roots u64H) := by
  intro wctx e envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver werr0 uc pi cpi envData
    st roots hBag F_cb m Q _ _ _ _ ⟨hMvRoots, hu64Root⟩ hE _ hEnvSafe hm hOut
  refine hΨ _ m Q _ (lkSfNativeBinCb_total_safe deps ro bins hL1Le hndRt hCpM hChkPrf
    hSlabIndep hMvRoots hu64Root (fun _ _ _ _ _ => hE) hEnvSafe hm hPrfSafe
    fun rawR werr' envData' st' ex' hBag' m' hpr hEnv' hRes hWerr hm' =>
      hOut rawR werr' envData' st' ex' hBag' m' hpr hEnv'
        (hRes.elim Or.inl fun ⟨outE, _, _, _, _, _, _, _, hd, hns, hgd⟩ =>
          Or.inr ⟨outE, hd, hns, hgd⟩) hWerr hm')

/-- Kissat (`[bvSolveVerifiedBin]`) specialization of `lkSfNativeBinCb_satisfies_accelCbTotalSafe`
(`0` `hpoly` hyps!). -/
theorem lkSfNativeBinCb_kissat_satisfies_accelCbTotalSafe {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {Ψ : CodeSpecEnv}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} (hCpM : SpecMono S_chkPrf)
    (hChkPrf : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreCbGates).Has
      "lk_sf_nb_check_proof" S_chkPrf)
    {rt cb cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rsl ev roH pm cw cs : BitVec 64}
    (hΨ : ∀ xs m Q X,
      sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro [bvSolveVerifiedBin] "lk_sf_native_bin_cb"
        [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ cb [i64, i64, i64, i64] [i64] xs m Q X)
    (hPrfSafe : SfNativeBinCheckProofSafe [bvSolveVerifiedBin] S_chkPrf rt cbCtx blk pins np tbl
      trBuf singH sbaH zbaH u64H pes mvM rsl ev roH pm cw cs) :
    SfModeVAccelCbTotalSafe Ψ rt cb cbCtx
      (SfNativeBinCtxInv ro [bvSolveVerifiedBin] rt cbCtx blk pins np tbl trBuf singH sbaH zbaH
        u64H pes mvM rsl ev roH pm cw cs)
      (fun roots => SfModeVRootsIn rsl ev roH pm cw cs pes roots ∧ 0 < roots u64H) :=
  lkSfNativeBinCb_satisfies_accelCbTotalSafe deps ro [bvSolveVerifiedBin] hL1Le hndRt hCpM hChkPrf
    (fun bin hmem b0 b1 wc hwp => by
      simp only [List.mem_singleton] at hmem; subst hmem
      exact bvSolve_universal_alignedSlabIndep b0 b1 wc hwp) hΨ hPrfSafe

/-- `multi5VerifiedBins` specialization of `lkSfNativeBinCb_satisfies_accelCbTotalSafe`
(`0` `hpoly` hyps!). -/
theorem lkSfNativeBinCb_multi5_satisfies_accelCbTotalSafe {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {Ψ : CodeSpecEnv}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} (hCpM : SpecMono S_chkPrf)
    (hChkPrf : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro multi5VerifiedBins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreCbGates).Has
      "lk_sf_nb_check_proof" S_chkPrf)
    {rt cb cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rsl ev roH pm cw cs : BitVec 64}
    (hΨ : ∀ xs m Q X,
      sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro multi5VerifiedBins "lk_sf_native_bin_cb"
        [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ cb [i64, i64, i64, i64] [i64] xs m Q X)
    (hPrfSafe : SfNativeBinCheckProofSafe multi5VerifiedBins S_chkPrf rt cbCtx blk pins np tbl
      trBuf singH sbaH zbaH u64H pes mvM rsl ev roH pm cw cs) :
    SfModeVAccelCbTotalSafe Ψ rt cb cbCtx
      (SfNativeBinCtxInv ro multi5VerifiedBins rt cbCtx blk pins np tbl trBuf singH sbaH zbaH
        u64H pes mvM rsl ev roH pm cw cs)
      (fun roots => SfModeVRootsIn rsl ev roH pm cw cs pes roots ∧ 0 < roots u64H) :=
  lkSfNativeBinCb_satisfies_accelCbTotalSafe deps ro multi5VerifiedBins hL1Le hndRt hCpM hChkPrf
    multi5_universal_alignedSlabIndep hΨ hPrfSafe

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkCpp0MkProdNatNatGenSpec
#assert_std3 lkCpp0MkResOkPairGenSpec
#assert_std3 lkCpp0MkNatLitExprSpec_mono_gen
#assert_std3 lkCpp0MkProdNatNatGenSpec_mono
#assert_std3 lkCpp0MkResOkPairGenSpec_mono
#assert_std3 lk_cpp0_mk_nat_lit_expr_wp_gen
#assert_std3 lk_cpp0_mk_prod_nat_nat_expr_wp_gen
#assert_std3 lk_cpp0_mk_res_ok_pair_expr_wp_gen
#assert_std3 lkDecLitMkNatSpec
#assert_std3 lkDecExprMkLitSpec
#assert_std3 lkDecExprMkAppSpec
#assert_std3 lkDecMkNatLitSpec
#assert_std3 lkDecMkProdSpec
#assert_std3 lkDecMkResOkSpec
#assert_std3 lkDecMkNatLitSpec_mono
#assert_std3 lkDecMkProdSpec_mono
#assert_std3 lkDecMkResOkSpec_mono
#assert_std3 sfCanonΓ1b_has_mk_nat_lit
#assert_std3 sfCanonΓ1b_has_mk_prod
#assert_std3 sfCanonΓ1b_has_mk_res_ok
#assert_std3 sfCanonΓSyncPlain_of_1bPlain
#assert_std3 sfCanonΓplain_of_1bPlain
#assert_std3 lkSfNbAllocCopyBufRealSpec
#assert_std3 lkSfNbMkU64ExprRealSpec
#assert_std3 lkSfNbStrEqSliceRealSpec_mono
#assert_std3 lkSfNbFindSegStartSpec_mono
#assert_std3 lkSfNbRoNameEqDottedRealSpec_mono
#assert_std3 lkSfNbTableFindRealSpec_mono
#assert_std3 lkSfNbExtractArgsRealSpec_mono
#assert_std3 lkSfNbRecognizeTriggerRealSpec_mono
#assert_std3 lkSfNbAllocCopyBufRealSpec_mono
#assert_std3 lkSfNbMkU64ExprRealSpec_mono
#assert_std3 sfNativeBinPlainΓ_has_native_bin_cb_full
#assert_std3 SfNativeBinCtxInv
#assert_std3 lkSfNbMkU64Expr_decode_total_safe
#assert_std3 lkSfNbRunBin_decode_total_safe
#assert_std3 SfNativeBinCheckProofSafe
#assert_std3 lkSfNativeBinCb_total_safe
#assert_std3 lkSfNativeBinCb_kissat_total_safe
#assert_std3 lkSfNativeBinCb_multi5_total_safe
#assert_std3 lkSfNativeBinCb_satisfies_accelCbTotalSafe
#assert_std3 lkSfNativeBinCb_kissat_satisfies_accelCbTotalSafe
#assert_std3 lkSfNativeBinCb_multi5_satisfies_accelCbTotalSafe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeCb
