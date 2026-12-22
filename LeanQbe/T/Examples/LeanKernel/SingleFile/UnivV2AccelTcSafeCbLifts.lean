/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeNb5Wp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeNb5Wp2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeModeVWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeLifts
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 Unified Accelerator Callback Canonical `.Has` Lifts
(`SingleFile/UnivV2AccelTcSafeCbLifts`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) canonical `foldFnEnv` `.Has` lifters
for ALL `32` V2 callback functions in `lkSfV2CbAll_fns`:
- `13` pure NativeBin helpers (`lkSfV2NbHelper_fns`),
- `lk_sf_v2_sync_ctx_env`,
- `7` V2 Mode-V callback functions (`lkSfV2ModeVSrc_fns`),
- `10` V2 4-arg & 5-arg NativeBin callback functions (`lkSfV2NbCbSrc_fns`), and
- unified `lk_sf_v2_accel_cb` (4-arg NativeBin → 5-arg NativeBin → Mode-V/JIT).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbLifts

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Core.Spec Core.ProofsCoreAlgName Env.Spec
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Hook.Spec Accel.Hook.ProofGateSpec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon NativeBinCb NativeBinWpCore NativeBinWp
open UnivArenaDriverWpBase (c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2)
open UnivModeVTotalSafeBase UnivModeVTotalSafeGates UnivModeVTotalSafeCb UnivModeVTotalSafeAll
open UnivV2AccelTcSafeBase UnivV2AccelTcSafeNb5Wp UnivV2AccelTcSafeNb5Wp2
open UnivV2AccelTcSafeModeVWp

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcSafeCbLifts leaked arch imports: {arch.toList}"

/-! ## 0. Private Monotonicity & List-Order Helpers -/

private theorem cbl_lift_base {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (hxb : EnvXFree Γ) (hg : Γ.Has g S) (hnin : g ∉ fs.map Fn.name) :
    (foldFnEnv ro Ψ Γ fs).Has g S := fun xs m Q X hs => by
  rw [foldFnEnv_eq_of_not_mem hnin]; exact hxb _ _ _ _ _ _ X _ (hg xs m Q X hs)

private theorem cbl_lift_prefix {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env}
    {pre post : List Fn} {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (hxb : EnvXFree Γ) (hg : (foldFnEnv ro Ψ Γ pre).Has g S) (hnin : g ∉ post.map Fn.name) :
    (foldFnEnv ro Ψ Γ (pre ++ post)).Has g S := fun xs m Q X hs => by
  rw [foldFnEnv_append _ _ hxb, foldFnEnv_eq_of_not_mem hnin]
  exact foldFnEnv_xFree ro Ψ Γ pre _ _ _ _ _ _ X _ (hg xs m Q X hs)

private theorem cbl_roIsPtr_mono : SpecMono lkRoIsPtrSpec :=
  fun _ _ _ _ _ _ h hi => hi _ _ h
private theorem cbl_roObjTag_mono : SpecMono lkRoObjTagSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨a, hq⟩ | ⟨a, hq⟩ | ⟨hdr, R, a, b, hm, hq⟩
  · exact Or.inl ⟨a, hi _ _ hq⟩
  · exact Or.inr (Or.inl ⟨a, hi _ _ hq⟩)
  · exact Or.inr (Or.inr ⟨hdr, R, a, b, hm, hi _ _ hq⟩)
private theorem cbl_roCtorGet_mono : SpecMono lkRoCtorGetSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hk⟩ hi => ⟨v, R, hm, hi _ _ hk⟩
private theorem cbl_roExprGnd_mono : SpecMono lkRoExprIsGroundSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨h1, hq⟩ | ⟨hdr, R, a, b, c, d, hq⟩ | ⟨hdr, d, R, a, b, c, e, hq⟩
  · exact Or.inl ⟨h1, hi _ _ hq⟩
  · exact Or.inr (Or.inl ⟨hdr, R, a, b, c, d, hi _ _ hq⟩)
  · exact Or.inr (Or.inr ⟨hdr, d, R, a, b, c, e, hi _ _ hq⟩)
private theorem cbl_roExtNat_mono : SpecMono lkRoExtractNatLitSpec := by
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
private theorem cbl_roNatU64_mono : SpecMono lkRoNatToU64Spec := by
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
private theorem cbl_roSbLen_mono : SpecMono lkRoSizedBytesLenSpec :=
  fun _ _ _ _ _ _ ⟨mr, n, o, R, h1, hm, hok, hfl⟩ hi =>
    ⟨mr, n, o, R, h1, hm, fun b m' a c d => hi _ _ (hok b m' a c d), fun v m' a =>
      hi _ _ (hfl v m' a)⟩
private theorem cbl_roSbCopy_mono : SpecMono lkRoSizedBytesCopySpec :=
  fun _ _ _ _ _ _ ⟨mr, n, d, o, R, h1, h2, hm, hok, hfl⟩ hi =>
    ⟨mr, n, d, o, R, h1, h2, hm, fun c t m' a b e f => hi _ _ (hok c t m' a b e f),
      fun v m' a => hi _ _ (hfl v m' a)⟩
private theorem cbl_nameEq_mono : SpecMono lkNameEqSpec :=
  fun _ _ _ _ _ _ ⟨NatAt, na, nb, h1, h2, h3, h4, hq⟩ hi =>
    ⟨NatAt, na, nb, h1, h2, h3, h4, hi _ _ hq⟩
private theorem cbl_inc_mono : SpecMono lkIncSpec :=
  fun _ _ _ _ _ _ h hi => TypeChecker.EngineWpState.lkIncSpec_mono _ _ _ _ _ _ h hi
private theorem cbl_dec_mono {S : Spec [i64, i64] [i32]} (hM : SpecMono S) : SpecMono S := hM
private theorem cbl_natU64_mono : SpecMono lkNatFromU64Spec := by
  rintro ⟨rt, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkNatFromU64Spec] at h ⊢
  by_cases hsm : n.toNat ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hsm] at h ⊢; rcases h with ⟨a, b, c, d, hm, hk⟩
    exact ⟨a, b, c, d, hm, fun p m' ho => hi _ _ (hk p m' ho)⟩
private theorem cbl_tcInit_mono : SpecMono lkTcInitSpec := by
  rintro ⟨tc, st, s, mrd, fl, hk, ⟨⟩⟩ m Q1 Q2 _ _ ⟨p, R, hm, hk1⟩ hi
  exact ⟨p, R, hm, fun m' hm' => hi _ _ (hk1 m' hm')⟩
private theorem cbl_mkAppBn_mono {S_in : Spec [i64] []} {S_ml : Spec [i64, i64] [i64]}
    {S_ap : Spec [i64, i64, i64] [i64]}
    (hInM : SpecMono S_in) (hMlM : SpecMono S_ml) (hApM : SpecMono S_ap) :
    SpecMono (lkSfNbMkAppBorrowedNatSpec S_in S_ml S_ap) := by
  rintro ⟨rt, hd, no, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine lkCps_mono hInM h fun () m1 h1 => lkCps_mono hMlM h1 fun ⟨l, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢
  by_cases hl : l = 0#64
  · rw [ite_eq_left hl] at h2 ⊢; exact hi _ _ h2
  · rw [ite_eq_right hl] at h2 ⊢
    exact lkCps_mono hInM h2 fun () m3 h3 => lkCps_mono hApM h3 hi
private theorem cbl_mkU64_mono {S_na S_ml : Spec [i64, i64] [i64]} {S_in : Spec [i64] []}
    {S_ap : Spec [i64, i64, i64] [i64]}
    (hNaM : SpecMono S_na) (hMlM : SpecMono S_ml) (hInM : SpecMono S_in) (hApM : SpecMono S_ap) :
    SpecMono (lkSfNbMkU64ExprSpec S_na S_ml S_in S_ap) := by
  rintro ⟨rt, hd, rc, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine lkCps_mono hNaM h fun ⟨rn, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hrn : rn = 0#64
  · rw [ite_eq_left hrn] at h1 ⊢; exact hi _ _ h1
  · rw [ite_eq_right hrn] at h1 ⊢
    refine lkCps_mono hMlM h1 fun ⟨rl, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
    by_cases hrl : rl = 0#64
    · rw [ite_eq_left hrl] at h2 ⊢; exact hi _ _ h2
    · rw [ite_eq_right hrl] at h2 ⊢
      exact lkCps_mono hInM h2 fun () m3 h3 => lkCps_mono hApM h3 hi
private theorem cbl_mkExpNb_mono {S_bn S_u6 : Spec [i64, i64, i64] [i64]} {S_in : Spec [i64] []}
    {S_de : Spec [i64, i64] [i32]} {S_ap : Spec [i64, i64, i64] [i64]}
    (hBnM : SpecMono S_bn) (hU6M : SpecMono S_u6) (hInM : SpecMono S_in)
    (hDeM : SpecMono S_de) (hApM : SpecMono S_ap) :
    SpecMono (lkSfNbMkExpectedTypeSpec S_bn S_u6 S_in S_de S_ap) := by
  rintro ⟨rt, nc, tr, ⟨⟩⟩ m Q1 Q2 _ _ ⟨shs, idx, sh, R0, hm0, h⟩ hi
  refine ⟨shs, idx, sh, R0, hm0, ?_⟩
  by_cases hsh : sh = 0#64
  · rw [ite_eq_left hsh] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hsh] at h ⊢; rcases h with ⟨sb, b0, R1, hm1, h1⟩
  refine ⟨sb, b0, R1, hm1, lkCps_mono hBnM h1 fun ⟨e0, ⟨⟩⟩ m1 h1b => ?_⟩; dsimp only at h1b ⊢
  by_cases hb0 : e0 = 0#64
  · rw [ite_eq_left hb0] at h1b ⊢; exact hi _ _ h1b
  rw [ite_eq_right hb0] at h1b ⊢; rcases h1b with ⟨sb1, b1, R2, hm2, h2⟩
  refine ⟨sb1, b1, R2, hm2, lkCps_mono hBnM h2 fun ⟨e1, ⟨⟩⟩ m2 h2b => ?_⟩; dsimp only at h2b ⊢
  by_cases hb1 : e1 = 0#64
  · rw [ite_eq_left hb1] at h2b ⊢; exact lkCps_mono hDeM h2b fun _ _ hq => hi _ _ hq
  rw [ite_eq_right hb1] at h2b ⊢; rcases h2b with ⟨zb, wc, R3, hm3, h3⟩
  refine ⟨zb, wc, R3, hm3, lkCps_mono hU6M h3 fun ⟨e2, ⟨⟩⟩ m3 h3b => ?_⟩; dsimp only at h3b ⊢
  by_cases hb2 : e2 = 0#64
  · rw [ite_eq_left hb2] at h3b ⊢
    exact lkCps_mono hDeM h3b fun _ _ h4 => lkCps_mono hDeM h4 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right hb2] at h3b ⊢
  refine lkCps_mono hInM h3b fun () m4 h4 => lkCps_mono hApM h4 fun ⟨a1, ⟨⟩⟩ m5 h5 => ?_
  dsimp only at h5 ⊢
  by_cases ha1 : a1 = 0#64
  · rw [ite_eq_left ha1] at h5 ⊢
    exact lkCps_mono hDeM h5 fun _ _ h6 => lkCps_mono hDeM h6 fun _ _ h7 =>
      lkCps_mono hDeM h7 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right ha1] at h5 ⊢
  refine lkCps_mono hApM h5 fun ⟨a2, ⟨⟩⟩ m6 h6 => ?_; dsimp only at h6 ⊢
  by_cases ha2 : a2 = 0#64
  · rw [ite_eq_left ha2] at h6 ⊢
    exact lkCps_mono hDeM h6 fun _ _ h7 => lkCps_mono hDeM h7 fun _ _ h8 =>
      lkCps_mono hDeM h8 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right ha2] at h6 ⊢
  exact lkCps_mono hApM h6 fun ⟨a3, ⟨⟩⟩ _ h7 => lkCps_mono hDeM h7 fun _ _ h8 =>
    lkCps_mono hDeM h8 fun _ _ h9 => lkCps_mono hDeM h9 fun _ _ hq => hi _ _ hq
private theorem cbl_allocWork_mono :
    SpecMono (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) := by
  rintro ⟨rt, len, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine lkCps_mono c0MheapMallocSpec_mono_d2 h fun ⟨p, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at h1 ⊢; exact hi _ _ h1
  · rw [ite_eq_right hp] at h1 ⊢
    exact lkCps_mono lkSfNbZeroBytesSpec_mono h1 fun () _ hq => hi _ _ hq
private theorem cbl_runBin_mono {ro : RoState} {Ψ : CodeSpecEnv}
    (hΨM : ∀ p a b xs m P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
      (∀ g c y m', E1 g c y m' → E2 g c y m') → Ψ p a b xs m P1 E1 → Ψ p a b xs m P2 E2)
    {S_u6 : Spec [i64, i64, i64] [i64]} (hU6M : SpecMono S_u6) :
    SpecMono (lkSfNbRunBinSpec ro Ψ lkSfNbAllocCopyBufRealSpec
      (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) c0MheapFreeSpec S_u6) := by
  rintro ⟨rt, wctx, nctx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨tr, tb, idx, b0n, b0l, b1l, wc, R0, hm0, h0⟩ hi
  refine ⟨tr, tb, idx, b0n, b0l, b1l, wc, R0, hm0,
    lkCps_mono lkSfNbAllocCopyBufRealSpec_mono h0 fun ⟨r0, ⟨⟩⟩ m1 h1 => ?_⟩
  dsimp only at h1 ⊢
  by_cases hr0 : r0 = 0#64
  · rw [ite_eq_left hr0] at h1 ⊢
    dsimp only [sfPropOomToWctx] at h1 ⊢
    rcases h1 with ⟨o, R, hm, hk⟩; exact ⟨o, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
  rw [ite_eq_right hr0] at h1 ⊢; rcases h1 with ⟨b1n, R1, hm1, h1⟩
  refine ⟨b1n, R1, hm1, lkCps_mono lkSfNbAllocCopyBufRealSpec_mono h1 fun ⟨r1, ⟨⟩⟩ m2 h2 => ?_⟩
  dsimp only at h2 ⊢
  by_cases hr1 : r1 = 0#64
  · rw [ite_eq_left hr1] at h2 ⊢
    refine lkCps_mono c0MheapFreeSpec_mono_d2 h2 fun () m3 h3 => ?_
    dsimp only [sfPropOomToWctx] at h3 ⊢
    rcases h3 with ⟨o, R, hm, hk⟩; exact ⟨o, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
  rw [ite_eq_right hr1] at h2 ⊢
  refine lkCps_mono cbl_allocWork_mono h2 fun ⟨rwk, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases hrw : rwk = 0#64
  · rw [ite_eq_left hrw] at h3 ⊢
    refine lkCps_mono c0MheapFreeSpec_mono_d2 h3 fun () m4 h4 =>
      lkCps_mono c0MheapFreeSpec_mono_d2 h4 fun () m5 h5 => ?_
    dsimp only [sfPropOomToWctx] at h5 ⊢
    rcases h5 with ⟨o, R, hm, hk⟩; exact ⟨o, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
  rw [ite_eq_right hrw] at h3 ⊢; rcases h3 with ⟨fnP, Rf, hmfn, hΨ⟩
  refine ⟨fnP, Rf, hmfn, hΨM _ _ _ _ _ _ _ _ _ (fun ⟨rc, ⟨⟩⟩ m4 h4 =>
    lkCps_mono c0MheapFreeSpec_mono_d2 h4 fun () m5 h5 =>
    lkCps_mono c0MheapFreeSpec_mono_d2 h5 fun () m6 h6 =>
    lkCps_mono c0MheapFreeSpec_mono_d2 h6 fun () m7 ⟨u6, Ru, hmu, h7⟩ =>
      ⟨u6, Ru, hmu, lkCps_mono hU6M h7 fun ⟨oe, ⟨⟩⟩ m8 h8 => by
        dsimp only at h8 ⊢
        by_cases ho : oe = 0#64
        · rw [ite_eq_left ho] at h8 ⊢
          dsimp only [sfPropOomToWctx] at h8 ⊢
          rcases h8 with ⟨o, R, hm, hk⟩; exact ⟨o, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
        · rw [ite_eq_right ho] at h8 ⊢; exact hi _ _ h8⟩) (fun _ _ _ _ h => h) hΨ⟩
private theorem cbl_nbGates_mono {S_s3 : Spec [i64, i64, i64] [i32]}
    {S_pi : Spec [i64, i64, i64, i64] [i32]} {S_cp : Spec [i64, i64, i64] [i32]}
    {S_rb : Spec [i64, i64, i64] [i64]}
    (hS3M : SpecMono S_s3) (hPiM : SpecMono S_pi) (hCpM : SpecMono S_cp) (hRbM : SpecMono S_rb) :
    SpecMono (lkSfNbCbGatesSpec S_s3 S_pi S_cp S_rb) := by
  rintro ⟨rt, wctx, nc, ⟨⟩⟩ m Q1 Q2 _ _ ⟨env, tr, pe, R0, hm0, h0⟩ hi
  refine ⟨env, tr, pe, R0, hm0, lkCps_mono hS3M h0 fun ⟨ok1, ⟨⟩⟩ m1 h1 => ?_⟩; dsimp only at h1 ⊢
  by_cases g1 : ok1 = 0#32
  · rw [ite_eq_left g1] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right g1] at h1 ⊢; rcases h1 with ⟨pi, np, R1, hm1, h1⟩
  refine ⟨pi, np, R1, hm1, lkCps_mono hPiM h1 fun ⟨ok2, ⟨⟩⟩ m2 h2 => ?_⟩; dsimp only at h2 ⊢
  by_cases g2 : ok2 = 0#32
  · rw [ite_eq_left g2] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right g2] at h2 ⊢
  refine lkCps_mono hCpM h2 fun ⟨ok3, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases g3 : ok3 = 0#32
  · rw [ite_eq_left g3] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right g3] at h3 ⊢; exact lkCps_mono hRbM h3 hi
private theorem cbl_mkCsApp3_mono {S_de : Spec [i64, i64] [i32]}
    {S_ml S_na : Spec [i64, i64] [i64]} {S_ap : Spec [i64, i64, i64] [i64]}
    (hDeM : SpecMono S_de) (hMlM : SpecMono S_ml) (hNaM : SpecMono S_na) (hApM : SpecMono S_ap) :
    SpecMono (lkSfMkCsApp3Spec lkIncSpec S_de S_ml S_na S_ap) := by
  rintro ⟨rt, hd, tr, ⟨⟩⟩ m Q1 Q2 _ _ ⟨p, R0, hm0, h0⟩ hi
  refine ⟨p, R0, hm0, lkCps_mono cbl_inc_mono h0 fun () m1 ⟨p1, R1, hm1, h1⟩ =>
    ⟨p1, R1, hm1, lkCps_mono hMlM h1 fun ⟨pl, ⟨⟩⟩ m2 h2 => ?_⟩⟩
  dsimp only at h2 ⊢
  by_cases g2 : pl = 0#64
  · rw [ite_eq_left g2] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right g2] at h2 ⊢; rcases h2 with ⟨inN, R2, hm2, h2⟩
  refine ⟨inN, R2, hm2, lkCps_mono cbl_inc_mono h2 fun () m3 ⟨inN1, R3, hm3, h3⟩ =>
    ⟨inN1, R3, hm3, lkCps_mono hMlM h3 fun ⟨il, ⟨⟩⟩ m4 h4 => ?_⟩⟩
  dsimp only at h4 ⊢
  by_cases g4 : il = 0#64
  · rw [ite_eq_left g4] at h4 ⊢; exact lkCps_mono hDeM h4 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right g4] at h4 ⊢; rcases h4 with ⟨sL, R4, hm4, h4⟩
  refine ⟨sL, R4, hm4, lkCps_mono hNaM h4 fun ⟨sn, ⟨⟩⟩ m5 h5 => ?_⟩; dsimp only at h5 ⊢
  by_cases g5 : sn = 0#64
  · rw [ite_eq_left g5] at h5 ⊢
    exact lkCps_mono hDeM h5 fun _ _ h6 => lkCps_mono hDeM h6 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right g5] at h5 ⊢
  refine lkCps_mono hMlM h5 fun ⟨sl, ⟨⟩⟩ m6 h6 => ?_; dsimp only at h6 ⊢
  by_cases g6 : sl = 0#64
  · rw [ite_eq_left g6] at h6 ⊢
    exact lkCps_mono hDeM h6 fun _ _ h7 => lkCps_mono hDeM h7 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right g6] at h6 ⊢
  refine lkCps_mono cbl_inc_mono h6 fun () m7 h7 =>
    lkCps_mono hApM h7 fun ⟨a1, ⟨⟩⟩ m8 h8 => ?_; dsimp only at h8 ⊢
  by_cases g8 : a1 = 0#64
  · rw [ite_eq_left g8] at h8 ⊢
    exact lkCps_mono hDeM h8 fun _ _ h9 => lkCps_mono hDeM h9 fun _ _ h10 =>
      lkCps_mono hDeM h10 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right g8] at h8 ⊢
  refine lkCps_mono hApM h8 fun ⟨a2, ⟨⟩⟩ m9 h9 => ?_; dsimp only at h9 ⊢
  by_cases g9 : a2 = 0#64
  · rw [ite_eq_left g9] at h9 ⊢
    exact lkCps_mono hDeM h9 fun _ _ h10 => lkCps_mono hDeM h10 fun _ _ h11 =>
      lkCps_mono hDeM h11 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right g9] at h9 ⊢
  exact lkCps_mono hApM h9 fun ⟨a3, ⟨⟩⟩ _ h10 => lkCps_mono hDeM h10 fun _ _ h11 =>
    lkCps_mono hDeM h11 fun _ _ h12 => lkCps_mono hDeM h12 fun _ _ hq => hi _ _ hq
private theorem cbl_mkExpCs_mono {S_a3 : Spec [i64, i64, i64] [i64]}
    {S_de : Spec [i64, i64] [i32]} {S_na S_ml : Spec [i64, i64] [i64]}
    {S_ap : Spec [i64, i64, i64] [i64]}
    (hA3M : SpecMono S_a3) (hDeM : SpecMono S_de) (hNaM : SpecMono S_na) (hMlM : SpecMono S_ml)
    (hApM : SpecMono S_ap) :
    SpecMono (lkSfMkExpectedCsTypeSpec S_a3 S_de S_na S_ml S_ap) := by
  rintro ⟨rt, mc, tr, ⟨⟩⟩ m Q1 Q2 _ _ ⟨k, cw, cs, R0, hm0, h0⟩ hi
  refine ⟨k, cw, cs, R0, hm0, ?_⟩
  dsimp only at h0 ⊢
  by_cases hh : (if k = 2#32 then cw else cs) = 0#64
  · rw [ite_eq_left hh] at h0 ⊢; exact hi _ _ h0
  rw [ite_eq_right hh] at h0 ⊢
  refine lkCps_mono hA3M h0 fun ⟨a3, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases ha3 : a3 = 0#64
  · rw [ite_eq_left ha3] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right ha3] at h1 ⊢
  by_cases hk3 : k = 3#32
  · rw [ite_eq_left hk3] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hk3] at h1 ⊢; rcases h1 with ⟨fl, R1, hm1, h2⟩
  refine ⟨fl, R1, hm1, lkCps_mono hNaM h2 fun ⟨fn, ⟨⟩⟩ m2 h3 => ?_⟩; dsimp only at h3 ⊢
  by_cases hfn : fn = 0#64
  · rw [ite_eq_left hfn] at h3 ⊢; exact lkCps_mono hDeM h3 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right hfn] at h3 ⊢
  refine lkCps_mono hMlM h3 fun ⟨ef, ⟨⟩⟩ m3 h4 => ?_; dsimp only at h4 ⊢
  by_cases hef : ef = 0#64
  · rw [ite_eq_left hef] at h4 ⊢; exact lkCps_mono hDeM h4 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right hef] at h4 ⊢
  exact lkCps_mono hApM h4 fun ⟨a4, ⟨⟩⟩ _ h5 => lkCps_mono hDeM h5 fun _ _ hq => hi _ _ hq

private theorem cbl_nbHelper_eq : lkSfV2NbHelper_fns =
    [lk_sf_nb_ro_str_eq_slice, lk_sf_nb_find_seg_start, lk_sf_nb_ro_name_eq_dotted,
     lk_sf_nb_table_find, lk_sf_nb_zero_bytes, lk_sf_nb_extract_args,
     lk_sf_nb_recognize_trigger, lk_sf_nb_mk_app_borrowed_nat, lk_sf_nb_mk_u64_expr,
     lk_sf_nb_mk_expected_type, lk_sf_nb_alloc_copy_buf, lk_sf_nb_alloc_zero_work,
     lk_sf_nb_run_bin] := rfl

private theorem cbl_modeV_eq : lkSfV2ModeVSrc_fns =
    [lk_sf_v2_mk_cs_app3, lk_sf_v2_mk_expected_cs_type, lk_sf_v2_mode_v_check_proof,
     lk_sf_v2_mode_v_run_jit, lk_sf_v2_mode_v_exec, lk_sf_v2_mode_v_cb_gates,
     lk_sf_v2_mode_v_cb] := rfl

private theorem cbl_nbCb_eq : lkSfV2NbCbSrc_fns =
    [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
     lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
     lk_sf_v2_nb5_recognize, lk_sf_v2_nb5_check_proof, lk_sf_v2_nb5_run_bin,
     lk_sf_v2_native_bin5_cb] := rfl

public section

/-! ## 1. Canonical V2 Accelerator Callback Environment (`sfV2AccelCbEnv`) -/

/-- The `31` V2 callback & helper functions preceding `lk_sf_v2_accel_cb` in strict DAG order. -/
@[expose] def lkSfV2CbPreAccel_fns : List Fn :=
  lkSfV2NbHelper_fns ++ [lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns

/-- All `32` V2 callback functions culminating in unified `lk_sf_v2_accel_cb`. -/
@[expose] def lkSfV2CbAll_fns : List Fn :=
  lkSfV2CbPreAccel_fns ++ [lk_sf_v2_accel_cb]

/-- Pure NativeBin helper environment (`13` fns in `lkSfV2NbHelper_fns`). -/
@[expose] def sfV2CbNbHelperEnv (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env) : Env :=
  foldFnEnv ro Ψ Γbase lkSfV2NbHelper_fns

/-- Full V2 unified accelerator callback environment (`32` fns over `Γbase`). -/
@[expose] def sfV2AccelCbEnv (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env) : Env :=
  foldFnEnv ro Ψ Γbase lkSfV2CbAll_fns

/-! ## 2. NativeBin `13`-Helper `.Has` Bundle (`sfV2CbNbHelperEnv_has_all`) -/

/-- Lifts all `7` externally called NativeBin helpers in `lkSfV2NbHelper_fns` into
`sfV2CbNbHelperEnv ro Ψ Γbase` with arbitrary monotone `Ψ` (`0` new `structure`s!). -/
theorem sfV2CbNbHelperEnv_has_all (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase)
    {S_dec : Spec [i64, i64] [i32]} {S_nat S_mkLit : Spec [i64, i64] [i64]}
    {S_app : Spec [i64, i64, i64] [i64]}
    (hDeM : SpecMono S_dec) (hNaM : SpecMono S_nat) (hMlM : SpecMono S_mkLit)
    (hApM : SpecMono S_app)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" S_nat)
    (hInc : Γbase.Has "lk_inc" lkIncSpec)
    (hDec : Γbase.Has "lk_dec" S_dec)
    (hApp : Γbase.Has "lk_expr_mk_app" S_app)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr" S_mkLit) :
    let Γh := sfV2CbNbHelperEnv ro Ψ Γbase
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_mkLit S_app
    let S_u6 := lkSfNbMkU64ExprSpec S_nat S_mkLit lkIncSpec S_app
    let S_aw := lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec
    Γh.Has "lk_sf_nb_ro_str_eq_slice" (lkSfNbStrEqSliceRealSpec ro) ∧
    Γh.Has "lk_sf_nb_find_seg_start" (lkSfNbFindSegStartSpec ro) ∧
    Γh.Has "lk_sf_nb_recognize_trigger" (lkSfNbRecognizeTriggerRealSpec ro) ∧
    Γh.Has "lk_sf_nb_mk_app_borrowed_nat" S_bn ∧
    Γh.Has "lk_sf_nb_mk_u64_expr" S_u6 ∧
    Γh.Has "lk_sf_nb_mk_expected_type"
      (lkSfNbMkExpectedTypeSpec S_bn S_u6 lkIncSpec S_dec S_app) ∧
    Γh.Has "lk_sf_nb_alloc_copy_buf" lkSfNbAllocCopyBufRealSpec ∧
    Γh.Has "lk_sf_nb_alloc_zero_work" S_aw ∧
    Γh.Has "lk_sf_nb_run_bin"
      (lkSfNbRunBinSpec ro Ψ lkSfNbAllocCopyBufRealSpec S_aw c0MheapFreeSpec S_u6) := by
  dsimp only [sfV2CbNbHelperEnv]
  let f0 := [lk_sf_nb_ro_str_eq_slice]
  let f1 := f0 ++ [lk_sf_nb_find_seg_start]
  let f2 := f1 ++ [lk_sf_nb_ro_name_eq_dotted]
  let f3 := f2 ++ [lk_sf_nb_table_find]
  let f4 := f3 ++ [lk_sf_nb_zero_bytes]
  let f5 := f4 ++ [lk_sf_nb_extract_args]
  let f6 := f5 ++ [lk_sf_nb_recognize_trigger]
  let f7 := f6 ++ [lk_sf_nb_mk_app_borrowed_nat]
  let f8 := f7 ++ [lk_sf_nb_mk_u64_expr]
  let f9 := f8 ++ [lk_sf_nb_mk_expected_type]
  let f10 := f9 ++ [lk_sf_nb_alloc_copy_buf]
  let f11 := f10 ++ [lk_sf_nb_alloc_zero_work]
  have hStr : (foldFnEnv ro Ψ Γbase f0).Has "lk_sf_nb_ro_str_eq_slice"
      (lkSfNbStrEqSliceRealSpec ro) :=
    foldFnEnv_has_of_wpRoInd_split (pre := []) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_ro_str_eq_slice_wp ro _ Ψ cbl_roIsPtr_mono cbl_roObjTag_mono
        (fun x m' Q' _ h' => hIp x m' Q' (fun _ _ _ _ => False) h')
        (fun x m' Q' _ h' => hTg x m' Q' (fun _ _ _ _ => False) h') xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hFs : (foldFnEnv ro Ψ Γbase f1).Has "lk_sf_nb_find_seg_start"
      (lkSfNbFindSegStartSpec ro) :=
    foldFnEnv_has_of_wpRoInd_split (pre := f0) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_find_seg_start_wp ro _ Ψ xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hNeq : (foldFnEnv ro Ψ Γbase f2).Has "lk_sf_nb_ro_name_eq_dotted"
      (lkSfNbRoNameEqDottedRealSpec ro) :=
    foldFnEnv_has_of_wpRoInd_split (pre := f1) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_ro_name_eq_dotted_wp ro _ Ψ cbl_roIsPtr_mono cbl_roObjTag_mono
        cbl_roCtorGet_mono (lkSfNbFindSegStartSpec_mono ro) (lkSfNbStrEqSliceRealSpec_mono ro)
        (cbl_lift_base hxb hIp (by decide)) (cbl_lift_base hxb hTg (by decide))
        (cbl_lift_base hxb hGt (by decide)) hFs
        (cbl_lift_prefix hxb hStr (by decide))
        xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hTf : (foldFnEnv ro Ψ Γbase f3).Has "lk_sf_nb_table_find" (lkSfNbTableFindRealSpec ro) :=
    foldFnEnv_has_of_wpRoInd_split (pre := f2) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_table_find_wp ro _ Ψ (lkSfNbRoNameEqDottedRealSpec_mono ro)
        hNeq xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hZb : (foldFnEnv ro Ψ Γbase f4).Has "lk_sf_nb_zero_bytes" lkSfNbZeroBytesSpec :=
    foldFnEnv_has_of_wpRoInd_split (pre := f3) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_zero_bytes_wp ro _ Ψ xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hEx : (foldFnEnv ro Ψ Γbase f5).Has "lk_sf_nb_extract_args" lkSfNbExtractArgsRealSpec :=
    foldFnEnv_has_of_wpRoInd_split (pre := f4) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_extract_args_wp ro _ Ψ cbl_roExtNat_mono cbl_roNatU64_mono
        cbl_roSbLen_mono cbl_roIsPtr_mono cbl_roExprGnd_mono
        (cbl_lift_base hxb hEn (by decide)) (cbl_lift_base hxb hNu (by decide))
        (cbl_lift_base hxb hSl (by decide)) (cbl_lift_base hxb hIp (by decide))
        (cbl_lift_base hxb hGd (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hRec : (foldFnEnv ro Ψ Γbase f6).Has "lk_sf_nb_recognize_trigger"
      (lkSfNbRecognizeTriggerRealSpec ro) :=
    foldFnEnv_has_of_wpRoInd_split (pre := f5) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_recognize_trigger_wp ro _ Ψ cbl_roIsPtr_mono cbl_roObjTag_mono
        cbl_roExprGnd_mono cbl_roCtorGet_mono (lkSfNbTableFindRealSpec_mono ro)
        lkSfNbExtractArgsRealSpec_mono
        (cbl_lift_base hxb hIp (by decide)) (cbl_lift_base hxb hTg (by decide))
        (cbl_lift_base hxb hGd (by decide)) (cbl_lift_base hxb hGt (by decide))
        (by
          have heq : f5 = f3 ++ [lk_sf_nb_zero_bytes, lk_sf_nb_extract_args] := rfl
          rw [heq]; exact cbl_lift_prefix hxb hTf (by decide)) hEx xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hBn : (foldFnEnv ro Ψ Γbase f7).Has "lk_sf_nb_mk_app_borrowed_nat"
      (lkSfNbMkAppBorrowedNatSpec lkIncSpec S_mkLit S_app) :=
    foldFnEnv_has_of_wpRoInd_split (pre := f6) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_mk_app_borrowed_nat_wp ro _ Ψ cbl_inc_mono
        hMlM hApM (cbl_lift_base hxb hInc (by decide))
        (cbl_lift_base hxb hMkLit (by decide)) (cbl_lift_base hxb hApp (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hU6 : (foldFnEnv ro Ψ Γbase f8).Has "lk_sf_nb_mk_u64_expr"
      (lkSfNbMkU64ExprSpec S_nat S_mkLit lkIncSpec S_app) :=
    foldFnEnv_has_of_wpRoInd_split (pre := f7) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_mk_u64_expr_wp ro _ Ψ hNaM hMlM
        cbl_inc_mono hApM (cbl_lift_base hxb hNat (by decide))
        (cbl_lift_base hxb hMkLit (by decide)) (cbl_lift_base hxb hInc (by decide))
        (cbl_lift_base hxb hApp (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hMe : (foldFnEnv ro Ψ Γbase f9).Has "lk_sf_nb_mk_expected_type"
      (lkSfNbMkExpectedTypeSpec (lkSfNbMkAppBorrowedNatSpec lkIncSpec S_mkLit S_app)
        (lkSfNbMkU64ExprSpec S_nat S_mkLit lkIncSpec S_app)
        lkIncSpec S_dec S_app) :=
    foldFnEnv_has_of_wpRoInd_split (pre := f8) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_mk_expected_type_wp ro _ Ψ
        (cbl_mkAppBn_mono cbl_inc_mono hMlM hApM)
        (cbl_mkU64_mono hNaM hMlM cbl_inc_mono hApM)
        cbl_inc_mono hDeM hApM
        (cbl_lift_prefix hxb hBn (by decide))
        hU6 (cbl_lift_base hxb hInc (by decide)) (cbl_lift_base hxb hDec (by decide))
        (cbl_lift_base hxb hApp (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hAc : (foldFnEnv ro Ψ Γbase f10).Has "lk_sf_nb_alloc_copy_buf" lkSfNbAllocCopyBufRealSpec :=
    foldFnEnv_has_of_wpRoInd_split (pre := f9) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_alloc_copy_buf_wp ro _ Ψ c0MheapMallocSpec_mono_d2
        c0MheapFreeSpec_mono_d2 cbl_roSbCopy_mono (cbl_lift_base hxb hMal (by decide))
        (cbl_lift_base hxb hFree (by decide)) (cbl_lift_base hxb hSc (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hAw : (foldFnEnv ro Ψ Γbase f11).Has "lk_sf_nb_alloc_zero_work"
      (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) :=
    foldFnEnv_has_of_wpRoInd_split (pre := f10) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_alloc_zero_work_wp ro _ Ψ c0MheapMallocSpec_mono_d2
        lkSfNbZeroBytesSpec_mono (cbl_lift_base hxb hMal (by decide))
        (by
          have heq : f10 = f4 ++ [lk_sf_nb_extract_args, lk_sf_nb_recognize_trigger,
            lk_sf_nb_mk_app_borrowed_nat, lk_sf_nb_mk_u64_expr, lk_sf_nb_mk_expected_type,
            lk_sf_nb_alloc_copy_buf] := rfl
          rw [heq]; exact cbl_lift_prefix hxb hZb (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hAllEq : lkSfV2NbHelper_fns = f11 ++ [lk_sf_nb_run_bin] := cbl_nbHelper_eq
  have hRb : (foldFnEnv ro Ψ Γbase lkSfV2NbHelper_fns).Has "lk_sf_nb_run_bin"
      (lkSfNbRunBinSpec ro Ψ lkSfNbAllocCopyBufRealSpec
        (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) c0MheapFreeSpec
        (lkSfNbMkU64ExprSpec S_nat S_mkLit lkIncSpec S_app)) := by
    rw [hAllEq]
    exact foldFnEnv_has_of_wpRoInd_split (pre := f11) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_run_bin_wp ro _ Ψ lkSfNbAllocCopyBufRealSpec_mono
        cbl_allocWork_mono c0MheapFreeSpec_mono_d2
        (cbl_mkU64_mono hNaM hMlM cbl_inc_mono hApM)
        (cbl_lift_prefix hxb hAc (by decide))
        hAw (cbl_lift_base hxb hFree (by decide))
        (by
          change (foldFnEnv ro Ψ Γbase (f8 ++ [lk_sf_nb_mk_expected_type, lk_sf_nb_alloc_copy_buf,
            lk_sf_nb_alloc_zero_work])).Has _ _
          exact cbl_lift_prefix hxb hU6 (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hLift : ∀ {pre post : List Fn} {g as bs} {S : Spec as bs},
      lkSfV2NbHelper_fns = pre ++ post → (foldFnEnv ro Ψ Γbase pre).Has g S →
      g ∉ post.map Fn.name → (foldFnEnv ro Ψ Γbase lkSfV2NbHelper_fns).Has g S :=
    fun heq hg hnin => by rw [heq]; exact cbl_lift_prefix hxb hg hnin
  exact ⟨hLift (pre := f0) (post := [lk_sf_nb_find_seg_start, lk_sf_nb_ro_name_eq_dotted,
      lk_sf_nb_table_find, lk_sf_nb_zero_bytes, lk_sf_nb_extract_args,
      lk_sf_nb_recognize_trigger, lk_sf_nb_mk_app_borrowed_nat, lk_sf_nb_mk_u64_expr,
      lk_sf_nb_mk_expected_type, lk_sf_nb_alloc_copy_buf, lk_sf_nb_alloc_zero_work,
      lk_sf_nb_run_bin]) cbl_nbHelper_eq hStr (by decide),
    hLift (pre := f1) (post := [lk_sf_nb_ro_name_eq_dotted, lk_sf_nb_table_find,
      lk_sf_nb_zero_bytes, lk_sf_nb_extract_args, lk_sf_nb_recognize_trigger,
      lk_sf_nb_mk_app_borrowed_nat, lk_sf_nb_mk_u64_expr, lk_sf_nb_mk_expected_type,
      lk_sf_nb_alloc_copy_buf, lk_sf_nb_alloc_zero_work, lk_sf_nb_run_bin])
      cbl_nbHelper_eq hFs (by decide),
    hLift (pre := f6) (post := [lk_sf_nb_mk_app_borrowed_nat, lk_sf_nb_mk_u64_expr,
      lk_sf_nb_mk_expected_type, lk_sf_nb_alloc_copy_buf, lk_sf_nb_alloc_zero_work,
      lk_sf_nb_run_bin]) cbl_nbHelper_eq hRec (by decide),
    hLift (pre := f7) (post := [lk_sf_nb_mk_u64_expr, lk_sf_nb_mk_expected_type,
      lk_sf_nb_alloc_copy_buf, lk_sf_nb_alloc_zero_work, lk_sf_nb_run_bin])
      cbl_nbHelper_eq hBn (by decide),
    hLift (pre := f8) (post := [lk_sf_nb_mk_expected_type, lk_sf_nb_alloc_copy_buf,
      lk_sf_nb_alloc_zero_work, lk_sf_nb_run_bin]) cbl_nbHelper_eq hU6 (by decide),
    hLift (pre := f9) (post := [lk_sf_nb_alloc_copy_buf, lk_sf_nb_alloc_zero_work,
      lk_sf_nb_run_bin]) cbl_nbHelper_eq hMe (by decide),
    hLift (pre := f10) (post := [lk_sf_nb_alloc_zero_work, lk_sf_nb_run_bin])
      cbl_nbHelper_eq hAc (by decide),
    hLift (pre := f11) (post := [lk_sf_nb_run_bin]) cbl_nbHelper_eq hAw (by decide), hRb⟩

/-! ## 3. V2 Mode-V, 4-Arg NativeBin, 5-Arg NativeBin, & Unified `lk_sf_v2_accel_cb` Lifts -/

/-- Lifts `lk_sf_v2_mode_v_cb` into `sfV2AccelCbEnv ro Ψ Γbase` with arbitrary monotone `Ψ`
(supporting BOTH CoreVM via `sfV2JitExecSafe_corevm` AND verified `JitWpX64` executors!). -/
theorem sfV2AccelCbEnv_has_mode_v_cb (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase)
    (hΨM : ∀ p a b xs m P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
      (∀ g c y m', E1 g c y m' → E2 g c y m') → Ψ p a b xs m P1 E1 → Ψ p a b xs m P2 E2)
    {S_rec : Spec [i64, i64, i64, i64] [i32]} {S_s3 : Spec [i64, i64, i64] [i32]}
    {S_pi : Spec [i64, i64, i64, i64] [i32]} {S_fp : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_clr : Spec [i64] []} {S_td : Spec [i64] []}
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    {S_dec : Spec [i64, i64] [i32]} {S_nat S_mkLit : Spec [i64, i64] [i64]}
    {S_app : Spec [i64, i64, i64] [i64]}
    (hReM : SpecMono S_rec) (hS3M : SpecMono S_s3) (hPiM : SpecMono S_pi)
    (hFpM : SpecMono S_fp) (hClM : SpecMono S_clr) (hTdM : SpecMono S_td)
    (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq) (hDeM : SpecMono S_dec)
    (hNaM : SpecMono S_nat) (hMlM : SpecMono S_mkLit) (hApM : SpecMono S_app)
    (hRec : Γbase.Has "lk_ro_recognize_wp_trigger" S_rec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" S_s3)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" S_pi)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath" S_fp)
    (hClr : Γbase.Has "lk_tc_state_clear_caches" S_clr)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" S_td)
    (hChk : Γbase.Has "lk_tc_check" S_chk)
    (hDeq : Γbase.Has "lk_tc_is_def_eq" S_deq)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" S_dec)
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" S_nat)
    (hApp : Γbase.Has "lk_expr_mk_app" S_app)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr" S_mkLit)
    (hMkRes : Γbase.Has "lk_cpp0_mk_res_ok_pair_expr" lkDecMkResOkSpec)
    (hMkProd : Γbase.Has "lk_cpp0_mk_prod_nat_nat_expr" lkDecMkProdSpec) :
    let S_a3 := lkSfMkCsApp3Spec lkIncSpec S_dec S_mkLit S_nat S_app
    let S_me := lkSfMkExpectedCsTypeSpec S_a3 S_dec S_nat S_mkLit S_app
    let S_cp := lkSfV2ModeVCheckProofSpec S_me S_fp (lkSfSyncCtxEnvSpec S_clr)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec S_td S_chk S_deq S_dec
    let S_rj := lkSfModeVRunJitSpec Ψ S_dec lkDecMkResOkSpec lkDecMkProdSpec
    (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_mode_v_cb"
      (lkSfModeVCbSpec S_rec (lkSfModeVCbGatesSpec S_s3 S_pi (lkSfModeVExecSpec S_cp S_rj))) := by
  let pre0 := lkSfV2NbHelper_fns
  let preSync := pre0 ++ [lk_sf_v2_sync_ctx_env]
  let preA3 := preSync ++ [lk_sf_v2_mk_cs_app3]
  let preMe := preA3 ++ [lk_sf_v2_mk_expected_cs_type]
  let preCp := preMe ++ [lk_sf_v2_mode_v_check_proof]
  let preRj := preCp ++ [lk_sf_v2_mode_v_run_jit]
  let preEx := preRj ++ [lk_sf_v2_mode_v_exec]
  let preGa := preEx ++ [lk_sf_v2_mode_v_cb_gates]
  let preCb := preGa ++ [lk_sf_v2_mode_v_cb]
  have hSync : (foldFnEnv ro Ψ Γbase preSync).Has "lk_sf_v2_sync_ctx_env"
      (lkSfSyncCtxEnvSpec S_clr) :=
    foldFnEnv_has_of_wpRoInd_split (pre := pre0) (post := []) hxb (by decide)
      (fun xs m Q hs => func_wp_to_wpRoInd (lk_sf_v2_sync_ctx_env_wp _ hClM
        (cbl_lift_base hxb hClr (by decide)) xs m Q _ hs)) (fun _ _ _ _ _ h => h)
  have hA3 : (foldFnEnv ro Ψ Γbase preA3).Has "lk_sf_v2_mk_cs_app3"
      (lkSfMkCsApp3Spec lkIncSpec S_dec S_mkLit S_nat S_app) :=
    foldFnEnv_has_of_wpRoInd_split (pre := preSync) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_mk_cs_app3_wp ro _ Ψ cbl_inc_mono hDeM hMlM
        hNaM hApM (cbl_lift_base hxb hInc (by decide))
        (cbl_lift_base hxb hDec (by decide)) (cbl_lift_base hxb hMkLit (by decide))
        (cbl_lift_base hxb hNat (by decide)) (cbl_lift_base hxb hApp (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hMe : (foldFnEnv ro Ψ Γbase preMe).Has "lk_sf_v2_mk_expected_cs_type"
      (lkSfMkExpectedCsTypeSpec
        (lkSfMkCsApp3Spec lkIncSpec S_dec S_mkLit S_nat S_app)
        S_dec S_nat S_mkLit S_app) :=
    foldFnEnv_has_of_wpRoInd_split (pre := preA3) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_mk_expected_cs_type_wp ro _ Ψ
        (cbl_mkCsApp3_mono hDeM hMlM hNaM hApM)
        hDeM hNaM hMlM hApM hA3
        (cbl_lift_base hxb hDec (by decide)) (cbl_lift_base hxb hNat (by decide))
        (cbl_lift_base hxb hMkLit (by decide)) (cbl_lift_base hxb hApp (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hCp : (foldFnEnv ro Ψ Γbase preCp).Has "lk_sf_v2_mode_v_check_proof"
      (lkSfV2ModeVCheckProofSpec _ S_fp (lkSfSyncCtxEnvSpec S_clr)
        c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec S_td S_chk S_deq S_dec) :=
    foldFnEnv_has_of_wpRoInd_split (pre := preMe) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_mode_v_check_proof_wp ro _ Ψ
        (cbl_mkExpCs_mono (cbl_mkCsApp3_mono hDeM hMlM hNaM hApM) hDeM hNaM hMlM hApM) hFpM
        (lkSfSyncCtxEnvSpec_mono hClM) c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
        cbl_tcInit_mono hTdM hCkM hDqM hDeM (cbl_lift_base hxb hIsSc (by decide))
        hMe (cbl_lift_base hxb hFp (by decide))
        (by
          have heq : preMe = preSync ++ [lk_sf_v2_mk_cs_app3, lk_sf_v2_mk_expected_cs_type] := by
            simp [preMe, preA3, List.append_assoc]
          rw [heq]; exact cbl_lift_prefix hxb hSync (by decide))
        (cbl_lift_base hxb hMal (by decide)) (cbl_lift_base hxb hFree (by decide))
        (cbl_lift_base hxb hInit (by decide)) (cbl_lift_base hxb hTd (by decide))
        (cbl_lift_base hxb hNil (by decide)) (cbl_lift_base hxb hChk (by decide))
        (cbl_lift_base hxb hDeq (by decide)) (cbl_lift_base hxb hDec (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hRj : (foldFnEnv ro Ψ Γbase preRj).Has "lk_sf_v2_mode_v_run_jit"
      (lkSfModeVRunJitSpec Ψ S_dec lkDecMkResOkSpec lkDecMkProdSpec) :=
    foldFnEnv_has_of_wpRoInd_split (pre := preCp) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_mode_v_run_jit_wp ro _ Ψ hDeM lkDecMkResOkSpec_mono
        lkDecMkProdSpec_mono (cbl_lift_base hxb hDec (by decide))
        (cbl_lift_base hxb hMkRes (by decide)) (cbl_lift_base hxb hMkProd (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hCpM := lkSfV2ModeVCheckProofSpec_mono
    (cbl_mkExpCs_mono (cbl_mkCsApp3_mono hDeM hMlM hNaM hApM) hDeM hNaM hMlM hApM) hFpM
    (lkSfSyncCtxEnvSpec_mono hClM) c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    cbl_tcInit_mono hTdM hCkM hDqM hDeM
  have hRjM := lkSfModeVRunJitSpec_mono hΨM hDeM lkDecMkResOkSpec_mono lkDecMkProdSpec_mono
  have hEx : (foldFnEnv ro Ψ Γbase preEx).Has "lk_sf_v2_mode_v_exec"
      (lkSfModeVExecSpec _ _) :=
    foldFnEnv_has_of_wpRoInd_split (pre := preRj) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_mode_v_exec_wp ro _ Ψ hCpM hRjM
        (cbl_lift_prefix hxb hCp (by decide)) hRj xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hGa : (foldFnEnv ro Ψ Γbase preGa).Has "lk_sf_v2_mode_v_cb_gates"
      (lkSfModeVCbGatesSpec S_s3 S_pi (lkSfModeVExecSpec _ _)) :=
    foldFnEnv_has_of_wpRoInd_split (pre := preEx) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_mode_v_cb_gates_wp ro _ Ψ hS3M hPiM
        (lkSfModeVExecSpec_mono hCpM hRjM) (cbl_lift_base hxb hS3 (by decide))
        (cbl_lift_base hxb hPi (by decide)) hEx xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hCb : (foldFnEnv ro Ψ Γbase preCb).Has "lk_sf_v2_mode_v_cb"
      (lkSfModeVCbSpec S_rec (lkSfModeVCbGatesSpec S_s3 S_pi (lkSfModeVExecSpec _ _))) :=
    foldFnEnv_has_of_wpRoInd_split (pre := preGa) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_mode_v_cb_wp ro _ Ψ hReM
        (lkSfModeVCbGatesSpec_mono hS3M hPiM (lkSfModeVExecSpec_mono hCpM hRjM))
        (cbl_lift_base hxb hRec (by decide)) hGa xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have heq : lkSfV2CbPreAccel_fns = preCb ++ lkSfV2NbCbSrc_fns := by
    dsimp only [lkSfV2CbPreAccel_fns, preCb, preGa, preEx, preRj, preCp, preMe, preA3, preSync,
      pre0]
    rw [cbl_modeV_eq]; simp [List.append_assoc]
  rw [heq]; exact cbl_lift_prefix hxb hCb (by decide)

/-- Lifts 4-arg `lk_sf_v2_native_bin_cb` into `foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns`. -/
theorem sfV2AccelCbEnv_has_native_bin_cb (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase)
    (hΨM : ∀ p a b xs m P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
      (∀ g c y m', E1 g c y m' → E2 g c y m') → Ψ p a b xs m P1 E1 → Ψ p a b xs m P2 E2)
    {S_s3 : Spec [i64, i64, i64] [i32]} {S_pi : Spec [i64, i64, i64, i64] [i32]}
    {S_fp : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_clr : Spec [i64] []} {S_td : Spec [i64] []}
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    {S_dec : Spec [i64, i64] [i32]} {S_nat S_mkLit S_natRb S_mkLitRb : Spec [i64, i64] [i64]}
    {S_app S_appRb : Spec [i64, i64, i64] [i64]}
    (hS3M : SpecMono S_s3) (hPiM : SpecMono S_pi) (hFpM : SpecMono S_fp)
    (hClM : SpecMono S_clr) (hTdM : SpecMono S_td)
    (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq)
    (hDeM : SpecMono S_dec) (hNaM : SpecMono S_nat) (hMlM : SpecMono S_mkLit)
    (hApM : SpecMono S_app) (hNaRbM : SpecMono S_natRb) (hMlRbM : SpecMono S_mkLitRb)
    (hApRbM : SpecMono S_appRb)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySpec)
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" S_s3)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" S_pi)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath" S_fp)
    (hClr : Γbase.Has "lk_tc_state_clear_caches" S_clr)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" S_td)
    (hChk : Γbase.Has "lk_tc_check" S_chk)
    (hDeq : Γbase.Has "lk_tc_is_def_eq" S_deq)
    (hNat : Γbase.Has "lk_nat_from_u64" S_nat)
    (hNatRb : Γbase.Has "lk_nat_from_u64" S_natRb)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" S_dec)
    (hApp : Γbase.Has "lk_expr_mk_app" S_app)
    (hAppRb : Γbase.Has "lk_expr_mk_app" S_appRb)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr" S_mkLit)
    (hMkLitRb : Γbase.Has "lk_cpp0_mk_nat_lit_expr" S_mkLitRb) :
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_mkLit S_app
    let S_u6 := lkSfNbMkU64ExprSpec S_nat S_mkLit lkIncSpec S_app
    let S_u6Rb := lkSfNbMkU64ExprSpec S_natRb S_mkLitRb lkIncSpec S_appRb
    let S_me := lkSfNbMkExpectedTypeSpec S_bn S_u6 lkIncSpec S_dec S_app
    let S_aw := lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec S_clr)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec S_td S_chk S_deq S_dec
    let S_rb4 := lkSfNbRunBinSpec ro Ψ lkSfNbAllocCopyBufRealSpec S_aw c0MheapFreeSpec S_u6Rb
    (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_native_bin_cb"
      (lkSfV2NativeBinCbSpec (lkSfNbRecognizeTriggerRealSpec ro)
        (lkSfNbCbGatesSpec S_s3 S_pi (lkSfV2NbCheckProofSpec S_me S_ver) S_rb4)) := by
  obtain ⟨_, _, hRec4, _, _, hMe, _, _, _⟩ := sfV2CbNbHelperEnv_has_all ro Ψ Γbase hxb
    hDeM hNaM hMlM hApM hIp hTg hGt hGd hEn hNu hSl hSc hMal hFree hNat hInc hDec hApp hMkLit
  obtain ⟨_, _, _, _, _, _, _, _, hRb4⟩ := sfV2CbNbHelperEnv_has_all ro Ψ Γbase hxb
    hDeM hNaRbM hMlRbM hApRbM hIp hTg hGt hGd hEn hNu hSl hSc hMal hFree hNatRb hInc hDec hAppRb
    hMkLitRb
  let preH := lkSfV2NbHelper_fns
  let preSync := preH ++ [lk_sf_v2_sync_ctx_env]
  let preMV := preSync ++ lkSfV2ModeVSrc_fns
  let p0 := preMV ++ [lk_sf_v2_nb_verify_exp_ty]
  let p1 := p0 ++ [lk_sf_v2_nb_check_proof]
  let p2 := p1 ++ [lk_sf_v2_nb_cb_gates]
  let p3 := p2 ++ [lk_sf_v2_native_bin_cb]
  have hLiftH : ∀ {post : List Fn} {g as bs} {S : Spec as bs},
      (sfV2CbNbHelperEnv ro Ψ Γbase).Has g S → g ∉ post.map Fn.name →
      (foldFnEnv ro Ψ Γbase (preH ++ post)).Has g S := fun hg hnin => cbl_lift_prefix hxb hg hnin
  have hSync : (foldFnEnv ro Ψ Γbase preSync).Has "lk_sf_v2_sync_ctx_env"
      (lkSfSyncCtxEnvSpec S_clr) :=
    foldFnEnv_has_of_wpRoInd_split (pre := preH) (post := []) hxb (by decide)
      (fun xs m Q hs => func_wp_to_wpRoInd (lk_sf_v2_sync_ctx_env_wp _ hClM
        (cbl_lift_base hxb hClr (by decide)) xs m Q _ hs)) (fun _ _ _ _ _ h => h)
  have hVerM := lkSfV2NbVerifyExpTySpec_mono hFpM (lkSfSyncCtxEnvSpec_mono hClM)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 cbl_tcInit_mono hTdM hCkM hDqM hDeM
  have hVer : (foldFnEnv ro Ψ Γbase p0).Has "lk_sf_v2_nb_verify_exp_ty" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := preMV) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb_verify_exp_ty_wp ro _ Ψ hFpM (lkSfSyncCtxEnvSpec_mono hClM)
        c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 cbl_tcInit_mono hTdM hCkM hDqM hDeM
        (cbl_lift_base hxb hFp (by decide)) (cbl_lift_prefix hxb hSync (by decide))
        (cbl_lift_base hxb hMal (by decide)) (cbl_lift_base hxb hFree (by decide))
        (cbl_lift_base hxb hInit (by decide)) (cbl_lift_base hxb hTd (by decide))
        (cbl_lift_base hxb hNil (by decide)) (cbl_lift_base hxb hChk (by decide))
        (cbl_lift_base hxb hDeq (by decide)) (cbl_lift_base hxb hDec (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hBnM := cbl_mkAppBn_mono cbl_inc_mono hMlM hApM
  have hU6M := cbl_mkU64_mono hNaM hMlM cbl_inc_mono hApM
  have hU6RbM := cbl_mkU64_mono hNaRbM hMlRbM cbl_inc_mono hApRbM
  have hMeM := cbl_mkExpNb_mono hBnM hU6M cbl_inc_mono hDeM hApM
  have hCp4 : (foldFnEnv ro Ψ Γbase p1).Has "lk_sf_v2_nb_check_proof" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p0) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb_check_proof_wp ro _ Ψ hMeM hVerM
        (cbl_lift_base hxb hIsSc (by decide))
        (by
          have heq : p0 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty]) := by simp [p0, preMV, preSync, List.append_assoc]
          rw [heq]; exact hLiftH hMe (by decide)) hVer xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hRb4M := cbl_runBin_mono (ro := ro) hΨM hU6RbM
  have hGa4 : (foldFnEnv ro Ψ Γbase p2).Has "lk_sf_v2_nb_cb_gates" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p1) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb_cb_gates_wp ro _ Ψ hS3M hPiM
        (lkSfV2NbCheckProofSpec_mono hMeM hVerM) hRb4M
        (cbl_lift_base hxb hS3 (by decide)) (cbl_lift_base hxb hPi (by decide)) hCp4
        (by
          have heq : p1 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof]) := by
            simp [p1, p0, preMV, preSync, List.append_assoc]
          rw [heq]; exact hLiftH hRb4 (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hNb4 : (foldFnEnv ro Ψ Γbase p3).Has "lk_sf_v2_native_bin_cb" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p2) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_native_bin_cb_wp ro _ Ψ (lkSfNbRecognizeTriggerRealSpec_mono ro)
        (cbl_nbGates_mono hS3M hPiM (lkSfV2NbCheckProofSpec_mono hMeM hVerM) hRb4M)
        (by
          have heq : p2 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates]) := by
            simp [p2, p1, p0, preMV, preSync, List.append_assoc]
          rw [heq]; exact hLiftH hRec4 (by decide)) hGa4 xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have heq : lkSfV2CbPreAccel_fns = p3 ++ [lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
      lk_sf_v2_nb5_recognize, lk_sf_v2_nb5_check_proof, lk_sf_v2_nb5_run_bin,
      lk_sf_v2_native_bin5_cb] := by
    dsimp only [lkSfV2CbPreAccel_fns, p3, p2, p1, p0, preMV, preSync, preH]
    rw [cbl_nbCb_eq]; simp [List.append_assoc]
  rw [heq]; exact cbl_lift_prefix hxb hNb4 (by decide)

/-- Lifts 5-arg `lk_sf_v2_native_bin5_cb` into `foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns`. -/
theorem sfV2AccelCbEnv_has_native_bin5_cb (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase)
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    {S_s3 : Spec [i64, i64, i64] [i32]} {S_pi : Spec [i64, i64, i64, i64] [i32]}
    {S_fp : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_clr : Spec [i64] []} {S_td : Spec [i64] []}
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    {S_dec : Spec [i64, i64] [i32]} {S_app S_mkC : Spec [i64, i64, i64] [i64]}
    (hS3M : SpecMono S_s3) (hPiM : SpecMono S_pi) (hFpM : SpecMono S_fp)
    (hClM : SpecMono S_clr) (hTdM : SpecMono S_td)
    (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq)
    (hDeM : SpecMono S_dec) (hApM : SpecMono S_app) (hMcM : SpecMono S_mkC)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySpec)
    (hNe : Γbase.Has "lk_name_eq" lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" S_s3)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" S_pi)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath" S_fp)
    (hClr : Γbase.Has "lk_tc_state_clear_caches" S_clr)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" S_td)
    (hChk : Γbase.Has "lk_tc_check" S_chk)
    (hDeq : Γbase.Has "lk_tc_is_def_eq" S_deq)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" S_dec)
    (hApp : Γbase.Has "lk_expr_mk_app" S_app) (hMc : Γbase.Has "lk_expr_mk_const" S_mkC)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr" lkDecMkNatLitSpec) :
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec lkDecMkNatLitSpec S_app
    let S_aw := lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec S_clr)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec S_td S_chk S_deq S_dec
    let S_tf5 := lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro)
    let S_ba5 := lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
    let S_rec5 := lkSfV2Nb5RecognizeSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
      lkRoCtorGetSpec lkNameEqSpec S_tf5 S_ba5 lkRoNatToU64Spec lkRoSizedBytesLenSpec
    let S_cp5 := lkSfV2Nb5CheckProofSpec lkRoCtorGetSpec lkIncSpec S_mkC S_bn S_app S_dec S_ver
    let S_rb5 := lkSfV2Nb5RunBinSpec ro Ψ lkSfNbAllocCopyBufRealSpec S_aw c0MheapFreeSpec
      lkNatFromU64Spec lkDecMkNatLitSpec
    (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_native_bin5_cb"
      (lkSfV2NativeBin5CbSpec S_rec5 S_ba5 S_s3 S_pi S_cp5 S_rb5) := by
  obtain ⟨hStr4, hFs4, _, hBn, _, _, hAc, hAw, _⟩ := sfV2CbNbHelperEnv_has_all ro Ψ Γbase hxb
    hDeM cbl_natU64_mono lkDecMkNatLitSpec_mono hApM hIp hTg hGt hGd hEn hNu hSl hSc hMal hFree
    hNat hInc hDec hApp hMkLit
  let preH := lkSfV2NbHelper_fns
  let preSync := preH ++ [lk_sf_v2_sync_ctx_env]
  let preMV := preSync ++ lkSfV2ModeVSrc_fns
  let p0 := preMV ++ [lk_sf_v2_nb_verify_exp_ty]
  let p3 := p0 ++ [lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates, lk_sf_v2_native_bin_cb]
  let p4 := p3 ++ [lk_sf_v2_is_ba_mk_name]
  let p5 := p4 ++ [lk_sf_v2_nb5_table_find]
  let p6 := p5 ++ [lk_sf_v2_nb5_recognize]
  let p7 := p6 ++ [lk_sf_v2_nb5_check_proof]
  let p8 := p7 ++ [lk_sf_v2_nb5_run_bin]
  have hLiftH : ∀ {post : List Fn} {g as bs} {S : Spec as bs},
      (sfV2CbNbHelperEnv ro Ψ Γbase).Has g S → g ∉ post.map Fn.name →
      (foldFnEnv ro Ψ Γbase (preH ++ post)).Has g S := fun hg hnin => cbl_lift_prefix hxb hg hnin
  have hSync : (foldFnEnv ro Ψ Γbase preSync).Has "lk_sf_v2_sync_ctx_env"
      (lkSfSyncCtxEnvSpec S_clr) :=
    foldFnEnv_has_of_wpRoInd_split (pre := preH) (post := []) hxb (by decide)
      (fun xs m Q hs => func_wp_to_wpRoInd (lk_sf_v2_sync_ctx_env_wp _ hClM
        (cbl_lift_base hxb hClr (by decide)) xs m Q _ hs)) (fun _ _ _ _ _ h => h)
  have hVerM := lkSfV2NbVerifyExpTySpec_mono hFpM (lkSfSyncCtxEnvSpec_mono hClM)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 cbl_tcInit_mono hTdM hCkM hDqM hDeM
  have hVer : (foldFnEnv ro Ψ Γbase p0).Has "lk_sf_v2_nb_verify_exp_ty" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := preMV) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb_verify_exp_ty_wp ro _ Ψ hFpM (lkSfSyncCtxEnvSpec_mono hClM)
        c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 cbl_tcInit_mono hTdM hCkM hDqM hDeM
        (cbl_lift_base hxb hFp (by decide)) (cbl_lift_prefix hxb hSync (by decide))
        (cbl_lift_base hxb hMal (by decide)) (cbl_lift_base hxb hFree (by decide))
        (cbl_lift_base hxb hInit (by decide)) (cbl_lift_base hxb hTd (by decide))
        (cbl_lift_base hxb hNil (by decide)) (cbl_lift_base hxb hChk (by decide))
        (cbl_lift_base hxb hDeq (by decide)) (cbl_lift_base hxb hDec (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hBnM := cbl_mkAppBn_mono cbl_inc_mono lkDecMkNatLitSpec_mono hApM
  have hBa5 : (foldFnEnv ro Ψ Γbase p4).Has "lk_sf_v2_is_ba_mk_name" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p3) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_is_ba_mk_name_wp ro _ Ψ cbl_roIsPtr_mono cbl_roObjTag_mono
        cbl_roCtorGet_mono (cbl_lift_base hxb hIp (by decide)) (cbl_lift_base hxb hTg (by decide))
        (cbl_lift_base hxb hGt (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hTf5 : (foldFnEnv ro Ψ Γbase p5).Has "lk_sf_v2_nb5_table_find" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p4) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_table_find_wp ro _ Ψ (lkSfNbFindSegStartSpec_mono ro)
        (lkSfNbStrEqSliceRealSpec_mono ro)
        (by
          have heq : p4 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name]) := by
            simp [p4, p3, p0, preMV, preSync, List.append_assoc]
          rw [heq]; exact hLiftH hFs4 (by decide))
        (by
          have heq : p4 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name]) := by
            simp [p4, p3, p0, preMV, preSync, List.append_assoc]
          rw [heq]; exact hLiftH hStr4 (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hBa5M := lkSfV2IsBaMkNameSpec_mono ro cbl_roIsPtr_mono cbl_roObjTag_mono cbl_roCtorGet_mono
  have hTf5M := lkSfV2Nb5TableFindSpec_mono ro (lkSfNbFindSegStartSpec_mono ro)
    (lkSfNbStrEqSliceRealSpec_mono ro)
  have hRec5 : (foldFnEnv ro Ψ Γbase p6).Has "lk_sf_v2_nb5_recognize" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p5) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_recognize_wp ro _ Ψ cbl_roIsPtr_mono cbl_roObjTag_mono
        cbl_roExprGnd_mono cbl_roCtorGet_mono cbl_nameEq_mono hTf5M hBa5M cbl_roNatU64_mono
        cbl_roSbLen_mono (cbl_lift_base hxb hIp (by decide)) (cbl_lift_base hxb hTg (by decide))
        (cbl_lift_base hxb hGd (by decide)) (cbl_lift_base hxb hGt (by decide))
        (cbl_lift_base hxb hNe (by decide)) hTf5 (cbl_lift_prefix hxb hBa5 (by decide))
        (cbl_lift_base hxb hNu (by decide)) (cbl_lift_base hxb hSl (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hCp5 : (foldFnEnv ro Ψ Γbase p7).Has "lk_sf_v2_nb5_check_proof" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p6) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_check_proof_wp ro _ Ψ cbl_roCtorGet_mono cbl_inc_mono
        hMcM hBnM hApM hDeM hVerM (cbl_lift_base hxb hGt (by decide))
        (cbl_lift_base hxb hInc (by decide)) (cbl_lift_base hxb hNil (by decide))
        (cbl_lift_base hxb hMc (by decide))
        (by
          have heq : p6 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
               lk_sf_v2_nb5_recognize]) := by
            simp [p6, p5, p4, p3, p0, preMV, preSync, List.append_assoc]
          rw [heq]; exact hLiftH hBn (by decide))
        (cbl_lift_base hxb hApp (by decide)) (cbl_lift_base hxb hDec (by decide))
        (by
          have heq : p6 = p0 ++ [lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
              lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
              lk_sf_v2_nb5_recognize] := by simp [p6, p5, p4, p3, List.append_assoc]
          rw [heq]; exact cbl_lift_prefix hxb hVer (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hRb5 : (foldFnEnv ro Ψ Γbase p8).Has "lk_sf_v2_nb5_run_bin" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p7) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_run_bin_wp ro _ Ψ lkSfNbAllocCopyBufRealSpec_mono
        cbl_allocWork_mono c0MheapFreeSpec_mono_d2 cbl_natU64_mono lkDecMkNatLitSpec_mono
        (by
          have heq : p7 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
               lk_sf_v2_nb5_recognize, lk_sf_v2_nb5_check_proof]) := by
            simp [p7, p6, p5, p4, p3, p0, preMV, preSync, List.append_assoc]
          rw [heq]; exact hLiftH hAc (by decide))
        (by
          have heq : p7 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
               lk_sf_v2_nb5_recognize, lk_sf_v2_nb5_check_proof]) := by
            simp [p7, p6, p5, p4, p3, p0, preMV, preSync, List.append_assoc]
          rw [heq]; exact hLiftH hAw (by decide))
        (cbl_lift_base hxb hFree (by decide)) (cbl_lift_base hxb hNat (by decide))
        (cbl_lift_base hxb hMkLit (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hPreEq : lkSfV2CbPreAccel_fns = p8 ++ [lk_sf_v2_native_bin5_cb] := by
    dsimp only [lkSfV2CbPreAccel_fns, p8, p7, p6, p5, p4, p3, p0, preMV, preSync, preH]
    rw [cbl_nbCb_eq]; simp [List.append_assoc]
  rw [hPreEq]
  exact foldFnEnv_has_of_wpRoInd_split (pre := p8) (post := []) hxb (by decide)
    (fun xs m Q hs => lk_sf_v2_native_bin5_cb_wp ro _ Ψ
      (lkSfV2Nb5RecognizeSpec_mono ro cbl_roIsPtr_mono cbl_roObjTag_mono cbl_roExprGnd_mono
        cbl_roCtorGet_mono cbl_nameEq_mono hTf5M hBa5M cbl_roNatU64_mono cbl_roSbLen_mono)
      hBa5M hS3M hPiM
      (lkSfV2Nb5CheckProofSpec_mono cbl_roCtorGet_mono cbl_inc_mono hMcM hBnM hApM hDeM hVerM)
      (lkSfV2Nb5RunBinSpec_mono ro hΨM
        lkSfNbAllocCopyBufRealSpec_mono cbl_allocWork_mono
        c0MheapFreeSpec_mono_d2 cbl_natU64_mono lkDecMkNatLitSpec_mono)
      (by
        change (foldFnEnv ro Ψ Γbase (p6 ++ [lk_sf_v2_nb5_check_proof, lk_sf_v2_nb5_run_bin])).Has
          _ _
        exact cbl_lift_prefix hxb hRec5 (by decide))
      (by
        change (foldFnEnv ro Ψ Γbase (p4 ++ [lk_sf_v2_nb5_table_find, lk_sf_v2_nb5_recognize,
          lk_sf_v2_nb5_check_proof, lk_sf_v2_nb5_run_bin])).Has _ _
        exact cbl_lift_prefix hxb hBa5 (by decide))
      (cbl_lift_base hxb hS3 (by decide)) (cbl_lift_base hxb hPi (by decide))
      (cbl_lift_prefix hxb hCp5 (by decide)) hRb5 xs m Q _ hs) (fun _ _ _ _ _ h => h)

/-- Lifts unified `lk_sf_v2_accel_cb` directly into `sfV2AccelCbEnv ro Ψ Γbase` from ANY
monotone `.Has` specs for `lk_sf_v2_native_bin_cb`, `lk_sf_v2_native_bin5_cb`, and
`lk_sf_v2_mode_v_cb` on `foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns`! -/
theorem sfV2AccelCbEnv_has_accel_cb (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase)
    {S_nb4 : Spec [i64, i64, i64, i64] [i64]}
    {S_nb5 : Spec [i64, i64, i64, i64, i64] [i64]}
    {S_mv : Spec [i64, i64, i64, i64] [i64]}
    (hN4M : SpecMono S_nb4) (hN5M : SpecMono S_nb5) (hMvM : SpecMono S_mv)
    (hNb4 : (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_native_bin_cb" S_nb4)
    (hNb5 : (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_native_bin5_cb" S_nb5)
    (hMv : (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_mode_v_cb" S_mv) :
    (sfV2AccelCbEnv ro Ψ Γbase).Has "lk_sf_v2_accel_cb" (lkSfV2AccelCbSpec S_nb4 S_nb5 S_mv) := by
  unfold sfV2AccelCbEnv lkSfV2CbAll_fns
  exact foldFnEnv_has_of_wpRoInd_split (pre := lkSfV2CbPreAccel_fns) (post := []) hxb (by decide)
    (fun xs m Q hs => lk_sf_v2_accel_cb_wp ro _ Ψ hN4M hN5M hMvM hNb4 hNb5 hMv xs m Q _ hs)
    (fun _ _ _ _ _ h => h)

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkSfV2CbPreAccel_fns
#assert_std3 lkSfV2CbAll_fns
#assert_std3 sfV2CbNbHelperEnv
#assert_std3 sfV2AccelCbEnv
#assert_std3 sfV2CbNbHelperEnv_has_all
#assert_std3 sfV2AccelCbEnv_has_mode_v_cb
#assert_std3 sfV2AccelCbEnv_has_native_bin_cb
#assert_std3 sfV2AccelCbEnv_has_native_bin5_cb
#assert_std3 sfV2AccelCbEnv_has_accel_cb

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbLifts
