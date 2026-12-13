/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable

/-!
# Arch-Free Native Realization Combinators (`LeanQbe.T.Examples.Native.NativeRealizationCommon`)

Zero-ISA (`0` `Amd64`, `0` `Arm64`, `0` `Kraken.{X64,AArch64}` imports, `<= std3`) shared
`Realization` lifting theorems and suite declaration macros for dual-arch
`{Amd64,Arm64}/Examples/Native*` realization modules.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.NativeRealizationCommon

open LeanQbe.T LeanQbe.T.Native

/-- Lift a `NativeProc`'s `QbeCallSpec` through any arch `Realization` via `exported` reflection. -/
public theorem spec_of_exported {sem : NativeSem} (P : NativeProc) (R : Realization sem P.unit)
    (hexp : exported P.fn R.exports = true := by rfl) :
    R.image.Spec sem P.dom P.fn P.abi P.post :=
  R.lift (mem_of_exported hexp) P.spec

/-- Lift non-vacuity (`consistent`) for `P` through any arch `Realization`. -/
public theorem consistent_of_exported {sem : NativeSem} (P : NativeProc)
    (R : Realization sem P.unit) {ins : NativeInputs} (hdom : P.dom ins = true)
    (hexp : exported P.fn R.exports = true := by rfl) :
    ¬ QbeCallSpec P.unit P.fn P.abi P.dom (fun _ _ => False) :=
  R.consistent (P := P) (mem_of_exported hexp) hdom

/-- Lift totality (`exists_returns`) for `P` through any arch `Realization`. -/
public theorem exists_returns_of_exported {sem : NativeSem} (P : NativeProc)
    (R : Realization sem P.unit) {ins : NativeInputs} (hdom : P.dom ins = true)
    (hexp : exported P.fn R.exports = true := by rfl) :
    ∃ obs, R.image.Returns sem P.fn P.abi ins obs ∧ P.Returns ins obs ∧ P.post ins obs :=
  R.exists_returns (P := P) (mem_of_exported hexp) hdom

/-- Lift an exact arch-free `QbeCallSpec` characterizing `obs₀` on `ins₀` directly into an
operational `img.Returns sem fn abi ins₀ obs₀` witness via `CodeImage.exists_returns_of_spec`,
using `himg : R.image = img` and `hfn : fn ∈ R.exports` so large `CodeImage` `Nat` literals are
never unfolded during unification. -/
public theorem returns_of_exact_callSpec {sem : NativeSem} {U : QbeUnit} {img : CodeImage}
    (R : Realization sem U) (himg : R.image = img) {fn : Sym} {abi : NativeAbi} {dom : NativeDom}
    {ins₀ : NativeInputs} {obs₀ : NativeObs}
    (hfn : fn ∈ R.exports) (hdom : dom ins₀ = true)
    (hcs : QbeCallSpec U fn abi dom (fun ins obs => ins = ins₀ → obs = obs₀)) :
    img.Returns sem fn abi ins₀ obs₀ := by
  obtain ⟨obs, hret, heq⟩ := CodeImage.exists_returns_of_spec (R.lift hfn hcs) hdom
  rw [himg] at hret
  exact heq rfl ▸ hret

public section

syntax "native_u64_2_suite!" ident ident ident ident ident
    term:arg term:arg term:arg term:arg str term:arg term:arg term:arg term:arg : command

syntax "native_sized_bin_suite!" ident ident ident num
    term:arg term:arg term:arg term:arg str term:arg term:arg term:arg term:arg term:arg : command

syntax "native_minirust_demo_suite!" ident ident ident ident ident ident ident ident ident ident
    ident ident term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg
    term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg
    term:arg : command

end

public meta section

macro_rules
  | `(native_u64_2_suite! $specT $consT $exT $a $b
        $unit $img $sem $real $fn $dom $abi $post $proc) =>
    `(public theorem $specT ($a $b : UInt64) :
          ($img).Spec $sem ($dom $a $b) $fn ($abi $a $b) ($post $a $b) :=
        LeanQbe.T.Examples.Native.NativeRealizationCommon.spec_of_exported ($proc $a $b) $real
      public theorem $consT ($a $b : UInt64) :
          ¬ LeanQbe.T.Native.QbeCallSpec $unit $fn ($abi $a $b) ($dom $a $b) (fun _ _ => False) :=
        LeanQbe.T.Examples.Native.NativeRealizationCommon.consistent_of_exported
          ($proc $a $b) $real (ins := #[]) rfl
      public theorem $exT ($a $b : UInt64) :
          ∃ obs, ($img).Returns $sem $fn ($abi $a $b) #[] obs ∧
            ($proc $a $b).Returns #[] obs ∧ $post $a $b #[] obs :=
        LeanQbe.T.Examples.Native.NativeRealizationCommon.exists_returns_of_exported
          ($proc $a $b) $real rfl)
  | `(native_sized_bin_suite! $specT $consT $exT $nB
        $unit $img $sem $real $fn $dom $abi $post $proc $domSz) =>
    `(public theorem $specT : ($img).Spec $sem $dom $fn $abi $post :=
        LeanQbe.T.Examples.Native.NativeRealizationCommon.spec_of_exported $proc $real
      public theorem $consT (a b : Nat) :
          ¬ LeanQbe.T.Native.QbeCallSpec $unit $fn $abi $dom (fun _ _ => False) :=
        LeanQbe.T.Examples.Native.NativeRealizationCommon.consistent_of_exported
          $proc $real ($domSz a b (by decide))
      public theorem $exT (a b : Nat) :
          let ins := LeanQbe.T.Native.sizedInputs
            #[LeanQbe.T.Native.SizedBytes.ofNat $nB a, LeanQbe.T.Native.SizedBytes.ofNat $nB b]
          ∃ obs, ($img).Returns $sem $fn $abi ins obs ∧
            ($proc).Returns ins obs ∧ $post ins obs :=
        LeanQbe.T.Examples.Native.NativeRealizationCommon.exists_returns_of_exported
          $proc $real ($domSz a b (by decide)))
  | `(native_minirust_demo_suite! $caS $caC $caE $saS $saC $saE $swS $swC $swE $oaS $oaC $oaE
        $unit $img $sem $real
        $caDom $caAbi $caPost $caProc
        $saDom $saAbi $saPost $saProc
        $swDom $swAbi $swPost $swProc
        $oaDom $oaAbi $oaPost $oaProc) =>
    `(public theorem $caS (a b : UInt64)
          (hnoOv : ¬ (a.toBitVec + b.toBitVec).ult a.toBitVec = true) :
          ($img).Spec $sem ($caDom a b) "mr_checked_add" ($caAbi a b) ($caPost a b) :=
        LeanQbe.T.Examples.Native.NativeRealizationCommon.spec_of_exported ($caProc a b hnoOv) $real
      public theorem $caC (a b : UInt64)
          (hnoOv : ¬ (a.toBitVec + b.toBitVec).ult a.toBitVec = true) :
          ¬ LeanQbe.T.Native.QbeCallSpec $unit "mr_checked_add" ($caAbi a b) ($caDom a b)
              (fun _ _ => False) :=
        LeanQbe.T.Examples.Native.NativeRealizationCommon.consistent_of_exported
          ($caProc a b hnoOv) $real (ins := #[]) rfl
      public theorem $caE (a b : UInt64)
          (hnoOv : ¬ (a.toBitVec + b.toBitVec).ult a.toBitVec = true) :
          ∃ obs, ($img).Returns $sem "mr_checked_add" ($caAbi a b) #[] obs ∧
            ($caProc a b hnoOv).Returns #[] obs ∧ $caPost a b #[] obs :=
        LeanQbe.T.Examples.Native.NativeRealizationCommon.exists_returns_of_exported
          ($caProc a b hnoOv) $real rfl
      public theorem $saS (wordCount : UInt64) :
          ($img).Spec $sem ($saDom wordCount) "mr_sum_array" ($saAbi wordCount) $saPost :=
        LeanQbe.T.Examples.Native.NativeRealizationCommon.spec_of_exported ($saProc wordCount) $real
      public theorem $saC (wordCount : UInt64) {ins : LeanQbe.T.Native.NativeInputs}
          (hdom : $saDom wordCount ins = true) :
          ¬ LeanQbe.T.Native.QbeCallSpec $unit "mr_sum_array" ($saAbi wordCount)
              ($saDom wordCount) (fun _ _ => False) :=
        LeanQbe.T.Examples.Native.NativeRealizationCommon.consistent_of_exported
          ($saProc wordCount) $real hdom
      public theorem $saE (wordCount : UInt64) {ins : LeanQbe.T.Native.NativeInputs}
          (hdom : $saDom wordCount ins = true) :
          ∃ obs, ($img).Returns $sem "mr_sum_array" ($saAbi wordCount) ins obs ∧
            ($saProc wordCount).Returns ins obs ∧ $saPost ins obs :=
        LeanQbe.T.Examples.Native.NativeRealizationCommon.exists_returns_of_exported
          ($saProc wordCount) $real hdom
      native_u64_2_suite! $swS $swC $swE a b
        $unit $img $sem $real "mr_mut_ref_swap" $swDom $swAbi $swPost $swProc
      public theorem $oaS (hasVal x y : UInt64) :
          ($img).Spec $sem ($oaDom hasVal x y) "mr_option_add"
            ($oaAbi hasVal x y) ($oaPost hasVal x y) :=
        LeanQbe.T.Examples.Native.NativeRealizationCommon.spec_of_exported
          ($oaProc hasVal x y) $real
      public theorem $oaC (hasVal x y : UInt64) :
          ¬ LeanQbe.T.Native.QbeCallSpec $unit "mr_option_add" ($oaAbi hasVal x y)
              ($oaDom hasVal x y) (fun _ _ => False) :=
        LeanQbe.T.Examples.Native.NativeRealizationCommon.consistent_of_exported
          ($oaProc hasVal x y) $real (ins := #[]) rfl
      public theorem $oaE (hasVal x y : UInt64) :
          ∃ obs, ($img).Returns $sem "mr_option_add" ($oaAbi hasVal x y) #[] obs ∧
            ($oaProc hasVal x y).Returns #[] obs ∧ $oaPost hasVal x y #[] obs :=
        LeanQbe.T.Examples.Native.NativeRealizationCommon.exists_returns_of_exported
          ($oaProc hasVal x y) $real rfl)

end

end LeanQbe.T.Examples.Native.NativeRealizationCommon
