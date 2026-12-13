/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainHints
import LeanQbe.T.Native.Std3Guard

/-! # Arch-Free Dual-Arch FiatCrypto Realization & DOIT Suite Combinators (`NativeCommon`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.NativeCommon

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit

public def emitLiveDebugAsm (I : Isa) (lt : LegalTarget) (fns : List Fn)
    (render : List Fn → List I.Directive → List I.Hints → Except String String) :
    Except String String := do
  let hs := fns.map (Fn.computeHints I lt)
  render fns (← compile I lt fns hs) hs

public section

syntax "fe44_limbs_exports!" : term
syntax "fe51_limbs_exports!" : term
syntax "fe52_limbs_exports!" : term
syntax "fe64_limbs_exports!" : term
syntax "p256as_limbs_exports!" : term
syntax "p256ecc_entry_exports!" : term
syntax "p384c448_limbs_exports!" : term

syntax "fiat_arch_bytesem!" ident ident term:arg term:arg : command
syntax "fiat_doit_audit!" ident ident ident ident ident ident ident ident ident ident
    term:arg term:arg term:arg num term:arg term:arg term:arg term:arg : command
syntax "fiat_ecc_doit_audit!" ident ident ident ident ident ident ident ident ident ident ident
    ident term:arg num term:arg term:arg term:arg term:arg term:arg : command
syntax "fiat_fe5_suite!" ident ident ident ident ident ident ident ident ident ident ident ident
    num term:arg term:arg term:arg term:arg ident ident ident term:arg term:arg term:arg term:arg
    term:arg term:arg str str str str str term:arg term:arg term:arg term:arg term:arg term:arg
    term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg : command
syntax "fiat_fe51_suite!" ident ident ident ident ident ident ident ident ident ident ident ident
    ident ident ident term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg
    term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg
    term:arg term:arg term:arg term:arg term:arg term:arg term:arg : command
syntax "fiat_fe4_suite!" ident ident ident ident ident ident ident ident num term:arg term:arg
    term:arg ident ident ident term:arg term:arg term:arg term:arg term:arg term:arg str str str str
    term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg
    term:arg term:arg : command
syntax "fiat_p256as_suite!" ident ident ident ident ident ident ident ident term:arg term:arg
    term:arg ident ident ident term:arg term:arg term:arg term:arg term:arg term:arg term:arg
    term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg
    term:arg term:arg term:arg term:arg : command
syntax "fiat_p384c448_suite!" ident ident ident ident ident ident ident ident ident ident ident
    ident term:arg term:arg term:arg ident ident ident term:arg term:arg term:arg term:arg term:arg
    term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg
    term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg : command
syntax "fiat_p256ecc_suite!" ident ident term:arg term:arg term:arg ident ident ident term:arg
    term:arg term:arg term:arg term:arg term:arg term:arg term:arg term:arg : command
syntax "fiat_let_all!" "[" term,+ "]" : term
syntax "fiat_assert_std3_suite!" "[" term,+ "]" : command

end

public meta section

macro_rules
  | `(fe44_limbs_exports!) =>
    `(["fe44_mul_limbs", "fe44_sqr_limbs", "fe44_add_limbs", "fe44_sub_limbs", "fe44_carry_limbs"])
  | `(fe51_limbs_exports!) =>
    `(["fe51_mul_limbs", "fe51_sqr_limbs", "fe51_add_limbs", "fe51_sub_limbs", "fe51_carry_limbs"])
  | `(fe52_limbs_exports!) =>
    `(["fe52_mul_limbs", "fe52_sqr_limbs", "fe52_add_limbs", "fe52_sub_limbs", "fe52_carry_limbs"])
  | `(fe64_limbs_exports!) =>
    `(["fe64_mul_limbs", "fe64_sqr_limbs", "fe64_add_limbs", "fe64_sub_limbs"])
  | `(p256as_limbs_exports!) =>
    `(["p256_add_limbs", "p256_sub_limbs", "p256_opp_limbs", "p256_selectznz_limbs"])
  | `(p256ecc_entry_exports!) => `(["p256_scalarmult_bytes"])
  | `(p384c448_limbs_exports!) =>
    `(["p384_mul_limbs", "p384_add_limbs", "p384_sub_limbs",
       "c448_mul_limbs", "c448_add_limbs", "c448_sub_limbs"])
  | `(fiat_arch_bytesem! $semDef $archThm $byteSem $archVal) =>
    `(public def $semDef : LeanQbe.T.Native.NativeSem := $byteSem
      public theorem $archThm : ($semDef).arch = $archVal := by unfold $semDef; rfl)
  | `(fiat_doit_audit! $abiRaw $doitRaw $coreEq $brRaw $abiDef $doitDef $brDef
        $abiThm $doitThm $brThm $cert $_unit $coreMod $k $abiFn $doitFn $noCtlFn $isRetFn) =>
    `(private theorem $abiRaw : $abiFn ($cert).code = true := by t_kernel_rfl
      private theorem $doitRaw : $doitFn ($cert).code = true := by t_kernel_rfl
      private theorem $coreEq : LeanQbe.T.chunksFns (($cert).chunks.take $k) = ($coreMod).fns :=
        (rfl : LeanQbe.T.chunksFns (($cert).chunks.take $k) =
          (LeanQbe.T.chunksFns ($cert).chunks).take $k).trans
          ((congrArg (List.take $k) ($cert).fns_eq.symm).trans rfl)
      private theorem $brRaw :
          $noCtlFn ((LeanQbe.T.chunksCode (($cert).chunks.take $k)).filter (! $isRetFn ·)) =
            true := by t_kernel_rfl
      public noncomputable def $abiDef : Bool := $abiFn ($cert).code
      public noncomputable def $doitDef : Bool := $doitFn ($cert).code
      public noncomputable def $brDef : Bool :=
        $noCtlFn ((LeanQbe.T.chunksCode (($cert).chunks.take $k)).filter (! $isRetFn ·))
      public theorem $abiThm : $abiDef = true := $abiRaw
      public theorem $doitThm : $doitDef = true := $doitRaw
      public theorem $brThm : $brDef = true := $brRaw)
  | `(fiat_ecc_doit_audit! $abiRaw $ctRaw $doitRaw $brRaw $abiDef $ctDef $doitDef $brDef
        $abiThm $ctThm $doitThm $brThm $cert $k $abiFn $ctFn $doitFn $noCtlFn $isRetFn) =>
    `(private theorem $abiRaw : $abiFn ($cert).code = true := by t_kernel_rfl
      private theorem $ctRaw : $ctFn ($cert).code = true := by t_kernel_rfl
      private theorem $doitRaw : $doitFn ($cert).code = true := by t_kernel_rfl
      private theorem $brRaw :
          $noCtlFn ((LeanQbe.T.chunksCode (($cert).chunks.take $k)).filter (! $isRetFn ·)) =
            true := by t_kernel_rfl
      public noncomputable def $abiDef : Bool := $abiFn ($cert).code
      public noncomputable def $ctDef : Bool := $ctFn ($cert).code
      public noncomputable def $doitDef : Bool := $doitFn ($cert).code
      public noncomputable def $brDef : Bool :=
        $noCtlFn ((LeanQbe.T.chunksCode (($cert).chunks.take $k)).filter (! $isRetFn ·))
      public theorem $abiThm : $abiDef = true := $abiRaw
      public theorem $ctThm : $ctDef = true := $ctRaw
      public theorem $doitThm : $doitDef = true := $doitRaw
      public theorem $brThm : $brDef = true := $brRaw)
  | `(fiat_fe5_suite! $mS $sS $aS $bS $cS $mC $sC $mE $sE $aE $bE $cE
        $nB $u $img $sem $real $lift $expT $imgT $bAbi $uAbi $bDom $uDom $bSz $uSz
        $mF $sF $aF $bF $cF $mP $sP $aP $bP $cP $mK $sK $aK $bK $cK $mPr $sPr $aPr $bPr $cPr) =>
    `(fiat_proc_spec! $mS $img $sem $bDom $mF $bAbi $mP $lift $mK
      fiat_proc_spec! $sS $img $sem $uDom $sF $uAbi $sP $lift $sK
      fiat_proc_spec! $aS $img $sem $bDom $aF $bAbi $aP $lift $aK
      fiat_proc_spec! $bS $img $sem $bDom $bF $bAbi $bP $lift $bK
      fiat_proc_spec! $cS $img $sem $uDom $cF $uAbi $cP $lift $cK
      fiat_proc_consistent_bin! $mC $u $mF $bAbi $bDom $real $expT $mPr $bSz
      fiat_proc_consistent_unary! $sC $u $sF $uAbi $uDom $real $expT $sPr $uSz
      fiat_proc_exists_bin! $mE $nB $img $sem $mF $bAbi $mPr $mP $real $expT $imgT $bSz
      fiat_proc_exists_unary! $sE $nB $img $sem $sF $uAbi $sPr $sP $real $expT $imgT $uSz
      fiat_proc_exists_bin! $aE $nB $img $sem $aF $bAbi $aPr $aP $real $expT $imgT $bSz
      fiat_proc_exists_bin! $bE $nB $img $sem $bF $bAbi $bPr $bP $real $expT $imgT $bSz
      fiat_proc_exists_unary! $cE $nB $img $sem $cF $uAbi $cPr $cP $real $expT $imgT $uSz)
  | `(fiat_fe51_suite! $mS $sS $aS $bS $cS $mC $sC $aC $bC $cC $mE $sE $aE $bE $cE
        $u $img $sem $real $bAbi $uAbi $bDom $uDom $bSz $uSz
        $mP $sP $aP $bP $cP $mK $sK $aK $bK $cK $mPr $sPr $aPr $bPr $cPr) =>
    `(fiat_proc_spec! $mS $img $sem $bDom "fe51_mul_limbs" $bAbi $mP (($real).lift) $mK
      fiat_proc_spec! $sS $img $sem $uDom "fe51_sqr_limbs" $uAbi $sP (($real).lift) $sK
      fiat_proc_spec! $aS $img $sem $bDom "fe51_add_limbs" $bAbi $aP (($real).lift) $aK
      fiat_proc_spec! $bS $img $sem $bDom "fe51_sub_limbs" $bAbi $bP (($real).lift) $bK
      fiat_proc_spec! $cS $img $sem $uDom "fe51_carry_limbs" $uAbi $cP (($real).lift) $cK
      public theorem $mC (a b : Nat) :
          ¬ LeanQbe.T.Native.QbeCallSpec $u "fe51_mul_limbs" $bAbi $bDom (fun _ _ => False) :=
        ($real).consistent (P := $mPr) (by decide) ($bSz a b)
      public theorem $sC (a : Nat) :
          ¬ LeanQbe.T.Native.QbeCallSpec $u "fe51_sqr_limbs" $uAbi $uDom (fun _ _ => False) :=
        ($real).consistent (P := $sPr) (by decide) ($uSz a)
      public theorem $aC (a b : Nat) :
          ¬ LeanQbe.T.Native.QbeCallSpec $u "fe51_add_limbs" $bAbi $bDom (fun _ _ => False) :=
        ($real).consistent (P := $aPr) (by decide) ($bSz a b)
      public theorem $bC (a b : Nat) :
          ¬ LeanQbe.T.Native.QbeCallSpec $u "fe51_sub_limbs" $bAbi $bDom (fun _ _ => False) :=
        ($real).consistent (P := $bPr) (by decide) ($bSz a b)
      public theorem $cC (a : Nat) :
          ¬ LeanQbe.T.Native.QbeCallSpec $u "fe51_carry_limbs" $uAbi $uDom (fun _ _ => False) :=
        ($real).consistent (P := $cPr) (by decide) ($uSz a)
      public theorem $mE (a b : Nat) :
          let ins := LeanQbe.T.Native.sizedInputs
            #[LeanQbe.T.Native.SizedBytes.ofNat 40 a, LeanQbe.T.Native.SizedBytes.ofNat 40 b]
          ∃ obs, ($img).Returns $sem "fe51_mul_limbs" $bAbi ins obs ∧
            ($mPr).Returns ins obs ∧ $mP ins obs :=
        ($real).exists_returns (P := $mPr) (by decide) ($bSz a b)
      public theorem $sE (a : Nat) :
          let ins := LeanQbe.T.Native.sizedInputs #[LeanQbe.T.Native.SizedBytes.ofNat 40 a]
          ∃ obs, ($img).Returns $sem "fe51_sqr_limbs" $uAbi ins obs ∧
            ($sPr).Returns ins obs ∧ $sP ins obs :=
        ($real).exists_returns (P := $sPr) (by decide) ($uSz a)
      public theorem $aE (a b : Nat) :
          let ins := LeanQbe.T.Native.sizedInputs
            #[LeanQbe.T.Native.SizedBytes.ofNat 40 a, LeanQbe.T.Native.SizedBytes.ofNat 40 b]
          ∃ obs, ($img).Returns $sem "fe51_add_limbs" $bAbi ins obs ∧
            ($aPr).Returns ins obs ∧ $aP ins obs :=
        ($real).exists_returns (P := $aPr) (by decide) ($bSz a b)
      public theorem $bE (a b : Nat) :
          let ins := LeanQbe.T.Native.sizedInputs
            #[LeanQbe.T.Native.SizedBytes.ofNat 40 a, LeanQbe.T.Native.SizedBytes.ofNat 40 b]
          ∃ obs, ($img).Returns $sem "fe51_sub_limbs" $bAbi ins obs ∧
            ($bPr).Returns ins obs ∧ $bP ins obs :=
        ($real).exists_returns (P := $bPr) (by decide) ($bSz a b)
      public theorem $cE (a : Nat) :
          let ins := LeanQbe.T.Native.sizedInputs #[LeanQbe.T.Native.SizedBytes.ofNat 40 a]
          ∃ obs, ($img).Returns $sem "fe51_carry_limbs" $uAbi ins obs ∧
            ($cPr).Returns ins obs ∧ $cP ins obs :=
        ($real).exists_returns (P := $cPr) (by decide) ($uSz a))
  | `(fiat_fe4_suite! $mS $sS $aS $bS $mE $sE $aE $bE $nB $img $sem $real $lift $expT $imgT
        $bAbi $uAbi $bDom $uDom $bSz $uSz $mF $sF $aF $bF $mP $sP $aP $bP $mK $sK $aK $bK
        $mPr $sPr $aPr $bPr) =>
    `(fiat_proc_spec! $mS $img $sem $bDom $mF $bAbi $mP $lift $mK
      fiat_proc_spec! $sS $img $sem $uDom $sF $uAbi $sP $lift $sK
      fiat_proc_spec! $aS $img $sem $bDom $aF $bAbi $aP $lift $aK
      fiat_proc_spec! $bS $img $sem $bDom $bF $bAbi $bP $lift $bK
      fiat_proc_exists_bin! $mE $nB $img $sem $mF $bAbi $mPr $mP $real $expT $imgT $bSz
      fiat_proc_exists_unary! $sE $nB $img $sem $sF $uAbi $sPr $sP $real $expT $imgT $uSz
      fiat_proc_exists_bin! $aE $nB $img $sem $aF $bAbi $aPr $aP $real $expT $imgT $bSz
      fiat_proc_exists_bin! $bE $nB $img $sem $bF $bAbi $bPr $bP $real $expT $imgT $bSz)
  | `(fiat_p256as_suite! $aS $bS $oS $zS $aE $bE $oE $zE $img $sem $real $lift $expT $imgT
        $bAbi $uAbi $zAbi $bDom $uDom $zDom $bSz $uSz $zSz $aP $bP $oP $zP $aK $bK $oK $zK
        $aPr $bPr $oPr $zPr) =>
    `(fiat_proc_spec! $aS $img $sem $bDom "p256_add_limbs" $bAbi $aP $lift $aK
      fiat_proc_spec! $bS $img $sem $bDom "p256_sub_limbs" $bAbi $bP $lift $bK
      fiat_proc_spec! $oS $img $sem $uDom "p256_opp_limbs" $uAbi $oP $lift $oK
      fiat_proc_spec! $zS $img $sem $zDom "p256_selectznz_limbs" $zAbi $zP $lift $zK
      fiat_proc_exists_bin! $aE 32 $img $sem "p256_add_limbs" $bAbi $aPr $aP $real $expT $imgT $bSz
      fiat_proc_exists_bin! $bE 32 $img $sem "p256_sub_limbs" $bAbi $bPr $bP $real $expT $imgT $bSz
      fiat_proc_exists_unary! $oE 32 $img $sem "p256_opp_limbs" $uAbi $oPr $oP $real $expT $imgT
        $uSz
      fiat_proc_exists_tern! $zE 32 $img $sem "p256_selectznz_limbs" $zAbi $zPr $zP $real $expT
        $imgT $zSz)
  | `(fiat_p384c448_suite! $pmS $paS $pbS $cmS $caS $cbS $pmE $paE $pbE $cmE $caE $cbE
        $img $sem $real $lift $expT $imgT $pAbi $pDom $pSz $cAbi $cDom $cSz
        $pmP $paP $pbP $cmP $caP $cbP $pmK $paK $pbK $cmK $caK $cbK
        $pmPr $paPr $pbPr $cmPr $caPr $cbPr) =>
    `(fiat_proc_spec! $pmS $img $sem $pDom "p384_mul_limbs" $pAbi $pmP $lift $pmK
      fiat_proc_spec! $paS $img $sem $pDom "p384_add_limbs" $pAbi $paP $lift $paK
      fiat_proc_spec! $pbS $img $sem $pDom "p384_sub_limbs" $pAbi $pbP $lift $pbK
      fiat_proc_spec! $cmS $img $sem $cDom "c448_mul_limbs" $cAbi $cmP $lift $cmK
      fiat_proc_spec! $caS $img $sem $cDom "c448_add_limbs" $cAbi $caP $lift $caK
      fiat_proc_spec! $cbS $img $sem $cDom "c448_sub_limbs" $cAbi $cbP $lift $cbK
      fiat_proc_exists_bin! $pmE 48 $img $sem "p384_mul_limbs" $pAbi $pmPr $pmP $real $expT $imgT
        $pSz
      fiat_proc_exists_bin! $paE 48 $img $sem "p384_add_limbs" $pAbi $paPr $paP $real $expT $imgT
        $pSz
      fiat_proc_exists_bin! $pbE 48 $img $sem "p384_sub_limbs" $pAbi $pbPr $pbP $real $expT $imgT
        $pSz
      fiat_proc_exists_bin! $cmE 64 $img $sem "c448_mul_limbs" $cAbi $cmPr $cmP $real $expT $imgT
        $cSz
      fiat_proc_exists_bin! $caE 64 $img $sem "c448_add_limbs" $cAbi $caPr $caP $real $expT $imgT
        $cSz
      fiat_proc_exists_bin! $cbE 64 $img $sem "c448_sub_limbs" $cAbi $cbPr $cbP $real $expT $imgT
        $cSz)
  | `(fiat_p256ecc_suite! $specT $exT $img $sem $real $lift $expT $imgT
        $dom $abi $post $callSpec $proc $prime $leFn $mulBytesFn $exHelper) =>
    `(fiat_proc_spec! $specT $img $sem $dom "p256_scalarmult_bytes" $abi $post $lift $callSpec
      public theorem $exT (s pt : List UInt8) (hs : s.length = 32) (hpt : pt.length = 64)
          (hx : $leFn (pt.take 32) < $prime) (hy : $leFn (pt.drop 32) < $prime) :
          ∃ obs, ($img).Returns $sem "p256_scalarmult_bytes" $abi #[s, pt] obs ∧
            ($proc).Returns #[s, pt] obs ∧ obs.rc = 1#64 ∧ obs.outs = #[$mulBytesFn s pt] := by
        have h := $exHelper $real (by rw [$expT:term]; decide) s pt hs hpt hx hy
        rwa [$imgT:term] at h)
  | `(fiat_let_all! [$t:term]) => `(let _ := $t; ())
  | `(fiat_let_all! [$t:term, $ts:term,*]) => `(let _ := $t; fiat_let_all! [$ts,*])
  | `(fiat_assert_std3_suite! [$ts:term,*]) =>
    `(set_option linter.all false in
      private noncomputable def _std3Suite : Unit := fiat_let_all! [$ts,*]
      #assert_std3 _std3Suite)

end

end LeanQbe.T.Examples.FiatCrypto.NativeCommon
