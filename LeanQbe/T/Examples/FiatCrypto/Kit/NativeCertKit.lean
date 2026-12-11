/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.MainCertSegApi

/-!
# Arch-Free FiatCrypto Native Realization Scaffolding (`FiatCrypto.Kit.NativeCertKit`)

Zero-ISA helper definitions and syntax macros (`castLinkedCert`, `fiat_realization_defs!`,
`fiat_proc_spec!`, `fiat_proc_consistent_{bin,unary}!`, `fiat_proc_exists_{bin,unary,tern}!`)
shared across all 14 `{Amd64,Arm64}/Examples/FiatCrypto/Native*.lean` realization modules.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit

open LeanQbe.T LeanQbe.T.Native

/-- Transport a `LinkedCert` across `mod₁.fns = mod₂.fns` without unfolding either module,
preserving `chunks` (and hence `code`) definitionally. -/
@[expose] public noncomputable def castLinkedCert {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod₁ mod₂ : Module} {nX maxBound : Nat}
    (c : LinkedCert T L lt hcl mod₁ [] [] nX maxBound) (h : mod₁.fns = mod₂.fns) :
    LinkedCert T L lt hcl mod₂ [] [] nX maxBound :=
  { chunks := c.chunks
    linkCheck := c.linkCheck
    fns_eq := h.symm.trans c.fns_eq
    supportsAll := fun f hf => c.supportsAll f (h.symm ▸ hf)
    maxBound_le := c.maxBound_le }

public section

syntax "fiat_realization_defs!" ident ident ident ident ident
    term:arg term:arg term:arg term:arg term:arg : command

syntax "fiat_proc_spec!" ident term:arg term:arg term:arg term:arg term:arg term:arg
    term:arg term:arg : command

syntax "fiat_proc_consistent_bin!" ident term:arg term:arg term:arg term:arg
    term:arg ident term:arg term:arg : command

syntax "fiat_proc_consistent_unary!" ident term:arg term:arg term:arg term:arg
    term:arg ident term:arg term:arg : command

syntax "fiat_proc_exists_bin!" ident term:arg term:arg term:arg term:arg term:arg
    term:arg term:arg term:arg ident ident term:arg : command

syntax "fiat_proc_exists_unary!" ident term:arg term:arg term:arg term:arg term:arg
    term:arg term:arg term:arg ident ident term:arg : command

syntax "fiat_proc_exists_tern!" ident term:arg term:arg term:arg term:arg term:arg
    term:arg term:arg term:arg ident ident term:arg : command

end

public meta section

macro_rules
  | `(fiat_realization_defs! $codeImg $realLift $real $realExports $realImg
        $sem $unit $imgExpr $realRaw $exps) =>
    `(public def $codeImg : LeanQbe.T.Native.CodeImage := $imgExpr
      public theorem $realLift :
          ∀ {fn abi dom post},
            fn ∈ ($exps : List LeanQbe.T.Sym) →
            LeanQbe.T.Native.QbeCallSpec $unit fn abi dom post →
            ($codeImg).Spec $sem dom fn abi post := by
        unfold $codeImg
        exact ($realRaw).lift
      @[native_realization] public def $real : LeanQbe.T.Native.Realization $sem $unit :=
        LeanQbe.T.Native.Realization.mk $codeImg $exps $realLift
      public theorem $realExports : ($real).exports = $exps := by
        unfold $real; rfl
      public theorem $realImg : ($real).image = $codeImg := by
        unfold $real; rfl)
  | `(fiat_proc_spec! $thm $img $sem $dom $fn $abi $post $lift $callSpec) =>
    `(public theorem $thm : ($img).Spec $sem $dom $fn $abi $post :=
        $lift (by decide) $callSpec)
  | `(fiat_proc_consistent_bin! $thm $unit $fn $abi $dom $real $expThm $proc $domFn) =>
    `(public theorem $thm (a b : Nat) :
          ¬ LeanQbe.T.Native.QbeCallSpec $unit $fn $abi $dom (fun _ _ => False) :=
        ($real).consistent (P := $proc) (by rw [$expThm:term]; decide) ($domFn a b))
  | `(fiat_proc_consistent_unary! $thm $unit $fn $abi $dom $real $expThm $proc $domFn) =>
    `(public theorem $thm (a : Nat) :
          ¬ LeanQbe.T.Native.QbeCallSpec $unit $fn $abi $dom (fun _ _ => False) :=
        ($real).consistent (P := $proc) (by rw [$expThm:term]; decide) ($domFn a))
  | `(fiat_proc_exists_bin! $thm $nBytes $img $sem $fn $abi $proc $post
        $real $expThm $imgThm $domFn) =>
    `(public theorem $thm (a b : Nat) :
          let ins := LeanQbe.T.Native.sizedInputs
            #[LeanQbe.T.Native.SizedBytes.ofNat $nBytes a,
              LeanQbe.T.Native.SizedBytes.ofNat $nBytes b]
          ∃ obs, ($img).Returns $sem $fn $abi ins obs ∧
            ($proc).Returns ins obs ∧ $post ins obs := by
        have h := ($real).exists_returns (P := $proc) (by rw [$expThm:term]; decide) ($domFn a b)
        rwa [$imgThm:term] at h)
  | `(fiat_proc_exists_unary! $thm $nBytes $img $sem $fn $abi $proc $post
        $real $expThm $imgThm $domFn) =>
    `(public theorem $thm (a : Nat) :
          let ins := LeanQbe.T.Native.sizedInputs #[LeanQbe.T.Native.SizedBytes.ofNat $nBytes a]
          ∃ obs, ($img).Returns $sem $fn $abi ins obs ∧
            ($proc).Returns ins obs ∧ $post ins obs := by
        have h := ($real).exists_returns (P := $proc) (by rw [$expThm:term]; decide) ($domFn a)
        rwa [$imgThm:term] at h)
  | `(fiat_proc_exists_tern! $thm $nBytes $img $sem $fn $abi $proc $post
        $real $expThm $imgThm $domFn) =>
    `(public theorem $thm (cond a b : Nat) :
          let ins := LeanQbe.T.Native.sizedInputs
            #[LeanQbe.T.Native.SizedBytes.ofNat 8 cond,
              LeanQbe.T.Native.SizedBytes.ofNat $nBytes a,
              LeanQbe.T.Native.SizedBytes.ofNat $nBytes b]
          ∃ obs, ($img).Returns $sem $fn $abi ins obs ∧
            ($proc).Returns ins obs ∧ $post ins obs := by
        have h := ($real).exists_returns (P := $proc) (by rw [$expThm:term]; decide)
          ($domFn cond a b)
        rwa [$imgThm:term] at h)

end

end LeanQbe.T.Examples.FiatCrypto.Kit.NativeCertKit
