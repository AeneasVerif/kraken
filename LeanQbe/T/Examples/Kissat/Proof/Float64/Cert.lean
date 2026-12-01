/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Spec.Float64
import LeanQbe.T.Examples.Kissat.Proof.Float64.Shim
import LeanQbe.T.Examples.Kissat.Proofs.Float64.f64u_msb64
import LeanQbe.T.Examples.Kissat.Proofs.Float64.f64u_round_pack
import LeanQbe.T.Examples.Kissat.Proofs.Float64.f64u_add_slow
import LeanQbe.T.Examples.Kissat.Proofs.Float64.f64u_add
import LeanQbe.T.Examples.Kissat.Proofs.Float64.f64u_sub
import LeanQbe.T.Examples.Kissat.Proofs.Float64.f64u_mul
import LeanQbe.T.Examples.Kissat.Proofs.Float64.f64u_div
import LeanQbe.T.Examples.Kissat.Proofs.Float64.f64u_inv_u64
import LeanQbe.T.Examples.Kissat.Proofs.Float64.f64u_from_u64
import LeanQbe.T.Examples.Kissat.Proofs.Float64.f64u_to_u64
import LeanQbe.T.Examples.Kissat.Proofs.Float64.u64_mul128
import LeanQbe.T.Examples.Kissat.Proofs.Float64.f64u_log10_u64
import LeanQbe.T.Examples.Kissat.Proofs.Float64.kissat_nlogpown
import LeanQbe.T.Examples.Kissat.Proofs.Float64.kissat_get_watermark4
import LeanQbe.T.Examples.Kissat.Proofs.Float64.kissat_set_watermark4

/-!
# Canonical Segment Certificate for `Kissat.Src.Float64` (`Kissat.Proof.Float64.Cert`)
-/

set_option autoImplicit false

public section
namespace LeanQbe.T.Examples.Kissat.Proof.Float64
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Float64
open LeanQbe.T.Examples.Kissat.Proof.Float64.Spec

theorem cert : SegCert [] Src.Float64.fns Spec.specs := by
  intro Γ _ hrows
  have has {nm as bs sp} {n : Nat} (hn : Spec.specs[n]? = some ⟨nm, as, bs, sp, true⟩)
      (hx : sp.XFree) : Γ.Has nm sp :=
    Env.Sat.has hrows ((List.getElem?_eq_some_iff.mp hn).2 ▸ List.getElem_mem _) hx
  have hMsb := has (n := 0) rfl f64uMsb64Spec_xfree
  have hPack := has (n := 1) rfl f64uPure2Spec_xfree
  have hAddSlow := has (n := 2) rfl f64uPure2Spec_xfree
  have hMul := has (n := 5) rfl f64uPure2Spec_xfree
  have hFrom := has (n := 8) rfl f64uPure1Spec_xfree
  have hMul128 := has (n := 10) rfl u64Mul128Spec_xfree
  have hLog := has (n := 11) rfl f64uPure1Spec_xfree
  exact
    ⟨ SpecEntry.Impl.of (Proofs.Float64.f64u_msb64_wp Γ)
    , SpecEntry.Impl.of (Proofs.Float64.f64u_round_pack_wp Γ hMsb)
    , SpecEntry.Impl.of (Proofs.Float64.f64u_add_slow_wp Γ hPack)
    , SpecEntry.Impl.of (Proofs.Float64.f64u_add_wp Γ hAddSlow)
    , SpecEntry.Impl.of (Proofs.Float64.f64u_sub_wp Γ hPack)
    , SpecEntry.Impl.of (Proofs.Float64.f64u_mul_wp Γ hMsb hPack)
    , SpecEntry.Impl.of (Proofs.Float64.f64u_div_wp Γ hMsb hPack)
    , SpecEntry.Impl.of (Proofs.Float64.f64u_inv_u64_wp Γ hMsb hPack)
    , SpecEntry.Impl.of (Proofs.Float64.f64u_from_u64_wp Γ hMsb)
    , SpecEntry.Impl.of (Proofs.Float64.f64u_to_u64_wp Γ)
    , SpecEntry.Impl.of (Proofs.Float64.u64_mul128_wp Γ)
    , SpecEntry.Impl.of (Proofs.Float64.f64u_log10_u64_wp Γ hMsb hPack hMul128)
    , SpecEntry.Impl.of (Proofs.Float64.kissat_nlogpown_wp Γ hLog hMul hFrom)
    , SpecEntry.Impl.of fun a m Q X h =>
        Proofs.Float64.kissat_get_watermark4_wp Γ a m Q X (Shim.getWatermark4_legacy_le a m Q X h)
    , SpecEntry.Impl.of fun a m Q X h =>
        Proofs.Float64.kissat_set_watermark4_wp Γ a m Q X (Shim.setWatermark4_legacy_le a m Q X h)
    , trivial ⟩

end LeanQbe.T.Examples.Kissat.Proof.Float64
