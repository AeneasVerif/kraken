/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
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
import LeanQbe.T.Examples.Kissat.Proofs.Float64.f64s_add
import LeanQbe.T.Examples.Kissat.Proofs.Float64.f64u_log10_u64
import LeanQbe.T.Examples.Kissat.Proofs.Float64.kissat_nlogpown
import LeanQbe.T.Examples.Kissat.Proofs.Float64.kissat_get_watermark4
import LeanQbe.T.Examples.Kissat.Proofs.Float64.kissat_set_watermark4

/-!
# Canonical Upward-Only Certificate Hub for `Float64` (`Proofs.Float64`)

Assembles `SegCert [] Src.Float64.fns Spec.Float64.specs` from the `16` FrameCalc leaf WP proofs
in `LeanQbe.T.Examples.Kissat.Proofs.Float64.*` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Float64

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Float64

public theorem specs_sigs : Spec.Float64.specs.map SpecEntry.sig = Src.Float64.fns.map Fn.sig :=
  rfl

public theorem cert : SegCert ([] : List SpecEntry) Src.Float64.fns Spec.Float64.specs := by
  intro Γ _ hOwn
  have hMsb := Spec.Float64.has_f64u_msb64 hOwn
  have hPack := Spec.Float64.has_f64u_round_pack hOwn
  have hAddSlow := Spec.Float64.has_f64u_add_slow hOwn
  have hAdd := Spec.Float64.has_f64u_add hOwn
  have hSub := Spec.Float64.has_f64u_sub hOwn
  have hMul := Spec.Float64.has_f64u_mul hOwn
  have hFrom := Spec.Float64.has_f64u_from_u64 hOwn
  have hMul128 := Spec.Float64.has_u64_mul128 hOwn
  have hLog := Spec.Float64.has_f64u_log10_u64 hOwn
  simp only [TableImpl, Src.Float64.fns, Src.Float64.float64_fns, Spec.Float64.specs]
  exact
    ⟨ ⟨⟨rfl, rfl, rfl⟩, f64u_msb64_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_round_pack_wp Γ hMsb⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_add_slow_wp Γ hPack⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_add_wp Γ hAddSlow⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_sub_wp Γ hPack⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_mul_wp Γ hMsb hPack⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_div_wp Γ hMsb hPack⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_inv_u64_wp Γ hMsb hPack⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_from_u64_wp Γ hMsb⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_to_u64_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, u64_mul128_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64s_add_wp Γ hAdd hSub⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_log10_u64_wp Γ hMsb hPack hMul128⟩
    , ⟨⟨rfl, rfl, rfl⟩, kissat_nlogpown_wp Γ hLog hMul hFrom⟩
    , ⟨⟨rfl, rfl, rfl⟩, kissat_get_watermark4_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, kissat_set_watermark4_wp Γ⟩
    , trivial ⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Float64.fns, Spec.Float64.specs, [], specs_sigs, Spec.Float64.specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Float64
