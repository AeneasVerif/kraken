/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
import LeanQbe.T.Examples.NumOpt.Interval.Iv64
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.IvLn
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.IvExpNeg
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Dedup
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Ebic
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.BoltzmannPips
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Entry
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics

/-!
# `NumOpt.Proofs.Spectral.RashomonUq`: Closed `ModuleOk` for `bwenRashomonUqMod` (`<= std3`)

Assembles all `24` C0 function WP proofs (`18` `iv64.h` + `6` `bwen_rashomon_uq_checker.h`)
into the closed module soundness theorem
`bwenRuqModule_ok : ModuleOk bwenRuqEnv bwenRashomonUqMod`
with `0` `sorry`, `0` `maxHeartbeats` overrides, and `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq

open LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Src.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.IvLn
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.IvExpNeg
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Dedup
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Ebic
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.BoltzmannPips
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Entry

/-- Segment certificate for all `6` functions of `bwen_rashomon_uq_checker.h`. -/
public theorem ruqCert : SegCert iv64Specs ruqFns ruqSpecs := by
  intro Γ hIv hSat
  has_spec hAddLo : "f64_add_lo", f64AddLoSpec from hIv in iv64Specs
  has_spec hAddHi : "f64_add_hi", f64AddHiSpec from hIv in iv64Specs
  has_spec hSubLo : "f64_sub_lo", f64SubLoSpec from hIv in iv64Specs
  has_spec hSubHi : "f64_sub_hi", f64SubHiSpec from hIv in iv64Specs
  has_spec hMulLo : "f64_mul_lo", f64MulLoSpec from hIv in iv64Specs
  has_spec hMulHi : "f64_mul_hi", f64MulHiSpec from hIv in iv64Specs
  has_spec hDivLo : "f64_div_lo", f64DivLoSpec from hIv in iv64Specs
  has_spec hDivHi : "f64_div_hi", f64DivHiSpec from hIv in iv64Specs
  has_spec hIvLn : "iv_ln_f64", ivLnF64Spec from hSat in ruqSpecs
  has_spec hIvExp : "iv_exp_neg_f64", ivExpNegF64Spec from hSat in ruqSpecs
  has_spec hDedup : "ruq_check_dedup", ruqCheckDedupSpec from hSat in ruqSpecs
  has_spec hEbic : "ruq_check_ebic", ruqCheckEbicSpec from hSat in ruqSpecs
  has_spec hBp : "ruq_check_boltzmann_pips", ruqCheckBoltzmannPipsSpec from hSat in ruqSpecs
  exact
    ⟨SpecEntry.Impl.of (iv_ln_f64_wp Γ hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hDivLo hDivHi),
     SpecEntry.Impl.of (iv_exp_neg_f64_wp Γ hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi
       hDivLo hDivHi),
     SpecEntry.Impl.of (ruq_check_dedup_wp Γ),
     SpecEntry.Impl.of (ruq_check_ebic_wp Γ hIvLn hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi),
     SpecEntry.Impl.of (ruq_check_boltzmann_pips_wp Γ hIvLn hIvExp hAddLo hAddHi hSubLo hSubHi
       hMulLo hMulHi hDivLo hDivHi),
     SpecEntry.Impl.of (bwen_ruq_check_bytes_wp Γ hDedup hEbic hBp),
     trivial⟩

/-- Complete `24`-function `TableImpl` for `Src.Spectral.RashomonUq.bwenRashomonUqMod`. -/
public theorem bwenRuqTableImpl (Γ : Env) (hSat : Γ.Sat bwenRuqSpecs) :
    TableImpl Γ bwenRashomonUqMod.fns bwenRuqSpecs := by
  have h1 := iv64Cert Γ (Env.Sat.nil Γ) hSat.left
  have h2 := ruqCert Γ hSat.left hSat.right
  rw [bwenRuqFns_eq]
  exact TableImpl.append_sigs h1 iv64Specs_sigs h2

/-- Closed module soundness for `bwenRashomonUqMod` (`24` functions, `<= std3`, `0` sorry). -/
public theorem bwenRuqModule_ok : ModuleOk bwenRuqEnv bwenRashomonUqMod :=
  ModuleOk.ofCanonicalTrie bwenRuqMod_checkAcyclicTrie bwenRuqMod_allWf
    bwenRuqSpecs_names bwenRuqTableImpl

#assert_std3 bwenRuqTableImpl
#assert_std3 bwenRuqModule_ok

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq
