module

public import Kraken.CTTheory

/-!
# RISC-V Re-export of Generic Omnisemantic Constant-Time Theory (`Kraken.CTTheory`)

Architecture-independent `ct.pdf` (Conoly, Erbsen, and Chlipala, PLDI 2025) constant-time theory
lives in `Kraken.CTTheory` (`namespace Kraken.CT`, owned by `KrakenCore`) and is re-exported under
`namespace Kraken.RISCV.CT` for RISC-V callers.
-/

set_option autoImplicit false

public section

namespace Kraken.RISCV.CT

export Kraken.CT (AdmitsLeakTransformRel AdmitsOracleTransform)

namespace AdmitsLeakTransformRel
export Kraken.CT.AdmitsLeakTransformRel (preserves_ct comp)
end AdmitsLeakTransformRel

namespace AdmitsOracleTransform
export Kraken.CT.AdmitsOracleTransform (preserves_oracle_ct comp of_leakTransform)
end AdmitsOracleTransform

namespace Theory
export Kraken.CT.Theory (
  LeakItem NondetTrace Oracle OracleCompat
  oracleCompat_nil oracleCompat_append_leak oracleCompat_append_choice
  oracleOfTrace oracleCompat_oracleOfTrace exists_oracleCompat
  StepKind EvalNondet EvalOracle EvalOracleStar
  evalOracle_of_evalNondet evalOracle_compat
  theorem_4_3 corollary_B_2
  PredAction Predictor Predicts runPredictorFuel
  predictorToOracleFn predictorToOracleFn_eq_some_iff
  theorem_5_3 corollary_5_4
)
end Theory

end Kraken.RISCV.CT
