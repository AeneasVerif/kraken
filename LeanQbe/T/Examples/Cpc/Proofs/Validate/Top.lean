/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Top

/-!
# Headline Compatibility Shim (`Cpc.Proofs.Validate.Top` → `Cpc.CheckCore.Proofs.Validate.Top`)

Preserves all 4 registered `cpc_validate.txt` top-level WP headlines by delegating directly to the
canonical shared `Cpc.CheckCore.Proofs.Validate.Top` theorems (`<= std3`, zero proof duplication).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Proofs.Validate

@[expose] public section

abbrev cpc_validate_prob_wp :=
  @CheckCore.Proofs.Validate.cpc_validate_prob_wp

abbrev cpc_validate_cert_core_wp :=
  @CheckCore.Proofs.Validate.cpc_validate_cert_core_wp

abbrev cpc_validate_cert_wp :=
  @CheckCore.Proofs.Validate.cpc_validate_cert_wp

abbrev cpc_validate_dag_wp :=
  @CheckCore.Proofs.Validate.cpc_validate_dag_wp

end

end LeanQbe.T.Examples.Cpc.Proofs.Validate
