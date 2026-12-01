/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.LratBytesProg

/-!
# Acyclic Module Packaging for `LratBytes` (`LratBytes.Spec.Lib.Module`)
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.LratBytes

/-- Acyclic `LeanQbe.T.Module` packaging all 6 functions (`externs = []`, `exits = []`). -/
def lratBytesModule : LeanQbe.T.Module :=
  { fns := lratBytesFns, externs := [], exits := [] }

end LeanQbe.T.Examples.LratBytes
