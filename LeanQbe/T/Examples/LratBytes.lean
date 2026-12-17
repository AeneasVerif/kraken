/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Mem
public import Std.Internal.Sat.CNF.Basic
public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Ref.Format
public import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
public import LeanQbe.T.Examples.LratBytes.Spec.Lib.TopContracts

/-!
# Compatibility Shell for `LratBytes` (`LeanQbe.T.Examples.LratBytes`)

Re-exports pure DIMACS/LRAT format definitions (`LratBytes.Ref.Format`),
`lratBytesModule` (`LratBytes.Spec.Lib.Module`), and top-level contracts
(`LratBytes.Spec.Lib.TopContracts`).
-/
