/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusWordPkgsChan
public import Bao1xOssBusNetlist.OssBusWordPkgsChanPorts
public import Bao1xOssBusNetlist.OssBusWordPkgsPx1x9
public import Bao1xOssBusNetlist.OssBusWordPkgsPx2x9
public import Bao1xOssBusNetlist.OssBusWordPkgsPx2x15

/-!
# Kernel-Checked Modular `W2AG` v1 Packages Umbrella (`OssBusWordPkgs`)

Re-exports all 10 modular `OssModWordCert` certificates (`OssBusWordPkgsChan`,
`OssBusWordPkgsPx1x9`, `OssBusWordPkgsPx2x9`, `OssBusWordPkgsPx2x15`) and the two projected netlist
preservation theorems (`axilCdcClkModeInv_preserved`, `bioChanDeadBitsInv_preserved`).
-/
