/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.LeanLCNF.LcnfC0FullFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.LcnfC0FullCertArm64Oracle

/-!
# `rtC0CoreMod` AAPCS64 Arm64 Heavy-Function Certificate (`lcnf_nat_to_str`)

Staged singleton `fn_cert!` certificate (`rtC0Arm64FnNatToStr`) for String `lcnf_nat_to_str`
(fn `79`) using precomputed oracle hints (`LeanQbe.T.Arm64.LcnfC0FullCertArm64Oracle`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T LeanQbe.T.LeanLCNF
open scoped LeanQbe.T

fn_cert! rtC0Arm64FnNatToStr armTarget armLayout armLegalTarget armLabelClean
  rtC0CoreFlat.flat.f79
  (hints := LeanQbe.T.Arm64.LcnfC0FullCertArm64Oracle.hint_lcnf_nat_to_str)
  (ext := LeanQbe.T.Arm64.LcnfC0FullCertArm64Oracle.ext_lcnf_nat_to_str)
  (exits := ["lcnf_panic"]) (nX := 64) (maxBound := 2048) (pruneExt := true) (staged := true)

end LeanQbe.T.Arm64
