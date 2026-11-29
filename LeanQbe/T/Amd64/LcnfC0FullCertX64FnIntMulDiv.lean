/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.LeanLCNF.LcnfC0FullFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.LcnfC0FullCertX64Oracle

/-!
# `rtC0CoreMod` SysV x64 Heavy-Function Certificate (`lcnf_int_muldiv`)

Staged singleton `fn_cert!` certificate (`rtC0FnIntMulDiv`) for BigNum `lcnf_int_muldiv`
(fn `37`) using precomputed oracle hints (`LeanQbe.T.Amd64.LcnfC0FullCertX64Oracle`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

open LeanQbe.T LeanQbe.T.LeanLCNF
open scoped LeanQbe.T

fn_cert! rtC0FnIntMulDiv x64Target x64Layout x64LegalTarget x64LabelClean
  rtC0CoreFlat.flat.f37
  (hints := LeanQbe.T.Amd64.LcnfC0FullCertX64Oracle.hint_lcnf_int_muldiv)
  (ext := LeanQbe.T.Amd64.LcnfC0FullCertX64Oracle.ext_lcnf_int_muldiv)
  (exits := ["lcnf_panic"]) (nX := 64) (maxBound := 2048) (pruneExt := true) (staged := true)

end LeanQbe.T.Amd64
