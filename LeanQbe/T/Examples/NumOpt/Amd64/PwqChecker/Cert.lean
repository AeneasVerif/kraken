/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker.Flat
public import LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker.S1
public import LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker.S2
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module SysV x86-64 `LinkedCert` (`NumOpt.Amd64.PwqChecker.Cert`)

Assembles `bwenPwqL0CheckerCert` (`36` fns: reuses `Convex.{cert00,cert01}` for the `18` `iv64.h`
functions plus `12` `PWC1` cert shards `certPwq_0..certPwq_11` across `S0..S2`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker

@[expose] public noncomputable def pwqSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [Convex.cert00, Convex.cert01, certPwq_0, certPwq_1, certPwq_2, certPwq_3, certPwq_4,
   certPwq_5, certPwq_6, certPwq_7, certPwq_8, certPwq_9, certPwq_10, certPwq_11]

public theorem bwenPwqL0Checker_fns_eq :
    (bwenPwqL0CheckerMod.inlinePlan pwqInlPlan).fns =
      SegChunks.allFns pwqSegs := by
  rw [← bwenPwqL0CheckerFlatMod_fns_eq]
  dsimp only [pwqSegs, SegChunks.allFns, bwenPwqL0CheckerFlatMod,
    List.cons_append, List.nil_append, List.append_nil]
  simp only [List.append_nil]
  rfl

public theorem bwenPwqL0Checker_link :
    checkLinkList x64Layout [] (SegChunks.allChunks pwqSegs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenPwqL0CheckerCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (bwenPwqL0CheckerMod.inlinePlan pwqInlPlan) [] [] 0 4096 :=
  LinkedCert.ofSegs pwqSegs bwenPwqL0Checker_fns_eq bwenPwqL0Checker_link

end LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker
