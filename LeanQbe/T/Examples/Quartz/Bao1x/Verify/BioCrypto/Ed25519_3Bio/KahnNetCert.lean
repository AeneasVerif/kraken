/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnNetDef
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnNetElab

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

@[expose] public section

emit_ed3_kahn_cert!

noncomputable def ed3PeriodicSkel : PeriodicSkel where
  initPush  := ⟨8, 0, 0, 0⟩
  preSk     := ed3PreSk
  repSk     := ed3RepSk
  postSk    := ed3PostSk
  repDeltaF := ⟨50, 50, 48, 56⟩
  preSched  := ed3PreSched
  repSched  := ed3RepSched
  postSched := ed3PostSched

set_option maxRecDepth 2048 in
theorem ed3Sk_match_cert :
    checkSkMatches3 ed3PeriodicSkel ed3Sk0 ed3Sk1 ed3Sk2 = true := by
  decide +kernel

set_option maxRecDepth 2048 in
theorem ed3PeriodicSkel_cert :
    checkPeriodicSkel3With ed3PeriodicSkel ed3Sk0 ed3Sk1 ed3Sk2 ed3Cert3 = true := by
  decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
