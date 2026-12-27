/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnNetDef
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnNetElab

/-!
# Verified `M = 3` Kahn Certificate for `ed25519_3bio` (`Ed25519_3Bio.KahnNetCert`)

Zero-Kraken-TCB, zero-`unsafe`, kernel-verified `M = 3` periodic Kahn process network certificate
for `ed25519_3core_c{0,1,2}`:
- `ed3PeriodicSkel`: finalized periodic 3-core skeleton with literal schedules `ed3PreSched`,
  `ed3RepSched`, `ed3PostSched`.
- `ed3Sk_match_cert`: proves `ed3Sk0/1/2` match `ed3PeriodicSkel.fullSk 3 c` element-by-element.
- `ed3PeriodicSkel_cert`: proves `checkPeriodicSkel3With ed3PeriodicSkel ed3Sk0 ed3Sk1 ed3Sk2
  ed3Cert3 = true` directly in the Lean 4 kernel (`decide +kernel`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

@[expose] public section

emit_ed3_kahn_cert!

/-- Finalized periodic 3-core Kahn skeleton for `ed25519_3bio` with literal schedules. -/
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
/-- `ed3Sk0/1/2` match `ed3PeriodicSkel.fullSk 3 0/1/2` at every step index. -/
theorem ed3Sk_match_cert :
    checkSkMatches3 ed3PeriodicSkel ed3Sk0 ed3Sk1 ed3Sk2 = true := by
  decide +kernel

set_option maxRecDepth 2048 in
/-- **Master `M = 3` Kernel Certificate for `ed25519_3bio`:**
Verifies all arbitrary-interleaving FIFO/event safety, causal-clock preservation, window/shift
invariance, and unblocked stage schedules directly in the Lean 4 kernel! -/
theorem ed3PeriodicSkel_cert :
    checkPeriodicSkel3With ed3PeriodicSkel ed3Sk0 ed3Sk1 ed3Sk2 ed3Cert3 = true := by
  decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
