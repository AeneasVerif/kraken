/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Arm64.CecHybGuestCert
import LeanQbe.Claims.Arm64.CecHybridGuest

/-!
# Smoke & Axiom Checks for AAPCS64 Arm64 Closed Hybrid CEC + Wasm Guest (`CecHybGuestCertArm64Test`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecHybGuestCertArm64Test

#assert_std3 LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_bound_eq
#assert_std3 LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_bound_le
#assert_std3 LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_linked_fnSpec
#assert_std3 LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_sound_of_host
#assert_std3 LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_accept_sound
#assert_std3 LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_cex_sound

end LeanQbeTest.T.CecHybGuestCertArm64Test
