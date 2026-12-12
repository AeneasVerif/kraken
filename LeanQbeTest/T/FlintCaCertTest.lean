/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Flint.Proofs.CaCertModule
import LeanQbe.T.Examples.GrindCheckers.Common.Encode
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Flint.Proofs.CaCertModule
meta import LeanQbe.T.Examples.GrindCheckers.Common.Encode
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End `Pack64VM` Verification of Calcium Certificates (`FlintCaCertTest`)

1. Verifies `#assert_std3` on `flintCaCertModule_ok`, `flintCaCert_callSpec`, `flintCaCertProc`,
   `flintCaCert_spec6At`, `caCertBinet_sound`, `hilbert_vieta_cert_of_disjoint_ivt`,
   `caCertPolyDiv_eval_eq`, `caCertBallNonzero_sound`, `dft_orthogonality_zero`.
2. Compiles `flintCaCertModule` (`49` fns) into `FastInterp` `Pack64VM` and verifies live execution
   across all `6` Calcium certificate operations (+ negative tamper rejections):
   * Op `0` (`binet.c`): `F_50 = 12586269025` & 2-limb `F_100 = 354224848179261915075`
   * Op `1` (`machin.c` `π`): Machin, Euler, Störmer, Takano
   * Op `2` (`machin.c` `log 2`): `2 atanh(1/3)` & `18 atanh(1/26) - 2 atanh(1/4801) + ...`
   * Op `3` (`hilbert_matrix.c`): `H_3` certified disjoint IVT sign-change intervals -> Vieta
   * Op `4` (`dft.c` / `swinnerton_dyer` / `elementary`): `Phi_6(x) ∣ (x^6 - 1)`
   * Op `5` (`quickstart` / `T_FALSE`): `(π - 3)^2` ball exclusion `0 ∉ [2004848/10^8 ± 1/10^8]`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FlintCaCertTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.Flint.Src.CaCert
open LeanQbe.T.Examples.Flint.Proofs

#assert_std3 flintCaCertModule_ok
#assert_std3 flintCaCert_callSpec
#assert_std3 flintCaCertProc
#assert_std3 flintCaCert_spec6At
#assert_std3 caCertBinet_sound
#assert_std3 hilbert_vieta_cert_of_disjoint_ivt
#assert_std3 caCertPolyDiv_eval_eq
#assert_std3 caCertBallNonzero_sound
#assert_std3 dft_orthogonality_zero

private def encBiNat (neg : Bool) (limbs : Array UInt64) : Array UInt64 :=
  let hdr : UInt64 := (limbs.size.toUInt64 <<< 1) ||| (if neg then 1 else 0)
  #[hdr] ++ limbs

private def encBiInt (z : Int) : Array UInt64 :=
  if z == 0 then #[0]
  else
    let neg := z < 0
    let m : Nat := z.natAbs
    if m < 2 ^ 64 then encBiNat neg #[m.toUInt64]
    else encBiNat neg #[(m % 2 ^ 64).toUInt64, (m / 2 ^ 64).toUInt64]

private def runCaCertPack64 (inWs : Array UInt64) (scrWords : Nat := 16384) :
    Except String UInt64 :=
  match hc : FastInterp.compile flintCaCertModule with
  | .error e => .error s!"compile failed: {reprStr e}"
  | .ok _ =>
    let scrLen := 8 * scrWords
    let v6 := flintCaCertVerified6 scrLen hc
    let pp := packProg v6.P
    let inBA := encodeWords64 inWs
    let auxBA := encodeWords64 #[0, 0]
    if hdom : flintCaCertDom scrLen #[inBA.data.toList, auxBA.data.toList] = true then
      if hfit : inBA.size + auxBA.size + scrLen < USize.size then
        let (rc, _) := runFastInterpPacked v6 pp inBA auxBA scrLen ⟨rfl, hdom⟩ hfit
        .ok rc
      else .error "arena fit failed"
    else .error "dom check failed"

private def expectRc (label : String) (inWs : Array UInt64) (want : UInt64) : IO Unit := do
  match runCaCertPack64 inWs with
  | .ok rc =>
    if rc != want then
      throw <| IO.userError s!"{label}: got rc={rc}, expected {want}"
  | .error e => throw <| IO.userError s!"{label}: {e}"

private def checkAll : IO Unit := do
  -- Op 0: Binet F_50 & 2-limb F_100 + tamper rejection
  expectRc "binet F_50" (#[0, 50] ++ encBiInt 12586269025) 1
  expectRc "binet F_100" (#[0, 100] ++ encBiNat false #[3736710778780434371, 19]) 1
  expectRc "binet F_100 tamper" (#[0, 100] ++ encBiNat false #[3736710778780434372, 19]) 0
  -- Op 1: Machin, Euler, Stormer, Takano pi formulas + tamper
  expectRc "machin pi" #[1, 2, 4, 1, 5, UInt64.ofNat (2^64 - 1), 1, 239] 1
  expectRc "euler pi" #[1, 2, 1, 1, 2, 1, 1, 3] 1
  expectRc "stormer pi" #[1, 3, 6, 1, 8, 2, 1, 57, 1, 1, 239] 1
  expectRc "takano pi"
    #[1, 4, 12, 1, 49, 32, 1, 57, UInt64.ofNat (2^64 - 5), 1, 239, 12, 1, 110443] 1
  expectRc "takano tamper"
    #[1, 4, 11, 1, 49, 32, 1, 57, UInt64.ofNat (2^64 - 5), 1, 239, 12, 1, 110443] 0
  -- Op 2: log(2) formulas
  expectRc "log2 simple" #[2, 1, 2, 1, 3] 1
  expectRc "log2 3-term" #[2, 3, 18, 1, 26, UInt64.ofNat (2^64 - 2), 1, 4801, 8, 1, 8749] 1
  -- Op 3: Hilbert H_3 IVT disjoint sign-change intervals -> Vieta
  let h3 : Array UInt64 :=
    #[3, 3] ++ encBiInt (-1) ++ encBiInt 381 ++ encBiInt (-3312) ++ encBiInt 2160 ++
    encBiInt 0 ++ encBiInt 1 ++ encBiInt 1 ++ encBiInt 100 ++
    encBiInt 1 ++ encBiInt 10 ++ encBiInt 1 ++ encBiInt 5 ++
    encBiInt 1 ++ encBiInt 1 ++ encBiInt 2 ++ encBiInt 1
  expectRc "hilbert H_3 IVT" h3 1
  -- Op 4: Phi_6(x) | (x^6 - 1)
  let phi6 : Array UInt64 :=
    #[4, 3, 5] ++
    encBiInt 1 ++ encBiInt (-1) ++ encBiInt 1 ++
    encBiInt (-1) ++ encBiInt (-1) ++ encBiInt 0 ++ encBiInt 1 ++ encBiInt 1 ++
    encBiInt (-1) ++ encBiInt 0 ++ encBiInt 0 ++ encBiInt 0 ++
    encBiInt 0 ++ encBiInt 0 ++ encBiInt 1
  expectRc "poly_div Phi_6" phi6 1
  -- Op 5: Quickstart (pi - 3)^2 ball nonzero + tamper
  let qBall : Array UInt64 :=
    #[5] ++ encBiInt 2004848 ++ encBiInt 100000000 ++ encBiInt 1 ++ encBiInt 100000000
  expectRc "quickstart ball nonzero" qBall 1
  let badBall : Array UInt64 :=
    #[5] ++ encBiInt 100 ++ encBiInt 1000 ++ encBiInt 100 ++ encBiInt 1000
  expectRc "ball nonzero tamper" badBall 0

#eval checkAll

end LeanQbeTest.T.FlintCaCertTest
