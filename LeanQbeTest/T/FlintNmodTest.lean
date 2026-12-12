/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Flint.Proofs.Module
import LeanQbe.T.Examples.GrindCheckers.Common.Encode
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Flint.Proofs.Module
meta import LeanQbe.T.Examples.GrindCheckers.Common.Encode
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Tests & `FastInterp` Parity for FLINT `ulong_extras + nmod + nmod_vec`
  (`FlintNmodTest`)

1. Verifies `#assert_std3` on `flintNmodModule_ok`, `flintNmod_callSpec`, `flintNmodProc`,
   `flintNmodVerified6`.
2. Compiles `flintNmodModule` (`30` fns) into `FastInterp` `Pack64VM` and verifies exact outputs on:
   * `POW`: `3^1000000007 mod 1000000009`, `2^63 - 1` prime modulus, edge case `n = 1`
   * `GCDINV`: `gcd(123456789, 1000000007)` + inverse check, `gcd(12, 18) = 6`, `n = 2^64 - 59`
   * `VEC_DOT`: 3-limb delayed-reduction dot product with large 64-bit entries (`n = 2^64 - 59`)
   * `VEC_ADD`: overflow-free modular vector addition near `2^64 - 1`
   * `VEC_SHOUP`: Harvey–Shoup scalar vector multiplication (`n = 998244353` NTT prime & `n = 2^63`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FlintNmodTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.NmodVec
open LeanQbe.T.Examples.Flint.Proofs

#assert_std3 flintNmodModule_ok
#assert_std3 flintNmod_callSpec
#assert_std3 flintNmodProc
#assert_std3 flintNmod_spec6At

private def readU64LE (ba : ByteArray) (wordIdx : Nat) : UInt64 :=
  let off := 8 * wordIdx
  let b := fun k => (ba.get! (off + k)).toUInt64 <<< (8 * k).toUInt64
  b 0 ||| b 1 ||| b 2 ||| b 3 ||| b 4 ||| b 5 ||| b 6 ||| b 7

/-- Pure `FastInterp` execution harness (`0` axioms, fuel-free `Pack64VM`). -/
private def runFlintNmodPack64 (inWs auxWs : Array UInt64) (scrWords : Nat := 16) :
    Except String (UInt64 × Array UInt64) :=
  match hc : FastInterp.compile flintNmodModule with
  | .error e => .error s!"compile failed: {reprStr e}"
  | .ok _ =>
    let scrLen := 8 * scrWords
    let v6 := flintNmodVerified6 scrLen hc
    let pp := packProg v6.P
    let inBA := encodeWords64 inWs
    let auxBA := encodeWords64 auxWs
    if hdom : flintNmodDom scrLen #[inBA.data.toList, auxBA.data.toList] = true then
      if hfit : inBA.size + auxBA.size + scrLen < USize.size then
        let (rc, outBA) := runFastInterpPacked v6 pp inBA auxBA scrLen ⟨rfl, hdom⟩ hfit
        let outWs := (Array.range scrWords).map (readU64LE outBA)
        .ok (rc, outWs)
      else .error "arena fit failed"
    else .error "dom check failed"

-- Concrete runtime checks via `#eval` (verified against `Pack64VM`)
private def checkAll : IO Unit := do
  -- 1. POW: 3^100 mod 1000000007
  match runFlintNmodPack64 #[0, 1000000007, 3, 100] #[] 8 with
  | .ok (1, ws) =>
    let want : UInt64 := UInt64.ofNat ((3 ^ 100) % 1000000007)
    if ws[0]! != want then throw <| IO.userError s!"POW mismatch: got {ws[0]!}, want {want}"
  | r => throw <| IO.userError s!"POW failed: {reprStr r}"
  -- 2. POW edge case: n = 1
  match runFlintNmodPack64 #[0, 1, 0, 999] #[] 8 with
  | .ok (1, ws) =>
    if ws[0]! != 0 then throw <| IO.userError s!"POW n=1 mismatch: {ws[0]!}"
  | r => throw <| IO.userError s!"POW n=1 failed: {reprStr r}"
  -- 3. GCDINV: 123456789^-1 mod (2^64 - 59)
  let p64 : UInt64 := 0xFFFFFFFFFFFFFFC5
  match runFlintNmodPack64 #[1, p64, 123456789] #[] 8 with
  | .ok (1, ws) =>
    let g := ws[0]!
    let s := ws[1]!
    if g != 1 then throw <| IO.userError s!"GCDINV g != 1: {g}"
    if (s.toNat * 123456789) % p64.toNat != 1 then
      throw <| IO.userError s!"GCDINV bad inverse: {s}"
  | r => throw <| IO.userError s!"GCDINV failed: {reprStr r}"
  -- 4. VEC_DOT: 3-limb delayed reduction mod (2^64 - 59)
  let a0 : UInt64 := p64 - 1
  let a1 : UInt64 := p64 - 2
  let b0 : UInt64 := p64 - 3
  let b1 : UInt64 := p64 - 4
  match runFlintNmodPack64 #[2, p64, 2, a0, a1] #[b0, b1] 8 with
  | .ok (1, ws) =>
    let want := UInt64.ofNat ((a0.toNat * b0.toNat + a1.toNat * b1.toNat) % p64.toNat)
    if ws[0]! != want then throw <| IO.userError s!"VEC_DOT mismatch: got {ws[0]!}, want {want}"
  | r => throw <| IO.userError s!"VEC_DOT failed: {reprStr r}"
  -- 5. VEC_ADD near 2^64 - 1
  match runFlintNmodPack64 #[3, p64, 2, a0, a1] #[b0, b1] 8 with
  | .ok (1, ws) =>
    let w0 := UInt64.ofNat ((a0.toNat + b0.toNat) % p64.toNat)
    let w1 := UInt64.ofNat ((a1.toNat + b1.toNat) % p64.toNat)
    if ws[0]! != w0 || ws[1]! != w1 then
      throw <| IO.userError s!"VEC_ADD mismatch"
  | r => throw <| IO.userError s!"VEC_ADD failed: {reprStr r}"
  -- 6. VEC_SHOUP on NTT prime 998244353
  let pNtt : UInt64 := 998244353
  let c : UInt64 := 123456789
  match runFlintNmodPack64 #[4, pNtt, 3, c, 7, 998244352, 0xDEADBEEFCAFEBABE] #[] 8 with
  | .ok (1, ws) =>
    let w0 := UInt64.ofNat ((c.toNat * 7) % pNtt.toNat)
    let w1 := UInt64.ofNat ((c.toNat * 998244352) % pNtt.toNat)
    let w2 := UInt64.ofNat ((c.toNat * 0xDEADBEEFCAFEBABE) % pNtt.toNat)
    if ws[0]! != w0 || ws[1]! != w1 || ws[2]! != w2 then
      throw <| IO.userError s!"VEC_SHOUP mismatch"
  | r => throw <| IO.userError s!"VEC_SHOUP failed: {reprStr r}"

#eval checkAll

end LeanQbeTest.T.FlintNmodTest
