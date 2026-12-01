module

public import LeanQbe.T.Examples.Bignum
public import LeanQbe.T.Examples.Native.Curve25519Limbs
public import LeanQbeAttest
import LimbsHost
meta import Lean
meta import LeanQbeNative
meta import LeanQbeAttest
meta import LeanQbe.T.Examples.Bignum
meta import LeanQbe.T.Examples.Native.Curve25519Limbs
meta import LimbsHost

/-!
# End-to-End Attested Native Curve25519 Limb Kernel Showcase (`Curve25519LimbsDemo`)

Executes the verified Curve25519 `256`-bit limb arithmetic kernels (`mul4x4_limbs`,
`addMod25519_limbs`, `subMod25519_limbs`) through `LeanQbe.Attest.runAttested`:
1. Arch-free `NativeProc`s (`mul4x4Proc`, `addMod25519Proc`, `subMod25519Proc` in
   `LeanQbe.T.Examples.Native.Curve25519Limbs`) use pure Lean `SizedBytes` little-endian `u64`
   limb marshaling (`0` GMP `mpz_t` assumptions!).
2. A **single** host-pinned closed `Realization` (`LimbsHost.hostCurve25519Real`) backs all
   three entry points inside **one** `mmap`ped executable image (`loadedImages` increments by
   exactly `1` across invocations of all three procs).
3. Returns kernel-verified `Nat` equalities whose `#print axioms` depend strictly on
   `propext, Classical.choice, Quot.sound` plus `*._native_obs_*`.
-/

set_option autoImplicit false

namespace LimbsDemo

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open LeanQbe.T.Examples.Bignum LeanQbe.T.Native LeanQbe.T.Examples.Native.Curve25519Limbs

/-! ## 1. Pure `Nat` Postcondition Extraction Helpers -/

public theorem mul4x4_eq_of_post {a b want : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    {sb0 sb1 outSb : SizedBytes} (h0 : sb0 = SizedBytes.ofNat 32 a)
    (h1 : sb1 = SizedBytes.ofNat 32 b) (hout : outSb.toNat = want)
    (hpost : mul4x4Post (sizedInputs #[sb0, sb1])
      ⟨BitVec.ofNat 64 1, sizedOutputs #[outSb]⟩) :
    a * b = want := by
  subst h0 h1
  exact (mul4x4_of_post ha hb hpost).symm.trans hout

public theorem mod25519_eq_of_post {op : Nat → Nat → Nat} {a b want : Nat}
    (ha : a < p25519) (hb : b < p25519) {sb0 sb1 outSb : SizedBytes}
    (h0 : sb0 = SizedBytes.ofNat 32 a) (h1 : sb1 = SizedBytes.ofNat 32 b)
    (hout : outSb.toNat = want)
    (hpost : mod25519Post op (sizedInputs #[sb0, sb1])
      ⟨BitVec.ofNat 64 1, sizedOutputs #[outSb]⟩) :
    op a b = want := by
  subst h0 h1
  exact (mod25519_of_post ha hb hpost).1.symm.trans hout

/-! ## 2. Attested Native Limb Runners & Tactics -/

meta section

private def encodeNatLimbs32 (x : Nat) : ByteArray :=
  (SizedBytes.ofNat 32 x).toByteArray

private def decodeOutNat (outLen : Nat) (ba : ByteArray) : Nat :=
  (SizedBytes.mk outLen (encodeByteArray ba)).toNat

private def runAttestedCurve25519 (procName : Name) (in0 in1 : ByteArray) :
    MetaM (LeanQbe.Native.RunResult × Expr) :=
  LeanQbe.Attest.runAttested (mkConst procName) (mkConst ``LimbsDemo.hostCurve25519Real)
    #[in0, in1]

private def runAttestedNat (procName : Name) (outLen a b : Nat) :
    MetaM (Nat × Expr) := do
  let ba0 := encodeNatLimbs32 a
  let ba1 := encodeNatLimbs32 b
  let (res, hPost) ← runAttestedCurve25519 procName ba0 ba1
  unless res.rc == 1 && res.outputs.size == 1 do
    throwError "curve25519 native call {procName} rejected inputs (rc={res.rc})"
  return (decodeOutNat outLen res.outputs[0]!, hPost)

private def evalNatReduced (e : Expr) : MetaM Nat := do
  let r ← Meta.reduce e
  let some n := r.rawNatLit?
    | throwError "expected concrete Nat literal, got {r}"
  return n

private def closeMul4x4Goal (aE bE wantE : Expr) : MetaM Expr := do
  let aNat ← evalNatReduced aE
  let bNat ← evalNatReduced bE
  let ba0 := encodeNatLimbs32 aNat
  let ba1 := encodeNatLimbs32 bNat
  let (res, hPost) ← runAttestedCurve25519 ``mul4x4Proc ba0 ba1
  unless res.rc == 1 && res.outputs.size == 1 do
    throwError "native_mul4x4: kernel rejected inputs (rc={res.rc})"
  let outBa := res.outputs[0]!
  let outNat := decodeOutNat 64 outBa
  let wantNat ← evalNatReduced wantE
  unless outNat == wantNat do
    throwError "native_mul4x4: native output {outNat} != expected {wantNat}"
  let sb0E := mkApp2 (mkConst ``SizedBytes.mk) (mkNatLit 32) (mkNatLit (encodeByteArray ba0))
  let sb1E := mkApp2 (mkConst ``SizedBytes.mk) (mkNatLit 32) (mkNatLit (encodeByteArray ba1))
  let outSbE := mkApp2 (mkConst ``SizedBytes.mk) (mkNatLit 64) (mkNatLit (encodeByteArray outBa))
  let two256E ← Meta.reduce (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 256])
  let ha ← mkDecideProof (← mkAppM ``LT.lt #[aE, two256E])
  let hb ← mkDecideProof (← mkAppM ``LT.lt #[bE, two256E])
  let h0 ← mkExpectedTypeHint (← mkEqRefl sb0E)
    (← mkEq sb0E (mkApp2 (mkConst ``SizedBytes.ofNat) (mkNatLit 32) aE))
  let h1 ← mkExpectedTypeHint (← mkEqRefl sb1E)
    (← mkEq sb1E (mkApp2 (mkConst ``SizedBytes.ofNat) (mkNatLit 32) bE))
  let hout ← mkExpectedTypeHint (← mkEqRefl wantE)
    (← mkEq (mkApp (mkConst ``SizedBytes.toNat) outSbE) wantE)
  mkAppM ``mul4x4_eq_of_post #[ha, hb, h0, h1, hout, hPost]

private def closeMod25519Goal (procName : Name) (aE bE wantE : Expr) : MetaM Expr := do
  let aNat ← evalNatReduced aE
  let bNat ← evalNatReduced bE
  let ba0 := encodeNatLimbs32 aNat
  let ba1 := encodeNatLimbs32 bNat
  let (res, hPost) ← runAttestedCurve25519 procName ba0 ba1
  unless res.rc == 1 && res.outputs.size == 1 do
    throwError "native_mod25519: kernel rejected inputs (rc={res.rc})"
  let outBa := res.outputs[0]!
  let outNat := decodeOutNat 32 outBa
  let wantNat ← evalNatReduced wantE
  unless outNat == wantNat do
    throwError "native_mod25519: native output {outNat} != expected {wantNat}"
  let sb0E := mkApp2 (mkConst ``SizedBytes.mk) (mkNatLit 32) (mkNatLit (encodeByteArray ba0))
  let sb1E := mkApp2 (mkConst ``SizedBytes.mk) (mkNatLit 32) (mkNatLit (encodeByteArray ba1))
  let outSbE := mkApp2 (mkConst ``SizedBytes.mk) (mkNatLit 32) (mkNatLit (encodeByteArray outBa))
  let ha ← mkDecideProof (← mkAppM ``LT.lt #[aE, mkConst ``p25519])
  let hb ← mkDecideProof (← mkAppM ``LT.lt #[bE, mkConst ``p25519])
  let h0 ← mkExpectedTypeHint (← mkEqRefl sb0E)
    (← mkEq sb0E (mkApp2 (mkConst ``SizedBytes.ofNat) (mkNatLit 32) aE))
  let h1 ← mkExpectedTypeHint (← mkEqRefl sb1E)
    (← mkEq sb1E (mkApp2 (mkConst ``SizedBytes.ofNat) (mkNatLit 32) bE))
  let hout ← mkExpectedTypeHint (← mkEqRefl wantE)
    (← mkEq (mkApp (mkConst ``SizedBytes.toNat) outSbE) wantE)
  mkAppM ``mod25519_eq_of_post #[ha, hb, h0, h1, hout, hPost]

end

public section

/-- Close a concrete `Nat` goal `a * b = want` via attested execution of `mul4x4Proc`. -/
syntax "native_mul4x4" : tactic

/-- Close a concrete `addMod25519Op a b = want` goal via attested execution of `addMod25519Proc`. -/
syntax "native_add25519" : tactic

/-- Close a concrete `subMod25519Op a b = want` goal via attested execution of `subMod25519Proc`. -/
syntax "native_sub25519" : tactic

end

elab_rules : tactic
  | `(tactic| native_mul4x4) => withMainContext do
    let gTy ← whnf (← getMainTarget)
    let_expr Eq _ lhs wantE := gTy
      | throwError "native_mul4x4: expected equality goal, got {gTy}"
    let_expr HMul.hMul _ _ _ _ aE bE := lhs
      | throwError "native_mul4x4: expected `a * b = want`, got {lhs}"
    let pf ← closeMul4x4Goal aE bE wantE
    closeMainGoal `native_mul4x4 pf
  | `(tactic| native_add25519) => withMainContext do
    let gTy ← getMainTarget
    let_expr Eq _ lhs wantE := gTy
      | throwError "native_add25519: expected equality goal, got {gTy}"
    let_expr addMod25519Op aE bE := lhs
      | throwError "native_add25519: expected `addMod25519Op a b = want`, got {lhs}"
    let pf ← closeMod25519Goal ``addMod25519Proc aE bE wantE
    closeMainGoal `native_add25519 pf
  | `(tactic| native_sub25519) => withMainContext do
    let gTy ← getMainTarget
    let_expr Eq _ lhs wantE := gTy
      | throwError "native_sub25519: expected equality goal, got {gTy}"
    let_expr subMod25519Op aE bE := lhs
      | throwError "native_sub25519: expected `subMod25519Op a b = want`, got {lhs}"
    let pf ← closeMod25519Goal ``subMod25519Proc aE bE wantE
    closeMainGoal `native_sub25519 pf

/-! ## 3. Live Attested Curve25519 Theorems (`<= std3 + *._native_obs_*`) -/

public section

/-- Exact `255 × 193 -> 512`-bit `mul4x4` product attested via `LeanQbe.Attest.runAttested`. -/
theorem curve25519_mul4x4_255_193_attested :
    (2 ^ 255 - 19) * (2 ^ 192 + 2) =
      (2 ^ 255 - 19) * 2 ^ 192 + 2 * (2 ^ 255 - 19) := by
  native_mul4x4

/-- Exact `255 × 65 -> 320`-bit decimal `Nat` `mul4x4` product attested via `runAttested`. -/
theorem curve25519_mul4x4_255_65_attested :
    (2 ^ 255 - 19) * (2 ^ 64 + 3) =
  1067993517960455041371198986940750350436708738691358246753425780909570708949156162885950256447431
    := by
  native_mul4x4

/-- Curve25519 modular addition wrap-around `(p25519 - 1) + 20 ≡ 19` via `runAttested`. -/
theorem curve25519_addMod25519_wrap_attested :
    addMod25519Op (p25519 - 1) 20 = 19 := by
  native_add25519

/-- Curve25519 modular subtraction underflow `5 - 25 ≡ p25519 - 20` via `runAttested`. -/
theorem curve25519_subMod25519_borrow_attested :
    subMod25519Op 5 25 =
      57896044618658097711785492504343953926634992332820282019728792003956564819929 := by
  native_sub25519

/-- Scalar boundary multiplication `(2^62 - 1) * 2 = 2^63 - 2` via `runAttested`. -/
theorem curve25519_mul4x4_scalar_attested :
    (2 ^ 62 - 1) * 2 = 9223372036854775806 := by
  native_mul4x4

/-- Negative check: wrong-answer multiplication goal is rejected by `native_mul4x4` (`0` axioms). -/
theorem curve25519_wrong_mul_rejected : True := by
  fail_if_success
    have : (2 ^ 255 - 19) * 3 = 1 := by
      native_mul4x4
  trivial

/-- Negative check: non-canonical `a = p25519` is rejected by `native_add25519` (`0` axioms). -/
theorem curve25519_noncanonical_rejected : True := by
  fail_if_success
    have : addMod25519Op p25519 1 = 1 := by
      native_add25519
  trivial

end

/-! ## 4. Live Multi-Entry Shared-`mmap` Check, Differential Matrix, and Axiom Audit -/

open LeanQbe.T.Native.Std3Guard in
run_meta do
  -- 4a. Verify strict `std3 + *._native_obs_*` axiom sets (no unpinned, no custom axioms).
  let isObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  for thm in [``curve25519_mul4x4_255_193_attested, ``curve25519_mul4x4_255_65_attested,
      ``curve25519_addMod25519_wrap_attested, ``curve25519_subMod25519_borrow_attested,
      ``curve25519_mul4x4_scalar_attested] do
    let axs ← collectAxioms thm
    unless axs.any isObs do throwError "{thm}: expected a _native_obs axiom"
    for ax in axs do
      unless isObs ax || allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom {ax}"
  for thm in [``curve25519_wrong_mul_rejected, ``curve25519_noncanonical_rejected] do
    let axs ← collectAxioms thm
    for ax in axs do
      unless allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom {ax}"

  -- 4b. Prove all 3 entry points (`mul4x4_limbs`, `addMod25519_limbs`, `subMod25519_limbs`) share
  -- ONE `mmap`ped image inside `LeanQbe.Attest`: `loadedImages` does not grow past 1 image.
  let imgsBefore ← LeanQbe.Attest.loadedImages
  let (mOut, _) ← runAttestedNat ``mul4x4Proc 64 (2 ^ 256 - 1) (2 ^ 256 - 1)
  unless mOut == (2 ^ 256 - 1) * (2 ^ 256 - 1) do
    throwError "mul4x4 max 256-bit mismatch"
  let (aOut, _) ← runAttestedNat ``addMod25519Proc 32 (p25519 - 1) (p25519 - 1)
  unless aOut == addMod25519Op (p25519 - 1) (p25519 - 1) do
    throwError "addMod25519 max mismatch"
  let (sOut, _) ← runAttestedNat ``subMod25519Proc 32 0 (p25519 - 1)
  unless sOut == subMod25519Op 0 (p25519 - 1) do
    throwError "subMod25519 underflow mismatch"
  let imgsAfter ← LeanQbe.Attest.loadedImages
  unless imgsAfter == imgsBefore && imgsBefore >= 1 do
    throwError "expected shared 1-image mmap across 3 entries: {imgsBefore} -> {imgsAfter}"

  -- 4c. Key boundary differential pairs across all 3 kernels (`runAttested`).
  let two63 : Nat := 2 ^ 63
  let two64 : Nat := 2 ^ 64
  let two128 : Nat := 2 ^ 128
  let two256 : Nat := 2 ^ 256
  let pairs : Array (Nat × Nat) := #[
    (0, 0), (1, two63 - 1), (two63, two64), (two64 + 1, two128 - 1),
    (p25519 - 1, 20), (5, 25), (p25519 - 2, p25519 - 1), (two256 - 1, p25519)
  ]
  for (a, b) in pairs do
    let (gotMul, _) ← runAttestedNat ``mul4x4Proc 64 a b
    unless gotMul == a * b do
      throwError "mul4x4 corner mismatch ({a}, {b}): {gotMul}"
    if a < p25519 && b < p25519 then
      let (gotAdd, _) ← runAttestedNat ``addMod25519Proc 32 a b
      unless gotAdd == addMod25519Op a b do
        throwError "addMod25519 corner mismatch"
      let (gotSub, _) ← runAttestedNat ``subMod25519Proc 32 a b
      unless gotSub == subMod25519Op a b do
        throwError "subMod25519 corner mismatch"

  -- 4d. Negative runtime rejections (`rc = 0`): wrong byte length and `>= p25519`.
  let short31 := ByteArray.mk (Array.replicate 31 0)
  let ok32 := encodeNatLimbs32 1
  let (rLen, _) ← runAttestedCurve25519 ``mul4x4Proc short31 ok32
  unless rLen.rc == 0 do throwError "expected rc=0 for 31-byte input, got {rLen.rc}"
  let (rGe, _) ← runAttestedCurve25519 ``addMod25519Proc (encodeNatLimbs32 p25519) ok32
  unless rGe.rc == 0 do throwError "expected rc=0 for a = p25519, got {rGe.rc}"

  let arch := LeanQbe.Native.hostArch?
  IO.println ("Curve25519LimbsDemo (" ++ s!"{repr arch}" ++
    "): shared_mmap_images=" ++ s!"{imgsAfter}" ++
    ", mul(p25519, 2^192+2)=" ++ s!"{(2 ^ 255 - 19) * (2 ^ 192 + 2)}" ++
    ", add(p-1, p-1)=" ++ s!"{aOut}" ++ " -> PASS (0 GMP assumptions!)")

#print axioms curve25519_mul4x4_255_193_attested
#print axioms curve25519_mul4x4_255_65_attested
#print axioms curve25519_addMod25519_wrap_attested
#print axioms curve25519_subMod25519_borrow_attested
#print axioms curve25519_mul4x4_scalar_attested
#print axioms curve25519_wrong_mul_rejected
#print axioms curve25519_noncanonical_rejected

end LimbsDemo
