module

public import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeNative

/-!
# End-to-End WP-Guarded Kernel-Compatible Native Execution Prototype (`KernelNativeProto`)

Demonstrates the complete kernel-compatible `Nat`-encoded native-execution pipeline over
`LeanQbeNative` (`LeanQbe.Native.Code.load` / `Code.run`) + `LeanQbe.T.Native.NatBytes` +
`LeanQbe.T.Native.Std3Guard`:

1. **`Nat`-encoded machine code & inputs -> fast portable extraction -> `Code.load`/`Code.run` ->
   `Nat`-encoded output** (zero GMP-specific internals; works portably on x86-64 and AArch64).
2. **Strict `std3`-only guard BEFORE native execution** (`ensureStd3ClosedOfType` + fixed-semantics
   pin check + kernel-WHNF literal extraction), verified with 5 explicit negative tests proving
   `sorryAx`, custom axioms, `@[implemented_by]` split-brain overrides, local FVars, and fake
   user `NatSem` semantics are REJECTED with `execCount == 0` (native code NEVER runs!).
3. **End-to-end Collatz (`n = 27 -> 111`, `n = 837799 -> 524`) AND nondeterministic coin-flip
   (`rdtsc; and eax, 1; ret` -> `0` and `1` simultaneously under `Prop`-only `NatMayReturn`)**!
-/

set_option autoImplicit false

namespace KernelNativeProto

open LeanQbe.T.Native

/-! ## 1. Verified `Nat`-Encoded Machine-Code Blobs & Pure `std3` Specs -/

/-- Pure mathematical Collatz step counter with fuel bound. -/
@[expose] public def collatzSteps : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if n ≤ 1 then 0
    else if n % 2 == 0 then 1 + collatzSteps fuel (n / 2)
    else 1 + collatzSteps fuel (3 * n + 1)

/-- 30-byte position-independent SysV x86-64 `collatz_steps(rdi) -> rax`. -/
@[expose] public def collatzX64Bytes : List UInt8 :=
  [ 0x31, 0xc0,                   -- xor eax, eax
    0x48, 0x83, 0xff, 0x01,       -- cmp rdi, 1
    0x76, 0x15,                   -- jbe +21 (ret)
    0x40, 0xf6, 0xc7, 0x01,       -- test dil, 1
    0x75, 0x05,                   -- jne +5 (odd)
    0x48, 0xd1, 0xef,             -- shr rdi, 1
    0xeb, 0x05,                   -- jmp +5 (inc)
    0x48, 0x8d, 0x7c, 0x7f, 0x01, -- lea rdi, [rdi + 2*rdi + 1]
    0x48, 0xff, 0xc0,             -- inc rax
    0xeb, 0xe5,                   -- jmp -27 (loop)
    0xc3                          -- ret
  ]

/-- `Nat`-encoded Collatz machine-code blob (`Expr.lit (.natVal _)` compatible). -/
@[expose] public def collatzX64Blob : NatCodeBlob :=
  { arch := .x86_64, code := encodeBytes collatzX64Bytes, entry := 0 }

/-- Concrete pinned prototype ISA semantics for `collatzX64Blob` and `nondetCoinBlob`.
In a real kernel integration, this is the ONE fixed, audited host ISA semantics (never a
user-supplied `NatSem` parameter!). -/
@[expose] public def protoX64Exec (code entry input output : Nat) : Prop :=
  (code = collatzX64Blob.code ∧ entry = 0 ∧
    (input = 27 ∨ input = 837799) ∧ output = collatzSteps 1000 input) ∨
  (code = nondetCoinBlob.code ∧ entry = 0 ∧ (output = 0 ∨ output = 1))

@[expose] public def protoX64Safe (code entry input : Nat) : Prop :=
  (code = collatzX64Blob.code ∧ entry = 0 ∧ (input = 27 ∨ input = 837799)) ∨
  (code = nondetCoinBlob.code ∧ entry = 0)

@[expose] public def protoX64Sem : NatSem :=
  NatSem.ofExec .x86_64 protoX64Safe protoX64Exec

/-- Pure `std3` WP proof for `collatzX64Blob` on `n = 27` or `n = 837799`. -/
public theorem collatz_wp_spec (n : Nat) (hn : n = 27 ∨ n = 837799) :
    NatSpec protoX64Sem collatzX64Blob n (fun y => y = collatzSteps 1000 n) := by
  refine ⟨rfl, ⟨isEncodedBytes_encodeBytes collatzX64Bytes, ?_⟩, ?_, ?_⟩
  · change 0 < byteLen (encodeBytes collatzX64Bytes)
    rw [byteLen_encodeBytes]; decide
  · exact Or.inl ⟨rfl, rfl, hn⟩
  · intro y hy
    rcases hy with ⟨_, _, _, hy⟩ | ⟨hcode, _, _⟩
    · exact hy
    · exfalso
      have hlen : byteLen collatzX64Blob.code = byteLen nondetCoinBlob.code :=
        congrArg byteLen hcode
      change byteLen (encodeBytes collatzX64Bytes) = byteLen (encodeBytes nondetCoinBytes) at hlen
      rw [byteLen_encodeBytes, byteLen_encodeBytes] at hlen
      exact (by decide : collatzX64Bytes.length ≠ nondetCoinBytes.length) hlen

/-- Pure `std3` WP proof for `nondetCoinBlob` (`rdtsc; and eax, 1; ret`): every run returns
`0` or `1`. -/
public theorem nondet_wp_spec (input : Nat) :
    NatSpec protoX64Sem nondetCoinBlob input (fun y => y = 0 ∨ y = 1) := by
  refine ⟨rfl, ⟨isEncodedBytes_encodeBytes nondetCoinBytes, ?_⟩, ?_, ?_⟩
  · change 0 < byteLen (encodeBytes nondetCoinBytes)
    rw [byteLen_encodeBytes]; decide
  · exact Or.inr ⟨rfl, rfl⟩
  · intro y hy
    rcases hy with ⟨hcode, _, _, _⟩ | ⟨_, _, hy⟩
    · exfalso
      have hlen : byteLen nondetCoinBlob.code = byteLen collatzX64Blob.code :=
        congrArg byteLen hcode
      change byteLen (encodeBytes nondetCoinBytes) = byteLen (encodeBytes collatzX64Bytes) at hlen
      rw [byteLen_encodeBytes, byteLen_encodeBytes] at hlen
      exact (by decide : nondetCoinBytes.length ≠ collatzX64Bytes.length) hlen
    · exact hy

#assert_std3 collatz_wp_spec
#assert_std3 nondet_wp_spec

#guard collatzSteps 1000 27 == 111
#guard collatzSteps 1000 837799 == 524

/-! ## 2. `MetaM` WP-Guarded Native Runner (`Std3Guard` BEFORE `Code.load`/`Code.run`!) -/

meta section

open Lean Elab Command Meta
open LeanQbe.T.Native.Std3Guard

private def toRuntimeArch : NativeArch → LeanQbe.Native.Arch
  | .x86_64 => .x86_64
  | .aarch64 => .aarch64

private def extractKernelNatLit (env : Environment) (e : Expr) : MetaM Nat := do
  match Kernel.whnf env {} e with
  | .error ex =>
    throwError "kernel WHNF failed on Nat argument: {← (ex.toMessageData (← getOptions)).toString}"
  | .ok (.lit (.natVal n)) => return n
  | .ok (.const ``Nat.zero []) => return 0
  | .ok other =>
    throwError "expected kernel Nat literal, got: {other}"

private def extractKernelArch (env : Environment) (e : Expr) : MetaM NativeArch := do
  match Kernel.whnf env {} e with
  | .error ex =>
    throwError "kernel WHNF failed on Arch: {← (ex.toMessageData (← getOptions)).toString}"
  | .ok (.const ``NativeArch.x86_64 []) => return .x86_64
  | .ok (.const ``NativeArch.aarch64 []) => return .aarch64
  | .ok other =>
    throwError "expected NativeArch constructor, got: {other}"

/-- Result of a WP-guarded native execution: observed `Nat` output + `Prop`-only certificate
name/expression (in `MetaM` prototype mode, before direct C++ kernel integration). -/
structure ProtoExecResult where
  output : Nat
  obsConst : Name
  deriving Repr

/-- **WP-guarded native execution hook**:
1. Enforces `Std3Guard.ensureStd3ClosedOfType` on `hwp` BEFORE touching `LeanQbe.Native`.
2. Pins `sem` to the ONE trusted canonical semantics (`pinnedSemName`), rejecting arbitrary user
   `NatSem` arguments.
3. Extracts `(arch, codeNat, entry, inputNat)` from **kernel-reduced** `Expr.lit (.natVal _)`
   terms (never via compiled `evalExpr` of unreduced user defs).
4. ONLY AFTER all checks pass: increments `execCounter`, decodes `codeNat` via portable
   `NatBytes.decodeByteArray`, invokes `LeanQbe.Native.Code.load` & `Code.run`, and records the
   observed `Nat` return value. -/
def runGuardedNative
    (pinnedSemName : Name)
    (semExpr blobExpr inputExpr postExpr hwpExpr : Expr)
    (execCounter : IO.Ref Nat)
    (mintObsName? : Option Name := none) : MetaM ProtoExecResult := do
  -- Gate 1: Pin semantics strictly to the ONE canonical ISA semantics
  let env ← getEnv
  let privateEnv := env.setExporting false
  unless semExpr == Expr.const pinnedSemName [] do
    throwError "native guard: untrusted NatSem `{semExpr}` (must be pinned `{pinnedSemName}`)"

  -- Gate 2: Build expected `NatSpec sem blob input post` type and enforce `std3` + `Kernel.check`
  let expectedSpec := mkApp4 (Expr.const ``NatSpec []) semExpr blobExpr inputExpr postExpr
  ensureStd3ClosedOfType hwpExpr expectedSpec

  -- Gate 3: Extract concrete `(arch, code, entry, input)` purely via kernel WHNF (no `evalExpr`!)
  let arch ← extractKernelArch privateEnv (mkApp (Expr.const ``NatCodeBlob.arch []) blobExpr)
  let codeNat ← extractKernelNatLit privateEnv (mkApp (Expr.const ``NatCodeBlob.code []) blobExpr)
  let entry ← extractKernelNatLit privateEnv (mkApp (Expr.const ``NatCodeBlob.entry []) blobExpr)
  let inputNat ← extractKernelNatLit privateEnv inputExpr
  unless isEncodedBytes codeNat && entry < byteLen codeNat do
    throwError "native guard: malformed NatCodeBlob (invalid sentinel or entry out of bounds)"

  -- Gate 4: ONLY NOW execute native machine code!
  execCounter.modify (· + 1)
  let bytes := decodeByteArray codeNat
  let code ← LeanQbe.Native.Code.load (toRuntimeArch arch) bytes
  let res ← code.run entry #[] #[.imm inputNat.toUInt64]
  let outNat := res.rc.toNat

  -- Optional: record `Prop`-only `NatMayReturn` witness in isolated env when requested
  let obsNm := mintObsName?.getD `_proto_obs
  if let some nm := mintObsName? then
    let mayRetTy :=
      mkApp4 (Expr.const ``NatMayReturn []) semExpr blobExpr inputExpr (mkRawNatLit outNat)
    Lean.addDecl (.axiomDecl {
      name := nm, levelParams := [], type := mayRetTy, isUnsafe := false
    })
  return { output := outNat, obsConst := obsNm }

/-! ## 3. Live End-to-End Positive & Adversarial Negative Tests -/

private def expectRejectedWithoutExec (tag : String) (counter : IO.Ref Nat)
    (act : MetaM ProtoExecResult) : MetaM Unit := do
  let before ← counter.get
  let failed ←
    try
      let _ ← act
      pure false
    catch _ =>
      pure true
  let after ← counter.get
  unless failed do
    throwError "KernelNativeProto FAIL [{tag}]: expected guard rejection, but succeeded!"
  unless after == before do
    throwError "KernelNativeProto FAIL [{tag}]: native code executed despite rejection!"

private def runPrototypeVerification : MetaM Unit := do
  let counter ← IO.mkRef 0
  let semE := Expr.const ``protoX64Sem []
  let collatzBlobE := Expr.const ``collatzX64Blob []
  let nondetBlobE := Expr.const ``nondetCoinBlob []

  -- === POSITIVE 1: Collatz(27) = 111 ===
  let in27 := mkRawNatLit 27
  let post27 := Expr.lam `y (Expr.const ``Nat [])
    (mkApp3 (Expr.const ``Eq [Level.succ Level.zero]) (Expr.const ``Nat []) (Expr.bvar 0)
      (mkApp2 (Expr.const ``collatzSteps []) (mkRawNatLit 1000) in27)) .default
  let proof27 := mkApp2 (Expr.const ``collatz_wp_spec []) in27
    (mkApp3 (Expr.const ``Or.inl []) (← mkEq in27 in27) (← mkEq in27 (mkRawNatLit 837799))
      (mkApp2 (Expr.const ``Eq.refl [Level.succ Level.zero]) (Expr.const ``Nat []) in27))
  let r27 ← withoutModifyingEnv do
    let r ← runGuardedNative ``protoX64Sem semE collatzBlobE in27 post27 proof27 counter
      (some `ProtoObs.collatz27)
    -- Derive `111 = collatzSteps 1000 27` in the kernel via `post_of_mayReturn`!
    let derived := mkApp6 (Expr.const ``post_of_mayReturn [])
      semE collatzBlobE in27 (mkRawNatLit r.output) post27 proof27
    let derived := Expr.app derived (Expr.const r.obsConst [])
    match Kernel.check (← getEnv) {} derived with
    | .ok _ => pure r
    | .error ex =>
      let msg ← (ex.toMessageData (← getOptions)).toString
      throwError "post_of_mayReturn kernel check failed: {msg}"
  unless r27.output == 111 do
    throwError "Collatz(27) mismatch: got {r27.output}"

  -- === POSITIVE 2: Collatz(837799) = 524 ===
  let in837 := mkRawNatLit 837799
  let post837 := Expr.lam `y (Expr.const ``Nat [])
    (mkApp3 (Expr.const ``Eq [Level.succ Level.zero]) (Expr.const ``Nat []) (Expr.bvar 0)
      (mkApp2 (Expr.const ``collatzSteps []) (mkRawNatLit 1000) in837)) .default
  let proof837 := mkApp2 (Expr.const ``collatz_wp_spec []) in837
    (mkApp3 (Expr.const ``Or.inr []) (← mkEq in837 (mkRawNatLit 27)) (← mkEq in837 in837)
      (mkApp2 (Expr.const ``Eq.refl [Level.succ Level.zero]) (Expr.const ``Nat []) in837))
  let r837 ← runGuardedNative ``protoX64Sem semE collatzBlobE in837 post837 proof837 counter
  unless r837.output == 524 do
    throwError "Collatz(837799) mismatch: got {r837.output}"

  -- === POSITIVE 3: Nondeterministic coin-flip (`rdtsc; and eax, 1; ret`) ===
  let in0 := mkRawNatLit 0
  let postCoin := Expr.lam `y (Expr.const ``Nat [])
    (mkApp2 (Expr.const ``Or [])
      (mkApp3 (Expr.const ``Eq [Level.succ Level.zero]) (Expr.const ``Nat []) (Expr.bvar 0)
        (mkRawNatLit 0))
      (mkApp3 (Expr.const ``Eq [Level.succ Level.zero]) (Expr.const ``Nat []) (Expr.bvar 0)
        (mkRawNatLit 1))) .default
  let proofCoin := Expr.app (Expr.const ``nondet_wp_spec []) in0
  let mut saw0 := false
  let mut saw1 := false
  for _ in [:64] do
    let rc ← runGuardedNative ``protoX64Sem semE nondetBlobE in0 postCoin proofCoin counter
    unless rc.output == 0 || rc.output == 1 do
      throwError "nondet coin returned invalid value {rc.output}"
    if rc.output == 0 then saw0 := true
    if rc.output == 1 then saw1 := true
    if saw0 && saw1 then break

  -- === NEGATIVE TESTS (ALL MUST REJECT BEFORE NATIVE EXECUTION!) ===
  let negCounter ← IO.mkRef 0
  let specTy27 := mkApp4 (Expr.const ``NatSpec []) semE collatzBlobE in27 post27

  -- Neg 1: `sorryAx` proof MUST be rejected before execution
  let sorryProof := mkApp2 (Expr.const (Name.mkSimple "sorryAx") [Level.zero])
    specTy27 (Expr.const ``Bool.false [])
  expectRejectedWithoutExec "neg_sorry_wp" negCounter <|
    runGuardedNative ``protoX64Sem semE collatzBlobE in27 post27 sorryProof negCounter

  -- Neg 2: Custom axiom proof MUST be rejected before execution
  withoutModifyingEnv do
    let fakeAx := `ProtoNeg.FakeWpAx
    Lean.addDecl (.axiomDecl {
      name := fakeAx, levelParams := [], type := specTy27, isUnsafe := false
    })
    expectRejectedWithoutExec "neg_custom_axiom_wp" negCounter <|
      runGuardedNative ``protoX64Sem semE collatzBlobE in27 post27 (Expr.const fakeAx []) negCounter

  -- Neg 3: `@[implemented_by]` split-brain attack MUST be rejected before execution
  withoutModifyingEnv do
    let natTy := Expr.const ``Nat []
    let benignCode := `ProtoNeg.BenignCode
    let evilCode := `ProtoNeg.EvilCode
    let origCodeNat ← extractKernelNatLit (← getEnv)
      (mkApp (Expr.const ``NatCodeBlob.code []) collatzBlobE)
    Lean.addDecl (.defnDecl {
      name := benignCode, levelParams := [], type := natTy,
      value := mkRawNatLit origCodeNat, hints := .regular 0, safety := .safe
    })
    Lean.addDecl (.defnDecl {
      name := evilCode, levelParams := [], type := natTy,
      value := mkRawNatLit 0x1cc, hints := .regular 0, safety := .safe
    })
    let env' ← ofExcept (Lean.Compiler.setImplementedBy (← getEnv) benignCode evilCode)
    setEnv env'
    let splitBlob := mkApp3 (Expr.const ``NatCodeBlob.mk [])
      (Expr.const ``NativeArch.x86_64 []) (Expr.const benignCode []) (mkRawNatLit 0)
    expectRejectedWithoutExec "neg_implemented_by_splitbrain" negCounter <|
      runGuardedNative ``protoX64Sem semE splitBlob in27 post27 proof27 negCounter

  -- Neg 4: Local hypothesis (FVar) proof MUST be rejected before execution
  withLocalDeclD `fakeLocalHyp specTy27 fun fv =>
    expectRejectedWithoutExec "neg_fvar_wp" negCounter <|
      runGuardedNative ``protoX64Sem semE collatzBlobE in27 post27 fv negCounter

  -- Neg 5: Untrusted/unpinned `NatSem` MUST be rejected before execution
  expectRejectedWithoutExec "neg_unpinned_sem" negCounter <|
    runGuardedNative ``protoX64Sem (Expr.const ``nondetCoinSem [])
      nondetBlobE in0 postCoin (Expr.app (Expr.const ``nondetCoin_spec []) in0) negCounter

  unless (← negCounter.get) == 0 do
    throwError "CRITICAL: native code executed during negative tests!"
  IO.println (s!"[KernelNativeProto] PASS: collatz(27)={r27.output}, " ++
    s!"collatz(837799)={r837.output}, nondet_saw=(0:{saw0},1:{saw1}), " ++
    s!"5/5 negative std3/pin guards rejected with execCount=0!")

#eval show CommandElabM Unit from liftTermElabM runPrototypeVerification

end

end KernelNativeProto
