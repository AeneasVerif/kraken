module

public import LeanQbe.T.Interp.Bridge
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Notation

/-!
# Ground Definitional Conservativity & `EnvPinned` Metadata (`LeanQbe.T.Interp.Conservativity`)

Tier-0 (`<= std3`, `0` ISA imports, `0` `FastInterp`/`LeanQbeNative` imports, `0` `unsafe`)
definitional conservativity framework, `EnvPinned` closure metadata, and concrete ground CIC
`t_kernel_rfl` reduction witnesses for `LK-1`:

1. **Abstract CIC Ground Definitional Adequacy (`CicGroundModel`, Layer 3 Step 3c Interface):**
   - `CicGroundModel` is an **abstract Step-3c interface** packaging unmodified-CIC (`lean4lean`)
     ground $\beta\delta\iota\zeta$ adequacy obligations (to be instantiated against `lean4lean`
     in `LK-2`/`LK-4`, and exercised on a concrete non-trivial ground reduction model in
     `InterpSpecTest.lean`), explicitly threading Mode V's 6th proof argument `hSafe` + `HasType`
     judgment and Mode S's `.trapped kind` outcomes.
   - `interpSpec_ground_defeq_conservative`, `interpSafe_ground_defeq_conservative`, &
     `interpSafe_trapped_ground_defeq_conservative`: pure structural evaluation lifts ground
     outcomes into unmodified CIC `IsDefEq` under `EnvPinned` with zero new defeq axioms.
   - `jitReduce_sound_of_stepUb`, `jitSfiReduce_sound_of_stepUb`, &
     `jitSfiReduce_trapped_sound_of_stepUb`: full Layer 3 (`3a+3b+3c`) composition from
     `JitStepUbRefines` / `JitSfiStepUbRefines` + `ByteSem` return + `stepUb ≤ fuel` into
     unmodified CIC `IsDefEq`.
2. **Canonical `EnvPinned` Closure Metadata (`InterpSpecPin`, `canonicalInterpSpecPin`):**
   - Freezes trigger signatures, `NON_GROUND_MASK = 0xFFFFFF0000000000`, wire magic (`LQB0\x01`),
     `.rodata` tag (`0x52`), memory geometry (`arenaBase`, `arenaPageStride`, `guestStackTop`),
     stack budget & guard gap (`defaultSfiStackBytes`, `stackGuardBytes`), core semantics/decoder
     entrypoints + `ConstDigestEntry` declaration metadata (`declDigests`), forbidden
     non-conservative constants (`WellFounded.fix`, `Acc.rec`, `Lean.ofReduceBool`, etc.), and
     complete structural FNV-1a metadata digest verified by `InterpSpecPin.wellFormed` (with
     cryptographic SHA-256 `ConstantInfo` Merkle body/type hashing in `LK-2`/`LK-4`).
3. **Concrete Ground Definitional Adequacy Witnesses (`t_kernel_rfl`, `<= std3`):**
   - Mode V loop (`sumToMod`), `LQB0\x01` I/O (`copyDoubleMod`), `.rodata` + `.stackalloc` +
     `8`-arg callee (`fidelityMod`) + non-empty `.rodata` roundtrips (`decodeFlatBytes` /
     `decodeLqb0FlatBytes`), `.stackalloc` straddling / inter-frame overflow / outer-frame access /
     oversized stack budget / read-only input slice traps, and Mode S SFI traps.
-/

set_option autoImplicit false

namespace LeanQbe.T.Interp

open LeanQbe.T LeanQbe.T.Native

/-! ## 1. Abstract CIC Ground Definitional Adequacy Interface (`Layer 3 Step 3c`) -/

/-- **Abstract Step-3c Interface** for unmodified CIC (`lean4lean` `VEnv`/`VExpr`/`HasType`/
`IsDefEq`) packaging the ground $\beta\delta\iota\zeta$ adequacy obligations of the pure
structurally-recursive `InterpSpec` entrypoints when the environment passes `EnvPinned`.
Intended to be instantiated against `lean4lean` in `LK-2`/`LK-4` (and instantiated on a concrete
non-trivial ground reduction model `miniCicModel` in `InterpSpecTest.lean`). -/
public structure CicGroundModel where
  VEnv : Type
  VExpr : Type
  WF : VEnv → Prop
  EnvPinned : VEnv → Prop
  HasType : VEnv → VExpr → VExpr → Prop
  IsDefEq : VEnv → VExpr → VExpr → VExpr → Prop
  interpCallResultTy : VExpr
  sfiCallResultTy : VExpr
  /-- Translated proposition type `FlatCallSafe prog fn abi ins` for Mode V's 6th argument. -/
  trFlatCallSafe :
    (prog : SizedBytes) → (fn : Sym) → (abi : NativeAbi) →
    (ins : Array SizedBytes) → VExpr
  /-- Translated 6-argument Mode V call `runVerifiedFlatNat prog fn abi ins fuel hSafe`. -/
  trVerifiedCall :
    (prog : SizedBytes) → (fn : Sym) → (abi : NativeAbi) →
    (ins : Array SizedBytes) → (fuel : Nat) → (hSafe : VExpr) → VExpr
  trInterpOk : NativeObs → VExpr
  trSafeCall :
    (prog : SizedBytes) → (fn : Sym) → (abi : NativeAbi) →
    (ins : Array SizedBytes) → (fuel : Nat) → VExpr
  trSfiOk : NativeObs → VExpr
  trSfiTrapped : SfiTrapKind → VExpr
  /-- Pure $\beta\delta\iota\zeta$ ground adequacy obligation for Mode V (`runVerifiedFlatNat`),
  requiring a well-typed 6th proof term `hSafeTerm : FlatCallSafe prog fn abi ins`. -/
  betaDeltaIotaVerified :
    ∀ {E : VEnv}, WF E → EnvPinned E →
      ∀ {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
        {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs} {hSafeTerm : VExpr},
        HasType E hSafeTerm (trFlatCallSafe prog fn abi ins) →
        interpFlatBytesBackedge prog fn abi ins fuel = .ok obs →
        IsDefEq E (trVerifiedCall prog fn abi ins fuel hSafeTerm)
          (trInterpOk obs) interpCallResultTy
  /-- Pure $\beta\delta\iota\zeta$ ground adequacy obligation for Mode S `.ok` outcomes. -/
  betaDeltaIotaSafe :
    ∀ {E : VEnv}, WF E → EnvPinned E →
      ∀ {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
        {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs},
        runSafeFlatNat prog fn abi ins fuel = .ok obs →
        IsDefEq E (trSafeCall prog fn abi ins fuel) (trSfiOk obs) sfiCallResultTy
  /-- Pure $\beta\delta\iota\zeta$ ground adequacy obligation for Mode S `.trapped` outcomes. -/
  betaDeltaIotaSafeTrapped :
    ∀ {E : VEnv}, WF E → EnvPinned E →
      ∀ {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
        {ins : Array SizedBytes} {fuel : Nat} {kind : SfiTrapKind},
        runSafeFlatNat prog fn abi ins fuel = .trapped kind →
        IsDefEq E (trSafeCall prog fn abi ins fuel) (trSfiTrapped kind) sfiCallResultTy

/-- **Layer 3 Step 3c (Mode V Ground Definitional Conservativity):**
Under `M.WF E`, `M.EnvPinned E`, and a well-typed 6th proof argument `hSafeTerm`, any ground
`runVerifiedFlatNat ... = .ok obs` equation lifts into unmodified CIC `M.IsDefEq`. -/
public theorem interpSpec_ground_defeq_conservative (M : CicGroundModel)
    {E : M.VEnv} (hWF : M.WF E) (hPin : M.EnvPinned E)
    {prog : SizedBytes} {fn : Sym} {abi : NativeAbi} {ins : Array SizedBytes}
    {fuel : Nat} {obs : NativeObs} {hSafe : FlatCallSafe prog fn abi ins}
    {hSafeTerm : M.VExpr} (hTy : M.HasType E hSafeTerm (M.trFlatCallSafe prog fn abi ins))
    (heval : runVerifiedFlatNat prog fn abi ins fuel hSafe = .ok obs) :
    M.IsDefEq E (M.trVerifiedCall prog fn abi ins fuel hSafeTerm)
      (M.trInterpOk obs) M.interpCallResultTy :=
  M.betaDeltaIotaVerified hWF hPin hTy heval

/-- **Layer 3 Step 3c (Mode S `.ok` Ground Definitional Conservativity):**
Under `M.WF E` and `M.EnvPinned E`, any ground `runSafeFlatNat ... = .ok obs` equation lifts
into unmodified CIC `M.IsDefEq`. -/
public theorem interpSafe_ground_defeq_conservative (M : CicGroundModel)
    {E : M.VEnv} (hWF : M.WF E) (hPin : M.EnvPinned E)
    {prog : SizedBytes} {fn : Sym} {abi : NativeAbi} {ins : Array SizedBytes}
    {fuel : Nat} {obs : NativeObs}
    (heval : runSafeFlatNat prog fn abi ins fuel = .ok obs) :
    M.IsDefEq E (M.trSafeCall prog fn abi ins fuel) (M.trSfiOk obs) M.sfiCallResultTy :=
  M.betaDeltaIotaSafe hWF hPin heval

/-- **Layer 3 Step 3c (Mode S `.trapped` Ground Definitional Conservativity):**
Under `M.WF E` and `M.EnvPinned E`, any ground `runSafeFlatNat ... = .trapped kind` equation
lifts into unmodified CIC `M.IsDefEq`. -/
public theorem interpSafe_trapped_ground_defeq_conservative (M : CicGroundModel)
    {E : M.VEnv} (hWF : M.WF E) (hPin : M.EnvPinned E)
    {prog : SizedBytes} {fn : Sym} {abi : NativeAbi} {ins : Array SizedBytes}
    {fuel : Nat} {kind : SfiTrapKind}
    (heval : runSafeFlatNat prog fn abi ins fuel = .trapped kind) :
    M.IsDefEq E (M.trSafeCall prog fn abi ins fuel) (M.trSfiTrapped kind) M.sfiCallResultTy :=
  M.betaDeltaIotaSafeTrapped hWF hPin heval

/-- **Full Layer 3 Composition (Mode V: `ByteSem` + `stepUb ≤ fuel` → Unmodified CIC `IsDefEq`):**
Composes Steps `3a + 3b + 3c`, discharging `JitReduceSound` for Mode V native JIT execution. -/
public theorem jitReduce_sound_of_stepUb (M : CicGroundModel)
    {E : M.VEnv} (hWF : M.WF E) (hPin : M.EnvPinned E)
    {sem : NativeSem} {img : CodeImage} {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {domOk : NativeDom} {abiStep : NativeAbi} {decodeObs : NativeObs → JitObs}
    (href : JitStepUbRefines sem img prog fn abi domOk abiStep decodeObs)
    {ins : Array SizedBytes} {fuel : Nat} {rawObs : NativeObs}
    {hSafeTerm : M.VExpr} (hTy : M.HasType E hSafeTerm (M.trFlatCallSafe prog fn abi ins))
    (hdom : domOk (sizedInputs ins) = true)
    (hret : img.Returns sem fn abiStep (sizedInputs ins) rawObs)
    (hok : (decodeObs rawObs).status = .ok)
    (hle : (decodeObs rawObs).stepUb ≤ fuel) :
    M.IsDefEq E (M.trVerifiedCall prog fn abi ins fuel hSafeTerm)
      (M.trInterpOk (decodeObs rawObs).obs) M.interpCallResultTy :=
  M.betaDeltaIotaVerified hWF hPin hTy (jit_bytesem_implies_interpSpec href hdom hret hok hle)

/-- **Full Layer 3 Composition (Mode S `.ok`: `ByteSem` + `stepUb ≤ fuel` → CIC `IsDefEq`):**
Composes Steps `3a + 3b + 3c`, discharging `JitReduceSound` for Mode S SFI `.ok` execution. -/
public theorem jitSfiReduce_sound_of_stepUb (M : CicGroundModel)
    {E : M.VEnv} (hWF : M.WF E) (hPin : M.EnvPinned E)
    {sem : NativeSem} {img : CodeImage} {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {domOk : NativeDom} {abiStep : NativeAbi} {decodeObs : NativeObs → JitObs}
    (href : JitSfiStepUbRefines sem img prog fn abi domOk abiStep decodeObs)
    {ins : Array SizedBytes} {fuel : Nat} {rawObs : NativeObs}
    (hdom : domOk (sizedInputs ins) = true)
    (hret : img.Returns sem fn abiStep (sizedInputs ins) rawObs)
    (hok : (decodeObs rawObs).status = .ok)
    (hle : (decodeObs rawObs).stepUb ≤ fuel) :
    M.IsDefEq E (M.trSafeCall prog fn abi ins fuel)
      (M.trSfiOk (decodeObs rawObs).obs) M.sfiCallResultTy :=
  M.betaDeltaIotaSafe hWF hPin (jit_bytesem_implies_runSafeFlatNat href hdom hret hok hle)

/-- **Full Layer 3 Composition (Mode S `.trapped`: `ByteSem` + `stepUb ≤ fuel` → CIC `IsDefEq`):**
Composes Steps `3a + 3b + 3c`, discharging `JitReduceSound` for Mode S SFI `.trapped` execution. -/
public theorem jitSfiReduce_trapped_sound_of_stepUb (M : CicGroundModel)
    {E : M.VEnv} (hWF : M.WF E) (hPin : M.EnvPinned E)
    {sem : NativeSem} {img : CodeImage} {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {domOk : NativeDom} {abiStep : NativeAbi} {decodeObs : NativeObs → JitObs}
    (href : JitSfiStepUbRefines sem img prog fn abi domOk abiStep decodeObs)
    {ins : Array SizedBytes} {fuel : Nat} {rawObs : NativeObs} {kind : SfiTrapKind}
    (hdom : domOk (sizedInputs ins) = true)
    (hret : img.Returns sem fn abiStep (sizedInputs ins) rawObs)
    (htrap : (decodeObs rawObs).status = .trapped kind)
    (hle : (decodeObs rawObs).stepUb ≤ fuel) :
    M.IsDefEq E (M.trSafeCall prog fn abi ins fuel) (M.trSfiTrapped kind) M.sfiCallResultTy :=
  M.betaDeltaIotaSafeTrapped hWF hPin
    (jit_bytesem_implies_runSafeFlatNat_trapped href hdom hret htrap hle)

/-! ## 2. Canonical `EnvPinned` Transitive-Closure Metadata (`InterpSpecPin`) -/

/-- Supported kernel-hook trigger modes in `reduce_leanqbe_interp` (`LK-4..LK-6`). -/
public inductive InterpTriggerMode where
  | modeVFlat
  | modeSFlat
  | modeVLqb0
  | modeSLqb0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Pin metadata for a single kernel reduction trigger constant. -/
public structure InterpTriggerSpec where
  mode : InterpTriggerMode
  constName : String
  arity : Nat
  numUnivParams : Nat := 0
  requiresWellTypedProof : Bool
  wireFormat : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Expected `ConstantInfo` declaration kind for a pinned `InterpSpec` constant. -/
public inductive PinnedConstKind where
  | defnInfo
  | ctorInfo
  | recursorInfo
  | inductInfo
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Declaration metadata & structural digest tag pinned for one `InterpSpec` constant.
Cryptographic SHA-256 `ConstantInfo` Merkle body/type hashing runs against the live Lean
`Environment` in `LK-2`/`LK-4`; `InterpSpecTest.lean` performs live structural `ConstantInfo`
body+type verification against every entry here. -/
public structure ConstDigestEntry where
  constName : String
  kind : PinnedConstKind
  numUnivParams : Nat := 0
  requireNoExtern : Bool := true
  requireSafe : Bool := true
  constInfoDigestFnv64 : UInt64 := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Canonical transitive-closure pin metadata consumed by `LK-2`/`LK-4`'s `EnvPinned` checker
(`verify_interp_pin_cached`) to reject shadowed, mutated, or axiomatized environments. -/
public structure InterpSpecPin where
  specVersion : Nat
  nonGroundMask : UInt64
  lqb0WireMagic : List UInt8
  rodataTag : UInt8
  defaultSfiDepth : Nat
  defaultSfiStackBytes : Nat
  stackGuardBytes : Nat
  arenaBase : Nat
  arenaPageStride : Nat
  guestStackTop : Nat
  supportsRodata : Bool
  supportsStackAlloc : Bool
  unboundedInternalArity : Bool
  triggers : List InterpTriggerSpec
  coreEntrypoints : List String
  declDigests : List ConstDigestEntry
  constInfoHashScheme : String
  forbiddenConsts : List String
  allowedAxioms : List String
  metadataFnv64 : UInt64
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Exact `Expr.Data` bitmask matching `hasFVar` (bit 40), `hasExprMVar` (bit 41),
`hasLevelMVar` (bit 42), `hasLevelParam` (bit 43), and `looseBVarRange` (bits 44..63):
`(0xFULL << 40) | (~0ULL << 44) = 0xFFFFFF0000000000`. -/
@[expose] public def nonGroundMask : UInt64 :=
  ((0xF : UInt64) <<< 40) ||| ((~~~(0 : UInt64)) <<< 44)

public theorem nonGroundMask_eq : nonGroundMask = 0xFFFFFF0000000000 := by
  decide

/-- Kernel-native 8-bit XOR using only C++ kernel-reduced `Nat` arithmetic (`add`/`mul`/`div`/
`mod`), bit-identical to `Nat.xor (a % 256) (b % 256)` with zero `Nat.bitwise` recursion. -/
@[expose] public def xor8 (a b : Nat) : Nat :=
  let b0 := (a + b) % 2
  let b1 := (a / 2 + b / 2) % 2
  let b2 := (a / 4 + b / 4) % 2
  let b3 := (a / 8 + b / 8) % 2
  let b4 := (a / 16 + b / 16) % 2
  let b5 := (a / 32 + b / 32) % 2
  let b6 := (a / 64 + b / 64) % 2
  let b7 := (a / 128 + b / 128) % 2
  b0 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32 + b6 * 64 + b7 * 128

/-- Kernel-fast FNV-1a 64-bit fold of a single byte (`(h ^^^ (b % 256)) * FNV_PRIME mod 2^64`). -/
@[expose] public def fnv1a64ByteNat (h b : Nat) : Nat :=
  let lo := xor8 (h % 256) (b % 256)
  ((h - h % 256 + lo) * 0x100000001b3) % 0x10000000000000000

/-- Kernel-fast pure structural FNV-1a 64-bit step over `Nat` (`mod 2^64`). -/
@[expose] public def fnv1a64StepNat (h : Nat) : List UInt8 → Nat
  | [] => h
  | b :: rest => fnv1a64StepNat (fnv1a64ByteNat h b.toNat) rest

/-- Pure structural FNV-1a 64-bit digest over a byte list (used for deterministic pin tagging). -/
@[expose] public def fnv1a64Step (h : UInt64) (bs : List UInt8) : UInt64 :=
  UInt64.ofNat (fnv1a64StepNat h.toNat bs)

/-- Kernel-fast pure structural FNV-1a 64-bit fold of a 64-bit `Nat` (8 LE bytes). -/
@[expose] public def fnv1a64NatCore (h n : Nat) : Nat :=
  let h := fnv1a64ByteNat h n
  let h := fnv1a64ByteNat h (n / 256)
  let h := fnv1a64ByteNat h (n / 65536)
  let h := fnv1a64ByteNat h (n / 16777216)
  let h := fnv1a64ByteNat h (n / 4294967296)
  let h := fnv1a64ByteNat h (n / 1099511627776)
  let h := fnv1a64ByteNat h (n / 281474976710656)
  fnv1a64ByteNat h (n / 72057594037927936)

/-- Kernel-fast FNV-1a 64-bit fold of a `Bool`. -/
@[expose] public def fnv1a64BoolNat (h : Nat) (b : Bool) : Nat :=
  fnv1a64ByteNat h (if b then 1 else 0)

/-- Kernel-fast FNV-1a 64-bit fold of a NUL-terminated UTF-8 string. -/
@[expose] public def fnv1a64StringNat (h : Nat) (s : String) : Nat :=
  fnv1a64ByteNat (fnv1a64StepNat h s.toByteArray.data.toList) 0

/-- Kernel-fast FNV-1a 64-bit fold over a delimited list of strings. -/
@[expose] public def fnv1a64StringListNat : List String → Nat → Nat
  | [], h => fnv1a64ByteNat h 0xFF
  | s :: rest, h => fnv1a64StringListNat rest (fnv1a64StringNat h s)

/-- Pure structural FNV-1a 64-bit digest over a list of strings (NUL-separated). -/
@[expose] public def fnv1a64Strings (xs : List String) : UInt64 :=
  UInt64.ofNat (fnv1a64StringListNat xs 0xcbf29ce484222325)

/-- Canonical byte tag for `InterpTriggerMode`. -/
@[expose] public def triggerModeTag : InterpTriggerMode → UInt8
  | .modeVFlat => 1
  | .modeSFlat => 2
  | .modeVLqb0 => 3
  | .modeSLqb0 => 4

/-- Canonical byte tag for `PinnedConstKind`. -/
@[expose] public def constKindTag : PinnedConstKind → UInt8
  | .defnInfo => 1
  | .ctorInfo => 2
  | .recursorInfo => 3
  | .inductInfo => 4

/-- Canonical trigger specifications for `LK-1..LK-6`. -/
@[expose] public def canonicalInterpTriggers : List InterpTriggerSpec :=
  [ { mode := .modeVFlat
      constName := "LeanQbe.T.Interp.runVerifiedFlatNat"
      arity := 6
      numUnivParams := 0
      requiresWellTypedProof := true
      wireFormat := "FlatModule+OptRodata" }
    , { mode := .modeSFlat
        constName := "LeanQbe.T.Interp.runSafeFlatNat"
        arity := 5
        numUnivParams := 0
        requiresWellTypedProof := false
        wireFormat := "FlatModule+OptRodata" }
    , { mode := .modeVLqb0
        constName := "LeanQbe.T.Interp.runVerifiedLqb0Nat"
        arity := 6
        numUnivParams := 0
        requiresWellTypedProof := true
        wireFormat := "LQB0v1+OptRodata" }
    , { mode := .modeSLqb0
        constName := "LeanQbe.T.Interp.runSafeLqb0Nat"
        arity := 5
        numUnivParams := 0
        requiresWellTypedProof := false
        wireFormat := "LQB0v1+OptRodata" } ]

/-- Core pinned constant names defining the `InterpSpec` executable closure (semantics, decoders,
memory geometry, stack budget/guard, and Mode V / Mode S entrypoints). -/
@[expose] public def canonicalCoreEntrypoints : List String :=
  [ "LeanQbe.T.OpCode.eval?"
    , "LeanQbe.T.Native.decodeVarNat"
    , "LeanQbe.T.Native.decodeSym"
    , "LeanQbe.T.Native.decodeFlatFn"
    , "LeanQbe.T.Native.decodeFlatFnListAux"
    , "LeanQbe.T.Native.arenaBaseAddr"
    , "LeanQbe.T.Native.arenaStride"
    , "LeanQbe.T.defaultGuestSp"
    , "LeanQbe.T.checkStackAllocOk"
    , "LeanQbe.T.Interp.defaultSfiCallDepth"
    , "LeanQbe.T.Interp.defaultSfiStackBytes"
    , "LeanQbe.T.Interp.stackGuardBytes"
    , "LeanQbe.T.Interp.nextSpecStackSp"
    , "LeanQbe.T.Interp.decodeRodataSection"
    , "LeanQbe.T.Interp.decodeFlatModuleBytes"
    , "LeanQbe.T.Interp.decodeFlatBytes"
    , "LeanQbe.T.Interp.decodeLqb0FlatBytes"
    , "LeanQbe.T.Interp.SpecArena.init"
    , "LeanQbe.T.Interp.SpecArena.loadVal"
    , "LeanQbe.T.Interp.SpecArena.storeMem"
    , "LeanQbe.T.Interp.SpecArena.storeMemSfi"
    , "LeanQbe.T.Interp.SpecArena.readOuts"
    , "LeanQbe.T.Interp.lookupFnList"
    , "LeanQbe.T.Interp.evalStraight"
    , "LeanQbe.T.Interp.interpBackedge"
    , "LeanQbe.T.Interp.interpBackedgeCall"
    , "LeanQbe.T.Interp.evalStraightSfi"
    , "LeanQbe.T.Interp.interpSfiBackedge"
    , "LeanQbe.T.Interp.interpSfiBackedgeCall"
    , "LeanQbe.T.Interp.runVerifiedFlatNat"
    , "LeanQbe.T.Interp.runSafeFlatNat"
    , "LeanQbe.T.Interp.runVerifiedLqb0Nat"
    , "LeanQbe.T.Interp.runSafeLqb0Nat" ]

/-- Construct a deterministic canonical `ConstDigestEntry` for one pinned constant. -/
@[expose] public def ConstDigestEntry.mkCanonical (constName : String)
    (kind : PinnedConstKind := .defnInfo) (numUnivParams : Nat := 0) : ConstDigestEntry :=
  let h0 := fnv1a64StringNat 0xcbf29ce484222325 constName
  let h1 := fnv1a64ByteNat h0 (constKindTag kind).toNat
  let h2 := fnv1a64NatCore h1 numUnivParams
  let h3 := fnv1a64BoolNat (fnv1a64BoolNat h2 true) true
  { constName := constName
    kind := kind
    numUnivParams := numUnivParams
    requireNoExtern := true
    requireSafe := true
    constInfoDigestFnv64 := UInt64.ofNat h3 }

/-- Canonical declaration metadata entries for every core `InterpSpec` entrypoint. -/
@[expose] public def canonicalDeclDigests : List ConstDigestEntry :=
  canonicalCoreEntrypoints.map fun nm => ConstDigestEntry.mkCanonical nm .defnInfo 0

/-- Constants strictly forbidden in the transitive executable closure of `InterpSpec`. -/
@[expose] public def canonicalForbiddenConsts : List String :=
  [ "WellFounded.fix"
    , "WellFounded.fixF"
    , "WellFounded.extrinsicFix"
    , "Acc.rec"
    , "Lean.ofReduceBool"
    , "Lean.ofReduceNat"
    , "Lean.trustCompiler"
    , "sorryAx" ]

/-- Kernel-fast pure structural FNV-1a 64-bit fold over EVERY field of every `InterpTriggerSpec`. -/
@[expose] public def fnv1a64TriggersNat (ts : List InterpTriggerSpec) (h : Nat) : Nat :=
  match ts with
  | [] => fnv1a64ByteNat h 0xFE
  | t :: rest =>
    let h1 := fnv1a64ByteNat h (triggerModeTag t.mode).toNat
    let h2 := fnv1a64StringNat h1 t.constName
    let h3 := fnv1a64NatCore (fnv1a64NatCore h2 t.arity) t.numUnivParams
    let h4 := fnv1a64BoolNat h3 t.requiresWellTypedProof
    let h5 := fnv1a64StringNat h4 t.wireFormat
    fnv1a64TriggersNat rest h5

/-- Pure structural FNV-1a 64-bit fold over EVERY field of every `InterpTriggerSpec`. -/
@[expose] public def fnv1a64Triggers (ts : List InterpTriggerSpec) (h : UInt64) : UInt64 :=
  UInt64.ofNat (fnv1a64TriggersNat ts h.toNat)

/-- Kernel-fast pure structural FNV-1a 64-bit fold over EVERY field of every `ConstDigestEntry`. -/
@[expose] public def fnv1a64DeclDigestsNat (ds : List ConstDigestEntry) (h : Nat) : Nat :=
  match ds with
  | [] => fnv1a64ByteNat h 0xFD
  | d :: rest =>
    let h1 := fnv1a64StringNat h d.constName
    let h2 := fnv1a64ByteNat h1 (constKindTag d.kind).toNat
    let h3 := fnv1a64NatCore h2 d.numUnivParams
    let h4 := fnv1a64BoolNat (fnv1a64BoolNat h3 d.requireNoExtern) d.requireSafe
    let h5 := fnv1a64NatCore h4 d.constInfoDigestFnv64.toNat
    fnv1a64DeclDigestsNat rest h5

/-- Compute the complete structural FNV-1a 64-bit digest over EVERY field of `InterpSpecPin`
(excluding `metadataFnv64` itself) so any single-field tampering invalidates `wellFormed`. -/
@[expose] public def InterpSpecPin.computeMetadataFnv64 (p : InterpSpecPin) : UInt64 :=
  let h := 0xcbf29ce484222325
  let h := fnv1a64NatCore h p.specVersion
  let h := fnv1a64NatCore h p.nonGroundMask.toNat
  let h := fnv1a64StepNat (fnv1a64NatCore h p.lqb0WireMagic.length) p.lqb0WireMagic
  let h := fnv1a64ByteNat h p.rodataTag.toNat
  let h := fnv1a64NatCore h p.defaultSfiDepth
  let h := fnv1a64NatCore h p.defaultSfiStackBytes
  let h := fnv1a64NatCore h p.stackGuardBytes
  let h := fnv1a64NatCore h p.arenaBase
  let h := fnv1a64NatCore h p.arenaPageStride
  let h := fnv1a64NatCore h p.guestStackTop
  let h := fnv1a64BoolNat (fnv1a64BoolNat (fnv1a64BoolNat h p.supportsRodata) p.supportsStackAlloc)
    p.unboundedInternalArity
  let h := fnv1a64TriggersNat p.triggers h
  let h := fnv1a64StringListNat p.coreEntrypoints h
  let h := fnv1a64DeclDigestsNat p.declDigests h
  let h := fnv1a64StringNat h p.constInfoHashScheme
  let h := fnv1a64StringListNat p.forbiddenConsts h
  UInt64.ofNat (fnv1a64StringListNat p.allowedAxioms h)

/-- Base canonical `InterpSpecPin` before stamping `metadataFnv64`. -/
@[expose] public def canonicalInterpSpecPinBase : InterpSpecPin :=
  { specVersion := 1
    nonGroundMask := nonGroundMask
    lqb0WireMagic := lqb0Magic
    rodataTag := rodataSectionTag
    defaultSfiDepth := defaultSfiCallDepth
    defaultSfiStackBytes := defaultSfiStackBytes
    stackGuardBytes := stackGuardBytes
    arenaBase := arenaBaseAddr
    arenaPageStride := arenaStride 0
    guestStackTop := defaultGuestSp
    supportsRodata := true
    supportsStackAlloc := true
    unboundedInternalArity := true
    triggers := canonicalInterpTriggers
    coreEntrypoints := canonicalCoreEntrypoints
    declDigests := canonicalDeclDigests
    constInfoHashScheme := "fnv1a64-pin+lk2-sha256-constinfo"
    forbiddenConsts := canonicalForbiddenConsts
    allowedAxioms := ["propext", "Classical.choice", "Quot.sound"]
    metadataFnv64 := 0 }

/-- Canonical `LK-1` `InterpSpecPin` metadata descriptor ready for `LK-2`/`LK-4` `EnvPinned`. -/
@[expose] public def canonicalInterpSpecPin : InterpSpecPin :=
  { canonicalInterpSpecPinBase with
    metadataFnv64 := canonicalInterpSpecPinBase.computeMetadataFnv64 }

/-- Decidable structural & tamper-detection check on an `InterpSpecPin`. -/
@[expose] public def InterpSpecPin.wellFormed (p : InterpSpecPin) : Bool :=
  p.specVersion == 1 &&
  p.nonGroundMask == 0xFFFFFF0000000000 &&
  p.lqb0WireMagic == lqb0Magic &&
  p.rodataTag == rodataSectionTag &&
  p.defaultSfiDepth == defaultSfiCallDepth &&
  p.defaultSfiStackBytes == LeanQbe.T.Interp.defaultSfiStackBytes &&
  p.stackGuardBytes == LeanQbe.T.Interp.stackGuardBytes &&
  p.arenaBase == arenaBaseAddr &&
  p.arenaPageStride == arenaStride 0 &&
  p.guestStackTop == defaultGuestSp &&
  p.supportsRodata &&
  p.supportsStackAlloc &&
  p.unboundedInternalArity &&
  p.triggers.length == 4 &&
  p.triggers.all (fun t => t.numUnivParams == 0 && (t.arity == 5 || t.arity == 6)) &&
  !p.declDigests.isEmpty &&
  p.declDigests.length == p.coreEntrypoints.length &&
  p.declDigests.all (fun d => d.constInfoDigestFnv64 != 0 && d.requireSafe) &&
  p.allowedAxioms == ["propext", "Classical.choice", "Quot.sound"] &&
  (let h := p.metadataFnv64
   h != 0 && h == p.computeMetadataFnv64)

public theorem canonicalInterpSpecPin_wellFormed :
    canonicalInterpSpecPin.wellFormed = true := by
  t_kernel_rfl

/-! ## 3. Concrete Ground Definitional Adequacy Witnesses (`t_kernel_rfl`, `<= std3`) -/

/-- Witness 1: Loop summing `1..n` (backedge fuel exactness: `n` iterations need `n + 1` jumps). -/
@[expose] public def sumToFn : Fn := tqbe $sum_to(%n:l) -> l {
  loop @lp(%i:l = %n, %acc:l = 0) {
    %done =b ceql %i, 0
    jnz %done, { ret %acc }, {
      %acc1 =l add %acc, %i
      %i1 =l sub %i, 1
      continue @lp(%i1, %acc1)
    }
  }
}

@[expose] public def sumToMod : Module := ⟨[sumToFn], [], [], []⟩
@[expose] public def sumToProg : SizedBytes := encodeModuleToSizedBytes sumToMod
@[expose] public def sumToAbi (n : UInt64) : NativeAbi := NativeAbi.ofArgs #[.imm n]

public theorem sumTo_fuel10_outOfFuel :
    interpFlatBytesBackedge sumToProg "sum_to" (sumToAbi 10) #[] 10 = .outOfFuel := by
  t_kernel_rfl

public theorem sumTo_fuel11_ok :
    interpFlatBytesBackedge sumToProg "sum_to" (sumToAbi 10) #[] 11 =
      .ok { rc := 55#64, outs := #[] } := by
  t_kernel_rfl

public theorem sumTo_safe : FlatCallSafe sumToProg "sum_to" (sumToAbi 10) #[] :=
  ⟨11, { rc := 55#64, outs := #[] }, sumTo_fuel11_ok⟩

/-- Ground definitional adequacy of Mode V `runVerifiedFlatNat` via pure CIC `t_kernel_rfl`! -/
public theorem sumTo_verified_rfl :
    runVerifiedFlatNat sumToProg "sum_to" (sumToAbi 10) #[] 11 sumTo_safe =
      .ok { rc := 55#64, outs := #[] } := by
  t_kernel_rfl

/-- Monotone-fuel upper-bound corollary on `sumToMod` (`11 ≤ 1000` with zero re-execution!). -/
public theorem sumTo_verified_fuel1000 :
    runVerifiedFlatNat sumToProg "sum_to" (sumToAbi 10) #[] 1000 sumTo_safe =
      .ok { rc := 55#64, outs := #[] } :=
  runFlatNat_mono (by decide : 11 ≤ 1000) sumTo_verified_rfl

/-- Witness 2: `LQB0\x01`-framed program reading input buffer byte `in[0]` and writing `2 * in[0]`
to scratch output buffer `scr[0]`. -/
@[expose] public def copyDoubleFn : Fn where
  name := "copy_double"
  as := [i64, i64]
  rs := [i64]
  body _ _ := fun (inP, scrP, ()) =>
    .load i8 (.var inP) fun b =>
    .let_ ⟨.add i8, (.var b, .var b, ())⟩ fun (b2, ()) =>
    .store (t := i8) (.var b2) (.var scrP)
      (.ret (.imm 1#64, ()))

@[expose] public def copyDoubleMod : Module := ⟨[copyDoubleFn], [], [], []⟩
@[expose] public def copyDoubleLqb0Prog : SizedBytes := encodeLqb0Module copyDoubleMod
@[expose] public def copyDoubleAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .scratchPtr 0] #[4] #[(0, 1)]
@[expose] public def copyDoubleIns : Array SizedBytes := #[SizedBytes.ofList [21]]

public theorem copyDouble_lqb0_safe :
    Lqb0CallSafe copyDoubleLqb0Prog "copy_double" copyDoubleAbi copyDoubleIns :=
  ⟨0, { rc := 1#64, outs := #[[42]] }, by t_kernel_rfl⟩

/-- Ground definitional adequacy of Mode V `runVerifiedLqb0Nat` (`LQB0\x01` + scratch outputs!). -/
public theorem copyDouble_lqb0_verified_rfl :
    runVerifiedLqb0Nat copyDoubleLqb0Prog "copy_double" copyDoubleAbi copyDoubleIns 0
      copyDouble_lqb0_safe = .ok { rc := 1#64, outs := #[[42]] } := by
  t_kernel_rfl

/-- Witness 3: Porting-fidelity showcase exercising `.rodata` (`RO-1..5`), lexical `.stackalloc`
(`SA-1..4`), and an `8`-argument (`>6`, `IC-5`) internal callee in a single module! -/
@[expose] public def sum8Fn : Fn :=
  tqbe $sum8(%a0:l, %a1:l, %a2:l, %a3:l, %a4:l, %a5:l, %a6:l, %a7:l) -> l {
    %s01 =l add %a0, %a1
    %s23 =l add %a2, %a3
    %s45 =l add %a4, %a5
    %s67 =l add %a6, %a7
    %s03 =l add %s01, %s23
    %s47 =l add %s45, %s67
    %tot =l add %s03, %s47
    ret %tot
  }

@[expose] public def fidelityEntryFn : Fn where
  name := "fidelity_entry"
  as := []
  rs := [i64]
  body _ _ := fun () =>
    .roAddr "ro_tbl" fun tbl =>
    .load i8 (.var tbl) fun b0 =>
    .let_ ⟨.add i64, (.var tbl, .imm 1#64, ())⟩ fun (p1, ()) =>
    .load i8 (.var p1) fun b1 =>
    .let_ ⟨.zext 8 64, (.var b0, ())⟩ fun (v0, ()) =>
    .let_ ⟨.zext 8 64, (.var b1, ())⟩ fun (v1, ()) =>
    .stackalloc 16 8 (ts := [i64])
      (fun sp done =>
        .store (t := i64) (.var v0) (.var sp)
          (.load i64 (.var sp) fun ld =>
           .call "sum8" (as := [i64, i64, i64, i64, i64, i64, i64, i64]) (bs := [i64])
             (.var ld, .var v1, .imm 3#64, .imm 4#64, .imm 5#64, .imm 6#64, .imm 7#64, .imm 8#64,
               ())
             fun (s, ()) => .jump done (.var s, ())))
      (fun (sv, ()) => .ret (.var sv, ()))

@[expose] public def roWriteFn : Fn where
  name := "ro_write"
  as := []
  rs := [i64]
  body _ _ := fun () =>
    .roAddr "ro_tbl" fun tbl =>
    .store (t := i8) (.imm 99#8) (.var tbl)
      (.ret (.imm 0#64, ()))

@[expose] public def fidelityRodata : RodataDef :=
  RodataDef.ofBytes "ro_tbl" (ByteArray.mk #[10, 20, 30, 40]) 8

@[expose] public def fidelityMod : Module :=
  ⟨[sum8Fn, fidelityEntryFn, roWriteFn], [], [], [fidelityRodata]⟩

@[expose] public def fidelityProg : SizedBytes := encodeModuleToSizedBytes fidelityMod
@[expose] public def fidelityAbi : NativeAbi := NativeAbi.ofArgs #[]

/-- Ground `t_kernel_rfl` witness: `.rodata` (`10, 20`) + lexical `.stackalloc` + `8`-arg callee
(`10 + 20 + 3 + 4 + 5 + 6 + 7 + 8 = 63`) reduces purely in Lean's unmodified CIC kernel! -/
public theorem fidelity_modeS_rfl :
    runSafeFlatNat fidelityProg "fidelity_entry" fidelityAbi #[] 4 =
      .ok { rc := 63#64, outs := #[] } := by
  t_kernel_rfl

public theorem fidelity_modeV_safe :
    FlatCallSafe fidelityProg "fidelity_entry" fidelityAbi #[] :=
  flatCallSafe_of_runSafeFlatNat_ok fidelity_modeS_rfl

public theorem fidelity_modeV_rfl :
    runVerifiedFlatNat fidelityProg "fidelity_entry" fidelityAbi #[] 4 fidelity_modeV_safe =
      .ok { rc := 63#64, outs := #[] } :=
  runSafeFlatNat_ok_eq_verified fidelity_modeS_rfl fidelity_modeV_safe

/-- Ground `t_kernel_rfl` witness: writing to immutable `.rodata` traps cleanly as `.oobMem`
under Mode S (SLRO enforcement, zero UB!). -/
public theorem fidelity_rodata_write_traps_rfl :
    runSafeFlatNat fidelityProg "ro_write" fidelityAbi #[] 4 = .trapped .oobMem := by
  t_kernel_rfl

/-- Witness 4: Unverified trap programs exercising Mode S total SFI without UB. -/
@[expose] public def oobLoadFn : Fn := tqbe $oob_load() -> l {
  %v =l load 0x99999999
  ret %v
}

@[expose] public def divZeroFn : Fn := tqbe $div_zero(%a:l, %b:l) -> l {
  %q =l udiv %a, %b
  ret %q
}

@[expose] public def sdivOvFn : Fn := tqbe $sdiv_ov(%a:l, %b:l) -> l {
  %q =l sdiv %a, %b
  ret %q
}

@[expose] public def sfiTrapsMod : Module := ⟨[oobLoadFn, divZeroFn, sdivOvFn], [], [], []⟩
@[expose] public def sfiTrapsProg : SizedBytes := encodeModuleToSizedBytes sfiTrapsMod

/-- Ground `t_kernel_rfl` witness: Mode S catches OOB load cleanly as `.trapped .oobMem`. -/
public theorem sfi_oobLoad_traps_rfl :
    runSafeFlatNat sfiTrapsProg "oob_load" (NativeAbi.ofArgs #[]) #[] 4 = .trapped .oobMem := by
  t_kernel_rfl

/-- Ground `t_kernel_rfl` witness: Mode S catches `udiv 42 0` cleanly as `.trapped .divByZero`. -/
public theorem sfi_udivZero_traps_rfl :
    runSafeFlatNat sfiTrapsProg "div_zero" (NativeAbi.ofArgs #[.imm 42, .imm 0]) #[] 4 =
      .trapped .divByZero := by
  t_kernel_rfl

/-- Ground `t_kernel_rfl` witness: Mode S catches `sdiv INT_MIN (-1)` cleanly as `.divByZero`. -/
public theorem sfi_sdivOverflow_traps_rfl :
    runSafeFlatNat sfiTrapsProg "sdiv_ov"
      (NativeAbi.ofArgs #[.imm 0x8000000000000000, .imm 0xFFFFFFFFFFFFFFFF]) #[] 4 =
      .trapped .divByZero := by
  t_kernel_rfl

/-- Ground `t_kernel_rfl` witness: non-empty `.rodata` module (`M.rodata ≠ []`) roundtrips
end-to-end through `encodeModuleToSizedBytes` → `decodeFlatBytes`! -/
public theorem fidelity_rodata_decodeFlatBytes_rfl :
    decodeFlatBytes fidelityProg =
      some ⟨fidelityMod.fns.map FlatFn.ofFn, moduleRodataEntries fidelityMod⟩ := by
  t_kernel_rfl

/-- Ground `t_kernel_rfl` witness: non-empty `.rodata` module (`M.rodata ≠ []`) roundtrips
end-to-end through `encodeLqb0Module` → `decodeLqb0FlatBytes`! -/
public theorem fidelity_rodata_decodeLqb0FlatBytes_rfl :
    decodeLqb0FlatBytes (encodeLqb0Module fidelityMod) =
      some ⟨fidelityMod.fns.map FlatFn.ofFn, moduleRodataEntries fidelityMod⟩ := by
  t_kernel_rfl

/-- Ground `t_kernel_rfl` witness: Mode S catches call-depth limit cleanly as `.callDepth`. -/
public theorem sfi_callDepth_traps_rfl :
    interpFlatBytesSfiBackedge fidelityProg "fidelity_entry" fidelityAbi #[] 4 0 =
      .trapped .callDepth := by
  t_kernel_rfl

/-! ### Witness 5: Guard-Gapped `.stackalloc` Isolation, Budget, & Read-Only Input Slices -/

/-- Nested 16B `.stackalloc` frames attempting a straddling `load i64 (sp2 + 12)`. -/
@[expose] public def nestedStraddleFn : Fn where
  name := "nested_straddle"
  as := []
  rs := [i64]
  body _ _ := fun () =>
    .stackalloc 16 8 (ts := [i64])
      (fun _sp1 done1 =>
        .stackalloc 16 8 (ts := [i64])
          (fun sp2 done2 =>
            .let_ ⟨.add i64, (.var sp2, .imm 12#64, ())⟩ fun (p, ()) =>
            .load i64 (.var p) fun v => .jump done2 (.var v, ()))
          (fun (v, ()) => .jump done1 (.var v, ())))
      (fun (r, ()) => .ret (.var r, ()))

/-- Nested 16B `.stackalloc` frames attempting an inter-frame `store i64 v (sp2 + 16)`. -/
@[expose] public def nestedOverflowFn : Fn where
  name := "nested_overflow"
  as := []
  rs := [i64]
  body _ _ := fun () =>
    .stackalloc 16 8 (ts := [i64])
      (fun sp1 done1 =>
        .store (t := i64) (.imm 0x1122334455667788#64) (.var sp1)
          (.stackalloc 16 8 (ts := [i64])
            (fun sp2 done2 =>
              .let_ ⟨.add i64, (.var sp2, .imm 16#64, ())⟩ fun (p, ()) =>
              .store (t := i64) (.imm 0xdeadbeef#64) (.var p)
                (.jump done2 (.imm 0#64, ())))
            (fun (_, ()) => .load i64 (.var sp1) fun v => .jump done1 (.var v, ()))))
      (fun (r, ()) => .ret (.var r, ()))

/-- Valid outer-frame pointer `sp1` read & updated cleanly from inside an inner `.stackalloc`. -/
@[expose] public def nestedOuterAccessFn : Fn where
  name := "nested_outer_ok"
  as := []
  rs := [i64]
  body _ _ := fun () =>
    .stackalloc 16 8 (ts := [i64])
      (fun sp1 done1 =>
        .store (t := i64) (.imm 42#64) (.var sp1)
          (.stackalloc 16 8 (ts := [i64])
            (fun sp2 done2 =>
              .store (t := i64) (.imm 99#64) (.var sp2)
                (.load i64 (.var sp1) fun v1 =>
                 .load i64 (.var sp2) fun v2 =>
                 .let_ ⟨.add i64, (.var v1, .var v2, ())⟩ fun (s, ()) =>
                 .store (t := i64) (.var s) (.var sp1)
                   (.jump done2 (.var s, ()))))
            (fun (_, ()) => .load i64 (.var sp1) fun v => .jump done1 (.var v, ()))))
      (fun (r, ()) => .ret (.var r, ()))

/-- Oversized `.stackalloc 0x10000000 16` exceeding `defaultSfiStackBytes` (`32768` B). -/
@[expose] public def oversizeStackFn : Fn where
  name := "oversize_stack"
  as := []
  rs := [i64]
  body _ _ := fun () =>
    .stackalloc 0x10000000 16 (ts := [i64])
      (fun _sp done => .jump done (.imm 1#64, ()))
      (fun (r, ()) => .ret (.var r, ()))

/-- Writing directly into input slice `in[0]` (read-only in Mode S). -/
@[expose] public def inputWriteFn : Fn where
  name := "input_write"
  as := [i64]
  rs := [i64]
  body _ _ := fun (inP, ()) =>
    .store (t := i8) (.imm 7#8) (.var inP)
      (.ret (.imm 0#64, ()))

@[expose] public def nestedStraddleProg : SizedBytes :=
  encodeModuleToSizedBytes ⟨[nestedStraddleFn], [], [], []⟩
@[expose] public def nestedOverflowProg : SizedBytes :=
  encodeModuleToSizedBytes ⟨[nestedOverflowFn], [], [], []⟩
@[expose] public def nestedOuterAccessProg : SizedBytes :=
  encodeModuleToSizedBytes ⟨[nestedOuterAccessFn], [], [], []⟩
@[expose] public def oversizeStackProg : SizedBytes :=
  encodeModuleToSizedBytes ⟨[oversizeStackFn], [], [], []⟩
@[expose] public def inputWriteProg : SizedBytes :=
  encodeModuleToSizedBytes ⟨[inputWriteFn], [], [], []⟩

/-- Ground `t_kernel_rfl`: straddling `load i64 (sp2 + 12)` across nested 16B frames traps. -/
public theorem sfi_stackalloc_straddle_traps_rfl :
    runSafeFlatNat nestedStraddleProg "nested_straddle" (NativeAbi.ofArgs #[]) #[] 4 =
      .trapped .oobMem := by
  t_kernel_rfl

/-- Ground `t_kernel_rfl`: inter-frame overflow `store i64 (sp2 + 16)` traps without corrupting
outer Frame 1 (blocked by mandatory 4096B inter-frame guard gap). -/
public theorem sfi_stackalloc_overflow_traps_rfl :
    runSafeFlatNat nestedOverflowProg "nested_overflow" (NativeAbi.ofArgs #[]) #[] 4 =
      .trapped .oobMem := by
  t_kernel_rfl

/-- Ground `t_kernel_rfl`: valid outer-frame pointer `sp1` passed into an inner `.stackalloc`
still reads and updates outer Frame 1 cleanly (`42 + 99 = 141`). -/
public theorem sfi_stackalloc_outer_access_ok_rfl :
    runSafeFlatNat nestedOuterAccessProg "nested_outer_ok" (NativeAbi.ofArgs #[]) #[] 4 =
      .ok { rc := 141#64, outs := #[] } := by
  t_kernel_rfl

/-- Ground `t_kernel_rfl`: oversized `.stackalloc 0x10000000 16` traps `.oobMem` in Mode S. -/
public theorem sfi_stackalloc_oversize_traps_rfl :
    runSafeFlatNat oversizeStackProg "oversize_stack" (NativeAbi.ofArgs #[]) #[] 4 =
      .trapped .oobMem := by
  t_kernel_rfl

/-- Ground `t_kernel_rfl`: writing to read-only input slice `in[0]` traps `.oobMem` in Mode S. -/
public theorem sfi_input_write_traps_rfl :
    runSafeFlatNat inputWriteProg "input_write" (NativeAbi.ofArgs #[.ptr 0])
      #[SizedBytes.ofList [1, 2, 3, 4]] 4 = .trapped .oobMem := by
  t_kernel_rfl

end LeanQbe.T.Interp
