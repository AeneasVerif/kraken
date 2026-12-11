module

public import LeanQbe.T.Interp.Bridge
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Notation

/-!
# Ground Definitional Conservativity & `EnvPinned` Metadata (`LeanQbe.T.Interp.Conservativity`)

Tier-0 (`<= std3`, `0` ISA imports, `0` `FastInterp`/`LeanQbeNative` imports, `0` `unsafe`)
definitional conservativity framework, `EnvPinned` closure metadata, and concrete ground CIC
`t_kernel_rfl` reduction witnesses for `LK-1`:

1. **Abstract CIC Ground Definitional Adequacy (`CicGroundModel`, Layer 3 Step 3c):**
   - `interpSpec_ground_defeq_conservative` & `interpSafe_ground_defeq_conservative`: pure
     structural evaluation lifts propositional `.ok` equality directly into unmodified CIC
     `IsDefEq` under `EnvPinned` with zero new definitional-equality axioms.
   - `jitReduce_sound_of_stepUb` & `jitSfiReduce_sound_of_stepUb`: full Layer 3 (`3a+3b+3c`)
     composition from `JitStepUbRefines` / `JitSfiStepUbRefines` + `ByteSem` return +
     `stepUb ≤ fuel` into unmodified CIC `IsDefEq`.
2. **Canonical `EnvPinned` Closure Metadata (`InterpSpecPin`, `canonicalInterpSpecPin`):**
   - Freezes trigger signatures, `NON_GROUND_MASK = 0xFFFFFF0000000000`, wire magic (`LQB0\x01`),
     `.rodata` tag (`0x52`), lexical `.stackalloc` & unbounded internal-arity flags, forbidden
     non-conservative constants (`WellFounded.fix`, `Acc.rec`, `Lean.ofReduceBool`, etc.), and
     canonical structural FNV-1a metadata digest ready for `LK-2`/`LK-4`.
3. **Concrete Ground Definitional Adequacy Witnesses (`t_kernel_rfl`, `<= std3`):**
   - Mode V loop (`sumToMod`, exact backedge fuel boundary `10` vs `11` vs `50`).
   - Mode V `LQB0\x01`-framed input/scratch output read-back (`copyDoubleMod`).
   - Porting-fidelity showcase (`fidelityShowcaseMod`): `.rodata` table (`RO-1..5`) + lexical
     `.stackalloc` (`SA-1..4`) + `8`-argument (`>6`, `IC-5`) internal callee + `.rodata` write
     trapping cleanly in Mode S!
   - Mode S total SFI traps: OOB memory (`.oobMem`), unsigned div-by-zero & signed `INT_MIN / -1`
     overflow (`.divByZero`), and call-depth overflow (`.callDepth`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Interp

open LeanQbe.T LeanQbe.T.Native

/-! ## 1. Abstract CIC Ground Definitional Adequacy (`Layer 3 Step 3c`) -/

/-- Abstract interface for unmodified CIC (`lean4lean` `VEnv`/`VExpr`/`IsDefEq`) capturing
ground definitional adequacy of the pure structurally-recursive `InterpSpec` entrypoints
when the environment passes `EnvPinned`. -/
public structure CicGroundModel where
  VEnv : Type
  VExpr : Type
  WF : VEnv → Prop
  EnvPinned : VEnv → Prop
  IsDefEq : VEnv → VExpr → VExpr → VExpr → Prop
  interpCallResultTy : VExpr
  sfiCallResultTy : VExpr
  trVerifiedCall :
    (prog : SizedBytes) → (fn : Sym) → (abi : NativeAbi) →
    (ins : Array SizedBytes) → (fuel : Nat) → VExpr
  trInterpOk : NativeObs → VExpr
  trSafeCall :
    (prog : SizedBytes) → (fn : Sym) → (abi : NativeAbi) →
    (ins : Array SizedBytes) → (fuel : Nat) → VExpr
  trSfiOk : NativeObs → VExpr
  /-- Pure $\beta\delta\iota\zeta$ ground adequacy for Mode V (`runVerifiedFlatNat`): holds in
  unmodified CIC because `runVerifiedFlatNat` is structurally recursive (`Nat.rec` + `TFlat.rec`)
  and ignores its erased `FlatCallSafe` argument. -/
  betaDeltaIotaVerified :
    ∀ {E : VEnv}, WF E → EnvPinned E →
      ∀ {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
        {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs},
        interpFlatBytesBackedge prog fn abi ins fuel = .ok obs →
        IsDefEq E (trVerifiedCall prog fn abi ins fuel) (trInterpOk obs) interpCallResultTy
  /-- Pure $\beta\delta\iota\zeta$ ground adequacy for Mode S (`runSafeFlatNat`). -/
  betaDeltaIotaSafe :
    ∀ {E : VEnv}, WF E → EnvPinned E →
      ∀ {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
        {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs},
        runSafeFlatNat prog fn abi ins fuel = .ok obs →
        IsDefEq E (trSafeCall prog fn abi ins fuel) (trSfiOk obs) sfiCallResultTy

/-- **Layer 3 Step 3c (Mode V Ground Definitional Conservativity):**
Under `M.WF E` and `M.EnvPinned E`, any ground `runVerifiedFlatNat ... = .ok obs` equation is
already derivable in unmodified CIC `M.IsDefEq` with zero new defeq axioms. -/
public theorem interpSpec_ground_defeq_conservative (M : CicGroundModel)
    {E : M.VEnv} (hWF : M.WF E) (hPin : M.EnvPinned E)
    {prog : SizedBytes} {fn : Sym} {abi : NativeAbi} {ins : Array SizedBytes}
    {fuel : Nat} {obs : NativeObs} {hSafe : FlatCallSafe prog fn abi ins}
    (heval : runVerifiedFlatNat prog fn abi ins fuel hSafe = .ok obs) :
    M.IsDefEq E (M.trVerifiedCall prog fn abi ins fuel) (M.trInterpOk obs) M.interpCallResultTy :=
  M.betaDeltaIotaVerified hWF hPin heval

/-- **Layer 3 Step 3c (Mode S Ground Definitional Conservativity):**
Under `M.WF E` and `M.EnvPinned E`, any ground `runSafeFlatNat ... = .ok obs` equation is
already derivable in unmodified CIC `M.IsDefEq` with zero new defeq axioms. -/
public theorem interpSafe_ground_defeq_conservative (M : CicGroundModel)
    {E : M.VEnv} (hWF : M.WF E) (hPin : M.EnvPinned E)
    {prog : SizedBytes} {fn : Sym} {abi : NativeAbi} {ins : Array SizedBytes}
    {fuel : Nat} {obs : NativeObs}
    (heval : runSafeFlatNat prog fn abi ins fuel = .ok obs) :
    M.IsDefEq E (M.trSafeCall prog fn abi ins fuel) (M.trSfiOk obs) M.sfiCallResultTy :=
  M.betaDeltaIotaSafe hWF hPin heval

/-- **Full Layer 3 Composition (Mode V: `ByteSem` + `stepUb ≤ fuel` → Unmodified CIC `IsDefEq`):**
Composes Steps `3a + 3b + 3c`, discharging `JitReduceSound` for Mode V native JIT execution. -/
public theorem jitReduce_sound_of_stepUb (M : CicGroundModel)
    {E : M.VEnv} (hWF : M.WF E) (hPin : M.EnvPinned E)
    {sem : NativeSem} {img : CodeImage} {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {domOk : NativeDom} {abiStep : NativeAbi} {decodeObs : NativeObs → JitObs}
    (href : JitStepUbRefines sem img prog fn abi domOk abiStep decodeObs)
    {ins : Array SizedBytes} {fuel : Nat} {rawObs : NativeObs}
    (hdom : domOk (sizedInputs ins) = true)
    (hret : img.Returns sem fn abiStep (sizedInputs ins) rawObs)
    (hok : (decodeObs rawObs).status = .ok)
    (hle : (decodeObs rawObs).stepUb ≤ fuel) :
    M.IsDefEq E (M.trVerifiedCall prog fn abi ins fuel)
      (M.trInterpOk (decodeObs rawObs).obs) M.interpCallResultTy :=
  M.betaDeltaIotaVerified hWF hPin (jit_bytesem_implies_interpSpec href hdom hret hok hle)

/-- **Full Layer 3 Composition (Mode S: `ByteSem` + `stepUb ≤ fuel` → Unmodified CIC `IsDefEq`):**
Composes Steps `3a + 3b + 3c`, discharging `JitReduceSound` for Mode S SFI JIT execution. -/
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

/-- Canonical transitive-closure pin metadata consumed by `LK-2`/`LK-4`'s `EnvPinned` checker
(`verify_interp_pin_cached`) to reject shadowed or axiomatized environments. -/
public structure InterpSpecPin where
  specVersion : Nat
  nonGroundMask : UInt64
  lqb0WireMagic : List UInt8
  rodataTag : UInt8
  defaultSfiDepth : Nat
  supportsRodata : Bool
  supportsStackAlloc : Bool
  unboundedInternalArity : Bool
  triggers : List InterpTriggerSpec
  coreEntrypoints : List String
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

/-- Pure structural FNV-1a 64-bit digest over a byte list (used for deterministic pin tagging). -/
@[expose] public def fnv1a64Step (h : UInt64) : List UInt8 → UInt64
  | [] => h
  | b :: rest => fnv1a64Step ((h ^^^ b.toUInt64) * 0x100000001b3) rest

/-- Pure structural FNV-1a 64-bit digest over a list of strings (NUL-separated). -/
@[expose] public def fnv1a64Strings (xs : List String) : UInt64 :=
  let rec go (h : UInt64) : List String → UInt64
    | [] => h
    | s :: rest => go (fnv1a64Step (fnv1a64Step h s.toByteArray.data.toList) [0]) rest
  go 0xcbf29ce484222325 xs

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

/-- Core pinned constant names defining the `InterpSpec` executable closure. -/
@[expose] public def canonicalCoreEntrypoints : List String :=
  [ "LeanQbe.T.Interp.decodeFlatModuleBytes"
    , "LeanQbe.T.Interp.decodeFlatBytes"
    , "LeanQbe.T.Interp.decodeLqb0FlatBytes"
    , "LeanQbe.T.Interp.SpecArena.init"
    , "LeanQbe.T.Interp.SpecArena.loadVal"
    , "LeanQbe.T.Interp.SpecArena.storeMem"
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

/-- Pure structural FNV-1a 64-bit digest over trigger specs + core entrypoint names
(avoids opaque `String.append` so `canonicalInterpSpecPin` reduces purely by `t_kernel_rfl`). -/
@[expose] public def fnv1a64Triggers (ts : List InterpTriggerSpec) (h : UInt64) : UInt64 :=
  match ts with
  | [] => h
  | t :: rest =>
    let h1 := fnv1a64Step h t.constName.toByteArray.data.toList
    let h2 := fnv1a64Step h1 [UInt8.ofNat t.arity, UInt8.ofNat t.numUnivParams]
    let h3 := fnv1a64Step h2 t.wireFormat.toByteArray.data.toList
    fnv1a64Triggers rest (fnv1a64Step h3 [0])

/-- Canonical `LK-1` `InterpSpecPin` metadata descriptor ready for `LK-2`/`LK-4` `EnvPinned`. -/
@[expose] public def canonicalInterpSpecPin : InterpSpecPin :=
  let h0 := fnv1a64Triggers canonicalInterpTriggers 0xcbf29ce484222325
  let h1 := canonicalCoreEntrypoints.foldl
    (fun acc s => fnv1a64Step (fnv1a64Step acc s.toByteArray.data.toList) [0]) h0
  { specVersion := 1
    nonGroundMask := nonGroundMask
    lqb0WireMagic := lqb0Magic
    rodataTag := rodataSectionTag
    defaultSfiDepth := defaultSfiCallDepth
    supportsRodata := true
    supportsStackAlloc := true
    unboundedInternalArity := true
    triggers := canonicalInterpTriggers
    coreEntrypoints := canonicalCoreEntrypoints
    forbiddenConsts := canonicalForbiddenConsts
    allowedAxioms := ["propext", "Classical.choice", "Quot.sound"]
    metadataFnv64 := h1 }

/-- Decidable structural sanity check on an `InterpSpecPin`. -/
@[expose] public def InterpSpecPin.wellFormed (p : InterpSpecPin) : Bool :=
  p.specVersion == 1 &&
  p.nonGroundMask == 0xFFFFFF0000000000 &&
  p.lqb0WireMagic == lqb0Magic &&
  p.rodataTag == rodataSectionTag &&
  p.supportsRodata &&
  p.supportsStackAlloc &&
  p.unboundedInternalArity &&
  p.triggers.length == 4 &&
  p.triggers.all (fun t => t.numUnivParams == 0 && (t.arity == 5 || t.arity == 6)) &&
  p.allowedAxioms == ["propext", "Classical.choice", "Quot.sound"] &&
  p.metadataFnv64 != 0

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

/-- Ground `t_kernel_rfl` witness: Mode S catches call-depth limit cleanly as `.callDepth`. -/
public theorem sfi_callDepth_traps_rfl :
    interpFlatBytesSfiBackedge fidelityProg "fidelity_entry" fidelityAbi #[] 4 0 =
      .trapped .callDepth := by
  t_kernel_rfl

end LeanQbe.T.Interp
