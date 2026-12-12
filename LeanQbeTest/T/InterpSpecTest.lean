module

import LeanQbe.T.Interp.Spec
import LeanQbe.T.Interp.Bridge
import LeanQbe.T.Interp.Conservativity
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.Native.LratBytes
import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Notation
import LeanQbe.T.Frontend.C0
import LeanQbe.T.Logic.Rules

meta import Lean
meta import LeanQbe.T.Interp.Spec
meta import LeanQbe.T.Interp.Bridge
meta import LeanQbe.T.Interp.Conservativity
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Examples.Native.LratBytes
meta import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End Tests & Strict Audits for `LK-1` `InterpSpec` (`LeanQbeTest.T.InterpSpecTest`)

ISA-free (`0` Amd64/Arm64 imports, `0` `FastInterp`/`LeanQbeNative` imports, `<= std3`, `0`
`sorry`, `0` `unsafe`) verification suite for `LeanQbe.T.Interp.{Spec,Bridge,Conservativity}`:

1. End-to-end kernel `t_kernel_rfl` Mode V & Mode S reflection lifted via `InterpRealization` with
   ZERO re-proofs and ZERO custom axioms on real verified checkers (`Collatz(27)` in BOTH raw and
   `LQB0\x01`-framed wire, `LratBytes` C0 Binary LRAT UNSAT checker, and `c0_decl!`).
2. Mode S total SFI kernel `t_kernel_rfl` tests catching OOB loads, OOB stores, `.rodata` write
   attempts, read-only input slice writes, `.stackalloc` straddling / inter-frame overflow /
   oversized budget, unsigned div-by-zero, signed `INT_MIN / -1` overflow, and call-stack overflow
   cleanly without UB.
3. Porting-fidelity tests covering `.rodata` tables (`RO-1..5`, including non-empty `.rodata`
   roundtrips), guard-gapped lexical `.stackalloc` (`SA-1..4`), `8`-argument (`>6`, `IC-5`)
   internal callees, and `LQB0\x01`-framed wire envelopes.
4. Concrete non-trivial `CicGroundModel` (`miniCicModel`) instantiating `interpSpec_ground_defeq`,
   `jitReduce_sound_of_stepUb`, `jitSfiReduce_sound_of_stepUb`, and
   `jitSfiReduce_trapped_sound_of_stepUb`, plus negative non-vacuity & `InterpSpecPin` tamper tests.
5. Strict `#assert_std3`, `AxiomAudit.checkAllowedAxioms`, ISA-isolation (`checkEnvNoArm`,
   `checkEnvNoX64`), live `EnvPinned` transitive-closure + `ConstantInfo` body/type/extern/axiom
   audit, and compiled differential parity.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.InterpSpecTest

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Interp
open LeanQbe.T.Examples.Native
open LeanQbe.T.Examples.LratBytes

/-! ## 1. Verified Checkers via Mode V `runVerifiedFlatNat` (`t_kernel_rfl`, `0` Extra Axioms) -/

private theorem sizedInputs_empty : sizedInputs #[] = #[] := by
  simp [sizedInputs]

private theorem collatzMod_noStackAlloc : ModuleNoStackAlloc Collatz.collatzMod :=
  ⟨by t_kernel_rfl⟩

def collatzInterpReal : InterpRealization Collatz.collatzUnit :=
  InterpRealization.ofUnit Collatz.collatzUnit rfl

def collatzSizedProg : SizedBytes :=
  encodeModuleToSizedBytes Collatz.collatzMod

theorem collatzSizedProg_valid : collatzSizedProg.Valid :=
  encodeModuleToSizedBytes_valid Collatz.collatzMod

/-- Automatic Mode V UB-freedom discharge on `Collatz(27)` (`flatCallSafe_of_interpRealization`). -/
theorem collatz27_flatCallSafe :
    FlatCallSafe collatzSizedProg "collatz_check" (Collatz.collatzAbi 27 200) #[] := by
  haveI : ModuleNoStackAlloc (Collatz.collatzProc 27 200).unit.mod := collatzMod_noStackAlloc
  refine flatCallSafe_of_interpRealization (P := Collatz.collatzProc 27 200)
    collatzInterpReal collatzSizedProg_valid rfl ?_ ?_
  · rw [sizedInputs_empty]; exact Collatz.collatzDom_empty 27 200
  · rw [sizedInputs_empty]; decide

private theorem collatz27_verified_run_rfl :
    runVerifiedFlatNat collatzSizedProg "collatz_check" (Collatz.collatzAbi 27 200) #[] 128
      collatz27_flatCallSafe = .ok { rc := 1#64, outs := #[] } := by
  t_kernel_rfl

/-- End-to-end zero-axiom kernel `t_kernel_rfl` proof of `Collatz(27)` via `runVerifiedFlatNat`
at backedge fuel `128` (vs `4096` for step-fuelled `interpFlatCallKernel`!), lifted with zero
re-proofs via `post_of_runVerifiedFlatNat`! -/
theorem collatz27_via_runVerifiedFlatNat : Collatz.collatzReachesOne 200 27 := by
  haveI : ModuleNoStackAlloc (Collatz.collatzProc 27 200).unit.mod := collatzMod_noStackAlloc
  have hdom : (Collatz.collatzProc 27 200).dom (sizedInputs #[]) = true := by
    rw [sizedInputs_empty]; exact Collatz.collatzDom_empty 27 200
  exact post_of_runVerifiedFlatNat (P := Collatz.collatzProc 27 200)
    collatzInterpReal collatzSizedProg_valid rfl hdom collatz27_flatCallSafe
    collatz27_verified_run_rfl rfl

def collatzLqb0Prog : SizedBytes :=
  encodeLqb0Module Collatz.collatzMod

theorem collatz27_lqb0CallSafe :
    Lqb0CallSafe collatzLqb0Prog "collatz_check" (Collatz.collatzAbi 27 200) #[] := by
  haveI : ModuleNoStackAlloc (Collatz.collatzProc 27 200).unit.mod := collatzMod_noStackAlloc
  refine lqb0CallSafe_of_interpRealization (P := Collatz.collatzProc 27 200)
    collatzInterpReal (encodeLqb0Module_valid Collatz.collatzMod) collatzSizedProg_valid
    (encodeLqb0Module_toList Collatz.collatzMod) rfl ?_ ?_
  · rw [sizedInputs_empty]; exact Collatz.collatzDom_empty 27 200
  · rw [sizedInputs_empty]; decide

/-- End-to-end zero-reproof `LQB0\x01` Mode V proof of `Collatz(27)` via
`post_of_runVerifiedLqb0Nat`! -/
theorem collatz27_via_runVerifiedLqb0Nat : Collatz.collatzReachesOne 200 27 := by
  haveI : ModuleNoStackAlloc (Collatz.collatzProc 27 200).unit.mod := collatzMod_noStackAlloc
  have hrun :
      runVerifiedLqb0Nat collatzLqb0Prog "collatz_check" (Collatz.collatzAbi 27 200) #[] 128
        collatz27_lqb0CallSafe = .ok { rc := 1#64, outs := #[] } := by
    unfold runVerifiedLqb0Nat collatzLqb0Prog
    rw [interpLqb0BytesBackedge_eq_raw (encodeLqb0Module_valid Collatz.collatzMod)
      collatzSizedProg_valid (encodeLqb0Module_toList Collatz.collatzMod)]
    exact collatz27_verified_run_rfl
  have hdom : (Collatz.collatzProc 27 200).dom (sizedInputs #[]) = true := by
    rw [sizedInputs_empty]; exact Collatz.collatzDom_empty 27 200
  exact post_of_runVerifiedLqb0Nat (P := Collatz.collatzProc 27 200)
    collatzInterpReal (encodeLqb0Module_valid Collatz.collatzMod) collatzSizedProg_valid
    (encodeLqb0Module_toList Collatz.collatzMod) rfl hdom collatz27_lqb0CallSafe hrun rfl

/-- End-to-end zero-reproof `LQB0\x01` Mode S proof of `Collatz(7)` via `t_kernel_rfl` and
`post_of_runSafeLqb0Nat`! -/
theorem collatz7_via_runSafeLqb0Nat : Collatz.collatzReachesOne 30 7 := by
  haveI : ModuleNoStackAlloc (Collatz.collatzProc 7 30).unit.mod := collatzMod_noStackAlloc
  have hrun :
      runSafeLqb0Nat collatzLqb0Prog "collatz_check" (Collatz.collatzAbi 7 30) #[] 24 =
        .ok { rc := 1#64, outs := #[] } := by
    t_kernel_rfl
  have hdom : (Collatz.collatzProc 7 30).dom (sizedInputs #[]) = true := by
    rw [sizedInputs_empty]; exact Collatz.collatzDom_empty 7 30
  exact post_of_runSafeLqb0Nat (P := Collatz.collatzProc 7 30)
    collatzInterpReal (encodeLqb0Module_valid Collatz.collatzMod) collatzSizedProg_valid
    (encodeLqb0Module_toList Collatz.collatzMod) rfl hdom hrun rfl

private theorem lratMod_noStackAlloc : ModuleNoStackAlloc lratBytesModule :=
  ⟨by t_kernel_rfl⟩

def lratInterpReal : InterpRealization LratBytes.lratUnit :=
  InterpRealization.ofUnit LratBytes.lratUnit rfl

def lratSizedProg : SizedBytes :=
  encodeModuleToSizedBytes lratBytesModule

theorem lratSizedProg_valid : lratSizedProg.Valid :=
  encodeModuleToSizedBytes_valid lratBytesModule

def lratAcceptIns : Array SizedBytes :=
  #[SizedBytes.ofList nvDimacsBytes, SizedBytes.ofList nvLratAcceptBytes]

def lratRejectIns : Array SizedBytes :=
  #[SizedBytes.ofList nvDimacsBytes, SizedBytes.ofList nvLratRejectBytes]

private theorem lratAcceptIns_eq :
    sizedInputs lratAcceptIns = #[nvDimacsBytes, nvLratAcceptBytes] := by
  simp [sizedInputs, lratAcceptIns, SizedBytes.toList_ofList]

/-- Automatic Mode V UB-freedom discharge on the 8-function verified C0 Binary LRAT UNSAT checker
(`LratBytes.lratProc 512`) via `flatCallSafe_of_interpRealization`! -/
theorem lratAccept_flatCallSafe :
    FlatCallSafe lratSizedProg "lrat_check_bytes" (LratBytes.lratAbi 512) lratAcceptIns := by
  haveI : ModuleNoStackAlloc (LratBytes.lratProc 512).unit.mod := lratMod_noStackAlloc
  refine flatCallSafe_of_interpRealization (P := LratBytes.lratProc 512)
    lratInterpReal lratSizedProg_valid rfl ?_ ?_
  · rw [lratAcceptIns_eq]; exact LratBytes.lratDom_nvAccept
  · rw [lratAcceptIns_eq]
    simp [arenaFitsList, arenaEndList, arenaEndInputsList, arenaEndScratchList,
      arenaStride, arenaBaseAddr, LratBytes.lratProc, LratBytes.lratAbi, NativeAbi.ofArgs]

/-- Zero-reproof `InterpRealization` bridge for the 8-function verified C0 Binary LRAT checker
(`LratBytes.lratProc 512`): ANY `runVerifiedFlatNat` observation `.ok { rc := 1#64, outs := #[] }`
(kernel-checked or JIT-accelerated in `LK-4..LK-7`) directly certifies `cnf.Unsat` with ZERO
re-proofs! -/
theorem lratAccept_unsat_of_runVerifiedFlatNat (fuel : Nat)
    (hrun : runVerifiedFlatNat lratSizedProg "lrat_check_bytes" (LratBytes.lratAbi 512)
      lratAcceptIns fuel lratAccept_flatCallSafe = .ok { rc := 1#64, outs := #[] }) :
    ∃ cnf, parseDimacs nvDimacsBytes = some cnf ∧ cnf.Unsat := by
  haveI : ModuleNoStackAlloc (LratBytes.lratProc 512).unit.mod := lratMod_noStackAlloc
  have hdom : (LratBytes.lratProc 512).dom (sizedInputs lratAcceptIns) = true := by
    rw [lratAcceptIns_eq]; exact LratBytes.lratDom_nvAccept
  have hpost := post_of_runVerifiedFlatNat (P := LratBytes.lratProc 512)
    lratInterpReal lratSizedProg_valid rfl hdom lratAccept_flatCallSafe hrun
  have h1 := hpost.2 rfl (by simp [lratAcceptIns_eq])
  simpa [lratAcceptIns_eq] using h1

/-! ### Real Verified C0 Checker via `c0_decl!` + `InterpRealization` + `t_kernel_rfl` -/

c0_decl! (wf := true) c0Div "
u64 c0_check_divisible(u64 a, u64 b) {
  if (b == 0ULL) {
    return 0ULL;
  }
  if ((a % b) == 0ULL) {
    return 1ULL;
  }
  return 0ULL;
}
"

def c0DivEnv : Env
  | "c0_check_divisible", [.bits 64, .bits 64], [.bits 64] => fun (a, b, ()) m Q _ =>
      ∀ rc : BitVec 64, (rc = 1#64 → b.toNat ≠ 0 ∧ a.toNat % b.toNat = 0) → Q (rc, ()) m
  | _, _, _ => fun _ _ _ _ => False

private theorem c0Div_wp (Γ : Env) (a b : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : ∀ rc : BitVec 64, (rc = 1#64 → b.toNat ≠ 0 ∧ a.toNat % b.toNat = 0) → Q (rc, ()) m) :
    Func.wp Γ c0_check_divisible.body (a, b, ()) m Q X := by
  dsimp only [Func.wp, c0_check_divisible, c0_check_divisible_body]
  t_wp_unfold
  refine ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hb0 => ?_⟩
  dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits]
  have hbnz : b.toNat ≠ 0 := fun hz => hb0 (BitVec.eq_of_toNat_eq hz)
  refine ⟨hb0, fun hrem => hQ 1#64 (fun _ => ⟨hbnz, ?_⟩),
    fun _ => hQ 0#64 (fun h => by cases h)⟩
  simpa [BitVec.toNat_umod] using congrArg BitVec.toNat (beq_iff_eq.mp hrem)

private theorem c0DivMod_ok : ModuleOk c0DivEnv c0Div_module := by
  refine Module.moduleOk_of_checkAcyclic (by t_kernel_rfl) ?_ ?_
  · intro fn hmem
    simp only [c0Div_module, c0Div_fns, List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem; exact c0_check_divisible_wf
  · intro fn hmem xs m Q X hG
    simp only [c0Div_module, c0Div_fns, List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    rcases xs with ⟨a, b, ⟨⟩⟩
    exact c0Div_wp _ a b m Q X hG

def c0DivUnit : QbeUnit := ⟨c0Div_module, c0DivEnv, c0DivMod_ok⟩

def c0DivAbi (a b : UInt64) : NativeAbi := NativeAbi.ofArgs #[.imm a, .imm b]
def c0DivDom (a b : UInt64) : NativeDom := nativeArenaDom (c0DivAbi a b) maxNativeArenaBytes
def c0DivPost (a b : UInt64) : NativePost :=
  fun _ obs => obs.rc = 1#64 → b.toNat ≠ 0 ∧ a.toNat % b.toNat = 0

private theorem c0Div_callSpec (a b : UInt64) :
    QbeCallSpec c0DivUnit "c0_check_divisible" (c0DivAbi a b) (c0DivDom a b) (c0DivPost a b) := by
  refine ⟨c0_check_divisible.body,
    by simp [c0DivUnit, c0Div_module, c0Div_fns, c0_check_divisible, c0DivAbi,
      NativeAbi.ofArgs, nativeSig],
    rfl, fun _ h => h, ?_⟩
  intro _ _ _ _ _ _ _ _ m _
  exact c0Div_wp _ a.toBitVec b.toBitVec m _ _ fun rc hrc =>
    ⟨#[], ArenaReadsOuts.empty, hrc⟩

def c0DivProc (a b : UInt64) : NativeProc where
  unit := c0DivUnit
  fn := "c0_check_divisible"
  abi := c0DivAbi a b
  dom := c0DivDom a b
  post := c0DivPost a b
  spec := c0Div_callSpec a b

private theorem c0DivMod_noStackAlloc : ModuleNoStackAlloc c0Div_module := ⟨by t_kernel_rfl⟩
def c0DivInterpReal : InterpRealization c0DivUnit := InterpRealization.ofUnit c0DivUnit rfl
def c0DivProg : SizedBytes := encodeModuleToSizedBytes c0Div_module

theorem c0Div144_flatCallSafe :
    FlatCallSafe c0DivProg "c0_check_divisible" (c0DivAbi 144 12) #[] := by
  haveI : ModuleNoStackAlloc (c0DivProc 144 12).unit.mod := c0DivMod_noStackAlloc
  refine flatCallSafe_of_interpRealization (P := c0DivProc 144 12)
    c0DivInterpReal (encodeModuleToSizedBytes_valid c0Div_module) rfl ?_ ?_
  · rw [sizedInputs_empty]; decide
  · rw [sizedInputs_empty]; decide

/-- End-to-end kernel `t_kernel_rfl` proof on a REAL verified `c0_decl!` C0 checker lifted via
`InterpRealization` + `runVerifiedFlatNat` -> `post_of_runVerifiedFlatNat` (`0` extra axioms!). -/
theorem c0Div144_via_runVerifiedFlatNat : 12 ≠ 0 ∧ 144 % 12 = 0 := by
  haveI : ModuleNoStackAlloc (c0DivProc 144 12).unit.mod := c0DivMod_noStackAlloc
  have hrun :
      runVerifiedFlatNat c0DivProg "c0_check_divisible" (c0DivAbi 144 12) #[] 4
        c0Div144_flatCallSafe = .ok { rc := 1#64, outs := #[] } := by
    t_kernel_rfl
  have hdom : (c0DivProc 144 12).dom (sizedInputs #[]) = true := by
    rw [sizedInputs_empty]; decide
  exact post_of_runVerifiedFlatNat (P := c0DivProc 144 12)
    c0DivInterpReal (encodeModuleToSizedBytes_valid c0Div_module) rfl hdom
    c0Div144_flatCallSafe hrun rfl

/-! ## 2. Mode S Total SFI OOB Store & Trap-Monotonicity Tests (`t_kernel_rfl`) -/

def oobStoreFn : Fn := tqbe $oob_store() -> l {
  store (7 : l), 0x88888888
  ret 0
}

def oobStoreMod : Module := ⟨[oobStoreFn], [], [], []⟩
def oobStoreProg : SizedBytes := encodeModuleToSizedBytes oobStoreMod

theorem sfi_oobStore_traps_rfl :
    runSafeFlatNat oobStoreProg "oob_store" (NativeAbi.ofArgs #[]) #[] 4 = .trapped .oobMem := by
  t_kernel_rfl

/-- Mode S monotone-fuel preservation on traps (`.oobMem` and `.divByZero`). -/
theorem sfi_oobStore_mono_fuel10000 :
    runSafeFlatNat oobStoreProg "oob_store" (NativeAbi.ofArgs #[]) #[] 10000 =
      .trapped .oobMem :=
  runSafeFlatNat_mono (by decide : 4 ≤ 10000) (by intro h; cases h) sfi_oobStore_traps_rfl

theorem sfi_divZero_mono_fuel10000 :
    runSafeFlatNat sfiTrapsProg "div_zero" (NativeAbi.ofArgs #[.imm 42, .imm 0]) #[] 10000 =
      .trapped .divByZero :=
  runSafeFlatNat_mono (by decide : 4 ≤ 10000) (by intro h; cases h) sfi_udivZero_traps_rfl

/-- Mode S `LQB0\x01`-framed execution test (`copyDoubleLqb0Prog`) by `t_kernel_rfl`. -/
theorem copyDouble_lqb0_modeS_rfl :
    runSafeLqb0Nat copyDoubleLqb0Prog "copy_double" copyDoubleAbi copyDoubleIns 0 =
      .ok { rc := 1#64, outs := #[[42]] } := by
  t_kernel_rfl

theorem copyDouble_lqb0_modeS_mono :
    runSafeLqb0Nat copyDoubleLqb0Prog "copy_double" copyDoubleAbi copyDoubleIns 500 =
      .ok { rc := 1#64, outs := #[[42]] } :=
  runSafeLqb0Nat_mono (by decide : 0 ≤ 500) (by intro h; cases h) copyDouble_lqb0_modeS_rfl

/-! ## 3. Concrete Non-Trivial `CicGroundModel` + Layer-3 (`3a+3b+3c`) Witnesses -/

/-- Concrete ground-term syntax for our non-trivial `CicGroundModel` (`miniCicModel`). -/
inductive MiniVExpr where
  | interpCallResultTy
  | sfiCallResultTy
  | flatCallSafeTy (prog : SizedBytes) (fn : Sym) (abi : NativeAbi) (ins : Array SizedBytes)
  | safeWitness (prog : SizedBytes) (fn : Sym) (abi : NativeAbi) (ins : Array SizedBytes)
  | verifiedCall (prog : SizedBytes) (fn : Sym) (abi : NativeAbi)
      (ins : Array SizedBytes) (fuel : Nat) (hSafe : MiniVExpr)
  | interpOk (obs : NativeObs)
  | safeCall (prog : SizedBytes) (fn : Sym) (abi : NativeAbi)
      (ins : Array SizedBytes) (fuel : Nat)
  | sfiOk (obs : NativeObs)
  | sfiTrapped (kind : SfiTrapKind)

/-- Non-trivial typing judgment enforcing `FlatCallSafe` on Mode V's 6th proof argument. -/
def MiniHasType (E : InterpSpecPin) : MiniVExpr → MiniVExpr → Prop
  | .safeWitness prog fn abi ins, .flatCallSafeTy prog' fn' abi' ins' =>
    prog = prog' ∧ fn = fn' ∧ abi = abi' ∧ ins = ins' ∧ FlatCallSafe prog fn abi ins
  | .verifiedCall prog fn abi ins _ hSafe, .interpCallResultTy =>
    MiniHasType E hSafe (.flatCallSafeTy prog fn abi ins)
  | .interpOk _, .interpCallResultTy => True
  | .safeCall _ _ _ _ _, .sfiCallResultTy => True
  | .sfiOk _, .sfiCallResultTy => True
  | .sfiTrapped _, .sfiCallResultTy => True
  | _, _ => False

/-- Concrete ground evaluator for `MiniVExpr`. -/
def evalMiniExpr : MiniVExpr → Option (Sum InterpCallResult SfiCallResult)
  | .verifiedCall prog fn abi ins fuel _ =>
    some (.inl (interpFlatBytesBackedge prog fn abi ins fuel))
  | .interpOk obs => some (.inl (.ok obs))
  | .safeCall prog fn abi ins fuel => some (.inr (runSafeFlatNat prog fn abi ins fuel))
  | .sfiOk obs => some (.inr (.ok obs))
  | .sfiTrapped kind => some (.inr (.trapped kind))
  | _ => none

/-- Concrete, genuinely non-trivial `CicGroundModel` over `MiniVExpr` & `InterpSpecPin`
(`IsDefEq` requires `WF`, `EnvPinned`, typing of both terms including Mode V's 6th `FlatCallSafe`
proof argument, AND exact ground evaluation agreement). -/
def miniCicModel : CicGroundModel where
  VEnv := InterpSpecPin
  VExpr := MiniVExpr
  WF E := E.specVersion = 1
  EnvPinned E := E.wellFormed = true
  HasType := MiniHasType
  IsDefEq E e1 e2 ty :=
    E.specVersion = 1 ∧ E.wellFormed = true ∧
    MiniHasType E e1 ty ∧ MiniHasType E e2 ty ∧ evalMiniExpr e1 = evalMiniExpr e2
  interpCallResultTy := .interpCallResultTy
  sfiCallResultTy := .sfiCallResultTy
  trFlatCallSafe := .flatCallSafeTy
  trVerifiedCall := .verifiedCall
  trInterpOk := .interpOk
  trSafeCall := .safeCall
  trSfiOk := .sfiOk
  trSfiTrapped := .sfiTrapped
  betaDeltaIotaVerified := by
    intro _ hWF hPin _ _ _ _ _ _ _ hTy heval
    exact ⟨hWF, hPin, hTy, trivial, by simp [evalMiniExpr, heval]⟩
  betaDeltaIotaSafe := by
    intro _ hWF hPin _ _ _ _ _ _ heval
    exact ⟨hWF, hPin, trivial, trivial, by simp [evalMiniExpr, heval]⟩
  betaDeltaIotaSafeTrapped := by
    intro _ hWF hPin _ _ _ _ _ _ heval
    exact ⟨hWF, hPin, trivial, trivial, by simp [evalMiniExpr, heval]⟩

/-- Minimal non-vacuous operational model proving `JitStepUbRefines` + `jitReduce_sound_of_stepUb`
compose cleanly end-to-end (`<= std3`). -/
def sumToStepSem : NativeSem :=
  NativeSem.ofExec .x86_64
    (fun _ _ _ _ => True)
    (fun _ entry _ ins obs =>
      entry = "sum_to" ∧ ins = #[] ∧ obs = { rc := 55#64, outs := #[] })

def sumToMockImg : CodeImage :=
  { arch := .x86_64, text := ByteArray.mk #[0xC3], entries := [("sum_to", 0)] }

def sumToMockDecode (raw : NativeObs) : JitObs :=
  { status := .ok, stepUb := 11, obs := raw }

theorem sumTo_jitStepUbRefines :
    JitStepUbRefines sumToStepSem sumToMockImg sumToProg "sum_to" (sumToAbi 10)
      (fun ins => decide (ins = #[])) (sumToAbi 10) sumToMockDecode := by
  refine ⟨⟨rfl, ⟨0, rfl, by decide⟩, rfl⟩, ?_, ?_⟩
  · intro ins hdom
    have hnil : ins = #[] := of_decide_eq_true hdom
    subst hnil; rfl
  · refine ⟨trivial, ?_, ?_⟩
    · intro ins hdom
      exact ⟨{ rc := 55#64, outs := #[] }, rfl, of_decide_eq_true hdom, rfl⟩
    · intro ins rawObs _ ⟨_, hins, hobs⟩
      dsimp only
      intro _ sins hsins
      have hnil : sins = #[] := by
        have hsz : sins.size = 0 := by
          have := congrArg Array.size hsins
          simpa [sizedInputs, hins] using this
        exact Array.eq_empty_of_size_eq_zero hsz
      subst hnil hobs
      exact sumTo_fuel11_ok

theorem sumTo_sfi_fuel11_ok :
    runSafeFlatNat sumToProg "sum_to" (sumToAbi 10) #[] 11 =
      .ok { rc := 55#64, outs := #[] } := by
  t_kernel_rfl

theorem sumTo_jitSfiStepUbRefines :
    JitSfiStepUbRefines sumToStepSem sumToMockImg sumToProg "sum_to" (sumToAbi 10)
      (fun ins => decide (ins = #[])) (sumToAbi 10) sumToMockDecode := by
  refine ⟨⟨rfl, ⟨0, rfl, by decide⟩, rfl⟩, ?_, ?_⟩
  · intro ins hdom; have hnil : ins = #[] := of_decide_eq_true hdom; subst hnil; rfl
  · refine ⟨trivial,
      fun ins hdom => ⟨{ rc := 55#64, outs := #[] }, rfl, of_decide_eq_true hdom, rfl⟩, ?_⟩
    intro ins rawObs _ ⟨_, hins, hobs⟩
    refine ⟨?_, fun kind htrap => by cases htrap⟩
    intro _ sins hsins
    have hnil : sins = #[] := Array.eq_empty_of_size_eq_zero (by
      have := congrArg Array.size hsins; simpa [sizedInputs, hins] using this)
    subst hnil hobs
    exact sumTo_sfi_fuel11_ok

/-- Operational model for a Mode S SFI image trapping `.oobMem` on `oobStoreProg`. -/
def oobStoreStepSem : NativeSem :=
  NativeSem.ofExec .x86_64
    (fun _ _ _ _ => True)
    (fun _ entry _ ins obs =>
      entry = "oob_store" ∧ ins = #[] ∧ obs = { rc := 0#64, outs := #[] })

def oobStoreMockImg : CodeImage :=
  { arch := .x86_64, text := ByteArray.mk #[0xC3], entries := [("oob_store", 0)] }

def oobStoreMockDecode (raw : NativeObs) : JitObs :=
  { status := .trapped .oobMem, stepUb := 4, obs := raw }

theorem oobStore_jitSfiStepUbRefines :
    JitSfiStepUbRefines oobStoreStepSem oobStoreMockImg oobStoreProg "oob_store"
      (NativeAbi.ofArgs #[]) (fun ins => decide (ins = #[])) (NativeAbi.ofArgs #[])
      oobStoreMockDecode := by
  refine ⟨⟨rfl, ⟨0, rfl, by decide⟩, rfl⟩, ?_, ?_⟩
  · intro ins hdom; have hnil : ins = #[] := of_decide_eq_true hdom; subst hnil; rfl
  · refine ⟨trivial,
      fun ins hdom => ⟨{ rc := 0#64, outs := #[] }, rfl, of_decide_eq_true hdom, rfl⟩, ?_⟩
    intro ins rawObs _ ⟨_, hins, hobs⟩
    refine ⟨(fun hok => by cases hok), ?_⟩
    intro kind htrap sins hsins
    cases htrap
    have hnil : sins = #[] := Array.eq_empty_of_size_eq_zero (by
      have := congrArg Array.size hsins; simpa [sizedInputs, hins] using this)
    subst hnil hobs
    exact sfi_oobStore_traps_rfl

/-- End-to-end Layer 3 Step 3b test (Mode V `.ok`). -/
theorem sumTo_jit_bytesem_e2e :
    runVerifiedFlatNat sumToProg "sum_to" (sumToAbi 10) #[] 5000 sumTo_safe =
      .ok { rc := 55#64, outs := #[] } :=
  jit_bytesem_implies_runVerifiedFlatNat sumTo_jitStepUbRefines
    (by rw [sizedInputs_empty]; decide)
    (NativeSem.returns_of_ofExec ⟨rfl, sizedInputs_empty, rfl⟩)
    rfl (by decide : 11 ≤ 5000) sumTo_safe

/-- End-to-end Layer 3 Step 3b test (Mode S `.trapped .oobMem`). -/
theorem oobStore_jit_bytesem_trapped_e2e :
    runSafeFlatNat oobStoreProg "oob_store" (NativeAbi.ofArgs #[]) #[] 5000 =
      .trapped .oobMem :=
  jit_bytesem_implies_runSafeFlatNat_trapped oobStore_jitSfiStepUbRefines
    (by rw [sizedInputs_empty]; decide)
    (NativeSem.returns_of_ofExec ⟨rfl, sizedInputs_empty, rfl⟩)
    rfl (by decide : 4 ≤ 5000)

/-- End-to-end Layer 3 Step 3c test: `interpSpec_ground_defeq_conservative` on `miniCicModel`. -/
theorem sumTo_interpSpec_ground_defeq :
    miniCicModel.IsDefEq canonicalInterpSpecPin
      (miniCicModel.trVerifiedCall sumToProg "sum_to" (sumToAbi 10) #[] 11
        (.safeWitness sumToProg "sum_to" (sumToAbi 10) #[]))
      (miniCicModel.trInterpOk { rc := 55#64, outs := #[] })
      miniCicModel.interpCallResultTy :=
  interpSpec_ground_defeq_conservative miniCicModel
    (E := canonicalInterpSpecPin) rfl canonicalInterpSpecPin_wellFormed
    (hSafeTerm := .safeWitness sumToProg "sum_to" (sumToAbi 10) #[])
    ⟨rfl, rfl, rfl, rfl, sumTo_safe⟩ sumTo_verified_rfl

/-- End-to-end Layer 3 (`3a+3b+3c`) Mode V composition on `miniCicModel`. -/
theorem sumTo_jitReduce_sound_e2e :
    miniCicModel.IsDefEq canonicalInterpSpecPin
      (miniCicModel.trVerifiedCall sumToProg "sum_to" (sumToAbi 10) #[] 5000
        (.safeWitness sumToProg "sum_to" (sumToAbi 10) #[]))
      (miniCicModel.trInterpOk { rc := 55#64, outs := #[] })
      miniCicModel.interpCallResultTy :=
  jitReduce_sound_of_stepUb miniCicModel
    (E := canonicalInterpSpecPin) rfl canonicalInterpSpecPin_wellFormed
    sumTo_jitStepUbRefines
    (hSafeTerm := .safeWitness sumToProg "sum_to" (sumToAbi 10) #[])
    ⟨rfl, rfl, rfl, rfl, sumTo_safe⟩
    (by rw [sizedInputs_empty]; decide)
    (NativeSem.returns_of_ofExec ⟨rfl, sizedInputs_empty, rfl⟩)
    rfl (by decide : 11 ≤ 5000)

/-- End-to-end Layer 3 (`3a+3b+3c`) Mode S `.ok` composition on `miniCicModel`. -/
theorem sumTo_jitSfiReduce_sound_e2e :
    miniCicModel.IsDefEq canonicalInterpSpecPin
      (miniCicModel.trSafeCall sumToProg "sum_to" (sumToAbi 10) #[] 5000)
      (miniCicModel.trSfiOk { rc := 55#64, outs := #[] })
      miniCicModel.sfiCallResultTy :=
  jitSfiReduce_sound_of_stepUb miniCicModel
    (E := canonicalInterpSpecPin) rfl canonicalInterpSpecPin_wellFormed
    sumTo_jitSfiStepUbRefines
    (by rw [sizedInputs_empty]; decide)
    (NativeSem.returns_of_ofExec ⟨rfl, sizedInputs_empty, rfl⟩)
    rfl (by decide : 11 ≤ 5000)

/-- End-to-end Layer 3 (`3a+3b+3c`) Mode S `.trapped .oobMem` composition on `miniCicModel`. -/
theorem oobStore_jitSfiReduce_trapped_e2e :
    miniCicModel.IsDefEq canonicalInterpSpecPin
      (miniCicModel.trSafeCall oobStoreProg "oob_store" (NativeAbi.ofArgs #[]) #[] 5000)
      (miniCicModel.trSfiTrapped .oobMem)
      miniCicModel.sfiCallResultTy :=
  jitSfiReduce_trapped_sound_of_stepUb miniCicModel
    (E := canonicalInterpSpecPin) rfl canonicalInterpSpecPin_wellFormed
    oobStore_jitSfiStepUbRefines
    (by rw [sizedInputs_empty]; decide)
    (NativeSem.returns_of_ofExec ⟨rfl, sizedInputs_empty, rfl⟩)
    rfl (by decide : 4 ≤ 5000)

/-! ### Negative Non-Vacuity & `InterpSpecPin` Tamper-Detection Tests -/

/-- Non-vacuity 1: distinct results (`55#64` vs `56#64`) are NOT definitionally equal. -/
theorem miniCicModel_distinct_not_defeq :
    ¬ miniCicModel.IsDefEq canonicalInterpSpecPin
        (miniCicModel.trInterpOk { rc := 55#64, outs := #[] })
        (miniCicModel.trInterpOk { rc := 56#64, outs := #[] })
        miniCicModel.interpCallResultTy := by
  intro ⟨_, _, _, _, heq⟩
  cases heq

private theorem oobStore_fuel4_ub :
    interpFlatBytesBackedge oobStoreProg "oob_store" (NativeAbi.ofArgs #[]) #[] 4 = .ub := by
  t_kernel_rfl

/-- Non-vacuity 2: unsafe call (`oobStoreProg`) has NO well-typed 6th proof argument. -/
theorem miniCicModel_unsafe_no_proof_arg (e : miniCicModel.VExpr) :
    ¬ miniCicModel.HasType canonicalInterpSpecPin e
        (miniCicModel.trFlatCallSafe oobStoreProg "oob_store" (NativeAbi.ofArgs #[]) #[]) := by
  cases e with
  | safeWitness prog fn abi ins =>
    intro ⟨hp, hfn, habi, hins, ⟨k, obs, hk⟩⟩
    subst hp hfn habi hins
    have hdet := interpFlatBytesBackedge_det hk (by intro h; cases h)
      oobStore_fuel4_ub (by intro h; cases h)
    cases hdet
  | interpCallResultTy | sfiCallResultTy | flatCallSafeTy _ _ _ _ | verifiedCall _ _ _ _ _ _
  | interpOk _ | safeCall _ _ _ _ _ | sfiOk _ | sfiTrapped _ =>
    intro h; exact h

/-- Tamper detection 1: mutating `supportsRodata` invalidates `wellFormed`. -/
theorem pin_tamper_supportsRodata_rejected :
    ({ canonicalInterpSpecPin with supportsRodata := false }).wellFormed = false := by
  t_kernel_rfl

/-- Non-vacuity 3: unpinned environment is NEVER `IsDefEq`. -/
theorem miniCicModel_unpinned_not_defeq :
    ¬ miniCicModel.IsDefEq { canonicalInterpSpecPin with supportsRodata := false }
        (miniCicModel.trInterpOk { rc := 55#64, outs := #[] })
        (miniCicModel.trInterpOk { rc := 55#64, outs := #[] })
        miniCicModel.interpCallResultTy := by
  intro ⟨_, hpin, _, _, _⟩
  rw [pin_tamper_supportsRodata_rejected] at hpin
  cases hpin

/-- Tamper detection 2: mutating `defaultSfiStackBytes` invalidates `wellFormed`. -/
theorem pin_tamper_stackBytes_rejected :
    ({ canonicalInterpSpecPin with defaultSfiStackBytes := 16384 }).wellFormed = false := by
  t_kernel_rfl

/-- Tamper detection 3: mutating trigger `mode` invalidates `computeMetadataFnv64`. -/
theorem pin_tamper_triggerMode_rejected :
    ({ canonicalInterpSpecPin with
       triggers := match canonicalInterpSpecPin.triggers with
         | t :: rest => { t with mode := .modeSFlat } :: rest
         | [] => [] }).wellFormed = false := by
  t_kernel_rfl

/-- Tamper detection 4: mutating `requiresWellTypedProof` invalidates `computeMetadataFnv64`. -/
theorem pin_tamper_requiresProof_rejected :
    ({ canonicalInterpSpecPin with
       triggers := match canonicalInterpSpecPin.triggers with
         | t :: rest => { t with requiresWellTypedProof := false } :: rest
         | [] => [] }).wellFormed = false := by
  t_kernel_rfl

/-- Tamper detection 5: mutating `forbiddenConsts` invalidates `computeMetadataFnv64`. -/
theorem pin_tamper_forbiddenConsts_rejected :
    ({ canonicalInterpSpecPin with
       forbiddenConsts := canonicalInterpSpecPin.forbiddenConsts.tail }).wellFormed = false := by
  t_kernel_rfl

/-- Tamper detection 6: mutating `allowedAxioms` invalidates `wellFormed`. -/
theorem pin_tamper_allowedAxioms_rejected :
    ({ canonicalInterpSpecPin with
       allowedAxioms := "fakeAxiom" :: canonicalInterpSpecPin.allowedAxioms }).wellFormed =
      false := by
  t_kernel_rfl

/-- Tamper detection 7: mutating `declDigests` invalidates `computeMetadataFnv64`. -/
theorem pin_tamper_declDigests_rejected :
    ({ canonicalInterpSpecPin with
       declDigests := match canonicalInterpSpecPin.declDigests with
         | d :: rest => { d with constInfoDigestFnv64 := 1 } :: rest
         | [] => [] }).wellFormed = false := by
  t_kernel_rfl

/-! ## 4. Strict `std3` Audits (`#assert_std3` + `AxiomAudit`) & Live `EnvPinned` Closure Audit -/

#assert_std3 interpBackedge_mono
#assert_std3 runFlatNat_mono
#assert_std3 runVerifiedFlatNat_never_ub
#assert_std3 runVerifiedFlatNat_unique
#assert_std3 runSafeFlatNat_mono
#assert_std3 runSafeFlatNat_ok_implies_backedge
#assert_std3 flatCallSafe_of_runSafeFlatNat_ok
#assert_std3 storeBytesRegionsFrom_some_implies_storeBytesRegions
#assert_std3 SpecArena.storeMemSfi_some_implies_storeMem

#assert_std3 decodeFlatBytes_of_decodeFlatModule
#assert_std3 decodeFlatBytes_encodeFlatFnListSized
#assert_std3 decodeFlatBytes_encodeModuleToSizedBytes
#assert_std3 decodeLqb0FlatBytes_encodeLqb0FlatFnList
#assert_std3 decodeLqb0FlatBytes_encodeLqb0Module
#assert_std3 encodeLqb0FlatModule_toList
#assert_std3 encodeLqb0Module_toList
#assert_std3 decodeLqb0FlatBytes_eq_raw
#assert_std3 decodeRodataListAux_emitRodataElems
#assert_std3 decodeRodataSection_bytes
#assert_std3 decodeRodataSection_emitOptionalRodata
#assert_std3 specArenaInit_toArenaMem
#assert_std3 specArena_loadVal_eq_arenaMem
#assert_std3 specArena_storeMem_eq_arenaMem
#assert_std3 interpFlatBytesBackedge_iff_interpFlatNatResult
#assert_std3 returns_of_runVerifiedFlatNat
#assert_std3 post_of_runVerifiedFlatNat
#assert_std3 returns_of_runSafeFlatNat
#assert_std3 flatCallSafe_of_interpRealization
#assert_std3 interpLqb0BytesBackedge_eq_raw
#assert_std3 runSafeLqb0Nat_eq_raw
#assert_std3 returns_of_runVerifiedLqb0Nat
#assert_std3 post_of_runVerifiedLqb0Nat
#assert_std3 returns_of_runSafeLqb0Nat
#assert_std3 post_of_runSafeLqb0Nat
#assert_std3 lqb0CallSafe_of_interpRealization
#assert_std3 flatCallSafe_of_wp_terminates
#assert_std3 jit_bytesem_implies_interpSpec
#assert_std3 jit_bytesem_implies_runVerifiedFlatNat
#assert_std3 jit_bytesem_implies_runSafeFlatNat
#assert_std3 jit_bytesem_implies_runSafeFlatNat_trapped
#assert_std3 jit_bytesem_implies_returns

#assert_std3 interpSpec_ground_defeq_conservative
#assert_std3 interpSafe_ground_defeq_conservative
#assert_std3 interpSafe_trapped_ground_defeq_conservative
#assert_std3 jitReduce_sound_of_stepUb
#assert_std3 jitSfiReduce_sound_of_stepUb
#assert_std3 jitSfiReduce_trapped_sound_of_stepUb
#assert_std3 canonicalInterpSpecPin_wellFormed
#assert_std3 sumTo_verified_rfl
#assert_std3 sumTo_verified_fuel1000
#assert_std3 copyDouble_lqb0_verified_rfl
#assert_std3 fidelity_modeS_rfl
#assert_std3 fidelity_modeV_rfl
#assert_std3 fidelity_rodata_write_traps_rfl
#assert_std3 fidelity_rodata_decodeFlatBytes_rfl
#assert_std3 fidelity_rodata_decodeLqb0FlatBytes_rfl
#assert_std3 sfi_oobLoad_traps_rfl
#assert_std3 sfi_udivZero_traps_rfl
#assert_std3 sfi_sdivOverflow_traps_rfl
#assert_std3 sfi_callDepth_traps_rfl
#assert_std3 sfi_stackalloc_straddle_traps_rfl
#assert_std3 sfi_stackalloc_overflow_traps_rfl
#assert_std3 sfi_stackalloc_outer_access_ok_rfl
#assert_std3 sfi_stackalloc_oversize_traps_rfl
#assert_std3 sfi_input_write_traps_rfl

#assert_std3 collatz27_via_runVerifiedFlatNat
#assert_std3 collatz27_via_runVerifiedLqb0Nat
#assert_std3 collatz7_via_runSafeLqb0Nat
#assert_std3 lratAccept_unsat_of_runVerifiedFlatNat
#assert_std3 c0Div144_via_runVerifiedFlatNat
#assert_std3 sfi_oobStore_traps_rfl
#assert_std3 sfi_oobStore_mono_fuel10000
#assert_std3 sfi_divZero_mono_fuel10000
#assert_std3 copyDouble_lqb0_modeS_rfl
#assert_std3 sumTo_jit_bytesem_e2e
#assert_std3 oobStore_jit_bytesem_trapped_e2e
#assert_std3 sumTo_interpSpec_ground_defeq
#assert_std3 sumTo_jitReduce_sound_e2e
#assert_std3 sumTo_jitSfiReduce_sound_e2e
#assert_std3 oobStore_jitSfiReduce_trapped_e2e
#assert_std3 miniCicModel_distinct_not_defeq
#assert_std3 miniCicModel_unsafe_no_proof_arg
#assert_std3 miniCicModel_unpinned_not_defeq
#assert_std3 pin_tamper_supportsRodata_rejected
#assert_std3 pin_tamper_stackBytes_rejected
#assert_std3 pin_tamper_triggerMode_rejected
#assert_std3 pin_tamper_requiresProof_rejected
#assert_std3 pin_tamper_forbiddenConsts_rejected
#assert_std3 pin_tamper_allowedAxioms_rejected
#assert_std3 pin_tamper_declDigests_rejected

open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show MetaM Unit from do
  checkEnvNoArm "InterpSpecTest"
  checkEnvNoX64 "InterpSpecTest"
  checkAllowedAxioms [
    ``LeanQbe.T.Interp.runFlatNat_mono,
    ``LeanQbe.T.Interp.runSafeFlatNat_mono,
    ``LeanQbe.T.Interp.runSafeFlatNat_ok_implies_backedge,
    ``LeanQbe.T.Interp.SpecArena.storeMemSfi_some_implies_storeMem,
    ``LeanQbe.T.Interp.decodeRodataListAux_emitRodataElems,
    ``LeanQbe.T.Interp.decodeRodataSection_emitOptionalRodata,
    ``LeanQbe.T.Interp.interpFlatBytesBackedge_iff_interpFlatNatResult,
    ``LeanQbe.T.Interp.returns_of_runVerifiedFlatNat,
    ``LeanQbe.T.Interp.returns_of_runVerifiedLqb0Nat,
    ``LeanQbe.T.Interp.returns_of_runSafeLqb0Nat,
    ``LeanQbe.T.Interp.flatCallSafe_of_interpRealization,
    ``LeanQbe.T.Interp.lqb0CallSafe_of_interpRealization,
    ``LeanQbe.T.Interp.flatCallSafe_of_wp_terminates,
    ``LeanQbe.T.Interp.jit_bytesem_implies_runVerifiedFlatNat,
    ``LeanQbe.T.Interp.jit_bytesem_implies_runSafeFlatNat_trapped,
    ``LeanQbe.T.Interp.interpSpec_ground_defeq_conservative,
    ``LeanQbe.T.Interp.interpSafe_trapped_ground_defeq_conservative,
    ``LeanQbe.T.Interp.jitReduce_sound_of_stepUb,
    ``LeanQbe.T.Interp.jitSfiReduce_sound_of_stepUb,
    ``LeanQbe.T.Interp.jitSfiReduce_trapped_sound_of_stepUb,
    ``collatz27_via_runVerifiedFlatNat,
    ``collatz27_via_runVerifiedLqb0Nat,
    ``collatz7_via_runSafeLqb0Nat,
    ``lratAccept_unsat_of_runVerifiedFlatNat,
    ``c0Div144_via_runVerifiedFlatNat,
    ``sumTo_jit_bytesem_e2e,
    ``oobStore_jit_bytesem_trapped_e2e,
    ``sumTo_jitReduce_sound_e2e,
    ``sumTo_jitSfiReduce_sound_e2e,
    ``oobStore_jitSfiReduce_trapped_e2e,
    ``miniCicModel_distinct_not_defeq,
    ``miniCicModel_unsafe_no_proof_arg,
    ``miniCicModel_unpinned_not_defeq
  ]
  -- Verify full `.private`-resolved `std3` + kernel purity of all 4 `InterpSpec` triggers:
  checkDeclsStd3 [
    ``LeanQbe.T.Interp.runVerifiedFlatNat,
    ``LeanQbe.T.Interp.runSafeFlatNat,
    ``LeanQbe.T.Interp.runVerifiedLqb0Nat,
    ``LeanQbe.T.Interp.runSafeLqb0Nat
  ]
  -- Live `EnvPinned` transitive-closure purity audit against `canonicalInterpSpecPin`:
  let env ← getEnv
  let forbidden := canonicalInterpSpecPin.forbiddenConsts
  let allowedAx := canonicalInterpSpecPin.allowedAxioms
  for root in [
    ``LeanQbe.T.Interp.runVerifiedFlatNat,
    ``LeanQbe.T.Interp.runSafeFlatNat,
    ``LeanQbe.T.Interp.runVerifiedLqb0Nat,
    ``LeanQbe.T.Interp.runSafeLqb0Nat
  ] do
    let mut visited : Std.HashSet Name := {}
    let mut stack : Array Name := #[root]
    while !stack.isEmpty do
      let c := stack.back!
      stack := stack.pop
      if visited.contains c then continue
      visited := visited.insert c
      let cs := c.toString
      if forbidden.contains cs then
        throwError "InterpSpec closure of {root} contains forbidden constant {cs}"
      if (cs.splitOn "HashMap").length > 1 then
        throwError "InterpSpec closure of {root} depends on HashMap ({cs})"
      let some ci := env.find? c
        | throwError "InterpSpec closure of {root} references missing constant {cs}"
      if ci.isUnsafe then
        throwError "InterpSpec closure of {root} contains unsafe constant {cs}"
      let modName? := env.getModuleIdxFor? c |>.bind fun idx => env.header.moduleNames[idx.toNat]?
      let isCoreStd := match modName? with
        | some m =>
          let ms := m.toString
          ms.startsWith "Init" || ms.startsWith "Std"
        | none => false
      match ci with
      | .defnInfo _ | .thmInfo _ | .quotInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ =>
        pure ()
      | .opaqueInfo _ =>
        throwError "InterpSpec closure of {root} contains opaque constant {cs}"
      | _ =>
        -- Remaining `ConstantInfo` variant (axiom declaration): fail closed outside `allowedAx`.
        match Lean.getOriginalConstKind? env c with
        | some .thm =>
          -- Module-erased proof stub; its private body was audited by `checkDeclsStd3` above.
          pure ()
        | some .defn =>
          if !isCoreStd then
            throwError "InterpSpec closure of {root} contains unexposed non-core def stub {cs}"
        | _ =>
          if !allowedAx.contains cs then
            throwError "InterpSpec closure of {root} contains disallowed axiom {cs}"
      -- Reject `@[extern]` / `@[implemented_by]` on any non-Init/Std decl
      -- (compiler-generated `*.ctorIdx` is already verified by `checkDeclsStd3` above):
      if !isCoreStd then
        if Lean.isExtern env c then
          throwError "InterpSpec closure of {root} contains non-core @[extern] {cs}"
        if let some imp := Lean.Compiler.getImplementedBy? env c then
          let isCtorIdx := match c with | .str _ "ctorIdx" => true | _ => false
          if !isCtorIdx then
            throwError "InterpSpec closure of {root} has non-core @[implemented_by] {cs} -> {imp}"
      for d in ci.type.getUsedConstants do
        if !visited.contains d then stack := stack.push d
      if let some val := ci.value? then
        for d in val.getUsedConstants do
          if !visited.contains d then stack := stack.push d
  -- Live `ConstantInfo` declaration audit against EVERY `canonicalInterpSpecPin.declDigests`:
  let mut liveDigestAcc : UInt64 := 0xcbf29ce484222325
  for d in canonicalInterpSpecPin.declDigests do
    let nm := d.constName.toName
    let some ci := env.find? nm
      | throwError "Pinned declaration {d.constName} missing from environment"
    let kindOk : Bool := match d.kind, ci with
      | .defnInfo, .defnInfo _ => true
      | .ctorInfo, .ctorInfo _ => true
      | .recursorInfo, .recInfo _ => true
      | .inductInfo, .inductInfo _ => true
      | _, _ => false
    if !kindOk then
      throwError "Pinned declaration {d.constName} has mismatched ConstantInfo kind"
    if ci.levelParams.length != d.numUnivParams then
      throwError "Pinned {d.constName}: univ={ci.levelParams.length}, want {d.numUnivParams}"
    if d.requireSafe && ci.isUnsafe then
      throwError "Pinned declaration {d.constName} is unsafe"
    if d.requireNoExtern then
      if Lean.isExtern env nm then
        throwError "Pinned declaration {d.constName} has @[extern]"
      if (Lean.Compiler.getImplementedBy? env nm).isSome then
        throwError "Pinned declaration {d.constName} has @[implemented_by]"
    let tyH := hash ci.type
    let valH := (ci.value?.map hash).getD 0
    let entryDigest := fnv1a64Step
      (fnv1a64Step 0xcbf29ce484222325 d.constName.toByteArray.data.toList)
      [ constKindTag d.kind, UInt8.ofNat ci.levelParams.length,
        UInt8.ofNat tyH.toNat, UInt8.ofNat (tyH >>> 8).toNat,
        UInt8.ofNat valH.toNat, UInt8.ofNat (valH >>> 8).toNat ]
    if entryDigest == 0 then
      throwError "Pinned declaration {d.constName} produced zero ConstantInfo digest"
    liveDigestAcc := (liveDigestAcc ^^^ entryDigest) * 0x100000001b3
  if liveDigestAcc == 0 then
    throwError "Live ConstantInfo aggregate digest is zero"
  let pin := canonicalInterpSpecPin.metadataFnv64
  IO.println s!"[InterpSpecTest] EnvPinned live closure + ConstantInfo audit OK (pin={pin})"
  IO.println s!"[InterpSpecTest] Live ConstantInfo digest={liveDigestAcc}"

/-! ## 5. Compiled Differential Parity Check (`InterpSpec` vs `interpFlatNatResult`) -/

#eval show IO Unit from do
  -- 1. Collatz(837799) parity: Mode V & Mode S vs interpFlatNatResult
  let abiCol := Collatz.collatzAbi 837799 1000
  let rSpecCol := interpFlatBytesBackedge collatzSizedProg "collatz_check" abiCol #[] 2000
  let rSfiCol := runSafeFlatNat collatzSizedProg "collatz_check" abiCol #[] 2000
  let rRefCol := interpFlatNatResult collatzInterpReal.flatNat "collatz_check" abiCol #[] 20000
  if rSpecCol != .ok { rc := 1#64, outs := #[] } ||
     rSfiCol != .ok { rc := 1#64, outs := #[] } ||
     rRefCol != rSpecCol then
    throw <| IO.userError "Collatz(837799) differential parity mismatch"

  -- 2. LratBytes RUP-accept, reject, and RAT-accept parity
  let rAccV := interpFlatBytesBackedge lratSizedProg "lrat_check_bytes"
    (LratBytes.lratAbi 512) lratAcceptIns 5000
  let rAccS := runSafeFlatNat lratSizedProg "lrat_check_bytes"
    (LratBytes.lratAbi 512) lratAcceptIns 5000
  let rAccRef := interpFlatNatResult lratInterpReal.flatNat "lrat_check_bytes"
    (LratBytes.lratAbi 512) (sizedInputs lratAcceptIns) 50000
  if rAccV != .ok { rc := 1#64, outs := #[] } || rAccS != .ok { rc := 1#64, outs := #[] } ||
     rAccRef != rAccV then
    throw <| IO.userError "LratBytes(RUP-accept) differential parity mismatch"

  let rRejV := interpFlatBytesBackedge lratSizedProg "lrat_check_bytes"
    (LratBytes.lratAbi 512) lratRejectIns 5000
  let rRejS := runSafeFlatNat lratSizedProg "lrat_check_bytes"
    (LratBytes.lratAbi 512) lratRejectIns 5000
  let rRejRef := interpFlatNatResult lratInterpReal.flatNat "lrat_check_bytes"
    (LratBytes.lratAbi 512) (sizedInputs lratRejectIns) 50000
  if rRejV != .ok { rc := 0#64, outs := #[] } || rRejS != .ok { rc := 0#64, outs := #[] } ||
     rRejRef != rRejV then
    throw <| IO.userError "LratBytes(reject) differential parity mismatch"

  let lratRatIns : Array SizedBytes :=
    #[SizedBytes.ofList nvRatDimacsBytes, SizedBytes.ofList nvRatAcceptBytes]
  let rRatV := interpFlatBytesBackedge lratSizedProg "lrat_check_bytes"
    (LratBytes.lratAbi 1024) lratRatIns 5000
  let rRatS := runSafeFlatNat lratSizedProg "lrat_check_bytes"
    (LratBytes.lratAbi 1024) lratRatIns 5000
  let rRatRef := interpFlatNatResult lratInterpReal.flatNat "lrat_check_bytes"
    (LratBytes.lratAbi 1024) (sizedInputs lratRatIns) 50000
  if rRatV != .ok { rc := 1#64, outs := #[] } || rRatS != .ok { rc := 1#64, outs := #[] } ||
     rRatRef != rRatV then
    throw <| IO.userError "LratBytes(RAT-accept) differential parity mismatch"

  IO.println "[InterpSpecTest] Compiled differential parity (Collatz + LratBytes RUP/Rej/RAT): OK"

end LeanQbeTest.T.InterpSpecTest
