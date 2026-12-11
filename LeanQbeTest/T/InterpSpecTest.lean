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

1. End-to-end kernel `t_kernel_rfl` Mode V reflection lifted via `InterpRealization` with ZERO
   re-proofs and ZERO custom axioms on real verified checkers (`Collatz(27)` and `LratBytes` C0
   Binary LRAT UNSAT checker!).
2. Mode S total SFI kernel `t_kernel_rfl` tests catching OOB loads, OOB stores, `.rodata` write
   attempts, unsigned div-by-zero, signed `INT_MIN / -1` overflow, and call-stack overflow cleanly
   without UB.
3. Porting-fidelity tests covering `.rodata` tables (`RO-1..5`), lexical `.stackalloc` (`SA-1..4`),
   `8`-argument (`>6`, `IC-5`) internal callees, and `LQB0\x01`-framed wire envelopes.
4. Monotone-fuel upper-bound tests (`runFlatNat_mono`, `runSafeFlatNat_mono`) and non-vacuous
   `JitStepUbRefines` + `CicGroundModel` Layer-3 composition witness.
5. Strict `#assert_std3`, `AxiomAudit.checkAllowedAxioms`, ISA-isolation (`checkEnvNoArm`,
   `checkEnvNoX64`), live `EnvPinned` transitive-closure purity audit (verifying `0`
   `WellFounded.fix`/`Acc.rec`/`opaque`/`HashMap`/`partial`), and compiled differential parity.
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

/-- End-to-end zero-axiom kernel `t_kernel_rfl` proof of `Collatz(27)` via `runVerifiedFlatNat`
at backedge fuel `128` (vs `4096` for step-fuelled `interpFlatCallKernel`!), lifted with zero
re-proofs via `post_of_runVerifiedFlatNat`! -/
theorem collatz27_via_runVerifiedFlatNat : Collatz.collatzReachesOne 200 27 := by
  haveI : ModuleNoStackAlloc (Collatz.collatzProc 27 200).unit.mod := collatzMod_noStackAlloc
  have hrun :
      runVerifiedFlatNat collatzSizedProg "collatz_check" (Collatz.collatzAbi 27 200) #[] 128
        collatz27_flatCallSafe = .ok { rc := 1#64, outs := #[] } := by
    t_kernel_rfl
  have hdom : (Collatz.collatzProc 27 200).dom (sizedInputs #[]) = true := by
    rw [sizedInputs_empty]; exact Collatz.collatzDom_empty 27 200
  exact post_of_runVerifiedFlatNat (P := Collatz.collatzProc 27 200)
    collatzInterpReal collatzSizedProg_valid rfl hdom collatz27_flatCallSafe hrun rfl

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

/-! ## 3. Non-Vacuous `JitStepUbRefines` + `CicGroundModel` Layer-3 Witness -/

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

/-- End-to-end Layer 3 Step 3b test: `JitStepUbRefines` + `ByteSem` return + `11 ≤ 5000` derives
`runVerifiedFlatNat ... 5000 = .ok { rc := 55#64, outs := #[] }`. -/
theorem sumTo_jit_bytesem_e2e :
    runVerifiedFlatNat sumToProg "sum_to" (sumToAbi 10) #[] 5000 sumTo_safe =
      .ok { rc := 55#64, outs := #[] } :=
  jit_bytesem_implies_runVerifiedFlatNat sumTo_jitStepUbRefines
    (by rw [sizedInputs_empty]; decide)
    (NativeSem.returns_of_ofExec ⟨rfl, sizedInputs_empty, rfl⟩)
    rfl (by decide : 11 ≤ 5000) sumTo_safe

/-! ## 4. Strict `std3` Audits (`#assert_std3` + `AxiomAudit`) & Live `EnvPinned` Closure Audit -/

#assert_std3 interpBackedge_mono
#assert_std3 runFlatNat_mono
#assert_std3 runVerifiedFlatNat_never_ub
#assert_std3 runVerifiedFlatNat_unique
#assert_std3 runSafeFlatNat_mono
#assert_std3 runSafeFlatNat_ok_implies_backedge
#assert_std3 flatCallSafe_of_runSafeFlatNat_ok

#assert_std3 decodeFlatBytes_of_decodeFlatModule
#assert_std3 decodeFlatBytes_encodeFlatFnListSized
#assert_std3 decodeFlatBytes_encodeModuleToSizedBytes
#assert_std3 decodeLqb0FlatBytes_encodeLqb0FlatFnList
#assert_std3 specArenaInit_toArenaMem
#assert_std3 specArena_loadVal_eq_arenaMem
#assert_std3 specArena_storeMem_eq_arenaMem
#assert_std3 interpFlatBytesBackedge_iff_interpFlatNatResult
#assert_std3 returns_of_runVerifiedFlatNat
#assert_std3 post_of_runVerifiedFlatNat
#assert_std3 returns_of_runSafeFlatNat
#assert_std3 flatCallSafe_of_interpRealization
#assert_std3 flatCallSafe_of_wp_terminates
#assert_std3 jit_bytesem_implies_interpSpec
#assert_std3 jit_bytesem_implies_runVerifiedFlatNat
#assert_std3 jit_bytesem_implies_runSafeFlatNat
#assert_std3 jit_bytesem_implies_returns

#assert_std3 interpSpec_ground_defeq_conservative
#assert_std3 interpSafe_ground_defeq_conservative
#assert_std3 jitReduce_sound_of_stepUb
#assert_std3 jitSfiReduce_sound_of_stepUb
#assert_std3 canonicalInterpSpecPin_wellFormed
#assert_std3 sumTo_verified_rfl
#assert_std3 sumTo_verified_fuel1000
#assert_std3 copyDouble_lqb0_verified_rfl
#assert_std3 fidelity_modeS_rfl
#assert_std3 fidelity_modeV_rfl
#assert_std3 fidelity_rodata_write_traps_rfl
#assert_std3 sfi_oobLoad_traps_rfl
#assert_std3 sfi_udivZero_traps_rfl
#assert_std3 sfi_sdivOverflow_traps_rfl
#assert_std3 sfi_callDepth_traps_rfl

#assert_std3 collatz27_via_runVerifiedFlatNat
#assert_std3 lratAccept_unsat_of_runVerifiedFlatNat
#assert_std3 c0Div144_via_runVerifiedFlatNat
#assert_std3 sfi_oobStore_traps_rfl
#assert_std3 sfi_oobStore_mono_fuel10000
#assert_std3 sfi_divZero_mono_fuel10000
#assert_std3 copyDouble_lqb0_modeS_rfl
#assert_std3 sumTo_jit_bytesem_e2e

open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show MetaM Unit from do
  checkEnvNoArm "InterpSpecTest"
  checkEnvNoX64 "InterpSpecTest"
  checkAllowedAxioms [
    ``LeanQbe.T.Interp.runFlatNat_mono,
    ``LeanQbe.T.Interp.runSafeFlatNat_mono,
    ``LeanQbe.T.Interp.runSafeFlatNat_ok_implies_backedge,
    ``LeanQbe.T.Interp.interpFlatBytesBackedge_iff_interpFlatNatResult,
    ``LeanQbe.T.Interp.returns_of_runVerifiedFlatNat,
    ``LeanQbe.T.Interp.flatCallSafe_of_interpRealization,
    ``LeanQbe.T.Interp.flatCallSafe_of_wp_terminates,
    ``LeanQbe.T.Interp.jit_bytesem_implies_runVerifiedFlatNat,
    ``LeanQbe.T.Interp.interpSpec_ground_defeq_conservative,
    ``LeanQbe.T.Interp.jitReduce_sound_of_stepUb,
    ``collatz27_via_runVerifiedFlatNat,
    ``lratAccept_unsat_of_runVerifiedFlatNat,
    ``c0Div144_via_runVerifiedFlatNat,
    ``sumTo_jit_bytesem_e2e
  ]
  -- Live `EnvPinned` transitive-closure purity audit against `canonicalInterpSpecPin`:
  let env ← getEnv
  let forbidden := canonicalInterpSpecPin.forbiddenConsts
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
        throwError "InterpSpec executable closure of {root} contains forbidden constant {cs}"
      if (cs.splitOn "HashMap").length > 1 then
        throwError "InterpSpec executable closure of {root} depends on HashMap ({cs})"
      if let some ci := env.find? c then
        if ci.isUnsafe then
          throwError "InterpSpec executable closure of {root} contains unsafe constant {cs}"
        if ci matches .opaqueInfo _ then
          throwError "InterpSpec executable closure of {root} contains opaque constant {cs}"
        if let some val := ci.value? then
          for d in val.getUsedConstants do
            if !visited.contains d then stack := stack.push d
  let pin := canonicalInterpSpecPin.metadataFnv64
  IO.println s!"[InterpSpecTest] EnvPinned live closure audit OK (pin={pin})"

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
