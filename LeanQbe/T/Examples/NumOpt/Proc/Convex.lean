/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.ScreenSound
public import LeanQbe.T.Examples.NumOpt.Spec.Convex.GapSafeScreen
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proc`: Arch-Free Verified Procedures, Dualities, Convergence & `#assert_std3`

Packages BOTH verified NumOpt C0 modules as arch-free `QbeUnit`s, `@[interp_realization]`s, and
`NativeProc`s compatible with BOTH `InterpVM` AND closed x86-64 `byteSem` JIT
(`LeanQbe.Attest.runExec`):

1. **`bwenCheckerUnit` / `bwenCheckerProc` / `bwenCheckerOutProc`** (`39` verified functions):
   - `bwen_checker_duality_sound`: returning `1#64` proves BOTH Tier-1 `BwenProblem` optimality
     gap + universal dual sphere AND Tier-2 Elitist/Group-SGL weak-duality optimality gap
     (`≤ gap_hi ≤ tol`).
2. **`bwenVerifiedSolverUnit` / `bwenVerifiedSolverProc`** (`55` verified functions):
   - `bwen_vsolv_duality_sound`: returning `1#64` proves the returned `beta` in
     `work[64..64+8*p)` achieves BOTH Tier-1 optimality gap + universal dual sphere AND Tier-2
     weak-duality optimality gap (`≤ gap_hi ≤ tol`).
   - `bwen_vsolv_code_convergence_sound` (`ρMin > 0` geometric contraction) AND
     `bwen_vsolv_rho0_convergence_sound` (`ρ = 0` reciprocal `O(1/K)`): proved **directly on
     `(bwenVerifiedSolverProc workLen outLen hout).Returns ins obs`** with zero opaque step
     functions and zero runtime overflow assumptions!
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Checker
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Solver
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.ScreenSound
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Verified `QbeUnit`s & `@[interp_realization]`s -/

/-- Closed verified 39-function QBE unit for `iv64.h` + `bwen_checker.h`. -/
@[expose] public def bwenCheckerUnit : QbeUnit :=
  ⟨Src.Checker.bwenCheckerMod, bwenCheckerEnv, bwenCheckerModule_ok⟩

/-- Certified interpreter realization of `bwenCheckerUnit` (auto-discovered by `runExec`). -/
@[expose, interp_realization] public def bwenCheckerInterpReal :
    InterpRealization bwenCheckerUnit :=
  InterpRealization.ofUnit bwenCheckerUnit rfl

/-- Closed verified 55-function QBE unit for `iv64.h` + `bwen_checker.h` +
`bwen_verified_solver.h`. -/
@[expose] public def bwenVerifiedSolverUnit : QbeUnit :=
  ⟨Src.VerifiedSolver.bwenVerifiedSolverMod, bwenVerifiedSolverEnv, bwenVerifiedSolverModule_ok⟩

/-- Certified interpreter realization of `bwenVerifiedSolverUnit`. -/
@[expose, interp_realization] public def bwenVerifiedSolverInterpReal :
    InterpRealization bwenVerifiedSolverUnit :=
  InterpRealization.ofUnit bwenVerifiedSolverUnit rfl

/-! ## 2. ABIs, Arena Domains, & Byte-Level Postconditions -/

/-- Zero-copyback 6-argument ABI for `bwen_check_bytes(prob, plen, cert, clen, work, wlen)`. -/
@[expose] public def bwenCheckerAbi (workLen : Nat) : NativeAbi :=
  NativeAbi.buf2Work workLen

/-- Header-readback 6-argument ABI for `bwen_check_bytes` (reads back `outLen` bytes from `work`,
default `64` bytes for `[status, D_lo, P_hi, gap_hi, err_code, screened, n, p]`). -/
@[expose] public def bwenCheckerOutAbi (workLen : Nat) (outLen : Nat := bwenOutHdrBytes) :
    NativeAbi :=
  NativeAbi.buf2Out workLen outLen

/-- Solution-readback 6-argument ABI for `bwen_vsolv_solve_and_check_bytes` (reads back `outLen`
bytes from `work`: 64-byte certified header + `beta[p]` + optional `theta[n]` + `screen[p]`). -/
@[expose] public def bwenVerifiedSolverAbi (workLen outLen : Nat) : NativeAbi :=
  NativeAbi.buf2Out workLen outLen

@[expose] public def bwenCheckerDom (workLen : Nat) : NativeDom :=
  nativeArenaDom (bwenCheckerAbi workLen) maxNativeArenaBytes

@[expose] public def bwenCheckerOutDom (workLen : Nat) (outLen : Nat := bwenOutHdrBytes) :
    NativeDom :=
  nativeArenaDom (bwenCheckerOutAbi workLen outLen) maxNativeArenaBytes

@[expose] public def bwenVerifiedSolverDom (workLen outLen : Nat) : NativeDom :=
  nativeArenaDom (bwenVerifiedSolverAbi workLen outLen) maxNativeArenaBytes

/-- Zero-copyback byte-level optimality postcondition for `bwen_check_bytes`. -/
@[expose] public def bwenCheckerPost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 → (h : 1 < ins.size) →
    ∃ wb' : List UInt8, BwenCheckBytesWitness ins[0] ins[1] wb')

/-- Header-readback byte-level optimality postcondition for `bwen_check_bytes`. -/
@[expose] public def bwenCheckerOutPost (outLen : Nat := bwenOutHdrBytes) : NativePost :=
  fun ins obs =>
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 1#64 → (h : 1 < ins.size) →
      ∃ (outBs wb' : List UInt8),
        obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
        BwenCheckBytesWitness ins[0] ins[1] wb')

/-- Solution-readback byte-level duality + code-level convergence postcondition for
`bwen_vsolv_solve_and_check_bytes`. -/
@[expose] public def bwenVerifiedSolverPost (outLen : Nat) : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ∃ (outBs wb' : List UInt8),
    obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
    (obs.rc = 1#64 → (h : 1 < ins.size) → BwenVsolvBytesWitness ins[0] ins[1] wb') ∧
    ((∃ ows : List (BitVec 64),
        bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64) →
      (h : 1 < ins.size) → BwenVsolvConvergeWitness ins[0] ins[1] wb')

/-- `hRun`-free arena byte-level duality + code-level convergence postcondition for
`bwen_verified_solve_arena`: discharges `work[48] = P.n ≠ 0` and `BwenVsolvConvergeWitness`
purely from static scratch sizing (`bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0`)
without any runtime pointer-alignment or `hRun` hypothesis! -/
@[expose] public def bwenVerifiedSolverArenaPost (workLen outLen : Nat) : NativePost :=
  fun ins obs =>
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    ∃ (outBs wb' : List UInt8),
      obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
      (obs.rc = 1#64 → (h : 1 < ins.size) → BwenVsolvBytesWitness ins[0] ins[1] wb') ∧
      ((h : 1 < ins.size) →
        ∀ (pws : List (BitVec 64)) (P : UnifiedProb),
          bytes64 pws = ins[0] → decodeProbWords pws = some P →
          ins[1].length % 8 = 0 →
          bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen → workLen % 8 = 0 →
          (∃ ows : List (BitVec 64),
            bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 = BitVec.ofNat 64 P.n) ∧
          BwenVsolvConvergeWitness ins[0] ins[1] wb')

/-! ## 3. Arch-Free `QbeCallSpec` Proofs & Packaged `NativeProc`s -/

private theorem bwen_check_bytes_mem :
    Src.Checker.bwen_check_bytes ∈ bwenCheckerUnit.mod.fns := by
  change Src.Checker.bwen_check_bytes ∈ Src.Checker.bwenCheckerMod.fns
  rw [bwenCheckerFns_eq]
  simp [checkerEntryFns]

private theorem bwen_verified_solve_arena_mem :
    Src.VerifiedSolver.bwen_verified_solve_arena ∈ bwenVerifiedSolverUnit.mod.fns := by
  change Src.VerifiedSolver.bwen_verified_solve_arena ∈
    Src.VerifiedSolver.bwenVerifiedSolverMod.fns
  rw [bwenVerifiedSolverFns_eq]
  simp [verifiedSolverFns]

private theorem bwen_vsolv_solve_and_check_bytes_mem :
    Src.VerifiedSolver.bwen_vsolv_solve_and_check_bytes ∈ bwenVerifiedSolverUnit.mod.fns := by
  change Src.VerifiedSolver.bwen_vsolv_solve_and_check_bytes ∈
    Src.VerifiedSolver.bwenVerifiedSolverMod.fns
  rw [bwenVerifiedSolverFns_eq]
  simp [verifiedSolverFns]

private theorem sep_rearr5 (A B C D E : Mem 64 → Prop) :
    (A ⋆ B ⋆ (C ⋆ D) ⋆ E) = (C ⋆ (D ⋆ A ⋆ B ⋆ E)) := by
  ac_rfl

private theorem bwenCheckerEnv_wp_check_bytes :
    ∀ xs m Q X, bwenCheckBytesSpec xs m Q X →
      Func.wp bwenCheckerEnv Src.Checker.bwen_check_bytes_body xs m Q X := by
  have hmem : Src.Checker.bwen_check_bytes ∈ Src.Checker.bwenCheckerMod.fns := bwen_check_bytes_mem
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenCheckerModule_ok.fnsOk pre Src.Checker.bwen_check_bytes post hsp).2.2
  exact fun xs m Q X hs => hfn xs m Q X (bwenCheckerEnv_has_check_bytes xs m Q X hs)

private theorem bwenVerifiedSolverEnv_wp_verified_solve_arena :
    ∀ xs m Q X, bwenVerifiedSolveArenaSpec xs m Q X →
      Func.wp bwenVerifiedSolverEnv Src.VerifiedSolver.bwen_verified_solve_arena_body
        xs m Q X := by
  have hmem : Src.VerifiedSolver.bwen_verified_solve_arena ∈
      Src.VerifiedSolver.bwenVerifiedSolverMod.fns := bwen_verified_solve_arena_mem
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenVerifiedSolverModule_ok.fnsOk pre
    Src.VerifiedSolver.bwen_verified_solve_arena post hsp).2.2
  exact fun xs m Q X hs =>
    hfn xs m Q X (bwenVerifiedSolverEnv_has_verified_solve_arena xs m Q X hs)

private theorem bwenVerifiedSolverEnv_wp_solve_and_check_bytes :
    ∀ xs m Q X, bwenVsolvSolveAndCheckBytesSpec xs m Q X →
      Func.wp bwenVerifiedSolverEnv Src.VerifiedSolver.bwen_vsolv_solve_and_check_bytes_body
        xs m Q X := by
  have hmem : Src.VerifiedSolver.bwen_vsolv_solve_and_check_bytes ∈
      Src.VerifiedSolver.bwenVerifiedSolverMod.fns := bwen_vsolv_solve_and_check_bytes_mem
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenVerifiedSolverModule_ok.fnsOk pre
    Src.VerifiedSolver.bwen_vsolv_solve_and_check_bytes post hsp).2.2
  exact fun xs m Q X hs =>
    hfn xs m Q X (bwenVerifiedSolverEnv_has_solve_and_check_bytes xs m Q X hs)

/-- Arch-free `QbeCallSpec` for `bwen_check_bytes` under zero-copyback `bwenCheckerAbi`. -/
public theorem bwenChecker_callSpec (workLen : Nat) :
    QbeCallSpec bwenCheckerUnit "bwen_check_bytes"
      (bwenCheckerAbi workLen) (bwenCheckerDom workLen) bwenCheckerPost :=
  callSpec_of_bytes3_wp (body := Src.Checker.bwen_check_bytes_body)
    bwen_check_bytes_mem (fun _ h => h) fun _ hi _ _ _ _ _ h0 h1 hw h0l h1l hwl hm =>
      bwenCheckerEnv_wp_check_bytes _ _ _ _
        ⟨_, _, _, _, hm, h0, h1, hw, by omega, by omega, by omega,
          fun rc wb' _ _ h01 _ hok => ⟨h01, fun h1 _ => ⟨wb', hok h1⟩⟩⟩

/-- Arch-free `QbeCallSpec` for `bwen_check_bytes` with `outLen`-byte header readback. -/
public theorem bwenCheckerOut_callSpec (workLen : Nat) (outLen : Nat := bwenOutHdrBytes)
    (hout : outLen ≤ workLen) :
    QbeCallSpec bwenCheckerUnit "bwen_check_bytes"
      (bwenCheckerOutAbi workLen outLen) (bwenCheckerOutDom workLen outLen)
      (bwenCheckerOutPost outLen) := by
  refine QbeCallSpec.ofBuf2Out (body := Src.Checker.bwen_check_bytes_body) hout
    bwen_check_bytes_mem (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  exact bwenCheckerEnv_wp_check_bytes _ _ _ _
    ⟨ins[0], ins[1], List.replicate workLen 0, R, hm,
      toNat_ofNat_lt64 (by omega), toNat_ofNat_lt64 (by omega),
      by rw [List.length_replicate]; exact toNat_ofNat_lt64 (by omega),
      by omega, by omega, by rw [List.length_replicate]; omega,
      fun rc wb' m' hwbL h01 hmOut hok =>
        ⟨wb'.take outLen,
          bytes (ps + BitVec.ofNat 64 outLen) (wb'.drop outLen) ⋆
            bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ R,
          by rw [List.length_take, hwbL, List.length_replicate]; exact Nat.min_eq_left hout,
          by
            have hlenW : wb'.length = workLen := by rwa [List.length_replicate] at hwbL
            have hsp := eq_append_At ps (wb'.take outLen) (wb'.drop outLen) (by simp; omega)
            rw [List.take_append_drop, List.length_take_of_le (by omega)] at hsp
            dsimp only [bytes] at hmOut ⊢
            rw [hsp] at hmOut
            exact (sep_rearr5 (Eq (ins[0].At p0)) (Eq (ins[1].At p1))
              (Eq ((wb'.take outLen).At ps))
              (Eq ((wb'.drop outLen).At (ps + BitVec.ofNat 64 outLen))) R) ▸ hmOut,
          ⟨h01, fun h1 _ => ⟨wb'.take outLen, wb', rfl, rfl, hok h1⟩⟩⟩⟩

/-- Arch-free `QbeCallSpec` for `bwen_vsolv_solve_and_check_bytes` (`outLen`-byte solution
readback), propagating BOTH `ArenaNoWrap` and zero-filled scratch directly into
`bwenVsolvSolveAndCheckBytesSpec` for end-to-end duality + code-level convergence! -/
public theorem bwenVerifiedSolver_callSpec (workLen outLen : Nat) (hout : outLen ≤ workLen) :
    QbeCallSpec bwenVerifiedSolverUnit "bwen_vsolv_solve_and_check_bytes"
      (bwenVerifiedSolverAbi workLen outLen) (bwenVerifiedSolverDom workLen outLen)
      (bwenVerifiedSolverPost outLen) := by
  have hwfScr : (bwenVerifiedSolverAbi workLen outLen).scratchWellFormed = true := by
    dsimp only [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed]
    simp [hout]
  refine ⟨Src.VerifiedSolver.bwen_vsolv_solve_and_check_bytes_body,
    bwen_vsolv_solve_and_check_bytes_mem, hwfScr, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hIn hScr hNwIn hNwScr m hm
  have hdom' := hdom
  unfold bwenVerifiedSolverDom nativeArenaDom at hdom'
  have hwf := (Bool.and_eq_true _ _).mp hdom' |>.1
  have hsum : (ins.toList.map List.length).sum + workLen ≤ maxNativeArenaBytes := by
    have hs := of_decide_eq_true ((Bool.and_eq_true _ _).mp hdom' |>.2)
    simpa [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs] using hs
  have hins2 : 2 ≤ ins.size := by
    simp [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, NativeAbi.wellFormed] at hwf
    omega
  obtain ⟨p0, b0, p1, b1, inRest, ps, bs, rfl, rfl, hlen0, hlen1, hscrLe, ⟨hi, hb0, hb1⟩,
    hbs, hm'⟩ := arenaUnpack_2_1 hins2 hsum hIn (by
      simpa [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
        pushScratchSpec, NativeAbi.ofArgs] using hScr) hm
  subst hb0; subst hb1
  have hnw0 : p0.toNat + ins[0].length < 2 ^ 64 := by
    simpa using hNwIn (p0, ins[0]) (by simp)
  have hnws : ps.toNat + (List.replicate workLen (0 : UInt8)).length < 2 ^ 64 := by
    have := hNwScr (ps, bs) (by simp)
    simpa [hbs] using this
  unfold maxNativeArenaBytes at hlen0 hlen1 hscrLe
  have hbsLen : bs.length = workLen := by rw [hbs, List.length_replicate]
  let Qpost : Post [i64] := fun rets m' =>
    ∃ outs : NativeOutputs,
      ArenaReadsOuts m' [(ps, bs)] (bwenVerifiedSolverAbi workLen outLen).outs outs ∧
      bwenVerifiedSolverPost outLen ins ⟨rets.1, outs⟩
  have hwp := bwenVerifiedSolverEnv_wp_solve_and_check_bytes
    (p0, BitVec.ofNat 64 ins[0].length, p1, BitVec.ofNat 64 ins[1].length,
      ps, BitVec.ofNat 64 workLen, ()) m Qpost (fun _ _ _ _ => False)
    ⟨ins[0], ins[1], List.replicate workLen 0, arenaMem inRest, hm',
      toNat_ofNat_lt64 (by omega), toNat_ofNat_lt64 (by omega),
      by rw [List.length_replicate]; exact toNat_ofNat_lt64 (by omega),
      by omega, by omega, by rw [List.length_replicate]; omega,
      fun rc wb' m' hwbL h01 hmOut hCert hConv _ => by
        have hlenW : wb'.length = workLen := by rwa [List.length_replicate] at hwbL
        have houtLen : (wb'.take outLen).length = outLen := by
          rw [List.length_take, hlenW, Nat.min_eq_left hout]
        have hmSplit : (Eq ((wb'.take outLen).At ps) ⋆
            (bytes (ps + BitVec.ofNat 64 outLen) (wb'.drop outLen) ⋆
              bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ arenaMem inRest)) m' := by
          have hsp := eq_append_At ps (wb'.take outLen) (wb'.drop outLen) (by simp; omega)
          rw [List.take_append_drop, List.length_take_of_le (by omega)] at hsp
          dsimp only [bytes] at hmOut ⊢
          rw [hsp] at hmOut
          exact (sep_rearr5 (Eq (ins[0].At p0)) (Eq (ins[1].At p1))
            (Eq ((wb'.take outLen).At ps))
            (Eq ((wb'.drop outLen).At (ps + BitVec.ofNat 64 outLen)))
            (arenaMem inRest)) ▸ hmOut
        have hro : ArenaReadsOuts m' [(ps, bs)] (bwenVerifiedSolverAbi workLen outLen).outs
            #[wb'.take outLen] := by
          have hro0 := arenaReadsOuts_at (bs := bs) (by rw [houtLen]; omega) hmSplit
          simpa [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
            pushScratchSpec, NativeAbi.ofArgs, houtLen] using hro0
        exact ⟨#[wb'.take outLen], hro, h01, wb'.take outLen, wb', rfl, rfl,
          fun h1 _ => hCert h1,
          fun hows _ => hConv hows (by rw [List.length_replicate]) hnws hnw0⟩⟩
  have hargs : nativeArgs ((p0, ins[0]) :: (p1, ins[1]) :: inRest) [(ps, bs)]
      (bwenVerifiedSolverAbi workLen outLen).args.toList =
      (p0, BitVec.ofNat 64 ins[0].length, p1, BitVec.ofNat 64 ins[1].length,
        ps, BitVec.ofNat 64 workLen, ()) := by
    simp [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, nativeArgs, evalNativeArg, hbsLen]
    rfl
  change Func.wp bwenVerifiedSolverEnv _ _ _ Qpost _
  rw [hargs]
  exact hwp

/-- Zero-copyback verified `NativeProc` for `bwen_check_bytes`. -/
@[expose] public def bwenCheckerProc (workLen : Nat) : NativeProc where
  unit := bwenCheckerUnit
  fn := "bwen_check_bytes"
  abi := bwenCheckerAbi workLen
  dom := bwenCheckerDom workLen
  post := bwenCheckerPost
  spec := bwenChecker_callSpec workLen

/-- Header-readback verified `NativeProc` for `bwen_check_bytes`. -/
@[expose] public def bwenCheckerOutProc (workLen : Nat) (outLen : Nat := bwenOutHdrBytes)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenCheckerUnit
  fn := "bwen_check_bytes"
  abi := bwenCheckerOutAbi workLen outLen
  dom := bwenCheckerOutDom workLen outLen
  post := bwenCheckerOutPost outLen
  spec := bwenCheckerOut_callSpec workLen outLen hout

private theorem bv64_and7_of_mod8 {k : Nat} (hlt : k < 2 ^ 64) (hmod : k % 8 = 0) :
    (BitVec.ofNat 64 k &&& 7#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have h7 : (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 := rfl
  rw [h7, Nat.and_two_pow_sub_one_eq_mod]; exact hmod

private theorem bv64_ofNat_P_n_ne_zero {P : UnifiedProb} : BitVec.ofNat 64 P.n ≠ 0#64 := by
  have hd := P.hn
  intro h0
  have h1 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold bwenMaxDim at hd; omega)] at h1
  change P.n = 0 at h1; omega

/-- Arch-free `hRun`-free `QbeCallSpec` for `bwen_verified_solve_arena` (`outLen`-byte solution
readback), discharging `work[48] = P.n ≠ 0` and `BwenVsolvConvergeWitness` purely from static
scratch sizing and `ArenaNoWrap` (ZERO `hRun` hypothesis!). -/
public theorem bwenVerifiedSolverArena_callSpec (workLen outLen : Nat) (hout : outLen ≤ workLen) :
    QbeCallSpec bwenVerifiedSolverUnit "bwen_verified_solve_arena"
      (bwenVerifiedSolverAbi workLen outLen) (bwenVerifiedSolverDom workLen outLen)
      (bwenVerifiedSolverArenaPost workLen outLen) := by
  have hwfScr : (bwenVerifiedSolverAbi workLen outLen).scratchWellFormed = true := by
    dsimp only [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed]
    simp [hout]
  refine ⟨Src.VerifiedSolver.bwen_verified_solve_arena_body,
    bwen_verified_solve_arena_mem, hwfScr, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hIn hScr hNwIn hNwScr m hm
  have hdom' := hdom
  unfold bwenVerifiedSolverDom nativeArenaDom at hdom'
  have hwf := (Bool.and_eq_true _ _).mp hdom' |>.1
  have hsum : (ins.toList.map List.length).sum + workLen ≤ maxNativeArenaBytes := by
    have hs := of_decide_eq_true ((Bool.and_eq_true _ _).mp hdom' |>.2)
    simpa [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs] using hs
  have hins2 : 2 ≤ ins.size := by
    simp [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, NativeAbi.wellFormed] at hwf
    omega
  obtain ⟨p0, b0, p1, b1, inRest, ps, bs, rfl, rfl, hlen0, hlen1, hscrLe, ⟨hi, hb0, hb1⟩,
    hbs, hm'⟩ := arenaUnpack_2_1 hins2 hsum hIn (by
      simpa [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
        pushScratchSpec, NativeAbi.ofArgs] using hScr) hm
  subst hb0; subst hb1
  have hnw0 : p0.toNat + ins[0].length < 2 ^ 64 := by
    simpa using hNwIn (p0, ins[0]) (by simp)
  have hnws : ps.toNat + (List.replicate workLen (0 : UInt8)).length < 2 ^ 64 := by
    have := hNwScr (ps, bs) (by simp)
    simpa [hbs] using this
  unfold maxNativeArenaBytes at hlen0 hlen1 hscrLe
  have hbsLen : bs.length = workLen := by rw [hbs, List.length_replicate]
  let Qpost : Post [i64] := fun rets m' =>
    ∃ outs : NativeOutputs,
      ArenaReadsOuts m' [(ps, bs)] (bwenVerifiedSolverAbi workLen outLen).outs outs ∧
      bwenVerifiedSolverArenaPost workLen outLen ins ⟨rets.1, outs⟩
  have hwp := bwenVerifiedSolverEnv_wp_verified_solve_arena
    (p0, BitVec.ofNat 64 ins[0].length, p1, BitVec.ofNat 64 ins[1].length,
      ps, BitVec.ofNat 64 workLen, ()) m Qpost (fun _ _ _ _ => False)
    ⟨ins[0], ins[1], List.replicate workLen 0, arenaMem inRest, hm',
      toNat_ofNat_lt64 (by omega), toNat_ofNat_lt64 (by omega),
      by rw [List.length_replicate]; exact toNat_ofNat_lt64 (by omega),
      by omega, by omega, by rw [List.length_replicate]; omega,
      fun rc wb' m' hwbL h01 hmOut hCert hConv hComp => by
        have hlenW : wb'.length = workLen := by rwa [List.length_replicate] at hwbL
        have houtLen : (wb'.take outLen).length = outLen := by
          rw [List.length_take, hlenW, Nat.min_eq_left hout]
        have hmSplit : (Eq ((wb'.take outLen).At ps) ⋆
            (bytes (ps + BitVec.ofNat 64 outLen) (wb'.drop outLen) ⋆
              bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ arenaMem inRest)) m' := by
          have hsp := eq_append_At ps (wb'.take outLen) (wb'.drop outLen) (by simp; omega)
          rw [List.take_append_drop, List.length_take_of_le (by omega)] at hsp
          dsimp only [bytes] at hmOut ⊢
          rw [hsp] at hmOut
          exact (sep_rearr5 (Eq (ins[0].At p0)) (Eq (ins[1].At p1))
            (Eq ((wb'.take outLen).At ps))
            (Eq ((wb'.drop outLen).At (ps + BitVec.ofNat 64 outLen)))
            (arenaMem inRest)) ▸ hmOut
        have hro : ArenaReadsOuts m' [(ps, bs)] (bwenVerifiedSolverAbi workLen outLen).outs
            #[wb'.take outLen] := by
          have hro0 := arenaReadsOuts_at (bs := bs) (by rw [houtLen]; omega) hmSplit
          simpa [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
            pushScratchSpec, NativeAbi.ofArgs, houtLen] using hro0
        refine ⟨#[wb'.take outLen], hro, h01, wb'.take outLen, wb', rfl, rfl,
          fun h1 _ => hCert h1,
          fun _ pws P hpB hdecP ha8 hNeed hw8 => ?_⟩
        have hp8 : ins[0].length % 8 = 0 := by rw [← hpB, bytes64_length_eq]; omega
        obtain ⟨ows, hows, h6⟩ := hComp hnws hnw0
          (bv64_and7_of_mod8 (by omega) hw8)
          (bv64_and7_of_mod8 (by omega) hp8)
          (fun _ => bv64_and7_of_mod8 (by omega) ha8)
          pws P hpB hdecP (by rw [List.length_replicate]; exact hNeed)
        exact ⟨⟨ows, hows, h6⟩,
          hConv ⟨ows, hows, h6 ▸ bv64_ofNat_P_n_ne_zero⟩
            (by rw [List.length_replicate]) hnws hnw0⟩⟩
  have hargs : nativeArgs ((p0, ins[0]) :: (p1, ins[1]) :: inRest) [(ps, bs)]
      (bwenVerifiedSolverAbi workLen outLen).args.toList =
      (p0, BitVec.ofNat 64 ins[0].length, p1, BitVec.ofNat 64 ins[1].length,
        ps, BitVec.ofNat 64 workLen, ()) := by
    simp [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, nativeArgs, evalNativeArg, hbsLen]
    rfl
  change Func.wp bwenVerifiedSolverEnv _ _ _ Qpost _
  rw [hargs]
  exact hwp

/-- Solution-readback `hRun`-free arena `NativeProc` for `bwen_verified_solve_arena`. -/
@[expose] public def bwenVerifiedSolverArenaProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenVerifiedSolverUnit
  fn := "bwen_verified_solve_arena"
  abi := bwenVerifiedSolverAbi workLen outLen
  dom := bwenVerifiedSolverDom workLen outLen
  post := bwenVerifiedSolverArenaPost workLen outLen
  spec := bwenVerifiedSolverArena_callSpec workLen outLen hout

/-- Solution-readback verified `NativeProc` for `bwen_vsolv_solve_and_check_bytes`. -/
@[expose] public def bwenVerifiedSolverProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenVerifiedSolverUnit
  fn := "bwen_vsolv_solve_and_check_bytes"
  abi := bwenVerifiedSolverAbi workLen outLen
  dom := bwenVerifiedSolverDom workLen outLen
  post := bwenVerifiedSolverPost outLen
  spec := bwenVerifiedSolver_callSpec workLen outLen hout

/-! ## 4. Top-Level Kernel Soundness & Code-Level Convergence Theorems (`<= std3`) -/

private theorem bytes64_inj {xs ys : List (BitVec 64)} (h : bytes64 xs = bytes64 ys) :
    xs = ys :=
  bytesOf64_inj ((bytesOf_i64_eq_bytes64 xs).trans (h.trans (bytesOf_i64_eq_bytes64 ys).symm))

/-- **Top-Level Checker Duality Soundness (`bwen_checker_duality_sound`, `<= std3`):** -/
public theorem bwen_checker_duality_sound {workLen : Nat} {ins : NativeInputs} {obs : NativeObs}
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {ci : CertInput}
    (hret : (bwenCheckerProc workLen).Returns ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1]) (hdecC : decodeCertWords P.n P.p cws = some ci) :
    let β : RVec P.p := fun j => f64ValRat (ci.betaBits.getD j.val 0#64)
    (∃ sβ : Fin P.effNg → Rat, P.BoxFeas β ∧ P.NormBounds β sβ ∧
      ∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat), P.BoxFeas β' → P.NormBounds β' s' →
        P.unifiedObj β sβ - P.unifiedObj β' s' ≤ ci.tol) ∧
    (∀ (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (_hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0),
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      ∃ θ : RVec P.n, B.BoxFeas β ∧
        (∀ β' : RVec P.p, B.BoxFeas β' → B.obj β - B.obj β' ≤ ci.tol) ∧
        (∀ βstar : RVec P.p, B.BoxFeas βstar → (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) →
          normSq (vecSub (B.res βstar) θ) ≤ 2 * ci.tol)) := by
  have hpost := NativeProc.post_of_returns hret
  obtain ⟨wb', pws', cws', ows, P', ci', hdr, hp', hdecP', hc', hdecC', _, _, _, _, _, _, hw⟩ :=
    hpost.2 hrc hi
  have hpEq : pws' = pws := bytes64_inj (hp'.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdecP'
  subst hdecP'
  have hcEq : cws' = cws := bytes64_inj (hc'.trans hcBytes.symm)
  rw [hcEq, hdecC, Option.some.injEq] at hdecC'
  subst hdecC'
  have htolEq : f64ValRat ci.tolBits = ci.tol := by
    simp +zetaHave only [decodeCertWords] at hdecC
    by_cases h1 : cws.length < 2
    · rw [ite_eq_left h1] at hdecC; cases hdecC
    · rw [ite_eq_right h1] at hdecC
      by_cases h2 : cws.length ≠
          2 + P.p + if ((cws.getD 1 0#64 &&& 1#64) != 0#64) = true then P.n else 0
      · rw [ite_eq_left h2] at hdecC; cases hdecC
      · rw [ite_eq_right h2] at hdecC
        by_cases h3 : f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64)
        · rw [dite_eq_left h3] at hdecC; cases hdecC; rfl
        · rw [dite_eq_right h3] at hdecC; cases hdecC
  constructor
  · obtain ⟨sβ, hβ, hsβ, hgap⟩ := hw.unified_opt_gap
    exact ⟨sβ, hβ, hsβ, fun β' s' hβ' hs' => by
      have ⟨h1, h2⟩ := hgap β' s' hβ' hs'; rw [htolEq] at h2; grind⟩
  · intro loVal hiVal hlo hhi hcurv hbwen
    obtain ⟨θ, hβ, hgap, hsph⟩ := hw.tier1_gap_and_sphere loVal hiVal hlo hhi hcurv hbwen
    have hgt : f64ValRat hdr.gap_hi ≤ ci.tol := by
      have := hw.2.2.2.2.2.2.2.1; rwa [htolEq] at this
    refine ⟨θ, hβ, fun β' hβ' => ?_, fun βstar hstar hmin => ?_⟩
    · have ⟨h1, h2⟩ := hgap β' hβ'; rw [htolEq] at h2; grind
    · have h1 := hsph βstar hstar hmin; grind

/-- **Top-Level VerifiedSolver Duality Soundness (`bwen_vsolv_duality_sound`, `<= std3`):** -/
public theorem bwen_vsolv_duality_sound {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs} {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (hret : (bwenVerifiedSolverProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen) :
    ∃ (outBs : List UInt8) (ows betaWs : List (BitVec 64)) (hdr : OutHdr),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧ decodeOutHdr ows = some hdr ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      f64ValRat hdr.gap_hi ≤ f64ValRat (vsolvEffTolBits aws) ∧
      let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∃ sβ : Fin P.effNg → Rat, P.BoxFeas β ∧ P.NormBounds β sβ ∧
        ∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat), P.BoxFeas β' → P.NormBounds β' s' →
          P.unifiedObj β sβ - P.unifiedObj β' s' ≤ f64ValRat hdr.gap_hi) ∧
      (∀ (loVal hiVal : RVec P.p)
        (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
        (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
        (_hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0),
        let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
        ∃ θ : RVec P.n, B.BoxFeas β ∧
          (∀ β' : RVec P.p, B.BoxFeas β' → B.obj β - B.obj β' ≤ f64ValRat hdr.gap_hi) ∧
          (∀ βstar : RVec P.p, B.BoxFeas βstar → (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) →
            normSq (vecSub (B.res βstar) θ) ≤ 2 * f64ValRat hdr.gap_hi)) := by
  have hpost := NativeProc.post_of_returns hret
  obtain ⟨_, outBs, wb', houts, houtEq, hCert, _⟩ := hpost
  obtain ⟨pws', aws', ows, betaWs, P', hdr, hp', hdecP', ha', hows, hdecO,
    _, _, _, _, hbetaB, hw⟩ := hCert hrc hi
  have hpEq : pws' = pws := bytes64_inj (hp'.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdecP'
  subst hdecP'
  have haEq : aws' = aws := bytes64_inj (ha'.trans haBytes.symm)
  subst haEq
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [houtEq, List.take_take, Nat.min_eq_left (by omega)]
  have htakeBeta : (outBs.drop bwenOutHdrBytes).take (8 * P.p) =
      (wb'.drop bwenOutHdrBytes).take (8 * P.p) := by
    rw [houtEq, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  refine ⟨outBs, ows, betaWs, hdr, houts, htakeHdr ▸ hows, hdecO,
    hw.1, htakeBeta ▸ hbetaB, hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, ?_, ?_⟩
  · obtain ⟨sβ, hβ, hsβ, hgap⟩ := hw.unified_opt_gap
    exact ⟨sβ, hβ, hsβ, fun β' s' hβ' hs' => (hgap β' s' hβ' hs').1⟩
  · intro loVal hiVal hlo hhi hcurv hbwen
    obtain ⟨θ, hβ, hgap, hsph⟩ := hw.tier1_gap_and_sphere loVal hiVal hlo hhi hcurv hbwen
    exact ⟨θ, hβ, fun β' hβ' => (hgap β' hβ').1, hsph⟩

/-- **End-to-End Code-Level Strongly-Convex Convergence (`bwen_vsolv_code_convergence_sound`,
`<= std3`):**
Proved **directly on `(bwenVerifiedSolverProc workLen outLen hout).Returns ins obs`** (valid for
BOTH `InterpVM` and closed x86-64 `byteSem` JIT!) with ZERO opaque step functions and ZERO
runtime overflow assumptions: for ANY Tier-1 strongly-convex finite-box problem `P` with static
regime `R` and iteration budget `bwenCodeIterBound ... ≤ vsolvEffMaxIters aws`, whenever the
solver completes (`hRun`: `ows.getD 6 0#64 ≠ 0#64`, i.e., `work[48] = P.n ≠ 0`, witnessing
8-byte pointer alignment and `bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0`,
whether `obs.rc = 1#64` early-certified OR `obs.rc = 0#64` max-iters exit!), the returned `betaWs`
in `outBs[64..64+8*P.p)` satisfies `B.BoxFeas βOut ∧ B.obj βOut - B.obj βstar ≤ tol`! -/
public theorem bwen_vsolv_code_convergence_sound
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    (hret : (bwenVerifiedSolverProc workLen outLen hout).Returns ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hRun : ∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64), bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64)
    (hng0 : P.ng = 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolNN : 0 ≤ f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    (hρPos : 0 < R.ρMin) (hρLe : R.ρMin ≤ R.cMin)
    {βstar : RVec P.p} {H0 : Rat}
    (hstar : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas βstar)
    (hH0 : (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj
      (bwenZeroClamp (P.toBwenProblem loVal hiVal hlo hhi hcurv)) -
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar ≤ H0)
    (hH0nn : 0 ≤ H0)
    (hFloor : R.E_cyc / (1 - bwenCycleFactorQ P.p R.ρMin R.L) < f64ValRat (vsolvEffTolBits aws))
    (hBudget : bwenCodeIterBound P.p R.ρMin R.L R.E_cyc H0 (f64ValRat (vsolvEffTolBits aws)) ≤
      vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      B.BoxFeas βOut ∧
      B.obj βOut - B.obj βstar ≤ f64ValRat (vsolvEffTolBits aws) := by
  have hpost := NativeProc.post_of_returns hret
  obtain ⟨_, outBs, wb', houts, houtEq, _, hConv⟩ := hpost
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [houtEq, List.take_take, Nat.min_eq_left (by omega)]
  have htakeBeta : (outBs.drop bwenOutHdrBytes).take (8 * P.p) =
      (wb'.drop bwenOutHdrBytes).take (8 * P.p) := by
    rw [houtEq, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  obtain ⟨ows, hows, hne0⟩ := hRun outBs houts
  have hcw := hConv ⟨ows, htakeHdr ▸ hows, hne0⟩ hi pws aws P hpBytes hdecP haBytes
  obtain ⟨betaWs, hbl, hbb, htier⟩ := hcw
  have hres := htier hng0 htolFin htolNN hMaxLt loVal hiVal hlo hhi hcurv R βstar H0
    hstar hH0 hH0nn (Or.inl ⟨hρPos, hρLe, hFloor, hBudget⟩)
  exact ⟨outBs, betaWs, houts, hbl, htakeBeta ▸ hbb, hres⟩

/-- **End-to-End Code-Level Convex (`ρ = 0`, Finite Box) `O(1/K)` Convergence
(`bwen_vsolv_rho0_convergence_sound`, `<= std3`):**
Proved directly on `(bwenVerifiedSolverProc workLen outLen hout).Returns ins obs` for Box-LASSO /
NNLS / BVLS at `ρ = 0`, where `hRun` (`work[48] = P.n ≠ 0`) witnesses passing 8-byte pointer
alignment and `bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0`! -/
public theorem bwen_vsolv_rho0_convergence_sound
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    (hret : (bwenVerifiedSolverProc workLen outLen hout).Returns ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hRun : ∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64), bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64)
    (hng0 : P.ng = 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolPos : 0 < f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    (hDboxPos : 0 < finSum (fun j : Fin P.p => ratSq (hiVal j - loVal j)))
    (hLpos : 0 < R.L)
    {βstar : RVec P.p} {H0 : Rat}
    (hstar : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas βstar)
    (hH0 : (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj
      (bwenZeroClamp (P.toBwenProblem loVal hiVal hlo hhi hcurv)) -
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar ≤ H0)
    (hH0pos : 0 < H0)
    (hEwBudget : 4 * R.E_w ≤ f64ValRat (vsolvEffTolBits aws))
    (hFloorBudget : 4 * R.E_floor_rho0 ≤ R.a_ccd * ratSq (f64ValRat (vsolvEffTolBits aws)))
    (hBudget : bwenCodeIterBoundRho0 R H0 (f64ValRat (vsolvEffTolBits aws)) ≤
      vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      B.BoxFeas βOut ∧
      B.obj βOut - B.obj βstar ≤ f64ValRat (vsolvEffTolBits aws) := by
  have hpost := NativeProc.post_of_returns hret
  obtain ⟨_, outBs, wb', houts, houtEq, _, hConv⟩ := hpost
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [houtEq, List.take_take, Nat.min_eq_left (by omega)]
  have htakeBeta : (outBs.drop bwenOutHdrBytes).take (8 * P.p) =
      (wb'.drop bwenOutHdrBytes).take (8 * P.p) := by
    rw [houtEq, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  obtain ⟨ows, hows, hne0⟩ := hRun outBs houts
  have hcw := hConv ⟨ows, htakeHdr ▸ hows, hne0⟩ hi pws aws P hpBytes hdecP haBytes
  obtain ⟨betaWs, hbl, hbb, htier⟩ := hcw
  have hres := htier hng0 htolFin (Rat.le_of_lt htolPos) hMaxLt loVal hiVal hlo hhi hcurv R
    βstar H0 hstar hH0 (Rat.le_of_lt hH0pos)
    (Or.inr ⟨hDboxPos, hLpos, hH0pos, htolPos, hEwBudget, hFloorBudget, hBudget⟩)
  exact ⟨outBs, betaWs, houts, hbl, htakeBeta ▸ hbb, hres⟩

/-- Pure bridge extracting `bwenVerifiedSolverPost` AND `hRun` from `bwenVerifiedSolverArenaPost`
using ONLY static scratch sizing (`bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0`). -/
public theorem bwenVerifiedSolverArenaPost.to_post_and_hRun
    {workLen outLen : Nat} {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (hpost : bwenVerifiedSolverArenaPost workLen outLen ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0) :
    bwenVerifiedSolverPost outLen ins obs ∧
    (∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64),
        bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64) := by
  obtain ⟨h01, outBs, wb', houts, houtEq, hCert, hArena⟩ := hpost
  have ha8 : ins[1].length % 8 = 0 := by rw [← haBytes, bytes64_length_eq]; omega
  obtain ⟨⟨ows, hows, h6⟩, hConv⟩ := hArena hi pws P hpBytes hdecP ha8 hWorkFit.1 hWorkFit.2
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [houtEq, List.take_take, Nat.min_eq_left houtFit]
  refine ⟨⟨h01, outBs, wb', houts, houtEq, hCert, fun _ _ => hConv⟩, fun outBs' h' => ?_⟩
  have heq : outBs' = outBs := by
    have h1 : [outBs'] = [outBs] := congrArg Array.toList (h'.symm.trans houts)
    exact (List.cons.inj h1).1
  subst heq
  exact ⟨ows, htakeHdr ▸ hows, h6 ▸ bv64_ofNat_P_n_ne_zero⟩

/-- **`hRun`-Free Arena Code-Level Strongly-Convex Convergence
(`bwen_vsolv_code_convergence_arena`, `<= std3`):** -/
public theorem bwen_vsolv_code_convergence_arena
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    (hret : (bwenVerifiedSolverArenaProc workLen outLen hout).Returns ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
    (hng0 : P.ng = 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolNN : 0 ≤ f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    (hρPos : 0 < R.ρMin) (hρLe : R.ρMin ≤ R.cMin)
    {βstar : RVec P.p} {H0 : Rat}
    (hstar : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas βstar)
    (hH0 : (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj
      (bwenZeroClamp (P.toBwenProblem loVal hiVal hlo hhi hcurv)) -
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar ≤ H0)
    (hH0nn : 0 ≤ H0)
    (hFloor : R.E_cyc / (1 - bwenCycleFactorQ P.p R.ρMin R.L) < f64ValRat (vsolvEffTolBits aws))
    (hBudget : bwenCodeIterBound P.p R.ρMin R.L R.E_cyc H0 (f64ValRat (vsolvEffTolBits aws)) ≤
      vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      B.BoxFeas βOut ∧
      B.obj βOut - B.obj βstar ≤ f64ValRat (vsolvEffTolBits aws) := by
  have ⟨hpost, hRun⟩ :=
    (NativeProc.post_of_returns hret).to_post_and_hRun hi hpBytes hdecP haBytes
      (by omega) hWorkFit
  obtain ⟨_, outBs, wb', houts, houtEq, _, hConv⟩ := hpost
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [houtEq, List.take_take, Nat.min_eq_left (by omega)]
  have htakeBeta : (outBs.drop bwenOutHdrBytes).take (8 * P.p) =
      (wb'.drop bwenOutHdrBytes).take (8 * P.p) := by
    rw [houtEq, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  obtain ⟨ows, hows, hne0⟩ := hRun outBs houts
  have hcw := hConv ⟨ows, htakeHdr ▸ hows, hne0⟩ hi pws aws P hpBytes hdecP haBytes
  obtain ⟨betaWs, hbl, hbb, htier⟩ := hcw
  have hres := htier hng0 htolFin htolNN hMaxLt loVal hiVal hlo hhi hcurv R βstar H0
    hstar hH0 hH0nn (Or.inl ⟨hρPos, hρLe, hFloor, hBudget⟩)
  exact ⟨outBs, betaWs, houts, hbl, htakeBeta ▸ hbb, hres⟩

/-- **`hRun`-Free Arena Code-Level Convex (`ρ = 0`, Finite Box) `O(1/K)` Convergence
(`bwen_vsolv_rho0_convergence_arena`, `<= std3`):** -/
public theorem bwen_vsolv_rho0_convergence_arena
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    (hret : (bwenVerifiedSolverArenaProc workLen outLen hout).Returns ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
    (hng0 : P.ng = 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolPos : 0 < f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    (hDboxPos : 0 < finSum (fun j : Fin P.p => ratSq (hiVal j - loVal j)))
    (hLpos : 0 < R.L)
    {βstar : RVec P.p} {H0 : Rat}
    (hstar : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas βstar)
    (hH0 : (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj
      (bwenZeroClamp (P.toBwenProblem loVal hiVal hlo hhi hcurv)) -
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar ≤ H0)
    (hH0pos : 0 < H0)
    (hEwBudget : 4 * R.E_w ≤ f64ValRat (vsolvEffTolBits aws))
    (hFloorBudget : 4 * R.E_floor_rho0 ≤ R.a_ccd * ratSq (f64ValRat (vsolvEffTolBits aws)))
    (hBudget : bwenCodeIterBoundRho0 R H0 (f64ValRat (vsolvEffTolBits aws)) ≤
      vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      B.BoxFeas βOut ∧
      B.obj βOut - B.obj βstar ≤ f64ValRat (vsolvEffTolBits aws) := by
  have ⟨hpost, hRun⟩ :=
    (NativeProc.post_of_returns hret).to_post_and_hRun hi hpBytes hdecP haBytes
      (by omega) hWorkFit
  obtain ⟨_, outBs, wb', houts, houtEq, _, hConv⟩ := hpost
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [houtEq, List.take_take, Nat.min_eq_left (by omega)]
  have htakeBeta : (outBs.drop bwenOutHdrBytes).take (8 * P.p) =
      (wb'.drop bwenOutHdrBytes).take (8 * P.p) := by
    rw [houtEq, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  obtain ⟨ows, hows, hne0⟩ := hRun outBs houts
  have hcw := hConv ⟨ows, htakeHdr ▸ hows, hne0⟩ hi pws aws P hpBytes hdecP haBytes
  obtain ⟨betaWs, hbl, hbb, htier⟩ := hcw
  have hres := htier hng0 htolFin (Rat.le_of_lt htolPos) hMaxLt loVal hiVal hlo hhi hcurv R
    βstar H0 hstar hH0 (Rat.le_of_lt hH0pos)
    (Or.inr ⟨hDboxPos, hLpos, hH0pos, htolPos, hEwBudget, hFloorBudget, hBudget⟩)
  exact ⟨outBs, betaWs, houts, hbl, htakeBeta ▸ hbb, hres⟩

/-- **Unconditional `UnifiedProb` Universal Dual Sphere from `UnifiedCertWitness` (`<= std3`):**
Holds uniformly across ALL `UnifiedProb` block kinds (`BWEN`, `ELITIST_L12`, and `GROUP_SGL`) and
arbitrary (finite, half-infinite, or `±∞`) box bounds! -/
public theorem unified_dual_sphere_of_witness {P : UnifiedProb} {betaWs : List (BitVec 64)}
    {tolBits DloBits PhiBits gapHiBits : BitVec 64}
    (hw : UnifiedCertWitness P betaWs tolBits DloBits PhiBits gapHiBits) :
    let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
    ∃ (sβ : Fin P.effNg → Rat) (θ : RVec P.n),
      P.BoxFeas β ∧ P.NormBounds β sβ ∧
      (∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat), P.BoxFeas β' → P.NormBounds β' s' →
        P.unifiedObj β sβ - P.unifiedObj β' s' ≤ f64ValRat gapHiBits ∧
        f64ValRat gapHiBits ≤ f64ValRat tolBits) ∧
      (∀ (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
        P.BoxFeas βstar → P.NormBounds βstar sStar →
        (∀ γ sγ, P.BoxFeas γ → P.NormBounds γ sγ → P.unifiedObj βstar sStar ≤ P.unifiedObj γ sγ) →
        normSq (vecSub (P.res βstar) θ) ≤ 2 * f64ValRat gapHiBits) := by
  rcases hw with ⟨_, _, _, _, _, _, _, hgt, hsub, _, sβ, θ, C, hβ, hsβ, hPhi, hDlo, hC⟩
  refine ⟨sβ, θ, hβ, hsβ, fun β' s' hβ' hs' => ⟨?_, hgt⟩, fun βstar sStar hstar hsStar hmin => ?_⟩
  · have hwd := P.weak_duality hβ' hs' hC; grind
  · have hsph := P.dual_gap_sphere hstar hsStar hC
    have hopt := hmin _ sβ hβ hsβ
    grind

/-- **Top-Level Checker Unconditional Unified Dual Sphere (`BWEN` + `ELITIST_L12` + `GROUP_SGL`,
`<= std3`):** -/
public theorem bwen_checker_unified_dual_sphere {workLen : Nat} {ins : NativeInputs}
    {obs : NativeObs} {pws cws : List (BitVec 64)} {P : UnifiedProb} {ci : CertInput}
    (hret : (bwenCheckerProc workLen).Returns ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1]) (hdecC : decodeCertWords P.n P.p cws = some ci) :
    let β : RVec P.p := fun j => f64ValRat (ci.betaBits.getD j.val 0#64)
    ∃ (sβ : Fin P.effNg → Rat) (θ : RVec P.n),
      P.BoxFeas β ∧ P.NormBounds β sβ ∧
      (∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat), P.BoxFeas β' → P.NormBounds β' s' →
        P.unifiedObj β sβ - P.unifiedObj β' s' ≤ ci.tol) ∧
      (∀ (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
        P.BoxFeas βstar → P.NormBounds βstar sStar →
        (∀ γ sγ, P.BoxFeas γ → P.NormBounds γ sγ → P.unifiedObj βstar sStar ≤ P.unifiedObj γ sγ) →
        normSq (vecSub (P.res βstar) θ) ≤ 2 * ci.tol) := by
  have hpost := NativeProc.post_of_returns hret
  obtain ⟨wb', pws', cws', ows, P', ci', hdr, hp', hdecP', hc', hdecC', _, _, _, _, _, _, hw⟩ :=
    hpost.2 hrc hi
  have hpEq : pws' = pws := bytes64_inj (hp'.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdecP'
  subst hdecP'
  have hcEq : cws' = cws := bytes64_inj (hc'.trans hcBytes.symm)
  rw [hcEq, hdecC, Option.some.injEq] at hdecC'
  subst hdecC'
  have htolEq : f64ValRat ci.tolBits = ci.tol := by
    simp +zetaHave only [decodeCertWords] at hdecC
    by_cases h1 : cws.length < 2
    · rw [ite_eq_left h1] at hdecC; cases hdecC
    · rw [ite_eq_right h1] at hdecC
      by_cases h2 : cws.length ≠
          2 + P.p + if ((cws.getD 1 0#64 &&& 1#64) != 0#64) = true then P.n else 0
      · rw [ite_eq_left h2] at hdecC; cases hdecC
      · rw [ite_eq_right h2] at hdecC
        by_cases h3 : f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64)
        · rw [dite_eq_left h3] at hdecC; cases hdecC; rfl
        · rw [dite_eq_right h3] at hdecC; cases hdecC
  obtain ⟨sβ, θ, hβ, hsβ, hgap, hsph⟩ := unified_dual_sphere_of_witness hw
  have hgt : f64ValRat hdr.gap_hi ≤ ci.tol := by
    have := hw.2.2.2.2.2.2.2.1; rwa [htolEq] at this
  refine ⟨sβ, θ, hβ, hsβ, fun β' s' hβ' hs' => ?_, fun βstar sStar hstar hsStar hmin => ?_⟩
  · have ⟨h1, h2⟩ := hgap β' s' hβ' hs'; rw [htolEq] at h2; grind
  · have h1 := hsph βstar sStar hstar hsStar hmin; grind

/-- **Top-Level Arena VerifiedSolver Duality & Unconditional Unified Dual Sphere (`<= std3`):** -/
public theorem bwen_vsolv_duality_sound_arena {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs} {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (hret : (bwenVerifiedSolverArenaProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen) :
    ∃ (outBs : List UInt8) (ows betaWs : List (BitVec 64)) (hdr : OutHdr),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧ decodeOutHdr ows = some hdr ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      f64ValRat hdr.gap_hi ≤ f64ValRat (vsolvEffTolBits aws) ∧
      let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      ∃ (sβ : Fin P.effNg → Rat) (θ : RVec P.n),
        P.BoxFeas β ∧ P.NormBounds β sβ ∧
        (∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat), P.BoxFeas β' → P.NormBounds β' s' →
          P.unifiedObj β sβ - P.unifiedObj β' s' ≤ f64ValRat hdr.gap_hi) ∧
        (∀ (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
          P.BoxFeas βstar → P.NormBounds βstar sStar →
          (∀ γ sγ, P.BoxFeas γ → P.NormBounds γ sγ →
            P.unifiedObj βstar sStar ≤ P.unifiedObj γ sγ) →
          normSq (vecSub (P.res βstar) θ) ≤ 2 * f64ValRat hdr.gap_hi) := by
  have hpost := NativeProc.post_of_returns hret
  obtain ⟨_, outBs, wb', houts, houtEq, hCert, _⟩ := hpost
  obtain ⟨pws', aws', ows, betaWs, P', hdr, hp', hdecP', ha', hows, hdecO,
    _, _, _, _, hbetaB, hw⟩ := hCert hrc hi
  have hpEq : pws' = pws := bytes64_inj (hp'.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdecP'
  subst hdecP'
  have haEq : aws' = aws := bytes64_inj (ha'.trans haBytes.symm)
  subst haEq
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [houtEq, List.take_take, Nat.min_eq_left (by omega)]
  have htakeBeta : (outBs.drop bwenOutHdrBytes).take (8 * P.p) =
      (wb'.drop bwenOutHdrBytes).take (8 * P.p) := by
    rw [houtEq, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  obtain ⟨sβ, θ, hβ, hsβ, hgap, hsph⟩ := unified_dual_sphere_of_witness hw
  exact ⟨outBs, ows, betaWs, hdr, houts, htakeHdr ▸ hows, hdecO,
    hw.1, htakeBeta ▸ hbetaB, hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1,
    sβ, θ, hβ, hsβ, fun β' s' hβ' hs' => (hgap β' s' hβ' hs').1, hsph⟩

/-! ## 4b. Certified Gap-Safe `screen[p]` Soundness (`Proc` & `[ArchimedeanField R]`) -/

/-- Closed verified 58-function QBE unit for `bwenVerifiedSolverMod` strengthened with end-to-end
Gap-Safe `screen[0..p)` certification (`bwenVerifiedSolverScreenModule_ok`). -/
@[expose] public def bwenVerifiedSolverScreenUnit : QbeUnit :=
  ⟨Src.VerifiedSolver.bwenVerifiedSolverMod, bwenVerifiedSolverScreenEnv,
    bwenVerifiedSolverScreenModule_ok⟩

/-- Certified interpreter realization of `bwenVerifiedSolverScreenUnit`. -/
@[expose] public def bwenVerifiedSolverScreenInterpReal :
    InterpRealization bwenVerifiedSolverScreenUnit :=
  InterpRealization.ofUnit bwenVerifiedSolverScreenUnit rfl

/-- Byte-level postcondition for `bwen_verified_solve_arena` carrying BOTH certified optimality
AND certified Gap-Safe `screen[0..p)` soundness at `work[64 + 8*p + 8*n .. +p)`. -/
@[expose] public def bwenVerifiedSolverScreenArenaPost (outLen : Nat) : NativePost :=
  fun ins obs =>
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    ∃ (outBs wb' : List UInt8),
      obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
      (obs.rc = 1#64 → (h : 1 < ins.size) → BwenVsolvScreenBytesWitness ins[0] ins[1] wb')

private theorem bwenVerifiedSolverScreenEnv_wp_verified_solve_arena :
    ∀ xs m Q X, bwenVerifiedSolveArenaScreenSpec xs m Q X →
      Func.wp bwenVerifiedSolverScreenEnv Src.VerifiedSolver.bwen_verified_solve_arena_body
        xs m Q X := by
  have hmem : Src.VerifiedSolver.bwen_verified_solve_arena ∈
      Src.VerifiedSolver.bwenVerifiedSolverMod.fns := bwen_verified_solve_arena_mem
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenVerifiedSolverScreenModule_ok.fnsOk pre
    Src.VerifiedSolver.bwen_verified_solve_arena post hsp).2.2
  exact fun xs m Q X hs =>
    hfn xs m Q X (bwenVerifiedSolverScreenEnv_has_verified_solve_arena xs m Q X hs)

/-- Arch-free `QbeCallSpec` for `bwen_verified_solve_arena` carrying certified Gap-Safe
`screen[0..p)` soundness! -/
public theorem bwenVerifiedSolverScreenArena_callSpec (workLen outLen : Nat)
    (hout : outLen ≤ workLen) :
    QbeCallSpec bwenVerifiedSolverScreenUnit "bwen_verified_solve_arena"
      (bwenVerifiedSolverAbi workLen outLen) (bwenVerifiedSolverDom workLen outLen)
      (bwenVerifiedSolverScreenArenaPost outLen) := by
  refine QbeCallSpec.ofBuf2Out (body := Src.VerifiedSolver.bwen_verified_solve_arena_body) hout
    bwen_verified_solve_arena_mem (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  exact bwenVerifiedSolverScreenEnv_wp_verified_solve_arena _ _ _ _
    ⟨ins[0], ins[1], List.replicate workLen 0, R, hm,
      toNat_ofNat_lt64 (by omega), toNat_ofNat_lt64 (by omega),
      by rw [List.length_replicate]; exact toNat_ofNat_lt64 (by omega),
      by omega, by omega, by rw [List.length_replicate]; omega,
      fun rc wb' m' hwbL h01 hmOut hScr =>
        ⟨wb'.take outLen,
          bytes (ps + BitVec.ofNat 64 outLen) (wb'.drop outLen) ⋆
            bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ R,
          by rw [List.length_take, hwbL, List.length_replicate]; exact Nat.min_eq_left hout,
          by
            have hlenW : wb'.length = workLen := by rwa [List.length_replicate] at hwbL
            have hsp := eq_append_At ps (wb'.take outLen) (wb'.drop outLen) (by simp; omega)
            rw [List.take_append_drop, List.length_take_of_le (by omega)] at hsp
            dsimp only [bytes] at hmOut ⊢
            rw [hsp] at hmOut
            exact (sep_rearr5 (Eq (ins[0].At p0)) (Eq (ins[1].At p1))
              (Eq ((wb'.take outLen).At ps))
              (Eq ((wb'.drop outLen).At (ps + BitVec.ofNat 64 outLen))) R) ▸ hmOut,
          ⟨h01, wb'.take outLen, wb', rfl, rfl, fun h1 _ => hScr h1⟩⟩⟩

/-- Packaged arch-free `NativeProc` for `bwen_verified_solve_arena` carrying certified Gap-Safe
`screen[0..p)` soundness (`<= std3`). -/
@[expose] public def bwenVerifiedSolverScreenArenaProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenVerifiedSolverScreenUnit
  fn := "bwen_verified_solve_arena"
  abi := bwenVerifiedSolverAbi workLen outLen
  dom := bwenVerifiedSolverDom workLen outLen
  post := bwenVerifiedSolverScreenArenaPost outLen
  spec := bwenVerifiedSolverScreenArena_callSpec workLen outLen hout

/-- **Top-Level Checker Certified Gap-Safe Screening Soundness over ANY `[ArchimedeanField R]`
(`<= std3`):** whenever `bwen_check_bytes` accepts (`rc = 1#64`) on a Tier-1 problem `P`, there
exists a certified dual center `θ` whose dual sphere (`2 * ci.tol ≤ rad²`) makes EVERY
`ScreenFlagCert P θ rad scrBs` sound over EVERY `[ArchimedeanField R]` (`ℝ`, `CReal`, `ℚ`)! -/
public theorem bwen_checker_screen_archimedean {R : Type u} [ArchimedeanField R]
    {workLen : Nat} {ins : NativeInputs} {obs : NativeObs}
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {ci : CertInput}
    (hret : (bwenCheckerProc workLen).Returns ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1]) (hdecC : decodeCertWords P.n P.p cws = some ci)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0) :
    ∃ θ : RVec P.n,
      ∀ (rad : Rat) (scrBs : List (BitVec 8)),
        0 ≤ rad → 2 * ci.tol ≤ ratSq rad → ScreenFlagCert P θ rad scrBs →
        ∀ (βstar : Fin P.p → R) (sStar : Fin P.effNg → R),
          P.BoxFeasR βstar → P.NormBoundsR βstar sStar →
          (∀ γ sγ, P.BoxFeasR γ → P.NormBoundsR γ sγ → P.objR βstar sStar ≤ P.objR γ sγ) →
          ∀ j : Fin P.p,
            (scrBs.getD j.val 0#8 = 1#8 → βstar j = 0) ∧
            (scrBs.getD j.val 0#8 = 2#8 → ∃ l : Rat, P.lo j = some l ∧ βstar j = ofRat l) ∧
            (scrBs.getD j.val 0#8 = 3#8 → ∃ h : Rat, P.hi j = some h ∧ βstar j = ofRat h) := by
  have hpost := NativeProc.post_of_returns hret
  obtain ⟨wb', pws', cws', ows, P', ci', hdr, hp', hdecP', hc', hdecC', _, _, _, _, _, _, hw⟩ :=
    hpost.2 hrc hi
  have hpEq : pws' = pws := bytes64_inj (hp'.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdecP'; subst hdecP'
  have hcEq : cws' = cws := bytes64_inj (hc'.trans hcBytes.symm)
  rw [hcEq, hdecC, Option.some.injEq] at hdecC'; subst hdecC'
  have htolEq : f64ValRat ci.tolBits = ci.tol := by
    simp +zetaHave only [decodeCertWords] at hdecC
    by_cases h1 : cws.length < 2
    · rw [ite_eq_left h1] at hdecC; cases hdecC
    · rw [ite_eq_right h1] at hdecC
      by_cases h2 : cws.length ≠
          2 + P.p + if ((cws.getD 1 0#64 &&& 1#64) != 0#64) = true then P.n else 0
      · rw [ite_eq_left h2] at hdecC; cases hdecC
      · rw [ite_eq_right h2] at hdecC
        by_cases h3 : f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64)
        · rw [dite_eq_left h3] at hdecC; cases hdecC; rfl
        · rw [dite_eq_right h3] at hdecC; cases hdecC
  rcases hw with ⟨_, _, _, _, _, _, _, hgt, hsub, _, sβ, θ, C, hβ, hsβ, hPhi, hDlo, hC⟩
  refine ⟨θ, fun rad scrBs hradNN hradSq hcert βstar sStar hstar hsStar hmin => ?_⟩
  have hgap : P.unifiedObj (fun j => f64ValRat (ci.betaBits.getD j.val 0#64)) sβ -
      (dot P.y θ - (1 / 2) * normSq θ - finSum C) ≤ ci.tol := by rw [← htolEq]; grind
  have hsph0 := P.dual_gap_sphere_R (R := R) hβ hsβ hC hgap hstar hsStar hmin
  have hsph : normSqR (fun i => P.resR βstar i - ofRat (θ i)) ≤ ofRat (ratSq rad) :=
    le_trans hsph0 (ofRat_le hradSq)
  exact P.screenFlagCert_archimedean hbwen hradNN hcert hstar hsStar hmin hsph

/-- **Top-Level Checker Certified Gap-Safe Screening Soundness over `ℚ` (`<= std3`):** -/
public theorem bwen_checker_screen_sound {workLen : Nat} {ins : NativeInputs} {obs : NativeObs}
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {ci : CertInput}
    (hret : (bwenCheckerProc workLen).Returns ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1]) (hdecC : decodeCertWords P.n P.p cws = some ci)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0) :
    ∃ θ : RVec P.n,
      ∀ (rad : Rat) (scrBs : List (BitVec 8)),
        0 ≤ rad → 2 * ci.tol ≤ ratSq rad → ScreenFlagCert P θ rad scrBs →
        ∀ (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
          P.BoxFeas βstar → P.NormBounds βstar sStar →
          (∀ γ sγ, P.BoxFeas γ → P.NormBounds γ sγ → P.unifiedObj βstar sStar ≤ P.unifiedObj γ sγ) →
          ∀ j : Fin P.p,
            (scrBs.getD j.val 0#8 = 1#8 → βstar j = 0) ∧
            (scrBs.getD j.val 0#8 = 2#8 → ∃ l : Rat, P.lo j = some l ∧ βstar j = l) ∧
            (scrBs.getD j.val 0#8 = 3#8 → ∃ h : Rat, P.hi j = some h ∧ βstar j = h) := by
  obtain ⟨θ, hArch⟩ := bwen_checker_screen_archimedean (R := Rat) hret hrc hi hpBytes hdecP
    hcBytes hdecC hbwen
  refine ⟨θ, fun rad scrBs hradNN hradSq hcert βstar sStar hstar hsStar hmin => ?_⟩
  exact hArch rad scrBs hradNN hradSq hcert βstar sStar
    ((P.boxFeasR_ofRat_iff (R := Rat) βstar).mpr hstar)
    ((P.normBoundsR_ofRat_iff (R := Rat) βstar sStar).mpr hsStar)
    (fun z sz hz hsz => by
      have h1 := hmin z sz ((P.boxFeasR_ofRat_iff (R := Rat) z).mp hz)
        ((P.normBoundsR_ofRat_iff (R := Rat) z sz).mp hsz)
      have h2 := P.objR_ofRat (R := Rat) βstar sStar
      have h3 := P.objR_ofRat (R := Rat) z sz
      change P.objR (R := Rat) βstar sStar ≤ P.objR (R := Rat) z sz
      change P.objR (R := Rat) βstar sStar = P.unifiedObj βstar sStar at h2
      change P.objR (R := Rat) z sz = P.unifiedObj z sz at h3
      rw [h2, h3]; exact h1)

/-- **Top-Level Arena VerifiedSolver Certified Gap-Safe `screen[0..p)` Soundness over ANY
`[ArchimedeanField R]` (`<= std3`):** whenever `bwen_verified_solve_arena` returns `rc = 1#64`,
the actual output bytes `screen[0..p)` written at `outBs[64 + 8*p + 8*n .. +p)` are certified
exact for EVERY global minimizer `(β*, s*)` over ANY `[ArchimedeanField R]` (`ℝ`, `CReal`, `ℚ`)! -/
public theorem bwen_vsolv_screen_archimedean_arena {R : Type u} [ArchimedeanField R]
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs} {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (hret : (bwenVerifiedSolverScreenArenaProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p + 8 * P.n + P.p ≤ outLen)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0) :
    ∃ (outBs : List UInt8) (ows betaWs : List (BitVec 64)) (scrBs : List (BitVec 8)) (hdr : OutHdr),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧ decodeOutHdr ows = some hdr ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      scrBs.length = P.p ∧
      scrBs.map UInt8.ofBitVec =
        (outBs.drop (bwenOutHdrBytes + 8 * P.p + 8 * P.n)).take P.p ∧
      ∀ (βstar : Fin P.p → R) (sStar : Fin P.effNg → R),
        P.BoxFeasR βstar → P.NormBoundsR βstar sStar →
        (∀ γ sγ, P.BoxFeasR γ → P.NormBoundsR γ sγ → P.objR βstar sStar ≤ P.objR γ sγ) →
        ∀ j : Fin P.p,
          (scrBs.getD j.val 0#8 = 1#8 → βstar j = 0) ∧
          (scrBs.getD j.val 0#8 = 2#8 → ∃ l : Rat, P.lo j = some l ∧ βstar j = ofRat l) ∧
          (scrBs.getD j.val 0#8 = 3#8 → ∃ h : Rat, P.hi j = some h ∧ βstar j = ofRat h) := by
  have hpost := NativeProc.post_of_returns hret
  obtain ⟨_, outBs, wb', houts, houtEq, hCert⟩ := hpost
  obtain ⟨pws', aws', ows, betaWs, scrBs, P', hdr, hp', hdecP', ha', hows, hdecO,
    _, _, _, hbl, hbetaB, hscrL, hscrB, _, hScrCert⟩ := hCert hrc hi
  have hpEq : pws' = pws := bytes64_inj (hp'.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdecP'; subst hdecP'
  have haEq : aws' = aws := bytes64_inj (ha'.trans haBytes.symm)
  subst haEq
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [houtEq, List.take_take, Nat.min_eq_left (by omega)]
  have htakeBeta : (outBs.drop bwenOutHdrBytes).take (8 * P.p) =
      (wb'.drop bwenOutHdrBytes).take (8 * P.p) := by
    rw [houtEq, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have htakeScr : (outBs.drop (bwenOutHdrBytes + 8 * P.p + 8 * P.n)).take P.p =
      (wb'.drop (bwenOutHdrBytes + 8 * P.p + 8 * P.n)).take P.p := by
    rw [houtEq, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  obtain ⟨θ, rad, βScr, sScr, C, hradNN, hβScr, hsScr, hC, hgap2, hcert⟩ := hScrCert hbwen
  refine ⟨outBs, ows, betaWs, scrBs, hdr, houts, htakeHdr ▸ hows, hdecO, hbl,
    htakeBeta ▸ hbetaB, hscrL, htakeScr ▸ hscrB, fun βstar sStar hstar hsStar hmin => ?_⟩
  have hgap : P.unifiedObj βScr sScr - (dot P.y θ - (1 / 2) * normSq θ - finSum C) ≤
      ratSq rad / 2 := by grind
  have hsph0 := P.dual_gap_sphere_R (R := R) hβScr hsScr hC hgap hstar hsStar hmin
  have h2half : (2 : Rat) * (ratSq rad / 2) = ratSq rad := by grind
  rw [h2half] at hsph0
  exact P.screenFlagCert_archimedean hbwen hradNN hcert hstar hsStar hmin hsph0

/-- **Top-Level Arena VerifiedSolver Certified Gap-Safe `screen[0..p)` Soundness over `ℚ`
(`<= std3`):** -/
public theorem bwen_vsolv_screen_sound_arena
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs} {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (hret : (bwenVerifiedSolverScreenArenaProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p + 8 * P.n + P.p ≤ outLen)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0) :
    ∃ (outBs : List UInt8) (ows betaWs : List (BitVec 64)) (scrBs : List (BitVec 8)) (hdr : OutHdr),
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take bwenOutHdrBytes ∧ decodeOutHdr ows = some hdr ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      scrBs.length = P.p ∧
      scrBs.map UInt8.ofBitVec =
        (outBs.drop (bwenOutHdrBytes + 8 * P.p + 8 * P.n)).take P.p ∧
      ∀ (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
        P.BoxFeas βstar → P.NormBounds βstar sStar →
        (∀ γ sγ, P.BoxFeas γ → P.NormBounds γ sγ → P.unifiedObj βstar sStar ≤ P.unifiedObj γ sγ) →
        ∀ j : Fin P.p,
          (scrBs.getD j.val 0#8 = 1#8 → βstar j = 0) ∧
          (scrBs.getD j.val 0#8 = 2#8 → ∃ l : Rat, P.lo j = some l ∧ βstar j = l) ∧
          (scrBs.getD j.val 0#8 = 3#8 → ∃ h : Rat, P.hi j = some h ∧ βstar j = h) := by
  obtain ⟨outBs, ows, betaWs, scrBs, hdr, h1, h2, h3, h4, h5, h6, h7, hArch⟩ :=
    bwen_vsolv_screen_archimedean_arena (R := Rat) hret hrc hi hpBytes hdecP haBytes houtFit hbwen
  refine ⟨outBs, ows, betaWs, scrBs, hdr, h1, h2, h3, h4, h5, h6, h7,
    fun βstar sStar hstar hsStar hmin => ?_⟩
  exact hArch βstar sStar
    ((P.boxFeasR_ofRat_iff (R := Rat) βstar).mpr hstar)
    ((P.normBoundsR_ofRat_iff (R := Rat) βstar sStar).mpr hsStar)
    (fun z sz hz hsz => by
      have ha := hmin z sz ((P.boxFeasR_ofRat_iff (R := Rat) z).mp hz)
        ((P.normBoundsR_ofRat_iff (R := Rat) z sz).mp hsz)
      have hb := P.objR_ofRat (R := Rat) βstar sStar
      have hc := P.objR_ofRat (R := Rat) z sz
      change P.objR (R := Rat) βstar sStar ≤ P.objR (R := Rat) z sz
      change P.objR (R := Rat) βstar sStar = P.unifiedObj βstar sStar at hb
      change P.objR (R := Rat) z sz = P.unifiedObj z sz at hc
      rw [hb, hc]; exact ha)

/-! ## 5. `#assert_std3` Kernel Axiom Audits -/

#assert_std3 bwenCheckerModule_ok
#assert_std3 bwenVerifiedSolverModule_ok
#assert_std3 bwenVerifiedSolverScreenModule_ok
#assert_std3 bwenCheckerInterpReal
#assert_std3 bwenVerifiedSolverInterpReal
#assert_std3 bwenVerifiedSolverScreenInterpReal
#assert_std3 bwenChecker_callSpec
#assert_std3 bwenCheckerOut_callSpec
#assert_std3 bwenVerifiedSolver_callSpec
#assert_std3 bwenVerifiedSolverArena_callSpec
#assert_std3 bwenVerifiedSolverScreenArena_callSpec
#assert_std3 unified_dual_sphere_of_witness
#assert_std3 bwen_checker_duality_sound
#assert_std3 bwen_checker_unified_dual_sphere
#assert_std3 bwen_checker_screen_archimedean
#assert_std3 bwen_checker_screen_sound
#assert_std3 bwen_vsolv_duality_sound
#assert_std3 bwen_vsolv_duality_sound_arena
#assert_std3 bwen_vsolv_screen_archimedean_arena
#assert_std3 bwen_vsolv_screen_sound_arena
#assert_std3 bwen_vsolv_code_convergence_sound
#assert_std3 bwen_vsolv_rho0_convergence_sound
#assert_std3 bwen_vsolv_code_convergence_arena
#assert_std3 bwen_vsolv_rho0_convergence_arena

end LeanQbe.T.Examples.NumOpt
