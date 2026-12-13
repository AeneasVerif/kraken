/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proc.Convex
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SolveEntry
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2DualGapComp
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
# `NumOpt.Tier2Proc`: Tier-2 Disjoint-Block Code-Level Convergence `NativeProc` (`<= std3`)

Packages `Src.VerifiedSolver.bwenVerifiedSolverMod` (`55` verified functions — the EXACT same C0
module as `bwenVerifiedSolverUnit`) with its strengthened Tier-2 block-convergence `ModuleOk`
(`bwenVerifiedSolverTier2Module_ok`), exporting:
- `bwenVerifiedSolverTier2Unit` / `bwenVerifiedSolverTier2Proc`
- `bwenVerifiedSolverTier2_callSpec`
- **`bwen_vsolv_tier2_block_convergence_sound`** (`#assert_std3`, `<= std3`): end-to-end
  code-level strongly-convex (`ρMin > 0`) geometric convergence directly on
  `(bwenVerifiedSolverTier2Proc workLen outLen hout).Returns ins obs` for **Group LASSO,
  Sparse-Group LASSO, Elitist LASSO, and heterogeneous Tier-2 block mixes (`P.ng > 0`)** under
  arbitrary finite, half-infinite, or unconstrained box bounds!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SolveCore
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SolveEntry
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2DualGapComp
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Verified Tier-2 `QbeUnit`, Postcondition & `QbeCallSpec` -/

/-- Closed verified 55-function QBE unit on `Src.VerifiedSolver.bwenVerifiedSolverMod` equipped
with the Tier-2 disjoint-block convergence proof (`bwenVerifiedSolverTier2Module_ok`). -/
@[expose] public def bwenVerifiedSolverTier2Unit : QbeUnit :=
  ⟨Src.VerifiedSolver.bwenVerifiedSolverMod, bwenVerifiedSolverTier2Env,
    bwenVerifiedSolverTier2Module_ok⟩

/-- Certified interpreter realization of `bwenVerifiedSolverTier2Unit`. -/
@[expose] public def bwenVerifiedSolverTier2InterpReal :
    InterpRealization bwenVerifiedSolverTier2Unit :=
  InterpRealization.ofUnit bwenVerifiedSolverTier2Unit rfl

/-- Byte-level duality + Tier-2 disjoint-block code-level convergence postcondition for
`bwen_vsolv_solve_and_check_bytes`. -/
@[expose] public def bwenVerifiedSolverTier2Post (outLen : Nat) : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ∃ (outBs wb' : List UInt8),
    obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
    (obs.rc = 1#64 → (h : 1 < ins.size) → BwenVsolvBytesWitness ins[0] ins[1] wb') ∧
    ((∃ ows : List (BitVec 64),
        bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64) →
      (h : 1 < ins.size) → BwenVsolvTier2ConvergeWitness ins[0] ins[1] wb')

/-- `hRun`-free arena Tier-2 postcondition for `bwen_verified_solve_arena`. -/
@[expose] public def bwenVerifiedSolverTier2ArenaPost (workLen outLen : Nat) : NativePost :=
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
          BwenVsolvTier2ConvergeWitness ins[0] ins[1] wb')

private theorem bwen_verified_solve_arena_mem_t2 :
    Src.VerifiedSolver.bwen_verified_solve_arena ∈ bwenVerifiedSolverTier2Unit.mod.fns := by
  change Src.VerifiedSolver.bwen_verified_solve_arena ∈
    Src.VerifiedSolver.bwenVerifiedSolverMod.fns
  rw [bwenVerifiedSolverFns_eq]
  simp [verifiedSolverFns]

private theorem bwen_vsolv_solve_and_check_bytes_mem_t2 :
    Src.VerifiedSolver.bwen_vsolv_solve_and_check_bytes ∈ bwenVerifiedSolverTier2Unit.mod.fns := by
  change Src.VerifiedSolver.bwen_vsolv_solve_and_check_bytes ∈
    Src.VerifiedSolver.bwenVerifiedSolverMod.fns
  rw [bwenVerifiedSolverFns_eq]
  simp [verifiedSolverFns]

private theorem sep_rearr5_t2 (A B C D E : Mem 64 → Prop) :
    (A ⋆ B ⋆ (C ⋆ D) ⋆ E) = (C ⋆ (D ⋆ A ⋆ B ⋆ E)) := by
  ac_rfl

private theorem bwenVerifiedSolverTier2Env_wp_verified_solve_arena :
    ∀ xs m Q X, bwenVerifiedSolveArenaTier2Spec xs m Q X →
      Func.wp bwenVerifiedSolverTier2Env Src.VerifiedSolver.bwen_verified_solve_arena_body
        xs m Q X := by
  have hmem : Src.VerifiedSolver.bwen_verified_solve_arena ∈
      Src.VerifiedSolver.bwenVerifiedSolverMod.fns := bwen_verified_solve_arena_mem_t2
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenVerifiedSolverTier2Module_ok.fnsOk pre
    Src.VerifiedSolver.bwen_verified_solve_arena post hsp).2.2
  exact fun xs m Q X hs =>
    hfn xs m Q X (bwenVerifiedSolverTier2Env_has_verified_solve_arena xs m Q X hs)

private theorem bwenVerifiedSolverTier2Env_wp_solve_and_check_bytes :
    ∀ xs m Q X, bwenVsolvSolveAndCheckBytesTier2Spec xs m Q X →
      Func.wp bwenVerifiedSolverTier2Env Src.VerifiedSolver.bwen_vsolv_solve_and_check_bytes_body
        xs m Q X := by
  have hmem : Src.VerifiedSolver.bwen_vsolv_solve_and_check_bytes ∈
      Src.VerifiedSolver.bwenVerifiedSolverMod.fns := bwen_vsolv_solve_and_check_bytes_mem_t2
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenVerifiedSolverTier2Module_ok.fnsOk pre
    Src.VerifiedSolver.bwen_vsolv_solve_and_check_bytes post hsp).2.2
  exact fun xs m Q X hs =>
    hfn xs m Q X (bwenVerifiedSolverTier2Env_has_solve_and_check_bytes xs m Q X hs)

/-- Arch-free `QbeCallSpec` for `bwen_vsolv_solve_and_check_bytes` carrying BOTH certified Fenchel
duality AND Tier-2 disjoint-block code-level convergence! -/
public theorem bwenVerifiedSolverTier2_callSpec (workLen outLen : Nat) (hout : outLen ≤ workLen) :
    QbeCallSpec bwenVerifiedSolverTier2Unit "bwen_vsolv_solve_and_check_bytes"
      (bwenVerifiedSolverAbi workLen outLen) (bwenVerifiedSolverDom workLen outLen)
      (bwenVerifiedSolverTier2Post outLen) := by
  have hwfScr : (bwenVerifiedSolverAbi workLen outLen).scratchWellFormed = true := by
    dsimp only [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed]
    simp [hout]
  refine ⟨Src.VerifiedSolver.bwen_vsolv_solve_and_check_bytes_body,
    bwen_vsolv_solve_and_check_bytes_mem_t2, hwfScr, fun _ h => h, ?_⟩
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
      bwenVerifiedSolverTier2Post outLen ins ⟨rets.1, outs⟩
  have hwp := bwenVerifiedSolverTier2Env_wp_solve_and_check_bytes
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
          exact (sep_rearr5_t2 (Eq (ins[0].At p0)) (Eq (ins[1].At p1))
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
  change Func.wp bwenVerifiedSolverTier2Env _ _ _ Qpost _
  rw [hargs]
  exact hwp

private theorem bv64_and7_of_mod8_t2 {k : Nat} (hlt : k < 2 ^ 64) (hmod : k % 8 = 0) :
    (BitVec.ofNat 64 k &&& 7#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have h7 : (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 := rfl
  rw [h7, Nat.and_two_pow_sub_one_eq_mod]; exact hmod

private theorem bv64_ofNat_P_n_ne_zero_t2 {P : UnifiedProb} : BitVec.ofNat 64 P.n ≠ 0#64 := by
  have hd := P.hn
  intro h0
  have h1 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold bwenMaxDim at hd; omega)] at h1
  change P.n = 0 at h1; omega

/-- Arch-free **`hRun`-free** `QbeCallSpec` for `bwen_verified_solve_arena` carrying BOTH certified
Fenchel duality AND Tier-2 disjoint-block code-level convergence! -/
public theorem bwenVerifiedSolverTier2Arena_callSpec (workLen outLen : Nat)
    (hout : outLen ≤ workLen) :
    QbeCallSpec bwenVerifiedSolverTier2Unit "bwen_verified_solve_arena"
      (bwenVerifiedSolverAbi workLen outLen) (bwenVerifiedSolverDom workLen outLen)
      (bwenVerifiedSolverTier2ArenaPost workLen outLen) := by
  have hwfScr : (bwenVerifiedSolverAbi workLen outLen).scratchWellFormed = true := by
    dsimp only [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed]
    simp [hout]
  refine ⟨Src.VerifiedSolver.bwen_verified_solve_arena_body,
    bwen_verified_solve_arena_mem_t2, hwfScr, fun _ h => h, ?_⟩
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
      bwenVerifiedSolverTier2ArenaPost workLen outLen ins ⟨rets.1, outs⟩
  have hwp := bwenVerifiedSolverTier2Env_wp_verified_solve_arena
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
          exact (sep_rearr5_t2 (Eq (ins[0].At p0)) (Eq (ins[1].At p1))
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
          (bv64_and7_of_mod8_t2 (by omega) hw8)
          (bv64_and7_of_mod8_t2 (by omega) hp8)
          (fun _ => bv64_and7_of_mod8_t2 (by omega) ha8)
          pws P hpB hdecP (by rw [List.length_replicate]; exact hNeed)
        exact ⟨⟨ows, hows, h6⟩,
          hConv ⟨ows, hows, h6 ▸ bv64_ofNat_P_n_ne_zero_t2⟩
            (by rw [List.length_replicate]) hnws hnw0⟩⟩
  have hargs : nativeArgs ((p0, ins[0]) :: (p1, ins[1]) :: inRest) [(ps, bs)]
      (bwenVerifiedSolverAbi workLen outLen).args.toList =
      (p0, BitVec.ofNat 64 ins[0].length, p1, BitVec.ofNat 64 ins[1].length,
        ps, BitVec.ofNat 64 workLen, ()) := by
    simp [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, nativeArgs, evalNativeArg, hbsLen]
    rfl
  change Func.wp bwenVerifiedSolverTier2Env _ _ _ Qpost _
  rw [hargs]
  exact hwp

/-- Solution-readback `hRun`-free arena Tier-2 `NativeProc` for `bwen_verified_solve_arena`. -/
@[expose] public def bwenVerifiedSolverTier2ArenaProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenVerifiedSolverTier2Unit
  fn := "bwen_verified_solve_arena"
  abi := bwenVerifiedSolverAbi workLen outLen
  dom := bwenVerifiedSolverDom workLen outLen
  post := bwenVerifiedSolverTier2ArenaPost workLen outLen
  spec := bwenVerifiedSolverTier2Arena_callSpec workLen outLen hout

/-- Solution-readback verified Tier-2 `NativeProc` for `bwen_vsolv_solve_and_check_bytes`. -/
@[expose] public def bwenVerifiedSolverTier2Proc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenVerifiedSolverTier2Unit
  fn := "bwen_vsolv_solve_and_check_bytes"
  abi := bwenVerifiedSolverAbi workLen outLen
  dom := bwenVerifiedSolverDom workLen outLen
  post := bwenVerifiedSolverTier2Post outLen
  spec := bwenVerifiedSolverTier2_callSpec workLen outLen hout

/-! ## 2. Headline End-to-End Tier-2 Block Convergence Theorem (`<= std3`) -/

/-- Pure extraction of the Tier-2 block convergence guarantee from `bwenVerifiedSolverTier2Post`. -/
public theorem tier2_block_convergence_of_post {outLen : Nat}
    {ins : NativeInputs} {obs : NativeObs} {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (hpost : bwenVerifiedSolverTier2Post outLen ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hRun : ∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64), bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64)
    (hngPos : P.ng > 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolNN : 0 ≤ f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (R : Tier2BlockRegime P)
    {s0 : Fin P.effNg → Rat} {βstar : RVec P.p} {sStar : Fin P.effNg → Rat} {H0 : Rat}
    (hs0 : P.NormBounds (optZeroClamp P) s0)
    (hstar : P.BoxFeas βstar) (hsStar : P.NormBounds βstar sStar)
    (hH0 : P.unifiedObj (optZeroClamp P) s0 - P.unifiedObj βstar sStar ≤ H0)
    (hH0nn : 0 ≤ H0)
    (hHead : P.unifiedObj βstar sStar + H0 + R.E_cyc / (1 - R.q_blk) +
      (P.p : Rat) * R.E_step_blk + R.E_virt ≤ (R.ρMin / 2) * ratSq R.M_β)
    (hFloor : R.E_cyc / (1 - R.q_blk) < f64ValRat (vsolvEffTolBits aws))
    (hBudget : R.codeIterBound H0 (f64ValRat (vsolvEffTolBits aws)) ≤ vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      P.BoxFeas βOut ∧
      ∃ sOut : Fin P.effNg → Rat,
        P.NormBounds βOut sOut ∧
        P.unifiedObj βOut sOut - P.unifiedObj βstar sStar ≤ f64ValRat (vsolvEffTolBits aws) := by
  obtain ⟨_, outBs, wb', houts, houtEq, _, hConv⟩ := hpost
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [houtEq, List.take_take, Nat.min_eq_left (by omega)]
  have htakeBeta : (outBs.drop bwenOutHdrBytes).take (8 * P.p) =
      (wb'.drop bwenOutHdrBytes).take (8 * P.p) := by
    rw [houtEq, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  obtain ⟨ows, hows, hne0⟩ := hRun outBs houts
  have hcw := hConv ⟨ows, htakeHdr ▸ hows, hne0⟩ hi pws aws P hpBytes hdecP haBytes
  obtain ⟨betaWs, hbl, hbb, htier⟩ := hcw
  have hres := htier.2 hngPos htolFin htolNN hMaxLt R s0 βstar sStar H0 hs0 hstar hsStar
    hH0 hH0nn hHead hFloor hBudget
  exact ⟨outBs, betaWs, houts, hbl, htakeBeta ▸ hbb, hres⟩

/-- **End-to-End Tier-2 Disjoint-Block Code-Level Convergence
(`bwen_vsolv_tier2_block_convergence_sound`, `<= std3`):**
Proved **directly on `(bwenVerifiedSolverTier2Proc workLen outLen hout).Returns ins obs`** (valid
for BOTH `InterpVM` and closed x86-64 `byteSem` JIT!) with ZERO opaque step functions and ZERO
runtime overflow assumptions: for ANY Tier-2 strongly-convex (`ρMin > 0`) block problem `P`
(`P.ng > 0` — Group LASSO, Sparse-Group LASSO, Elitist LASSO, or heterogeneous mixes under
arbitrary finite, half-infinite, or unconstrained box bounds!) with static regime `R` and
iteration budget `R.codeIterBound H0 tol ≤ vsolvEffMaxIters aws`, whenever the solver completes
(`hRun`: `ows.getD 6 0#64 ≠ 0#64`, i.e., `work[48] = P.n ≠ 0`, witnessing 8-byte pointer alignment
and `bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0`, whether `obs.rc = 1#64`
early-certified OR `obs.rc = 0#64` max-iters exit!), the returned `betaWs` in
`outBs[64..64+8*P.p)` satisfies `P.BoxFeas βOut ∧ ∃ sOut, P.NormBounds βOut sOut ∧
P.unifiedObj βOut sOut - P.unifiedObj βstar sStar ≤ f64ValRat (vsolvEffTolBits aws)`! -/
public theorem bwen_vsolv_tier2_block_convergence_sound
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (hret : (bwenVerifiedSolverTier2Proc workLen outLen hout).Returns ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hRun : ∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64), bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64)
    (hngPos : P.ng > 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolNN : 0 ≤ f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (R : Tier2BlockRegime P)
    {s0 : Fin P.effNg → Rat} {βstar : RVec P.p} {sStar : Fin P.effNg → Rat} {H0 : Rat}
    (hs0 : P.NormBounds (optZeroClamp P) s0)
    (hstar : P.BoxFeas βstar) (hsStar : P.NormBounds βstar sStar)
    (hH0 : P.unifiedObj (optZeroClamp P) s0 - P.unifiedObj βstar sStar ≤ H0)
    (hH0nn : 0 ≤ H0)
    (hHead : P.unifiedObj βstar sStar + H0 + R.E_cyc / (1 - R.q_blk) +
      (P.p : Rat) * R.E_step_blk + R.E_virt ≤ (R.ρMin / 2) * ratSq R.M_β)
    (hFloor : R.E_cyc / (1 - R.q_blk) < f64ValRat (vsolvEffTolBits aws))
    (hBudget : R.codeIterBound H0 (f64ValRat (vsolvEffTolBits aws)) ≤ vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      P.BoxFeas βOut ∧
      ∃ sOut : Fin P.effNg → Rat,
        P.NormBounds βOut sOut ∧
        P.unifiedObj βOut sOut - P.unifiedObj βstar sStar ≤ f64ValRat (vsolvEffTolBits aws) :=
  tier2_block_convergence_of_post (NativeProc.post_of_returns hret) hi hpBytes hdecP haBytes
    houtFit hRun hngPos htolFin htolNN hMaxLt R hs0 hstar hsStar hH0 hH0nn hHead hFloor hBudget

/-- Pure `hRun`-free extraction of Tier-2 block convergence from
`bwenVerifiedSolverTier2ArenaPost`. -/
public theorem tier2_block_convergence_of_arena_post {workLen outLen : Nat}
    {ins : NativeInputs} {obs : NativeObs} {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (hpost : bwenVerifiedSolverTier2ArenaPost workLen outLen ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
    (hngPos : P.ng > 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolNN : 0 ≤ f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (R : Tier2BlockRegime P)
    {s0 : Fin P.effNg → Rat} {βstar : RVec P.p} {sStar : Fin P.effNg → Rat} {H0 : Rat}
    (hs0 : P.NormBounds (optZeroClamp P) s0)
    (hstar : P.BoxFeas βstar) (hsStar : P.NormBounds βstar sStar)
    (hH0 : P.unifiedObj (optZeroClamp P) s0 - P.unifiedObj βstar sStar ≤ H0)
    (hH0nn : 0 ≤ H0)
    (hHead : P.unifiedObj βstar sStar + H0 + R.E_cyc / (1 - R.q_blk) +
      (P.p : Rat) * R.E_step_blk + R.E_virt ≤ (R.ρMin / 2) * ratSq R.M_β)
    (hFloor : R.E_cyc / (1 - R.q_blk) < f64ValRat (vsolvEffTolBits aws))
    (hBudget : R.codeIterBound H0 (f64ValRat (vsolvEffTolBits aws)) ≤ vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      P.BoxFeas βOut ∧
      ∃ sOut : Fin P.effNg → Rat,
        P.NormBounds βOut sOut ∧
        P.unifiedObj βOut sOut - P.unifiedObj βstar sStar ≤ f64ValRat (vsolvEffTolBits aws) := by
  obtain ⟨h01, outBs, wb', houts, houtEq, hCert, hArena⟩ := hpost
  have ha8 : ins[1].length % 8 = 0 := by rw [← haBytes, bytes64_length_eq]; omega
  obtain ⟨⟨ows, hows, h6⟩, hConv⟩ := hArena hi pws P hpBytes hdecP ha8 hWorkFit.1 hWorkFit.2
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [houtEq, List.take_take, Nat.min_eq_left (by omega)]
  have hRun : ∀ outBs', obs.outs = #[outBs'] →
      ∃ ows' : List (BitVec 64),
        bytes64 ows' = outBs'.take bwenOutHdrBytes ∧ ows'.getD 6 0#64 ≠ 0#64 := by
    intro outBs' h'
    have heq : outBs' = outBs := by
      have h1 : [outBs'] = [outBs] := congrArg Array.toList (h'.symm.trans houts)
      exact (List.cons.inj h1).1
    subst heq
    exact ⟨ows, htakeHdr ▸ hows, h6 ▸ bv64_ofNat_P_n_ne_zero_t2⟩
  exact tier2_block_convergence_of_post ⟨h01, outBs, wb', houts, houtEq, hCert, fun _ _ => hConv⟩
    hi hpBytes hdecP haBytes houtFit hRun hngPos htolFin htolNN hMaxLt R hs0 hstar hsStar
    hH0 hH0nn hHead hFloor hBudget

/-- **`hRun`-Free End-to-End Tier-2 Disjoint-Block Code-Level Convergence
(`bwen_vsolv_tier2_block_convergence_arena`, `<= std3`):** -/
public theorem bwen_vsolv_tier2_block_convergence_arena
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (hret : (bwenVerifiedSolverTier2ArenaProc workLen outLen hout).Returns ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
    (hngPos : P.ng > 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolNN : 0 ≤ f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (R : Tier2BlockRegime P)
    {s0 : Fin P.effNg → Rat} {βstar : RVec P.p} {sStar : Fin P.effNg → Rat} {H0 : Rat}
    (hs0 : P.NormBounds (optZeroClamp P) s0)
    (hstar : P.BoxFeas βstar) (hsStar : P.NormBounds βstar sStar)
    (hH0 : P.unifiedObj (optZeroClamp P) s0 - P.unifiedObj βstar sStar ≤ H0)
    (hH0nn : 0 ≤ H0)
    (hHead : P.unifiedObj βstar sStar + H0 + R.E_cyc / (1 - R.q_blk) +
      (P.p : Rat) * R.E_step_blk + R.E_virt ≤ (R.ρMin / 2) * ratSq R.M_β)
    (hFloor : R.E_cyc / (1 - R.q_blk) < f64ValRat (vsolvEffTolBits aws))
    (hBudget : R.codeIterBound H0 (f64ValRat (vsolvEffTolBits aws)) ≤ vsolvEffMaxIters aws) :
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
      P.BoxFeas βOut ∧
      ∃ sOut : Fin P.effNg → Rat,
        P.NormBounds βOut sOut ∧
        P.unifiedObj βOut sOut - P.unifiedObj βstar sStar ≤ f64ValRat (vsolvEffTolBits aws) :=
  tier2_block_convergence_of_arena_post (NativeProc.post_of_returns hret) hi hpBytes hdecP
    haBytes houtFit hWorkFit hngPos htolFin htolNN hMaxLt R hs0 hstar hsStar hH0 hH0nn hHead
    hFloor hBudget

/-! ## 3. Guaranteed Tier-2 Dual-Gap Certification (`obs.rc = 1#64`, Zero `hRun`, `<= std3`) -/

/-- Closed verified 55-function QBE unit on `Src.VerifiedSolver.bwenVerifiedSolverMod` equipped
with the Tier-2 dual-gap completeness proof (`bwenTier2DualGapModule_ok`, zero C0 changes!). -/
@[expose] public def bwenTier2DualGapUnit : QbeUnit :=
  ⟨Src.VerifiedSolver.bwenVerifiedSolverMod, bwenTier2DualGapEnv, bwenTier2DualGapModule_ok⟩

/-- Certified interpreter realization of `bwenTier2DualGapUnit`. -/
@[expose] public def bwenTier2DualGapInterpReal : InterpRealization bwenTier2DualGapUnit :=
  InterpRealization.ofUnit bwenTier2DualGapUnit rfl

/-- `hRun`-free arena Tier-2 dual-gap postcondition for `bwen_verified_solve_arena`: guarantees
`obs.rc = 1#64` + `BwenVsolvBytesWitness` whenever `T2.BudgetOk` holds! -/
@[expose] public def bwenTier2DualGapArenaPost (workLen outLen : Nat) : NativePost :=
  fun ins obs =>
    (h : 1 < ins.size) →
    ∀ (pws aws : List (BitVec 64)) (P : UnifiedProb) (T2 : Tier2DualGapRegime P)
      (s0 : Fin P.effNg → Rat) (H0 : Rat),
      bytes64 pws = ins[0] → decodeProbWords pws = some P → bytes64 aws = ins[1] →
      bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen → workLen % 8 = 0 →
      T2.BudgetOk s0 H0 (vsolvEffTolBits aws) (vsolvEffMaxIters aws) →
      obs.rc = 1#64 ∧
      ∃ (outBs wb' : List UInt8),
        obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧ BwenVsolvBytesWitness ins[0] ins[1] wb'

private theorem bwenTier2DualGapEnv_wp_verified_solve_arena_t2_dg :
    ∀ xs m Q X, bwenVerifiedSolveArenaT2DualGapSpec xs m Q X →
      Func.wp bwenTier2DualGapEnv Src.VerifiedSolver.bwen_verified_solve_arena_body xs m Q X := by
  have hmem : Src.VerifiedSolver.bwen_verified_solve_arena ∈
      Src.VerifiedSolver.bwenVerifiedSolverMod.fns := bwen_verified_solve_arena_mem_t2
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenTier2DualGapModule_ok.fnsOk pre
    Src.VerifiedSolver.bwen_verified_solve_arena post hsp).2.2
  exact fun xs m Q X hs =>
    hfn xs m Q X (bwenTier2DualGapEnv_has_verified_solve_arena_t2_dg xs m Q X hs)

private theorem bwenTier2DualGapEnv_wp_verified_solve_arena_t2 :
    ∀ xs m Q X, bwenVerifiedSolveArenaTier2Spec xs m Q X →
      Func.wp bwenTier2DualGapEnv Src.VerifiedSolver.bwen_verified_solve_arena_body xs m Q X := by
  have hmem : Src.VerifiedSolver.bwen_verified_solve_arena ∈
      Src.VerifiedSolver.bwenVerifiedSolverMod.fns := bwen_verified_solve_arena_mem_t2
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenTier2DualGapModule_ok.fnsOk pre
    Src.VerifiedSolver.bwen_verified_solve_arena post hsp).2.2
  exact fun xs m Q X hs =>
    hfn xs m Q X (bwenTier2DualGapEnv_has_verified_solve_arena_t2 xs m Q X hs)

/-- Arch-free **`hRun`-free** `QbeCallSpec` for `bwen_verified_solve_arena` guaranteeing
`obs.rc = 1#64` certification across Tier-2 `ELITIST_L12`, `GROUP_SGL`, `BWEN`, and heterogeneous
block mixes under `T2.BudgetOk`! -/
public theorem bwenTier2DualGapArena_callSpec (workLen outLen : Nat) (hout : outLen ≤ workLen) :
    QbeCallSpec bwenTier2DualGapUnit "bwen_verified_solve_arena"
      (bwenVerifiedSolverAbi workLen outLen) (bwenVerifiedSolverDom workLen outLen)
      (bwenTier2DualGapArenaPost workLen outLen) := by
  have hwfScr : (bwenVerifiedSolverAbi workLen outLen).scratchWellFormed = true := by
    dsimp only [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed]
    simp [hout]
  refine ⟨Src.VerifiedSolver.bwen_verified_solve_arena_body,
    bwen_verified_solve_arena_mem_t2, hwfScr, fun _ h => h, ?_⟩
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
  have hnw0 : p0.toNat + ins[0].length < 2 ^ 64 := by simpa using hNwIn (p0, ins[0]) (by simp)
  have hnws : ps.toNat + (List.replicate workLen (0 : UInt8)).length < 2 ^ 64 := by
    have := hNwScr (ps, bs) (by simp); simpa [hbs] using this
  unfold maxNativeArenaBytes at hlen0 hlen1 hscrLe
  have hbsLen : bs.length = workLen := by rw [hbs, List.length_replicate]
  let Qpost : Post [i64] := fun rets m' =>
    ∃ outs : NativeOutputs,
      ArenaReadsOuts m' [(ps, bs)] (bwenVerifiedSolverAbi workLen outLen).outs outs ∧
      bwenTier2DualGapArenaPost workLen outLen ins ⟨rets.1, outs⟩
  have hargs : nativeArgs ((p0, ins[0]) :: (p1, ins[1]) :: inRest) [(ps, bs)]
      (bwenVerifiedSolverAbi workLen outLen).args.toList =
      (p0, BitVec.ofNat 64 ins[0].length, p1, BitVec.ofNat 64 ins[1].length,
        ps, BitVec.ofNat 64 workLen, ()) := by
    simp [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, nativeArgs, evalNativeArg, hbsLen]
    rfl
  change Func.wp bwenTier2DualGapEnv _ _ _ Qpost _
  rw [hargs]
  by_cases hHas : ∃ (pws aws : List (BitVec 64)) (P : UnifiedProb) (T2 : Tier2DualGapRegime P)
      (s0 : Fin P.effNg → Rat) (H0 : Rat),
      bytes64 pws = ins[0] ∧ decodeProbWords pws = some P ∧ bytes64 aws = ins[1] ∧
      bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0 ∧
      T2.BudgetOk s0 H0 (vsolvEffTolBits aws) (vsolvEffMaxIters aws)
  · rcases hHas with ⟨pws, aws, P, T2, s0, H0, hpB, hdecP, haB, hNeed, hw8, hBud⟩
    exact bwenTier2DualGapEnv_wp_verified_solve_arena_t2_dg
      (p0, BitVec.ofNat 64 ins[0].length, p1, BitVec.ofNat 64 ins[1].length,
        ps, BitVec.ofNat 64 workLen, ()) m Qpost (fun _ _ _ _ => False)
      ⟨ins[0], ins[1], List.replicate workLen 0, arenaMem inRest, hm',
        toNat_ofNat_lt64 (by omega), toNat_ofNat_lt64 (by omega),
        by rw [List.length_replicate]; exact toNat_ofNat_lt64 (by omega),
        by omega, by omega, by rw [List.length_replicate]; omega,
        pws, aws, P, T2, s0, H0, hpB, hdecP, haB,
        by rw [List.length_replicate]; exact hNeed, by rw [List.length_replicate]; exact hw8,
        hnws, hnw0, hBud, fun wb' m' hwbL hmOut hBw => by
          have hlenW : wb'.length = workLen := by rwa [List.length_replicate] at hwbL
          have houtLen : (wb'.take outLen).length = outLen := by
            rw [List.length_take, hlenW, Nat.min_eq_left hout]
          have hmSplit : (Eq ((wb'.take outLen).At ps) ⋆
              (bytes (ps + BitVec.ofNat 64 outLen) (wb'.drop outLen) ⋆
                bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ arenaMem inRest)) m' := by
            have hsp := eq_append_At ps (wb'.take outLen) (wb'.drop outLen) (by simp; omega)
            rw [List.take_append_drop, List.length_take_of_le (by omega)] at hsp
            dsimp only [bytes] at hmOut ⊢; rw [hsp] at hmOut
            exact (sep_rearr5_t2 (Eq (ins[0].At p0)) (Eq (ins[1].At p1))
              (Eq ((wb'.take outLen).At ps))
              (Eq ((wb'.drop outLen).At (ps + BitVec.ofNat 64 outLen))) (arenaMem inRest)) ▸ hmOut
          have hro : ArenaReadsOuts m' [(ps, bs)] (bwenVerifiedSolverAbi workLen outLen).outs
              #[wb'.take outLen] := by
            have hro0 := arenaReadsOuts_at (bs := bs) (by rw [houtLen]; omega) hmSplit
            simpa [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
              pushScratchSpec, NativeAbi.ofArgs, houtLen] using hro0
          exact ⟨#[wb'.take outLen], hro,
            fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, wb'.take outLen, wb', rfl, rfl, hBw⟩⟩⟩
  · exact bwenTier2DualGapEnv_wp_verified_solve_arena_t2
      (p0, BitVec.ofNat 64 ins[0].length, p1, BitVec.ofNat 64 ins[1].length,
        ps, BitVec.ofNat 64 workLen, ()) m Qpost (fun _ _ _ _ => False)
      ⟨ins[0], ins[1], List.replicate workLen 0, arenaMem inRest, hm',
        toNat_ofNat_lt64 (by omega), toNat_ofNat_lt64 (by omega),
        by rw [List.length_replicate]; exact toNat_ofNat_lt64 (by omega),
        by omega, by omega, by rw [List.length_replicate]; omega,
        fun rc wb' m' hwbL _ hmOut _ _ _ => by
          have hlenW : wb'.length = workLen := by rwa [List.length_replicate] at hwbL
          have houtLen : (wb'.take outLen).length = outLen := by
            rw [List.length_take, hlenW, Nat.min_eq_left hout]
          have hmSplit : (Eq ((wb'.take outLen).At ps) ⋆
              (bytes (ps + BitVec.ofNat 64 outLen) (wb'.drop outLen) ⋆
                bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ arenaMem inRest)) m' := by
            have hsp := eq_append_At ps (wb'.take outLen) (wb'.drop outLen) (by simp; omega)
            rw [List.take_append_drop, List.length_take_of_le (by omega)] at hsp
            dsimp only [bytes] at hmOut ⊢; rw [hsp] at hmOut
            exact (sep_rearr5_t2 (Eq (ins[0].At p0)) (Eq (ins[1].At p1))
              (Eq ((wb'.take outLen).At ps))
              (Eq ((wb'.drop outLen).At (ps + BitVec.ofNat 64 outLen))) (arenaMem inRest)) ▸ hmOut
          have hro : ArenaReadsOuts m' [(ps, bs)] (bwenVerifiedSolverAbi workLen outLen).outs
              #[wb'.take outLen] := by
            have hro0 := arenaReadsOuts_at (bs := bs) (by rw [houtLen]; omega) hmSplit
            simpa [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
              pushScratchSpec, NativeAbi.ofArgs, houtLen] using hro0
          exact ⟨#[wb'.take outLen], hro, fun _ pws aws P T2 s0 H0 hpB hdecP haB hNeed hw8 hBud =>
            False.elim (hHas ⟨pws, aws, P, T2, s0, H0, hpB, hdecP, haB, hNeed, hw8, hBud⟩)⟩⟩

/-- Verified `hRun`-free arena `NativeProc` for `bwen_verified_solve_arena` carrying guaranteed
Tier-2 dual-gap certification (`obs.rc = 1#64`) under `T2.BudgetOk`! -/
@[expose] public def bwenTier2DualGapArenaProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenTier2DualGapUnit
  fn := "bwen_verified_solve_arena"
  abi := bwenVerifiedSolverAbi workLen outLen
  dom := bwenVerifiedSolverDom workLen outLen
  post := bwenTier2DualGapArenaPost workLen outLen
  spec := bwenTier2DualGapArena_callSpec workLen outLen hout

private theorem bytes64_inj_t2dg {xs ys : List (BitVec 64)} (h : bytes64 xs = bytes64 ys) :
    xs = ys :=
  bytesOf64_inj ((bytesOf_i64_eq_bytes64 xs).trans (h.trans (bytesOf_i64_eq_bytes64 ys).symm))

/-- Pure `hRun`-free extraction of guaranteed `obs.rc = 1#64` certification + optimality + universal
dual sphere from `bwenTier2DualGapArenaPost`. -/
public theorem tier2_dual_gap_of_arena_post {workLen outLen : Nat}
    {ins : NativeInputs} {obs : NativeObs} {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (T2 : Tier2DualGapRegime P) {s0 : Fin P.effNg → Rat} {H0 : Rat}
    (hpost : bwenTier2DualGapArenaPost workLen outLen ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
    (hBudget : T2.BudgetOk s0 H0 (vsolvEffTolBits aws) (vsolvEffMaxIters aws)) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
      let βOut : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      ∃ (sOut : Fin P.effNg → Rat) (θ : RVec P.n),
        P.BoxFeas βOut ∧ P.NormBounds βOut sOut ∧
        (∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat), P.BoxFeas β' → P.NormBounds β' s' →
          P.unifiedObj βOut sOut - P.unifiedObj β' s' ≤ f64ValRat (vsolvEffTolBits aws)) ∧
        (∀ (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
          P.BoxFeas βstar → P.NormBounds βstar sStar →
          (∀ γ sγ, P.BoxFeas γ → P.NormBounds γ sγ → P.unifiedObj βstar sStar ≤ P.unifiedObj γ sγ) →
          normSq (vecSub (P.res βstar) θ) ≤ 2 * f64ValRat (vsolvEffTolBits aws)) := by
  obtain ⟨hrc1, outBs, wb', houts, houtEq, hBw⟩ :=
    hpost hi pws aws P T2 s0 H0 hpBytes hdecP haBytes hWorkFit.1 hWorkFit.2 hBudget
  rcases hBw with
    ⟨pws', aws', ows', betaWs, P', hdr, hp', hdecP', ha', _, _, _, _, _, _, hbetaB, hw⟩
  have hpEq : pws' = pws := bytes64_inj_t2dg (hp'.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdecP'; subst hdecP'
  have haEq : aws' = aws := bytes64_inj_t2dg (ha'.trans haBytes.symm)
  rcases haEq with rfl
  have htakeBeta : (outBs.drop bwenOutHdrBytes).take (8 * P.p) =
      (wb'.drop bwenOutHdrBytes).take (8 * P.p) := by
    rw [houtEq, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  obtain ⟨sOut, θ, hβ, hsOut, hgap, hsph⟩ := unified_dual_sphere_of_witness hw
  have htolLe : f64ValRat hdr.gap_hi ≤ f64ValRat (vsolvEffTolBits aws') := hw.2.2.2.2.2.2.2.1
  refine ⟨hrc1, outBs, betaWs, houts, hw.1, htakeBeta ▸ hbetaB, hw.2.2.2.2.2.2.2.2.2.1,
    sOut, θ, hβ, hsOut, fun β' s' hβ' hs' => ?_, fun βstar sStar hstar hsStar hmin => ?_⟩
  · have := (hgap β' s' hβ' hs').1; grind
  · have := hsph βstar sStar hstar hsStar hmin; grind

/-- **`hRun`-Free End-to-End Tier-2 Guaranteed Dual-Gap Certification
(`bwen_vsolv_tier2_dual_gap_termination_arena`, `<= std3`):** -/
public theorem bwen_vsolv_tier2_dual_gap_termination_arena
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    (T2 : Tier2DualGapRegime P) {s0 : Fin P.effNg → Rat} {H0 : Rat}
    (hret : (bwenTier2DualGapArenaProc workLen outLen hout).Returns ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hWorkFit : bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0)
    (hBudget : T2.BudgetOk s0 H0 (vsolvEffTolBits aws) (vsolvEffMaxIters aws)) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
      let βOut : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      ∃ (sOut : Fin P.effNg → Rat) (θ : RVec P.n),
        P.BoxFeas βOut ∧ P.NormBounds βOut sOut ∧
        (∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat), P.BoxFeas β' → P.NormBounds β' s' →
          P.unifiedObj βOut sOut - P.unifiedObj β' s' ≤ f64ValRat (vsolvEffTolBits aws)) ∧
        (∀ (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
          P.BoxFeas βstar → P.NormBounds βstar sStar →
          (∀ γ sγ, P.BoxFeas γ → P.NormBounds γ sγ → P.unifiedObj βstar sStar ≤ P.unifiedObj γ sγ) →
          normSq (vecSub (P.res βstar) θ) ≤ 2 * f64ValRat (vsolvEffTolBits aws)) :=
  tier2_dual_gap_of_arena_post T2 (NativeProc.post_of_returns hret) hi hpBytes hdecP haBytes
    houtFit hWorkFit hBudget

/-! ## 4. `#assert_std3` Kernel Axiom Audits -/

#assert_std3 bwenVerifiedSolverTier2Module_ok
#assert_std3 bwenVerifiedSolverTier2InterpReal
#assert_std3 bwenVerifiedSolverTier2_callSpec
#assert_std3 bwenVerifiedSolverTier2Arena_callSpec
#assert_std3 bwen_vsolv_tier2_block_convergence_sound
#assert_std3 bwen_vsolv_tier2_block_convergence_arena
#assert_std3 bwenTier2DualGapModule_ok
#assert_std3 bwenTier2DualGapInterpReal
#assert_std3 bwenTier2DualGapArena_callSpec
#assert_std3 bwen_vsolv_tier2_dual_gap_termination_arena

end LeanQbe.T.Examples.NumOpt
