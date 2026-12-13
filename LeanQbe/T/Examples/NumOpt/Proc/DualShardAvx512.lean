/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShardAvx512
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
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
# `NumOpt.Proc.DualShardAvx512`: Arch-Free Verified EVEX-512 `v8f64` `WireShard` Procedures

Packages the verified `48`-function 1-pass fused 4-col EVEX-512 (`v8f64`, 32 doubles/iter)
+ multi-core sharded convex checker `bwenDualShardAvx512Unit` (`iv64.h` +
`bwen_dual_shard_avx512.h`) as an arch-free `QbeUnit`, `@[interp_realization]`, and three
`NativeProc`s compatible with BOTH `InterpVM` and closed x86-64 `byteSem` EVEX-512 JIT:

1. **`bwenDualShardAvx512WorkerProc`**: `bwen_dual_shard_v8_worker_bytes`.
2. **`bwenDualShardAvx512ReduceProc`**: `bwen_dual_shard_v8_reduce_bytes`.
3. **`bwenDualShardAvx512SingleProc`**: `bwen_dual_shard_v8_check_single_bytes`.

Top-level end-to-end theorems (`<= std3`, `0` `sorry`):
- `bwen_dual_shard_avx512_single_sound`: single-call fused duality + universal dual sphere.
- `bwen_dual_shard_avx512_reduce_sound`: multi-core `T`-shard worker + reducer weak-duality.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShardAvx512.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShardAvx512
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Verified `QbeUnit` & `@[interp_realization]` -/

/-- Closed verified `48`-function QBE unit for `iv64.h` + `bwen_dual_shard_avx512.h`. -/
@[expose] public def bwenDualShardAvx512Unit : QbeUnit :=
  ⟨Src.DualShardAvx512.bwenDualShardAvx512Mod,
    bwenDualShardAvx512Env, bwenDualShardAvx512Module_ok⟩

/-- Certified interpreter realization of `bwenDualShardAvx512Unit`. -/
@[expose, interp_realization] public def bwenDualShardAvx512InterpReal :
    InterpRealization bwenDualShardAvx512Unit :=
  InterpRealization.ofUnit bwenDualShardAvx512Unit rfl

/-! ## 2. ABIs, Arena Domains, & Byte-Level Postconditions -/

@[expose] public def bwenDualShardAvx512Abi (workLen : Nat)
    (outLen : Nat := bwenOutHdrBytes) : NativeAbi :=
  NativeAbi.buf2Out workLen outLen

@[expose] public def bwenDualShardAvx512Dom (workLen : Nat)
    (outLen : Nat := bwenOutHdrBytes) : NativeDom :=
  nativeArenaDom (bwenDualShardAvx512Abi workLen outLen) maxNativeArenaBytes

@[expose] public def bwenDualShardAvx512WorkerPost
    (outLen : Nat := bwenDsShardHdrBytes) : NativePost :=
  fun ins obs =>
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 1#64 → (h : 1 < ins.size) →
      ∃ (outBs wb' : List UInt8),
        obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
        BwenDsWorkerWitness ins[0] ins[1] wb')

@[expose] public def bwenDualShardAvx512ReducePost
    (outLen : Nat := bwenOutHdrBytes) : NativePost :=
  fun ins obs =>
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 1#64 → (h : 1 < ins.size) →
      ∃ (outBs wb' : List UInt8),
        obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
        BwenDsReduceWitness ins[0] ins[1] wb')

@[expose] public def bwenDualShardAvx512SinglePost
    (outLen : Nat := bwenOutHdrBytes) : NativePost :=
  fun ins obs =>
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 1#64 → (h : 1 < ins.size) →
      ∃ (outBs wb' : List UInt8),
        obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
        BwenDsSingleWitness ins[0] ins[1] wb')

/-! ## 3. Arch-Free `QbeCallSpec` Proofs & Packaged `NativeProc`s -/

private theorem bwen_ds_v8_worker_mem :
    Src.DualShardAvx512.bwen_dual_shard_v8_worker_bytes ∈ bwenDualShardAvx512Unit.mod.fns := by
  change Src.DualShardAvx512.bwen_dual_shard_v8_worker_bytes ∈
    Src.DualShardAvx512.bwenDualShardAvx512Mod.fns
  rw [bwenDualShardAvx512Fns_eq]
  simp [dualShardAvx512Fns]

private theorem bwen_ds_v8_reduce_mem :
    Src.DualShardAvx512.bwen_dual_shard_v8_reduce_bytes ∈ bwenDualShardAvx512Unit.mod.fns := by
  change Src.DualShardAvx512.bwen_dual_shard_v8_reduce_bytes ∈
    Src.DualShardAvx512.bwenDualShardAvx512Mod.fns
  rw [bwenDualShardAvx512Fns_eq]
  simp [dualShardAvx512Fns]

private theorem bwen_ds_v8_single_mem :
    Src.DualShardAvx512.bwen_dual_shard_v8_check_single_bytes ∈
      bwenDualShardAvx512Unit.mod.fns := by
  change Src.DualShardAvx512.bwen_dual_shard_v8_check_single_bytes ∈
    Src.DualShardAvx512.bwenDualShardAvx512Mod.fns
  rw [bwenDualShardAvx512Fns_eq]
  simp [dualShardAvx512Fns]

private theorem ds512_sep_rearr5 (A B C D E : Mem 64 → Prop) :
    (A ⋆ B ⋆ (C ⋆ D) ⋆ E) = (C ⋆ (D ⋆ A ⋆ B ⋆ E)) := by
  ac_rfl

private theorem bwenDualShardAvx512Env_wp_worker :
    ∀ xs m Q X, bwenDualShardWorkerBytesSpec xs m Q X →
      Func.wp bwenDualShardAvx512Env
        Src.DualShardAvx512.bwen_dual_shard_v8_worker_bytes_body xs m Q X := by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem bwen_ds_v8_worker_mem
  have hfn := (bwenDualShardAvx512Module_ok.fnsOk pre
    Src.DualShardAvx512.bwen_dual_shard_v8_worker_bytes post hsp).2.2
  exact fun xs m Q X hs => hfn xs m Q X (bwenDualShardAvx512Env_has_worker_bytes xs m Q X hs)

private theorem bwenDualShardAvx512Env_wp_reduce :
    ∀ xs m Q X, bwenDualShardReduceBytesSpec xs m Q X →
      Func.wp bwenDualShardAvx512Env
        Src.DualShardAvx512.bwen_dual_shard_v8_reduce_bytes_body xs m Q X := by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem bwen_ds_v8_reduce_mem
  have hfn := (bwenDualShardAvx512Module_ok.fnsOk pre
    Src.DualShardAvx512.bwen_dual_shard_v8_reduce_bytes post hsp).2.2
  exact fun xs m Q X hs => hfn xs m Q X (bwenDualShardAvx512Env_has_reduce_bytes xs m Q X hs)

private theorem bwenDualShardAvx512Env_wp_single :
    ∀ xs m Q X, bwenDualShardCheckSingleBytesSpec xs m Q X →
      Func.wp bwenDualShardAvx512Env
        Src.DualShardAvx512.bwen_dual_shard_v8_check_single_bytes_body xs m Q X := by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem bwen_ds_v8_single_mem
  have hfn := (bwenDualShardAvx512Module_ok.fnsOk pre
    Src.DualShardAvx512.bwen_dual_shard_v8_check_single_bytes post hsp).2.2
  exact fun xs m Q X hs => hfn xs m Q X (bwenDualShardAvx512Env_has_check_single_bytes xs m Q X hs)

/-- Arch-free `QbeCallSpec` for `bwen_dual_shard_v8_worker_bytes`. -/
public theorem bwenDualShardAvx512Worker_callSpec (workLen : Nat)
    (outLen : Nat := bwenDsShardHdrBytes) (hout : outLen ≤ workLen := by omega) :
    QbeCallSpec bwenDualShardAvx512Unit "bwen_dual_shard_v8_worker_bytes"
      (bwenDualShardAvx512Abi workLen outLen) (bwenDualShardAvx512Dom workLen outLen)
      (bwenDualShardAvx512WorkerPost outLen) := by
  refine QbeCallSpec.ofBuf2Out
    (body := Src.DualShardAvx512.bwen_dual_shard_v8_worker_bytes_body) hout
    bwen_ds_v8_worker_mem (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  exact bwenDualShardAvx512Env_wp_worker _ _ _ _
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
            dsimp only [bytes] at hmOut ⊢; rw [hsp] at hmOut
            exact (ds512_sep_rearr5 (Eq (ins[0].At p0)) (Eq (ins[1].At p1))
              (Eq ((wb'.take outLen).At ps))
              (Eq ((wb'.drop outLen).At (ps + BitVec.ofNat 64 outLen))) R) ▸ hmOut,
          ⟨h01, fun h1 _ => ⟨wb'.take outLen, wb', rfl, rfl, hok h1⟩⟩⟩⟩

/-- Arch-free `QbeCallSpec` for `bwen_dual_shard_v8_reduce_bytes`. -/
public theorem bwenDualShardAvx512Reduce_callSpec (workLen : Nat)
    (outLen : Nat := bwenOutHdrBytes) (hout : outLen ≤ workLen := by omega) :
    QbeCallSpec bwenDualShardAvx512Unit "bwen_dual_shard_v8_reduce_bytes"
      (bwenDualShardAvx512Abi workLen outLen) (bwenDualShardAvx512Dom workLen outLen)
      (bwenDualShardAvx512ReducePost outLen) := by
  refine QbeCallSpec.ofBuf2Out
    (body := Src.DualShardAvx512.bwen_dual_shard_v8_reduce_bytes_body) hout
    bwen_ds_v8_reduce_mem (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  exact bwenDualShardAvx512Env_wp_reduce _ _ _ _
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
            dsimp only [bytes] at hmOut ⊢; rw [hsp] at hmOut
            exact (ds512_sep_rearr5 (Eq (ins[0].At p0)) (Eq (ins[1].At p1))
              (Eq ((wb'.take outLen).At ps))
              (Eq ((wb'.drop outLen).At (ps + BitVec.ofNat 64 outLen))) R) ▸ hmOut,
          ⟨h01, fun h1 _ => ⟨wb'.take outLen, wb', rfl, rfl, hok h1⟩⟩⟩⟩

/-- Arch-free `QbeCallSpec` for `bwen_dual_shard_v8_check_single_bytes`. -/
public theorem bwenDualShardAvx512Single_callSpec (workLen : Nat)
    (outLen : Nat := bwenOutHdrBytes) (hout : outLen ≤ workLen := by omega) :
    QbeCallSpec bwenDualShardAvx512Unit "bwen_dual_shard_v8_check_single_bytes"
      (bwenDualShardAvx512Abi workLen outLen) (bwenDualShardAvx512Dom workLen outLen)
      (bwenDualShardAvx512SinglePost outLen) := by
  refine QbeCallSpec.ofBuf2Out
    (body := Src.DualShardAvx512.bwen_dual_shard_v8_check_single_bytes_body) hout
    bwen_ds_v8_single_mem (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  exact bwenDualShardAvx512Env_wp_single _ _ _ _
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
            dsimp only [bytes] at hmOut ⊢; rw [hsp] at hmOut
            exact (ds512_sep_rearr5 (Eq (ins[0].At p0)) (Eq (ins[1].At p1))
              (Eq ((wb'.take outLen).At ps))
              (Eq ((wb'.drop outLen).At (ps + BitVec.ofNat 64 outLen))) R) ▸ hmOut,
          ⟨h01, fun h1 _ => ⟨wb'.take outLen, wb', rfl, rfl, hok h1⟩⟩⟩⟩

/-- Verified `NativeProc` for EVEX-512 shard worker `bwen_dual_shard_v8_worker_bytes`. -/
@[expose] public def bwenDualShardAvx512WorkerProc (workLen : Nat)
    (outLen : Nat := bwenDsShardHdrBytes) (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenDualShardAvx512Unit
  fn := "bwen_dual_shard_v8_worker_bytes"
  abi := bwenDualShardAvx512Abi workLen outLen
  dom := bwenDualShardAvx512Dom workLen outLen
  post := bwenDualShardAvx512WorkerPost outLen
  spec := bwenDualShardAvx512Worker_callSpec workLen outLen hout

/-- Verified `NativeProc` for EVEX-512 reducer `bwen_dual_shard_v8_reduce_bytes`. -/
@[expose] public def bwenDualShardAvx512ReduceProc (workLen : Nat)
    (outLen : Nat := bwenOutHdrBytes) (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenDualShardAvx512Unit
  fn := "bwen_dual_shard_v8_reduce_bytes"
  abi := bwenDualShardAvx512Abi workLen outLen
  dom := bwenDualShardAvx512Dom workLen outLen
  post := bwenDualShardAvx512ReducePost outLen
  spec := bwenDualShardAvx512Reduce_callSpec workLen outLen hout

/-- Verified `NativeProc` for EVEX-512 single checker `bwen_dual_shard_v8_check_single_bytes`. -/
@[expose] public def bwenDualShardAvx512SingleProc (workLen : Nat)
    (outLen : Nat := bwenOutHdrBytes) (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenDualShardAvx512Unit
  fn := "bwen_dual_shard_v8_check_single_bytes"
  abi := bwenDualShardAvx512Abi workLen outLen
  dom := bwenDualShardAvx512Dom workLen outLen
  post := bwenDualShardAvx512SinglePost outLen
  spec := bwenDualShardAvx512Single_callSpec workLen outLen hout

/-! ## 4. Top-Level Single-Call & Multi-Core `WireShard` Soundness Theorems (`<= std3`) -/

private theorem ds512_bytes64_inj {xs ys : List (BitVec 64)} (h : bytes64 xs = bytes64 ys) :
    xs = ys :=
  bytesOf64_inj ((bytesOf_i64_eq_bytes64 xs).trans (h.trans (bytesOf_i64_eq_bytes64 ys).symm))

/-- **EVEX-512 `v8f64` 1-Call Fused Checker Soundness (`bwen_dual_shard_avx512_single_sound`):**
Returning `obs.rc = 1#64` on `bwenDualShardAvx512SingleProc` proves BOTH unified Tier-1 + Tier-2
weak-duality optimality gap (`≤ tol`) AND Tier-1 universal dual sphere (`≤ 2·tol`). -/
public theorem bwen_dual_shard_avx512_single_sound {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws cws : List (BitVec 64)} {P : UnifiedProb}
    (hret : (bwenDualShardAvx512SingleProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1]) :
    let tolRat := f64ValRat (cws.getD 0 0#64)
    let β : RVec P.p := fun j => f64ValRat (((cws.drop 2).take P.p).getD j.val 0#64)
    (∃ sβ : Fin P.effNg → Rat, P.BoxFeas β ∧ P.NormBounds β sβ ∧
      ∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat), P.BoxFeas β' → P.NormBounds β' s' →
        P.unifiedObj β sβ - P.unifiedObj β' s' ≤ tolRat) ∧
    (∀ (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (_hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0),
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      ∃ θ : RVec P.n, B.BoxFeas β ∧
        (∀ β' : RVec P.p, B.BoxFeas β' → B.obj β - B.obj β' ≤ tolRat) ∧
        (∀ βstar : RVec P.p, B.BoxFeas βstar → (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) →
          normSq (vecSub (B.res βstar) θ) ≤ 2 * tolRat)) := by
  have hpost := NativeProc.post_of_returns hret
  obtain ⟨outBs, wb', _, _, pws', cws', ows, P', hdr, hp', hdecP', hc',
    _, _, _, _, _, _, _, _, hw⟩ :=
    hpost.2 hrc hi
  have hpEq : pws' = pws := ds512_bytes64_inj (hp'.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdecP'
  subst hdecP'
  have hcEq : cws' = cws := ds512_bytes64_inj (hc'.trans hcBytes.symm)
  subst hcEq
  constructor
  · obtain ⟨sβ, hβ, hsβ, hgap⟩ := hw.unified_opt_gap
    exact ⟨sβ, hβ, hsβ, fun β' s' hβ' hs' => by
      have ⟨h1, h2⟩ := hgap β' s' hβ' hs'; grind⟩
  · intro loVal hiVal hlo hhi hcurv hbwen
    obtain ⟨θ, hβ, hgap, hsph⟩ := hw.tier1_gap_and_sphere loVal hiVal hlo hhi hcurv hbwen
    have hgt : f64ValRat hdr.gap_hi ≤ f64ValRat (cws'.getD 0 0#64) := hw.2.2.2.2.2.2.2.1
    refine ⟨θ, hβ, fun β' hβ' => ?_, fun βstar hstar hmin => ?_⟩
    · have ⟨h1, h2⟩ := hgap β' hβ'; grind
    · have h1 := hsph βstar hstar hmin; grind

/-- **EVEX-512 `v8f64` Multi-Core `T`-Shard `WireShard` Soundness
(`bwen_dual_shard_avx512_reduce_sound`, `<= std3`):** composes `T` independent verified EVEX-512
worker executions with one verified reducer execution to prove unified Tier-1 + Tier-2 weak-duality
optimality gap (`≤ tol`) AND Tier-1 universal dual sphere (`≤ 2·tol`). -/
public theorem bwen_dual_shard_avx512_reduce_sound
    {T : Nat} {wLenW outLenW wLenR outLenR : Nat}
    {houtW : outLenW ≤ wLenW} {houtR : outLenR ≤ wLenR}
    {houtW64 : bwenDsShardHdrBytes ≤ outLenW}
    {insR : NativeInputs} {obsR : NativeObs}
    {insW : Fin T → NativeInputs} {obsW : Fin T → NativeObs}
    {pws rwsRed : List (BitVec 64)} {P : UnifiedProb}
    (hRed : (bwenDualShardAvx512ReduceProc wLenR outLenR houtR).Returns insR obsR)
    (hrcR : obsR.rc = 1#64) (hiR : 1 < insR.size)
    (hWork : ∀ t : Fin T,
      (bwenDualShardAvx512WorkerProc wLenW outLenW houtW).Returns (insW t) (obsW t))
    (hrcW : ∀ t : Fin T, (obsW t).rc = 1#64) (hiW : ∀ t : Fin T, 1 < (insW t).size)
    (hSameProb : ∀ t : Fin T, (insW t)[0]'(by have := hiW t; omega) = insR[0])
    (hpBytes : bytes64 pws = insR[0]) (hdecP : decodeProbWords pws = some P)
    (hrBytes : bytes64 rwsRed = insR[1]) (hTEq : (rwsRed.getD 1 0#64).toNat = T)
    (hHdrMatch : ∀ t : Fin T, ∀ outBsW, (obsW t).outs = #[outBsW] →
      outBsW.take bwenDsShardHdrBytes =
        (insR[1].drop (bwenDsRedHdrBytes + t.val * bwenDsShardHdrBytes)).take bwenDsShardHdrBytes)
    (hVecMatch : ∀ t : Fin T,
      ((insW t)[1]'(hiW t)).drop bwenDsReqHdrBytes =
        insR[1].drop (bwenDsRedHdrBytes + T * bwenDsShardHdrBytes)) :
    let tolRat := f64ValRat (rwsRed.getD 0 0#64)
    let betaOff := 3 + 8 * T
    let β : RVec P.p := fun j => f64ValRat (((rwsRed.drop betaOff).take P.p).getD j.val 0#64)
    (∃ sβ : Fin P.effNg → Rat, P.BoxFeas β ∧ P.NormBounds β sβ ∧
      ∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat), P.BoxFeas β' → P.NormBounds β' s' →
        P.unifiedObj β sβ - P.unifiedObj β' s' ≤ tolRat) ∧
    (∀ (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (_hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0),
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      ∃ θ : RVec P.n, B.BoxFeas β ∧
        (∀ β' : RVec P.p, B.BoxFeas β' → B.obj β - B.obj β' ≤ tolRat) ∧
        (∀ βstar : RVec P.p, B.BoxFeas βstar → (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) →
          normSq (vecSub (B.res βstar) θ) ≤ 2 * tolRat)) := by
  have hpostR := NativeProc.post_of_returns hRed
  obtain ⟨_, wbRed', _, _, hRedWit⟩ := hpostR.2 hrcR hiR
  have hWorkEx : ∀ t : Fin T, ∃ (outBsW wbW' : List UInt8),
      (obsW t).outs = #[outBsW] ∧ outBsW = wbW'.take outLenW ∧
      BwenDsWorkerWitness insR[0] ((insW t)[1]'(hiW t)) wbW' := fun t => by
    have hp := (NativeProc.post_of_returns (hWork t)).2 (hrcW t) (hiW t)
    obtain ⟨outBsW, wbW', h1, h2, h3⟩ := hp
    rw [hSameProb t] at h3
    exact ⟨outBsW, wbW', h1, h2, h3⟩
  let wbW' : Fin T → List UInt8 := fun t => Classical.choose (Classical.choose_spec (hWorkEx t))
  have hWbSpec : ∀ t : Fin T,
      (wbW' t).take bwenDsShardHdrBytes =
        (insR[1].drop (bwenDsRedHdrBytes + t.val * bwenDsShardHdrBytes)).take bwenDsShardHdrBytes ∧
      BwenDsWorkerWitness insR[0] ((insW t)[1]'(hiW t)) (wbW' t) := fun t => by
    have h1 := Classical.choose_spec (Classical.choose_spec (hWorkEx t))
    have htake : (wbW' t).take bwenDsShardHdrBytes =
        (Classical.choose (hWorkEx t)).take bwenDsShardHdrBytes := by
      rw [h1.2.1, List.take_take, Nat.min_eq_left houtW64]
    exact ⟨htake.trans (hHdrMatch t _ h1.1), h1.2.2⟩
  obtain ⟨pws', rwsRed', ows, P', hdr, hp', hdecP', hr', _, _, _, _, sβ', _, hGapTol, hw⟩ :=
    compose_workers_and_reduce hRedWit ⟨rwsRed, hrBytes, hTEq⟩
      (fun t => (hWbSpec t).2) (fun t => (hWbSpec t).1) hVecMatch
  have hpEq : pws' = pws := ds512_bytes64_inj (hp'.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdecP'
  subst hdecP'
  have hrEq : rwsRed' = rwsRed := ds512_bytes64_inj (hr'.trans hrBytes.symm)
  subst hrEq
  constructor
  · obtain ⟨sβ, hβ, hsβ, hgap⟩ := hw.unified_opt_gap
    exact ⟨sβ, hβ, hsβ, fun β' s' hβ' hs' => by
      have ⟨h1, h2⟩ := hgap β' s' hβ' hs'; grind⟩
  · intro loVal hiVal hlo hhi hcurv hbwen
    obtain ⟨θ, hβ, hgap, hsph⟩ := hw.tier1_gap_and_sphere loVal hiVal hlo hhi hcurv hbwen
    refine ⟨θ, hβ, fun β' hβ' => ?_, fun βstar hstar hmin => ?_⟩
    · have ⟨h1, h2⟩ := hgap β' hβ'; grind
    · have h1 := hsph βstar hstar hmin; grind

#assert_std3 bwenDualShardAvx512Unit
#assert_std3 bwenDualShardAvx512InterpReal
#assert_std3 bwenDualShardAvx512Worker_callSpec
#assert_std3 bwenDualShardAvx512Reduce_callSpec
#assert_std3 bwenDualShardAvx512Single_callSpec
#assert_std3 bwen_dual_shard_avx512_single_sound
#assert_std3 bwen_dual_shard_avx512_reduce_sound

end LeanQbe.T.Examples.NumOpt
