/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq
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
# `NumOpt.Proc.RashomonUq`: Arch-Free Verified `RUQ1` Rashomon UQ Procedure (`<= std3`)

Packages the closed `24`-function verified `RUQ1` (`EBIC_γ` + Boltzmann simplex weights +
marginal Compound PIPs + global unseen-Rashomon tail-mass bound) checker
`bwenRashomonUqMod` (`18` `iv64.h` + `6` `bwen_rashomon_uq_checker.h`) as an arch-free `QbeUnit`,
`@[interp_realization]`, and `NativeProc` (`bwenRuqProc`):
- `bwenRuqUnit` / `bwenRuqInterpReal`
- `bwenRuqAbi` / `bwenRuqDom` / `bwenRuqPost`
- `bwenRuq_callSpec` / `bwenRuqProc` (`bwen_ruq_check_bytes`)
- Master arch-free soundness theorems (`<= std3`, universe-polymorphic over EVERY
  `[OrderedExpLogField R]`):
  1. **`bwen_ruq_proc_certified_R`**: Standalone decoded `(P, C, O)` bound to raw bytes with
     exact compound-set deduplication & distinctness, certified `EBIC_γ` winner optimality,
     Boltzmann simplex weight enclosures, marginal Compound PIP enclosures & `∑ pip = E[K]`,
     and universal unseen-Rashomon global tail-mass bound.
  2. **`bwen_ruq_proc_l0c1_tail_mass_R`**: Direct `L0C1` Top-`M` pool dominance bridge into the
     certified global unseen-Rashomon Boltzmann tail-mass bound `Z_unseen / (Z_pool + Z_unseen) ≤
     O.tailHi ≤ 1`.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Src.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.RatBridge
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Verified `QbeUnit` & `@[interp_realization]` -/

/-- Closed verified `24`-function QBE unit for `iv64.h` + `bwen_rashomon_uq_checker.h`. -/
@[expose] public def bwenRuqUnit : QbeUnit :=
  ⟨Src.Spectral.RashomonUq.bwenRashomonUqMod, bwenRuqEnv, bwenRuqModule_ok⟩

/-- Certified interpreter realization of `bwenRuqUnit`. -/
@[expose, interp_realization] public def bwenRuqInterpReal :
    InterpRealization bwenRuqUnit :=
  InterpRealization.ofUnit bwenRuqUnit rfl

/-! ## 2. ABI, Arena Domain, & Byte-Level Postcondition -/

/-- 6-argument ABI for `bwen_ruq_check_bytes(pool_buf, plen, cert_buf, clen, work, wlen)`. -/
@[expose] public def bwenRuqAbi (workLen outLen : Nat) : NativeAbi :=
  NativeAbi.buf2Out workLen outLen

@[expose] public def bwenRuqDom (workLen outLen : Nat) : NativeDom :=
  nativeArenaDom (bwenRuqAbi workLen outLen) maxNativeArenaBytes

/-- Byte-level postcondition for `bwen_ruq_check_bytes`. -/
@[expose] public def bwenRuqPost (outLen : Nat) : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ∃ (outBs wb' : List UInt8),
    obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
    (obs.rc = 1#64 → (h : 1 < ins.size) → BwenRuqCheckBytesWitness ins[0] ins[1] wb')

/-! ## 3. Arch-Free `QbeCallSpec` & `NativeProc` Packaging -/

private theorem bwen_ruq_check_bytes_mem :
    Src.Spectral.RashomonUq.bwen_ruq_check_bytes ∈ bwenRuqUnit.mod.fns := by
  change Src.Spectral.RashomonUq.bwen_ruq_check_bytes ∈
    Src.Spectral.RashomonUq.bwenRashomonUqMod.fns
  rw [bwenRuqFns_eq]
  simp [ruqFns]

private theorem sep_rearr5_ruq (A B C D E : Mem 64 → Prop) :
    (A ⋆ B ⋆ (C ⋆ D) ⋆ E) = (C ⋆ (D ⋆ A ⋆ B ⋆ E)) := by
  simp only [sep_assoc]
  rw [sep_comm_l B C, sep_comm_l A C, sep_comm_l B D, sep_comm_l A D]

private theorem bwenRuqEnv_wp_check_bytes :
    ∀ xs m Q X, bwenRuqCheckBytesSpec xs m Q X →
      Func.wp bwenRuqEnv Src.Spectral.RashomonUq.bwen_ruq_check_bytes_body xs m Q X := by
  have hmem := bwen_ruq_check_bytes_mem
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenRuqModule_ok.fnsOk pre
    Src.Spectral.RashomonUq.bwen_ruq_check_bytes post hsp).2.2
  exact fun xs m Q X hs => hfn xs m Q X (bwenRuqEnv_has_check_bytes xs m Q X hs)

/-- Arch-free `QbeCallSpec` for `bwen_ruq_check_bytes` (`<= std3`). -/
public theorem bwenRuq_callSpec (workLen outLen : Nat) (hout : outLen ≤ workLen) :
    QbeCallSpec bwenRuqUnit "bwen_ruq_check_bytes"
      (bwenRuqAbi workLen outLen) (bwenRuqDom workLen outLen) (bwenRuqPost outLen) := by
  refine QbeCallSpec.ofBuf2Out
    (body := Src.Spectral.RashomonUq.bwen_ruq_check_bytes_body) hout
    bwen_ruq_check_bytes_mem (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  exact bwenRuqEnv_wp_check_bytes _ _ _ _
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
            rw [hsp, sep_rearr5_ruq] at hmOut
            exact hmOut,
          ⟨h01, wb'.take outLen, wb', rfl, rfl, fun hrc _ => hok hrc⟩⟩⟩

/-- Packaged `NativeProc` for `bwen_ruq_check_bytes`. -/
@[expose] public def bwenRuqProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenRuqUnit
  fn := "bwen_ruq_check_bytes"
  abi := bwenRuqAbi workLen outLen
  dom := bwenRuqDom workLen outLen
  post := bwenRuqPost outLen
  spec := bwenRuq_callSpec workLen outLen hout

/-! ## 4. Master Arch-Free Soundness Theorems (`<= std3`, Universal `[OrderedExpLogField R]`) -/

/-- **Master Theorem 1 — Arch-Free Verified `RUQ1` (`EBIC_γ`, Boltzmann Simplex, Compound PIPs,
& Global Unseen-Rashomon Tail Mass over EVERY `[OrderedExpLogField R]`, `<= std3`):**
Given any certified return (`obs.rc = 1#64`) of `bwenRuqProc`, produces standalone decoded
`(P, C, O)` bound directly to raw bytes (`ins[0]`, `ins[1]`, `outBs`/`wb'`) with all `f64`
values finite, and establishes all 5 mathematical guarantees over EVERY `[OrderedExpLogField R]`. -/
public theorem bwen_ruq_proc_certified_R (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    (hpost : (bwenRuqProc workLen outLen hout).post ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs wb' : List UInt8) (pws cws ows : List (BitVec 64))
      (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C),
      obs.outs = #[outBs] ∧
      outBs = wb'.take outLen ∧
      bytes64 pws = ins[0] ∧
      decodeRuqPoolWords pws = some P ∧
      bytes64 cws = ins[1] ∧
      decodeRuqCertWords P cws = some C ∧
      ruqWorkBytesSize C.mDedup P.nComps ≤ wb'.length ∧
      bytes64 ows = wb'.take ((ruqOutHdrWords + 4 * C.mDedup + 2 * P.nComps) * 8) ∧
      ((ruqOutHdrWords + 4 * C.mDedup + 2 * P.nComps) * 8 ≤ outLen →
        bytes64 ows = outBs.take ((ruqOutHdrWords + 4 * C.mDedup + 2 * P.nComps) * 8)) ∧
      decodeRuqOutWords P C ows = some O ∧
      ∀ {R : Type u} [OrderedExpLogField R],
        -- 1. Exact compound-set deduplication, distinctness, & min-RSS representative:
        ((∀ a : Fin P.nPool, ∃ m : Fin C.mDedup,
            csetOf P.nComps P.compId (P.supp a) = C.cset m ∧ C.rss m ≤ P.rss a) ∧
         (∀ m : Fin C.mDedup, ∃ a : Fin P.nPool,
            csetOf P.nComps P.compId (P.supp a) = C.cset m ∧ C.rss m = P.rss a) ∧
         (∀ m1 m2 : Fin C.mDedup, m1 ≠ m2 → C.cset m1 ≠ C.cset m2)) ∧
        -- 2. Certified EBIC_γ optimality within tie_tol:
        (∀ m : Fin C.mDedup,
          ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma
            (C.rss C.bestIdx) (C.cset C.bestIdx).length ≤
          ebicR (R := R) P.nRaw P.nEff P.nComps P.gamma (C.rss m) (C.cset m).length +
            ArchimedeanField.ofRat C.tieTol) ∧
        -- 3. Exact Boltzmann simplex weights enclosed in [w_lo, w_hi] ⊆ [0, 1]:
        (let w := boltzmannWeightsR (R := R) P C
         finSumR w = ArchimedeanField.ofRat 1 ∧
         ∀ m : Fin C.mDedup,
           0 ≤ w m ∧ ArchimedeanField.ofRat (O.wLo m) ≤ w m ∧
           w m ≤ ArchimedeanField.ofRat (O.wHi m) ∧ w m ≤ ArchimedeanField.ofRat 1) ∧
        -- 4. Exact marginal Compound PIPs enclosed in [pip_lo, pip_hi] ⊆ [0, 1] & exact E[K]:
        (let pip := compoundPipR (R := R) P C
         (∀ c : Fin P.nComps,
           0 ≤ pip c ∧ ArchimedeanField.ofRat (O.pipLo c) ≤ pip c ∧
           pip c ≤ ArchimedeanField.ofRat (O.pipHi c) ∧ pip c ≤ ArchimedeanField.ofRat 1) ∧
         finSumR pip = finSumR (fun m : Fin C.mDedup =>
           boltzmannWeightsR P C m * ArchimedeanField.ofRat ((C.cset m).length : Rat))) ∧
        -- 5. Global unseen-Rashomon tail-mass bound whenever TAIL_BOUND flag is enabled:
        ((P.flags &&& 1#64) != 0#64 →
          ∀ {nU : Nat} (uRss : Fin nU → Rat) (uCard : Fin nU → Nat),
            (∀ u : Fin nU, P.kMinUnseen ≤ uCard u ∧ uCard u ≤ P.kCap) →
            (∀ u : Fin nU, P.unseenRssLo ≤ uRss u) →
            (∀ k : Nat, P.kMinUnseen ≤ k → k ≤ P.kCap →
              ((List.finRange nU).filter (fun u => uCard u == k)).length ≤
                Spec.Spectral.RashomonUq.natChoose P.nComps k) →
            let zPool : R := boltzmannZR (R := R) P C (0 : R)
            let zUnseen : R := finSumR fun u : Fin nU =>
              OrderedExpLogField.expR
                (-(ArchimedeanField.ofRat (1 / 2) *
                  ebicR P.nRaw P.nEff P.nComps P.gamma (uRss u) (uCard u)))
            0 ≤ zUnseen / (zPool + zUnseen) ∧
            zUnseen / (zPool + zUnseen) ≤ ArchimedeanField.ofRat O.tailHi ∧
            ArchimedeanField.ofRat (R := R) O.tailHi ≤ ArchimedeanField.ofRat 1) := by
  obtain ⟨_, outBs, wb', houts, houtEq, hwitFn⟩ := hpost
  obtain ⟨pws, cws, ows, P, C, O, hpB, hdecP, hcB, hdecC, hfit, hoB, hdecO, hRat⟩ := hwitFn hrc hi
  have hWit : RuqCheckWitness.{u} P C O := ruqRatCert_to_witness.{u} hRat
  refine ⟨outBs, wb', pws, cws, ows, P, C, O, houts, houtEq, hpB, hdecP, hcB, hdecC, hfit, hoB,
    fun hle => by rw [hoB, houtEq, List.take_take, Nat.min_eq_left hle], hdecO, ?_⟩
  intro R _
  obtain ⟨h1, h2, h3, h4⟩ := bwen_ruq_certified_R (R := R) P C O hWit
  exact ⟨h1, h2, h3, h4, fun hfl {_} uRss uCard hr hrf hcnt =>
    rashomon_global_tail_mass_bound_R (R := R) P C O hWit hfl uRss uCard hr hrf hcnt⟩

/-- **Master Theorem 2 — Arch-Free `L0C1` Top-`M` Pool Dominance → Global Unseen-Rashomon
Boltzmann Tail Mass (`<= std3`, Universal `[OrderedExpLogField R]`):**
Links Stage-2 `L0C1`'s certified pool dominance floor (`pLast - uObj u ≤ tol`, with
`P.unseenRssLo ≤ 2 * (pLast - tol)`) directly to the total omitted Boltzmann probability mass
`Z_unseen / (Z_pool + Z_unseen) ≤ O.tailHi ≤ 1`! -/
public theorem bwen_ruq_proc_l0c1_tail_mass_R (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    (hpost : (bwenRuqProc workLen outLen hout).post ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs wb' : List UInt8) (pws cws ows : List (BitVec 64))
      (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C),
      obs.outs = #[outBs] ∧
      outBs = wb'.take outLen ∧
      bytes64 pws = ins[0] ∧ decodeRuqPoolWords pws = some P ∧
      bytes64 cws = ins[1] ∧ decodeRuqCertWords P cws = some C ∧
      bytes64 ows = wb'.take ((ruqOutHdrWords + 4 * C.mDedup + 2 * P.nComps) * 8) ∧
      decodeRuqOutWords P C ows = some O ∧
      ∀ {R : Type u} [OrderedExpLogField R],
        (P.flags &&& 1#64) != 0#64 →
        ∀ {pLast tol : Rat}, P.unseenRssLo ≤ 2 * (pLast - tol) →
        ∀ {nU : Nat} (uObj : Fin nU → Rat) (uCard : Fin nU → Nat),
          (∀ u : Fin nU, P.kMinUnseen ≤ uCard u ∧ uCard u ≤ P.kCap) →
          (∀ u : Fin nU, pLast - uObj u ≤ tol) →
          (∀ k : Nat, P.kMinUnseen ≤ k → k ≤ P.kCap →
            ((List.finRange nU).filter (fun u => uCard u == k)).length ≤
              Spec.Spectral.RashomonUq.natChoose P.nComps k) →
          let zPool : R := boltzmannZR (R := R) P C (0 : R)
          let zUnseen : R := finSumR fun u : Fin nU =>
            OrderedExpLogField.expR
              (-(ArchimedeanField.ofRat (1 / 2) *
                ebicR P.nRaw P.nEff P.nComps P.gamma (2 * uObj u) (uCard u)))
          0 ≤ zUnseen / (zPool + zUnseen) ∧
          zUnseen / (zPool + zUnseen) ≤ ArchimedeanField.ofRat O.tailHi ∧
          ArchimedeanField.ofRat (R := R) O.tailHi ≤ ArchimedeanField.ofRat 1 := by
  obtain ⟨_, outBs, wb', houts, houtEq, hwitFn⟩ := hpost
  obtain ⟨pws, cws, ows, P, C, O, hpB, hdecP, hcB, hdecC, _, hoB, hdecO, hRat⟩ := hwitFn hrc hi
  have hWit : RuqCheckWitness.{u} P C O := ruqRatCert_to_witness.{u} hRat
  exact ⟨outBs, wb', pws, cws, ows, P, C, O, houts, houtEq, hpB, hdecP, hcB, hdecC, hoB, hdecO,
    fun {R} _ hfl {_ _} hFloor {_} uObj uCard hr hdom hcnt =>
      rashomon_l0c1_pool_tail_mass_bound_R (R := R) P C O hWit hfl hFloor uObj uCard hr hdom hcnt⟩

#assert_std3 bwenRuq_callSpec
#assert_std3 bwen_ruq_proc_certified_R
#assert_std3 bwen_ruq_proc_l0c1_tail_mass_R

end LeanQbe.T.Examples.NumOpt
