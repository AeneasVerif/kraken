/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ArchimedeanLift
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Init.Data.Rat.Lemmas
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proc.PwqChecker`: Verified Generalized Piecewise-Quadratic `PWC1` Proof-Tree Checker

Packages the closed 36-function verified generalized piecewise-quadratic `PWC1` proof-tree checker
(`bwen_pwq_l0_checker.h`: 18 `iv64.h` primitives + 18 `PWC1` checker functions supporting
asymmetric expectile, rail-clipped Tobit, and Huber-capped quadratic losses with `EXACT_K`,
`COMP_DISTINCT`, `MIN_EFFECT`, Top-`M` Rashomon pools, safe screening, and strict-root
nonnegative `PWQ_OBBT`) as an arch-free `QbeUnit`, `@[interp_realization]`, and `NativeProc`:
- `bwenPwqL0CheckerUnit` / `bwenPwqL0CheckerInterpReal`
- `bwenPwqL0Checker_callSpec` / `bwenPwqL0CheckerProc` (`bwen_pwq_l0_check_bytes`)
- Master arch-free soundness theorems (`<= std3`, ALL wire bindings preserved directly on `outBs`):
  1. **`pwq_l0_checker_rashomon_sound`**: Full Best-`M` Rashomon global optimality + per-support
     optimality + completeness (covering `EXACT_K`, `COMP_DISTINCT`, `MIN_EFFECT`, `OBBT`, and
     specializing directly via `Spec.pwq_topm_rashomon_sound`).
  2. **`pwq_l0_checker_global_opt_sound`**: Global `tol`-optimality (`M = 1`) for BOTH
     `‖β‖₀ ≤ K` and `‖β‖₀ = K`, including `lam0 = 0` pure BSS and `PWQ_OBBT`.
  3. **`pwq_l0_checker_min_effect_rashomon_sound`**: Min-effect `|β_j| ≥ δ_min` non-degeneracy +
     pairwise separation `‖β_a - β_b‖_∞ ≥ δ_min` + Rashomon global optimality (specializing
     directly via `Spec.pwq_topm_min_effect_rashomon_sound`).
  4. **`PwqCheckerArchPost` / `pwq_l0_checker_rashomon_archimedean_of_post` /
     `pwq_l0_checker_global_opt_archimedean_of_post`**: Universal `ℚ^p → R^p` Best-`M` Rashomon
     and `M = 1` global optimality over EVERY `[ArchimedeanField R]` directly on `PwqProbData`
     (arbitrary `Option Rat` boxes including `[0, +∞)^p`, ZERO `hlo`/`hhi`/`hcurv` restrictions).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ArchimedeanLift
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Verified `QbeUnit` & `@[interp_realization]` -/

/-- Closed verified 36-function QBE unit for `iv64.h` + `bwen_pwq_l0_checker.h`. -/
@[expose] public def bwenPwqL0CheckerUnit : QbeUnit :=
  ⟨Src.L0.PwqChecker.bwenPwqL0CheckerMod, bwenPwqL0CheckerEnv, bwenPwqL0CheckerModule_ok⟩

/-- Certified interpreter realization of `bwenPwqL0CheckerUnit`. -/
@[expose, interp_realization] public def bwenPwqL0CheckerInterpReal :
    InterpRealization bwenPwqL0CheckerUnit :=
  InterpRealization.ofUnit bwenPwqL0CheckerUnit rfl

/-! ## 2. ABI, Arena Domain, & Byte-Level Postcondition -/

/-- 6-argument ABI for `bwen_pwq_l0_check_bytes(prob_buf, plen, cert_buf, clen, work, wlen)`. -/
@[expose] public def bwenPwqL0CheckerAbi (workLen outLen : Nat) : NativeAbi :=
  NativeAbi.buf2Out workLen outLen

@[expose] public def bwenPwqL0CheckerDom (workLen outLen : Nat) : NativeDom :=
  nativeArenaDom (bwenPwqL0CheckerAbi workLen outLen) maxNativeArenaBytes

/-- Byte-level postcondition for `bwen_pwq_l0_check_bytes`. -/
@[expose] public def bwenPwqL0CheckerPost (outLen : Nat) : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ∃ (outBs wb' : List UInt8),
    obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
    (obs.rc = 1#64 → (h : 1 < ins.size) → BwenPwqL0CheckerBytesWitness ins[0] ins[1] wb')

/-! ## 3. Arch-Free `QbeCallSpec` & `NativeProc` Packaging -/

private theorem bwen_pwq_l0_check_bytes_mem :
    Src.L0.PwqChecker.bwen_pwq_l0_check_bytes ∈ bwenPwqL0CheckerUnit.mod.fns := by
  change Src.L0.PwqChecker.bwen_pwq_l0_check_bytes ∈ Src.L0.PwqChecker.bwenPwqL0CheckerMod.fns
  rw [bwenPwqL0CheckerFns_eq]
  simp [pwqCheckerFns]

private theorem sep_rearr5_pwq (A B C D E : Mem 64 → Prop) :
    (A ⋆ B ⋆ (C ⋆ D) ⋆ E) = (C ⋆ (D ⋆ A ⋆ B ⋆ E)) := by
  simp only [sep_assoc]
  rw [sep_comm_l B C, sep_comm_l A C, sep_comm_l B D, sep_comm_l A D]

private theorem maxArena_lt_2_60 : maxNativeArenaBytes < 2 ^ 60 := by decide

private theorem maxArena_lt_2_64 : maxNativeArenaBytes < 2 ^ 64 := by decide

private theorem bwenPwqL0CheckerEnv_wp_check_bytes :
    ∀ xs m Q X, bwenPwqL0CheckBytesSpec xs m Q X →
      Func.wp bwenPwqL0CheckerEnv Src.L0.PwqChecker.bwen_pwq_l0_check_bytes_body xs m Q X := by
  have hmem := bwen_pwq_l0_check_bytes_mem
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenPwqL0CheckerModule_ok.fnsOk pre
    Src.L0.PwqChecker.bwen_pwq_l0_check_bytes post hsp).2.2
  exact fun xs m Q X hs => hfn xs m Q X (bwenPwqL0CheckerEnv_has_check_bytes xs m Q X hs)

/-- Arch-free `QbeCallSpec` for `bwen_pwq_l0_check_bytes`. -/
public theorem bwenPwqL0Checker_callSpec (workLen outLen : Nat) (hout : outLen ≤ workLen) :
    QbeCallSpec bwenPwqL0CheckerUnit "bwen_pwq_l0_check_bytes"
      (bwenPwqL0CheckerAbi workLen outLen) (bwenPwqL0CheckerDom workLen outLen)
      (bwenPwqL0CheckerPost outLen) := by
  refine QbeCallSpec.ofBuf2Out
    (body := Src.L0.PwqChecker.bwen_pwq_l0_check_bytes_body) hout
    bwen_pwq_l0_check_bytes_mem (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hw hm
  have h0_60 : ins[0].length < 2 ^ 60 := Nat.lt_of_le_of_lt h0 maxArena_lt_2_60
  have h1_60 : ins[1].length < 2 ^ 60 := Nat.lt_of_le_of_lt h1 maxArena_lt_2_60
  have hw_60 : workLen < 2 ^ 60 := Nat.lt_of_le_of_lt hw maxArena_lt_2_60
  have h0_64 : ins[0].length < 2 ^ 64 := Nat.lt_of_le_of_lt h0 maxArena_lt_2_64
  have h1_64 : ins[1].length < 2 ^ 64 := Nat.lt_of_le_of_lt h1 maxArena_lt_2_64
  have hw_64 : workLen < 2 ^ 64 := Nat.lt_of_le_of_lt hw maxArena_lt_2_64
  exact bwenPwqL0CheckerEnv_wp_check_bytes _ _ _ _
    ⟨ins[0], ins[1], List.replicate workLen 0, R, hm,
      toNat_ofNat_lt64 h0_64, toNat_ofNat_lt64 h1_64,
      by rw [List.length_replicate]; exact toNat_ofNat_lt64 hw_64,
      h0_60, h1_60, by rw [List.length_replicate]; exact hw_60,
      fun rc wb' m' hwbL h01 hmOut hok =>
        ⟨wb'.take outLen,
          bytes (ps + BitVec.ofNat 64 outLen) (wb'.drop outLen) ⋆
            bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ R,
          by rw [List.length_take, hwbL, List.length_replicate]; exact Nat.min_eq_left hout,
          by
            have hlenW : wb'.length = workLen := by rwa [List.length_replicate] at hwbL
            have hsumLen : (wb'.take outLen).length + (wb'.drop outLen).length ≤ 2 ^ 64 := by
              rw [← List.length_append, List.take_append_drop, hlenW]
              exact Nat.le_of_lt hw_64
            have hsp := eq_append_At ps (wb'.take outLen) (wb'.drop outLen) hsumLen
            rw [List.take_append_drop, List.length_take_of_le (hlenW ▸ hout)] at hsp
            dsimp only [bytes] at hmOut ⊢
            rw [hsp, sep_rearr5_pwq] at hmOut
            exact hmOut,
          ⟨h01, wb'.take outLen, wb', rfl, rfl, fun hrc _ => hok hrc⟩⟩⟩

/-- Packaged `NativeProc` for `bwen_pwq_l0_check_bytes`. -/
@[expose] public def bwenPwqL0CheckerProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen) : NativeProc where
  unit := bwenPwqL0CheckerUnit
  fn := "bwen_pwq_l0_check_bytes"
  abi := bwenPwqL0CheckerAbi workLen outLen
  dom := bwenPwqL0CheckerDom workLen outLen
  post := bwenPwqL0CheckerPost outLen
  spec := bwenPwqL0Checker_callSpec workLen outLen hout

/-! ## 4. Empty-Stack Pool Extraction & Master End-to-End Soundness Theorems (`<= std3`) -/

private theorem bytes64_inj_pwq {xs ys : List (BitVec 64)} (h : bytes64 xs = bytes64 ys) :
    xs = ys :=
  bytesOf64_inj ((bytesOf_i64_eq_bytes64 xs).trans (h.trans (bytesOf_i64_eq_bytes64 ys).symm))

private theorem take_prefix_of_take_pwq {α : Type} (xs : List α) {k n : Nat} (h : k ≤ n) :
    (xs.take n).take k = xs.take k := by
  rw [List.take_take, Nat.min_eq_left h]

private theorem drop_take_of_take_pwq {α : Type} (xs : List α) {d k n : Nat} (h : d + k ≤ n) :
    ((xs.take n).drop d).take k = (xs.drop d).take k := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (Nat.le_sub_of_add_le' h)]

private theorem pwq_fin_pigeonhole {M k : Nat} (hlt : k < M) (g : Fin M → Fin k) :
    ∃ i j : Fin M, i ≠ j ∧ g i = g j := by
  induction k generalizing M with
  | zero => exact Fin.elim0 (g ⟨0, hlt⟩)
  | succ k ih =>
    by_cases hex : ∃ i : Fin M, (g i).val = k
    · rcases hex with ⟨i0, hi0⟩
      by_cases hex2 : ∃ j : Fin M, j ≠ i0 ∧ (g j).val = k
      · rcases hex2 with ⟨j0, hjne, hj0⟩
        exact ⟨i0, j0, fun h => hjne h.symm, Fin.ext (hi0.trans hj0.symm)⟩
      · have hMpos : 1 ≤ M := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
        have hM2 : k < M - 1 := Nat.lt_of_succ_lt_succ ((Nat.sub_add_cancel hMpos).symm ▸ hlt)
        let skip : Fin (M - 1) → Fin M := fun t =>
          if ht : t.val < i0.val then ⟨t.val, Nat.lt_trans ht i0.isLt⟩
          else ⟨t.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ t.isLt)
            (Nat.le_of_eq (Nat.sub_add_cancel hMpos))⟩
        have hskip_ne : ∀ t : Fin (M - 1), skip t ≠ i0 := fun t heq => by
          dsimp only [skip] at heq; by_cases ht : t.val < i0.val
          · simp only [ht, ↓reduceDIte] at heq
            exact Nat.ne_of_lt ht (by simpa using congrArg Fin.val heq)
          · simp only [ht, ↓reduceDIte] at heq
            have hv : t.val + 1 = i0.val := by simpa using congrArg Fin.val heq
            exact Nat.not_lt.mpr (Nat.le_of_not_lt ht) (hv ▸ Nat.lt_succ_self t.val)
        have hskip_inj : ∀ t₁ t₂ : Fin (M - 1), skip t₁ = skip t₂ → t₁ = t₂ := fun t₁ t₂ heq => by
          dsimp only [skip] at heq
          by_cases h1 : t₁.val < i0.val <;> by_cases h2 : t₂.val < i0.val <;>
            simp only [h1, h2, ↓reduceDIte] at heq
          · exact Fin.ext (by simpa using congrArg Fin.val heq)
          · have hv : t₁.val = t₂.val + 1 := by simpa using congrArg Fin.val heq
            rw [hv] at h1; exact False.elim (h2 (Nat.lt_of_succ_lt h1))
          · have hv : t₁.val + 1 = t₂.val := by simpa using congrArg Fin.val heq
            rw [← hv] at h2; exact False.elim (h1 (Nat.lt_of_succ_lt h2))
          · exact Fin.ext (Nat.succ.inj (by simpa using congrArg Fin.val heq))
        let g' : Fin (M - 1) → Fin k := fun t =>
          ⟨(g (skip t)).val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (g (skip t)).isLt)
            (fun h => hex2 ⟨skip t, hskip_ne t, h⟩)⟩
        rcases ih hM2 g' with ⟨t₁, t₂, htne, hgeq⟩
        have hv := congrArg Fin.val hgeq
        exact ⟨skip t₁, skip t₂, fun h => htne (hskip_inj t₁ t₂ h), Fin.ext hv⟩
    · let g' : Fin M → Fin k := fun i =>
        ⟨(g i).val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (g i).isLt) (fun h => hex ⟨i, h⟩)⟩
      rcases ih (Nat.lt_trans (Nat.lt_succ_self k) hlt) g' with ⟨i, j, hij, hgeq⟩
      have hv := congrArg Fin.val hgeq
      exact ⟨i, j, hij, Fin.ext hv⟩

private theorem pwq_sub_le_trans {a b c t : Rat} (hab : a ≤ b) (h : b - c ≤ t) : a - c ≤ t := by
  refine Rat.le_trans ?_ h
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact Rat.add_le_add_right.mpr hab

private theorem pwq_empty_to_rashomon_opt {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} {flags : BitVec 64} {K M : Nat} {dmin tol : Rat}
    {compId : Fin P.p → Nat} {pool : TopMPool P.p}
    (hinv : PwqPoolInv P ch lam0 flags K dmin compId M pool tol []) :
    PwqPoolValid P ch lam0 flags K dmin compId M pool ∧
    (∀ β : RVec P.p, PwqFeas P flags K dmin compId β →
      (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
      pool.len = M ∧ 0 < M ∧
        pool.pHi (M - 1) - pwqL0Obj P ch lam0 β ≤ tol ∧
        pwqL0Obj P ch lam0 (pool.beta (M - 1)) - pwqL0Obj P ch lam0 β ≤ tol) ∧
    (∀ a : Nat, a < pool.len → ∀ β : RVec P.p, PwqFeas P flags K dmin compId β →
      suppEq β (pool.beta a) →
      pool.pHi a - pwqL0Obj P ch lam0 β ≤ tol ∧
        pwqL0Obj P ch lam0 (pool.beta a) - pwqL0Obj P ch lam0 β ≤ tol) ∧
    (∀ f : Fin M → RVec P.p,
      (∀ i : Fin M, PwqFeas P flags K dmin compId (f i)) →
      (∀ i j : Fin M, i ≠ j → ¬ suppEq (f i) (f j)) →
      pool.len = M) := by
  refine ⟨hinv.1, ?_, ?_, ?_⟩
  · intro β hβ hnot
    rcases hinv.2.2 β hβ with ⟨a, ha, hs, _⟩ | ⟨_, hm, _⟩ | ⟨hfull, hMpos, hcut⟩
    · exact False.elim (hnot a ha hs)
    · cases hm
    · have hobj := (hinv.1.2.1 (M - 1) (by rw [hfull]; exact Nat.sub_lt hMpos Nat.zero_lt_one)).2
      exact ⟨hfull, hMpos, hcut, pwq_sub_le_trans hobj hcut⟩
  · intro a ha β hβ hsupp
    have hobj := (hinv.1.2.1 a ha).2
    rcases hinv.2.2 β hβ with ⟨b, hb, hsb, hgap⟩ | ⟨_, hm, _⟩ | ⟨hfull, hMpos, hcut⟩
    · have hab : a = b := Classical.byContradiction fun hne =>
        hinv.1.2.2.1 a b ha hb hne (suppEq_trans (suppEq_symm hsupp) hsb)
      subst hab; exact ⟨hgap, pwq_sub_le_trans hobj hgap⟩
    · cases hm
    · have haM : a ≤ M - 1 := Nat.le_sub_one_of_lt (hfull ▸ ha)
      have hMlt : M - 1 < pool.len := by rw [hfull]; exact Nat.sub_lt hMpos Nat.zero_lt_one
      have hsort := hinv.1.2.2.2 a (M - 1) haM hMlt
      have h1 := pwq_sub_le_trans hsort hcut
      exact ⟨h1, pwq_sub_le_trans hobj h1⟩
  · intro f hf hdist
    by_cases heq : pool.len = M
    · exact heq
    · exfalso
      have hlt : pool.len < M := Nat.lt_of_le_of_ne hinv.1.1 heq
      have hmap : ∀ i : Fin M, ∃ a : Fin pool.len, suppEq (f i) (pool.beta a.val) := fun i => by
        rcases hinv.2.2 (f i) (hf i) with ⟨a, ha, hs, _⟩ | ⟨_, hm, _⟩ | ⟨hfull, _, _⟩
        · exact ⟨⟨a, ha⟩, hs⟩
        · cases hm
        · exact absurd hfull heq
      let g : Fin M → Fin pool.len := fun i => Classical.choose (hmap i)
      have hg : ∀ i : Fin M, suppEq (f i) (pool.beta (g i).val) :=
        fun i => Classical.choose_spec (hmap i)
      rcases pwq_fin_pigeonhole hlt g with ⟨i, j, hij, hgeq⟩
      have hfi := hg i; rw [hgeq] at hfi
      exact hdist i j hij (suppEq_trans hfi (suppEq_symm (hg j)))

/-- **Master Theorem 1 — Verified `PWC1` Proof-Tree Best-`M` Rashomon Global Optimality &
Completeness (`<= std3`):** -/
public theorem pwq_l0_checker_rashomon_sound (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {D : PwqProbData} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodePwqProbWords pws = some D)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = pwq1PoolM (cws.getD 3 0#64))
    (houtFit : pwq1OutHdrBytes + 8 * poolM + 8 * (poolM * D.prob.p) ≤ outLen)
    (hret : (bwenPwqL0CheckerProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64)
      (poolLen maxD : Nat),
      let P := D.prob
      let ch := D.ch
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take pwq1OutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop pwq1OutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (pwq1OutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      cws.length ≥ pwc1HdrWords ∧
      cws.getD 0 0#64 = pwc1Magic ∧ cws.getD 1 0#64 = pwq1Version ∧
      cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
      cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
      cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      (flagsBit &&& 0xFFFFFFFF000000F0#64) = 0#64 ∧
      poolM = pwq1PoolM flagsBit ∧ 1 ≤ poolM ∧ poolM ≤ pwq1MaxM ∧
      maxD = pwq1MaxDepth flagsBit ∧ 1 ≤ maxD ∧ maxD ≤ P.p + 2 ∧ kBit.toNat ≤ P.p ∧
      (if pwq1HasMinEff flagsBit then f64IsFinite dminBit = true ∧ 0 < f64ValRat dminBit
       else dminBit = 0#64) ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
      f64IsFinite (ows.getD 1 0#64) = true ∧
      f64IsFinite (ows.getD 2 0#64) = true ∧
      f64IsFinite (ows.getD 3 0#64) = true ∧
      ows.getD 4 0#64 = pwq1ErrOk ∧ 0 < (ows.getD 5 0#64).toNat ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
      ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (pwc1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if pwq1HasCompDist flagsBit then (cws.getD (pwc1HdrWords + P.p + j.val) 0#64).toNat else 0
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      PwqValidProb P ch lam0 flagsBit nCompsBit.toNat compId ∧
      (∀ j : Fin P.p, f64IsFinite (cws.getD (pwc1HdrWords + j.val) 0#64) = true) ∧
      PwqPoolValid P ch lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId poolM pool ∧
      (∀ β : RVec P.p, PwqFeas P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
        (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
        pool.len = poolM ∧ 0 < poolM ∧
          pool.pHi (poolM - 1) - pwqL0Obj P ch lam0 β ≤ f64ValRat tolBit ∧
          pwqL0Obj P ch lam0 (pool.beta (poolM - 1)) - pwqL0Obj P ch lam0 β ≤ f64ValRat tolBit) ∧
      (∀ a : Nat, a < pool.len →
        ∀ β : RVec P.p, PwqFeas P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
          suppEq β (pool.beta a) →
          pool.pHi a - pwqL0Obj P ch lam0 β ≤ f64ValRat tolBit ∧
            pwqL0Obj P ch lam0 (pool.beta a) - pwqL0Obj P ch lam0 β ≤ f64ValRat tolBit) ∧
      (∀ f : Fin poolM → RVec P.p,
        (∀ i : Fin poolM, PwqFeas P flagsBit kBit.toNat (f64ValRat dminBit) compId (f i)) →
        (∀ i j : Fin poolM, i ≠ j → ¬ suppEq (f i) (f j)) →
        pool.len = poolM) ∧
      (pwq1HasCompDist flagsBit = false → pwq1HasMinEff flagsBit = false →
        PwqTopMPoolValid P ch lam0 (pwq1CardMode flagsBit kBit.toNat) poolM pool) := by
  obtain ⟨_, outBs, wb', houts, houtEq, hW⟩ :=
    hret.2 _ (bwenPwqL0Checker_callSpec workLen outLen hout)
  obtain ⟨pws', cws', ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, poolM', maxD, hpB', hcB', hows', hcLen, hMag, hVer, hTolW, hFlagsW, hKW, hDmW, hNcW,
    hNeW, hTolF, hTolNN, ⟨hFMask, _⟩, hM', hM1, hMM, hD', hD1, hDmOk, howL, how0, how1, how2, how3,
    how4, how5, how6, how7, hpl1, hplM, hForD⟩ := hW hrc hi
  have hpwsEq : pws' = pws := bytes64_inj_pwq (hpB'.trans hpBytes.symm)
  have hcwsEq : cws' = cws := bytes64_inj_pwq (hcB'.trans hcBytes.symm)
  subst hpwsEq; subst hcwsEq
  have hMEq : poolM = poolM' := by rw [hpoolM, hFlagsW, ← hM']
  rcases hMEq with rfl
  obtain ⟨hpHiB, hpBetaB, hpHiL, hpBetaL, hkLeP, hdLeP, hPFin, hValid, hLamF, hInv⟩ := hForD D hdecP
  have hr := pwq_empty_to_rashomon_opt hInv
  have hFit1 : pwq1OutHdrBytes ≤ outLen :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) houtFit)
  have hFit2 : pwq1OutHdrBytes + 8 * poolM ≤ outLen :=
    Nat.le_trans (Nat.le_add_right _ _) houtFit
  refine ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, maxD, houts, ?_, ?_, ?_, hcLen, hMag, hVer, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    hTolF, hTolNN, hFMask, hM', hM1, hMM, hD', hD1, hdLeP, hkLeP, hDmOk, howL, how0, how1, how2,
    how3, how4, how5, how6, how7, hpHiL, hpBetaL, hpl1, hplM, hPFin, hValid, hLamF, hr.1, hr.2.1,
    hr.2.2.1, hr.2.2.2, fun hNoComp hNoMin =>
      (Spec.pwq_topm_rashomon_sound (pwqPoolInv_to_spec_topm hNoComp hNoMin hInv)).1⟩
  · rw [houtEq, take_prefix_of_take_pwq wb' hFit1]; exact hows'
  · rw [houtEq, drop_take_of_take_pwq wb' hFit2]; exact hpHiB
  · rw [houtEq, drop_take_of_take_pwq wb' houtFit]; exact hpBetaB

/-- **Master Theorem 2 — Verified `PWC1` Proof-Tree Global Optimality (`M = 1`, `<= std3`):** -/
public theorem pwq_l0_checker_global_opt_sound (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {D : PwqProbData}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodePwqProbWords pws = some D)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM1 : pwq1PoolM (cws.getD 3 0#64) = 1)
    (houtFit : pwq1OutHdrBytes + 8 + 8 * D.prob.p ≤ outLen)
    (hret : (bwenPwqL0CheckerProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64),
      let P := D.prob
      let ch := D.ch
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take pwq1OutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop pwq1OutHdrBytes).take 8 ∧
      bytes64 pBetaWs = (outBs.drop (pwq1OutHdrBytes + 8)).take (8 * P.p) ∧
      cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
      cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
      cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      kBit.toNat ≤ P.p ∧
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (pwc1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if pwq1HasCompDist flagsBit then (cws.getD (pwc1HdrWords + P.p + j.val) 0#64).toNat else 0
      let pool := decodePool P.p pHiWs pBetaWs 1
      PwqValidProb P ch lam0 flagsBit nCompsBit.toNat compId ∧
      PwqFeas P flagsBit kBit.toNat (f64ValRat dminBit) compId (pool.beta 0) ∧
      pwqL0Obj P ch lam0 (pool.beta 0) ≤ pool.pHi 0 ∧
      ∀ γ : RVec P.p, PwqFeas P flagsBit kBit.toNat (f64ValRat dminBit) compId γ →
        pool.pHi 0 - pwqL0Obj P ch lam0 γ ≤ f64ValRat tolBit ∧
        pwqL0Obj P ch lam0 (pool.beta 0) - pwqL0Obj P ch lam0 γ ≤ f64ValRat tolBit := by
  have hout' : pwq1OutHdrBytes + 8 * 1 + 8 * (1 * D.prob.p) ≤ outLen := by simpa using houtFit
  obtain ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, _, houts, hows, hpHi, hpBeta, _, _, _, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    hTolF, hTolNN, _, _, _, _, _, _, _, hkLeP, _, _, _, _, _, _, _, _, _, _, _, _, hpl1, hplM,
    _, hValid, _, hPV, hDom, hPerS, _, _⟩ :=
    pwq_l0_checker_rashomon_sound workLen outLen hout hi hpBytes hdecP
      hcBytes hpoolM1.symm hout' hret hrc
  have hplEq : poolLen = 1 := Nat.le_antisymm hplM hpl1
  subst hplEq
  have h0 := hPV.2.1 0 (by simp [decodePool, TopMPool.len])
  refine ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    houts, hows, by simpa using hpHi, by simpa using hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    hTolF, hTolNN, hkLeP, hValid, h0.1, h0.2, fun γ hγ => ?_⟩
  by_cases hs : suppEq γ (decodePool D.prob.p pHiWs pBetaWs 1 |>.beta 0)
  · exact hPerS 0 (by simp [decodePool, TopMPool.len]) γ hγ hs
  · have hnot : ∀ a < (decodePool D.prob.p pHiWs pBetaWs 1).len,
        ¬ suppEq γ ((decodePool D.prob.p pHiWs pBetaWs 1).beta a) := fun a ha => by
      simp only [decodePool, TopMPool.len, List.length_map, List.length_range] at ha
      have ha0 : a = 0 := Nat.lt_one_iff.mp ha
      subst ha0; exact hs
    have h2 := hDom γ hγ hnot
    exact ⟨h2.2.2.1, h2.2.2.2⟩

/-- **Master Theorem 3 — Verified `PWC1` Proof-Tree Min-Effect Non-Degenerate Rashomon Optimality
(`|β_j| ≥ δ_min`, `‖β_a - β_b‖_∞ ≥ δ_min`, `<= std3`):** -/
public theorem pwq_l0_checker_min_effect_rashomon_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {D : PwqProbData} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodePwqProbWords pws = some D)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = pwq1PoolM (cws.getD 3 0#64))
    (hMinEff : pwq1HasMinEff (cws.getD 3 0#64) = true)
    (houtFit : pwq1OutHdrBytes + 8 * poolM + 8 * (poolM * D.prob.p) ≤ outLen)
    (hret : (bwenPwqL0CheckerProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64) (poolLen : Nat),
      let P := D.prob
      let ch := D.ch
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take pwq1OutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop pwq1OutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (pwq1OutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
      cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
      cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
      f64IsFinite dminBit = true ∧ 0 < f64ValRat dminBit ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (pwc1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if pwq1HasCompDist flagsBit then (cws.getD (pwc1HdrWords + P.p + j.val) 0#64).toNat else 0
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      PwqPoolValid P ch lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId poolM pool ∧
      (∀ a : Nat, a < pool.len → MinEffectFeas (f64ValRat dminBit) (pool.beta a)) ∧
      (∀ a b : Nat, a < pool.len → b < pool.len → a ≠ b →
        ∃ j : Fin P.p, f64ValRat dminBit ≤ (pool.beta a j - pool.beta b j).abs) ∧
      (∀ a : Nat, a < pool.len →
        (supportCount (pool.beta a) : Rat) * f64ValRat dminBit ≤ l1Norm (pool.beta a) ∧
        (supportCount (pool.beta a) : Rat) * ratSq (f64ValRat dminBit) ≤ normSq (pool.beta a)) ∧
      (∀ β : RVec P.p, PwqFeas P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
        (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
        pool.len = poolM ∧ 0 < poolM ∧
          pool.pHi (poolM - 1) - pwqL0Obj P ch lam0 β ≤ f64ValRat tolBit ∧
          pwqL0Obj P ch lam0 (pool.beta (poolM - 1)) - pwqL0Obj P ch lam0 β ≤ f64ValRat tolBit) ∧
      (∀ a : Nat, a < pool.len →
        ∀ β : RVec P.p, PwqFeas P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
          suppEq β (pool.beta a) →
          pool.pHi a - pwqL0Obj P ch lam0 β ≤ f64ValRat tolBit ∧
            pwqL0Obj P ch lam0 (pool.beta a) - pwqL0Obj P ch lam0 β ≤ f64ValRat tolBit) ∧
      (∀ f : Fin poolM → RVec P.p,
        (∀ i : Fin poolM, PwqFeas P flagsBit kBit.toNat (f64ValRat dminBit) compId (f i)) →
        (∀ i j : Fin poolM, i ≠ j → ¬ suppEq (f i) (f j)) →
        pool.len = poolM) ∧
      (pwq1HasCompDist flagsBit = false →
        PwqTopMMinEffectPoolValid P ch lam0 (pwq1CardMode flagsBit kBit.toNat)
          (f64ValRat dminBit) poolM pool) := by
  obtain ⟨_, outBs, wb', houts, houtEq, hW⟩ :=
    hret.2 _ (bwenPwqL0Checker_callSpec workLen outLen hout)
  obtain ⟨pws', cws', ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, poolM', _, hpB', hcB', hows', _, _, _, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    _, _, _, hM', _, _, _, _, hDmOk, _, _, _, _, _, _, _, _, _, hpl1, hplM, hForD⟩ := hW hrc hi
  have hpwsEq : pws' = pws := bytes64_inj_pwq (hpB'.trans hpBytes.symm)
  have hcwsEq : cws' = cws := bytes64_inj_pwq (hcB'.trans hcBytes.symm)
  subst hpwsEq; subst hcwsEq
  have hMEq : poolM = poolM' := by rw [hpoolM, hFlagsW, ← hM']
  rcases hMEq with rfl
  have hmf : pwq1HasMinEff flagsBit = true := by rwa [← hFlagsW]
  simp only [hmf, ↓reduceIte] at hDmOk
  obtain ⟨hpHiB, hpBetaB, _, _, _, _, _, _, _, hInv⟩ := hForD D hdecP
  have hr := pwq_empty_to_rashomon_opt hInv
  have hnd := l0_topm_nondeg_min_effect (p := D.prob.p) hDmOk.2
  have hme : ∀ a : Nat, a < (decodePool D.prob.p pHiWs pBetaWs poolLen).len →
      MinEffectFeas (f64ValRat dminBit) ((decodePool D.prob.p pHiWs pBetaWs poolLen).beta a) :=
    fun a ha => (hr.1.2.1 a ha).1.2.2.1 hmf
  have hFit1 : pwq1OutHdrBytes ≤ outLen :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) houtFit)
  have hFit2 : pwq1OutHdrBytes + 8 * poolM ≤ outLen :=
    Nat.le_trans (Nat.le_add_right _ _) houtFit
  refine ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, houts, ?_, ?_, ?_, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW, hDmOk.1, hDmOk.2,
    hpl1, hplM, hr.1, hme, fun a b ha hb hne => hnd.1 _ _ (hme a ha) (hme b hb)
      (hr.1.2.2.1 a b ha hb hne), fun a ha => hnd.2 _ (hme a ha), hr.2.1, hr.2.2.1, hr.2.2.2,
    fun hNoComp => (Spec.pwq_topm_min_effect_rashomon_sound hDmOk.2
      (pwqPoolInv_to_spec_min_effect hNoComp hmf hInv)).1⟩
  · rw [houtEq, take_prefix_of_take_pwq wb' hFit1]; exact hows'
  · rw [houtEq, drop_take_of_take_pwq wb' hFit2]; exact hpHiB
  · rw [houtEq, drop_take_of_take_pwq wb' houtFit]; exact hpBetaB

/-! ## 5. Universal `[ArchimedeanField R]` (`ℝ^p`) Postcondition & Master Soundness Theorems -/

/-- Shared, non-vacuous `[ArchimedeanField R]` Top-`M` Rashomon & Global Optimality postcondition
for the standalone piecewise-quadratic `PWC1` proof-tree checker (`bwenPwqL0CheckerImg`), directly
on `PwqProbData` / `pwqL0ObjR` (arbitrary `Option Rat` box bounds including nonnegative `[0, +∞)^p`
and zero-curvature columns with ZERO `hlo`/`hhi`/`hcurv` restrictions; covers asymmetric expectile,
rail-clipped Tobit, Huber, `EXACT_K`, `COMP_DISTINCT`, `MIN_EFFECT`, and `PWQ_OBBT`). -/
@[expose] public def PwqCheckerArchPost.{u} (outLen : Nat) : NativePost :=
  fun ins obs =>
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 1#64 →
      ∀ (hi : 1 < ins.size) (pws cws : List (BitVec 64)) (D : PwqProbData) (poolM : Nat),
        bytes64 pws = ins[0] → decodePwqProbWords pws = some D →
        bytes64 cws = ins[1] → poolM = pwq1PoolM (cws.getD 3 0#64) →
        pwq1OutHdrBytes + 8 * poolM + 8 * (poolM * D.prob.p) ≤ outLen →
        ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
          (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64) (poolLen : Nat),
          let P := D.prob
          let ch := D.ch
          obs.outs = #[outBs] ∧
          bytes64 ows = outBs.take pwq1OutHdrBytes ∧
          bytes64 pHiWs = (outBs.drop pwq1OutHdrBytes).take (8 * poolM) ∧
          bytes64 pBetaWs = (outBs.drop (pwq1OutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
          pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
          cws.getD 0 0#64 = pwc1Magic ∧ cws.getD 1 0#64 = pwq1Version ∧
          cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
          cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
          cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
          f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
          kBit.toNat ≤ P.p ∧
          ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 4 0#64 = pwq1ErrOk ∧
          f64IsFinite (ows.getD 1 0#64) = true ∧ f64IsFinite (ows.getD 2 0#64) = true ∧
          f64IsFinite (ows.getD 3 0#64) = true ∧
          0 < (ows.getD 5 0#64).toNat ∧
          ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
          ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
          1 ≤ poolLen ∧ poolLen ≤ poolM ∧
          PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
          (∀ j : Fin P.p, f64IsFinite (cws.getD (pwc1HdrWords + j.val) 0#64) = true) ∧
          let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (pwc1HdrWords + j.val) 0#64)
          let compId : Fin P.p → Nat := fun j =>
            if pwq1HasCompDist flagsBit then
              (cws.getD (pwc1HdrWords + P.p + j.val) 0#64).toNat
            else 0
          let pool := decodePool P.p pHiWs pBetaWs poolLen
          PwqValidProb P ch lam0 flagsBit nCompsBit.toNat compId ∧
          PwqPoolValid P ch lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId poolM pool ∧
          ∀ {R : Type u} [ArchimedeanField R],
            (∀ a : Nat, a < pool.len →
              PwqFeasR (R := R) P flagsBit kBit.toNat (f64ValRat dminBit) compId
                (fun j => ofRat (pool.beta a j)) ∧
              pwqL0ObjR P ch lam0 (fun j => ofRat (R := R) (pool.beta a j)) ≤
                ofRat (pool.pHi a)) ∧
            (∀ β' : Fin P.p → R,
              PwqFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
              (∀ a : Nat, a < pool.len → ¬ suppEqR β' (fun j => ofRat (pool.beta a j))) →
              pool.len = poolM ∧ 0 < poolM ∧
                ofRat (R := R) (pool.pHi (poolM - 1)) - pwqL0ObjR P ch lam0 β' ≤
                  ofRat (f64ValRat tolBit) ∧
                pwqL0ObjR P ch lam0 (fun j => ofRat (pool.beta (poolM - 1) j)) -
                  pwqL0ObjR P ch lam0 β' ≤ ofRat (f64ValRat tolBit)) ∧
            (∀ a : Nat, a < pool.len →
              ∀ β' : Fin P.p → R,
                PwqFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
                suppEqR β' (fun j => ofRat (pool.beta a j)) →
                ofRat (R := R) (pool.pHi a) - pwqL0ObjR P ch lam0 β' ≤
                  ofRat (f64ValRat tolBit) ∧
                pwqL0ObjR P ch lam0 (fun j => ofRat (pool.beta a j)) - pwqL0ObjR P ch lam0 β' ≤
                  ofRat (f64ValRat tolBit)))

/-- Lift `bwenPwqL0CheckerPost` directly to `PwqCheckerArchPost.{u}` (`<= std3`). -/
public theorem bwenPwqL0CheckerPost_to_arch.{u} {outLen : Nat}
    {ins : NativeInputs} {obs : NativeObs}
    (hpost : bwenPwqL0CheckerPost outLen ins obs) :
    PwqCheckerArchPost.{u} outLen ins obs := by
  refine ⟨hpost.1, fun hrc hi pws cws D poolM hpB hdecP hcB hpoolM houtFit => ?_⟩
  obtain ⟨outBs, wb', houts, houtEq, hW⟩ := hpost.2
  obtain ⟨pws', cws', ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, poolM', _, hpB', hcB', hows', _, hMag, hVer, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    hTolF, hTolNN, _, hM', _, _, _, _, hDmOk, howL, how0, how1, how2, how3, how4, how5, how6,
    how7, hpl1, hplM, hForD⟩ := hW hrc hi
  have hpwsEq : pws' = pws := bytes64_inj_pwq (hpB'.trans hpB.symm)
  have hcwsEq : cws' = cws := bytes64_inj_pwq (hcB'.trans hcB.symm)
  subst hpwsEq; subst hcwsEq
  have hMEq : poolM = poolM' := by rw [hpoolM, hFlagsW, ← hM']
  rcases hMEq with rfl
  obtain ⟨hpHiB, hpBetaB, hpHiL, hpBetaL, hkLeP, _, hPFin, hValid, hLamF, hInv⟩ := hForD D hdecP
  have hdmin : pwq1HasMinEff flagsBit = true → 0 ≤ f64ValRat dminBit := fun hmf => by
    simp only [hmf, ↓reduceIte] at hDmOk; exact Rat.le_of_lt hDmOk.2
  have hFit1 : pwq1OutHdrBytes ≤ outLen :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) houtFit)
  have hFit2 : pwq1OutHdrBytes + 8 * poolM ≤ outLen :=
    Nat.le_trans (Nat.le_add_right _ _) houtFit
  refine ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, houts, ?_, ?_, ?_, hpHiL, hpBetaL, hMag, hVer, hTolW, hFlagsW, hKW, hDmW, hNcW,
    hNeW, hTolF, hTolNN, hkLeP, howL, how0, how4, how1, how2, how3, how5, how6, how7,
    hpl1, hplM, hPFin, hLamF, hValid, hInv.1, fun {_R} _ =>
      pwq_rashomon_lift_to_archimedean D.hValid hdmin hInv⟩
  · rw [houtEq, take_prefix_of_take_pwq wb' hFit1]; exact hows'
  · rw [houtEq, drop_take_of_take_pwq wb' hFit2]; exact hpHiB
  · rw [houtEq, drop_take_of_take_pwq wb' houtFit]; exact hpBetaB

/-- **Master Theorem 4 — Universal `[ArchimedeanField R]` (`ℝ^p`) Best-`M` Rashomon Soundness
directly on `PwqProbData` (ZERO `hlo`/`hhi`/`hcurv`, `<= std3`):** -/
public theorem pwq_l0_checker_rashomon_archimedean_of_post.{u} (outLen : Nat)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {D : PwqProbData} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodePwqProbWords pws = some D)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = pwq1PoolM (cws.getD 3 0#64))
    (houtFit : pwq1OutHdrBytes + 8 * poolM + 8 * (poolM * D.prob.p) ≤ outLen)
    (hpost : bwenPwqL0CheckerPost outLen ins obs) (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64) (poolLen : Nat),
      let P := D.prob
      let ch := D.ch
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take pwq1OutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop pwq1OutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBs.drop (pwq1OutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
      cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
      cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
      ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 4 0#64 = 0#64 ∧
      ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧ ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
      pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (pwc1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if pwq1HasCompDist flagsBit then
          (cws.getD (pwc1HdrWords + P.p + j.val) 0#64).toNat
        else 0
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      PwqValidProb P ch lam0 flagsBit nCompsBit.toNat compId ∧
      ∀ {R : Type u} [ArchimedeanField R],
        (∀ a : Nat, a < pool.len →
          PwqFeasR (R := R) P flagsBit kBit.toNat (f64ValRat dminBit) compId
            (fun j => ofRat (pool.beta a j)) ∧
          pwqL0ObjR P ch lam0 (fun j => ofRat (R := R) (pool.beta a j)) ≤
            ofRat (pool.pHi a)) ∧
        (∀ β' : Fin P.p → R,
          PwqFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
          (∀ a : Nat, a < pool.len → ¬ suppEqR β' (fun j => ofRat (pool.beta a j))) →
          pool.len = poolM ∧ 0 < poolM ∧
            ofRat (R := R) (pool.pHi (poolM - 1)) - pwqL0ObjR P ch lam0 β' ≤
              ofRat (f64ValRat tolBit) ∧
            pwqL0ObjR P ch lam0 (fun j => ofRat (pool.beta (poolM - 1) j)) -
              pwqL0ObjR P ch lam0 β' ≤ ofRat (f64ValRat tolBit)) ∧
        (∀ a : Nat, a < pool.len →
          ∀ β' : Fin P.p → R,
            PwqFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
            suppEqR β' (fun j => ofRat (pool.beta a j)) →
            ofRat (R := R) (pool.pHi a) - pwqL0ObjR P ch lam0 β' ≤
              ofRat (f64ValRat tolBit) ∧
            pwqL0ObjR P ch lam0 (fun j => ofRat (pool.beta a j)) - pwqL0ObjR P ch lam0 β' ≤
              ofRat (f64ValRat tolBit)) := by
  obtain ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, houts, hows, hpHi, hpBeta, hpHiL, hpBetaL, _, _, hTolW, hFlagsW, hKW, hDmW, hNcW,
    hNeW, _, _, _, howL, how0, how4, _, _, _, _, how6, how7, hpl1, hplM, hPFin, _, hValid, _,
    hArch⟩ :=
    (bwenPwqL0CheckerPost_to_arch.{u} hpost).2 hrc hi pws cws D poolM hpBytes hdecP hcBytes
      hpoolM houtFit
  exact ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, houts, hows, hpHi, hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    howL, how0, how4, how6, how7, hpHiL, hpBetaL, hpl1, hplM, hPFin, hValid, hArch⟩

/-- **Master Theorem 5 — Universal `[ArchimedeanField R]` (`ℝ^p`) Global Optimality (`M = 1`)
directly on `PwqProbData` (ZERO `hlo`/`hhi`/`hcurv`, `<= std3`):** -/
public theorem pwq_l0_checker_global_opt_archimedean_of_post.{u} (outLen : Nat)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {D : PwqProbData}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodePwqProbWords pws = some D)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM1 : pwq1PoolM (cws.getD 3 0#64) = 1)
    (houtFit : pwq1OutHdrBytes + 8 + 8 * D.prob.p ≤ outLen)
    (hpost : bwenPwqL0CheckerPost outLen ins obs) (hrc : obs.rc = 1#64) :
    ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
      (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64),
      let P := D.prob
      let ch := D.ch
      obs.outs = #[outBs] ∧
      bytes64 ows = outBs.take pwq1OutHdrBytes ∧
      bytes64 pHiWs = (outBs.drop pwq1OutHdrBytes).take 8 ∧
      bytes64 pBetaWs = (outBs.drop (pwq1OutHdrBytes + 8)).take (8 * P.p) ∧
      cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
      cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
      cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
      let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (pwc1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if pwq1HasCompDist flagsBit then
          (cws.getD (pwc1HdrWords + P.p + j.val) 0#64).toNat
        else 0
      let pool := decodePool P.p pHiWs pBetaWs 1
      PwqValidProb P ch lam0 flagsBit nCompsBit.toNat compId ∧
      ∀ {R : Type u} [ArchimedeanField R],
        PwqFeasR (R := R) P flagsBit kBit.toNat (f64ValRat dminBit) compId
          (fun j => ofRat (pool.beta 0 j)) ∧
        pwqL0ObjR P ch lam0 (fun j => ofRat (R := R) (pool.beta 0 j)) ≤
          ofRat (pool.pHi 0) ∧
        ∀ β' : Fin P.p → R,
          PwqFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
          ofRat (R := R) (pool.pHi 0) - pwqL0ObjR P ch lam0 β' ≤
            ofRat (f64ValRat tolBit) ∧
          pwqL0ObjR P ch lam0 (fun j => ofRat (pool.beta 0 j)) - pwqL0ObjR P ch lam0 β' ≤
            ofRat (f64ValRat tolBit) := by
  have hout' : pwq1OutHdrBytes + 8 * 1 + 8 * (1 * D.prob.p) ≤ outLen := by simpa using houtFit
  obtain ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, houts, hows, hpHi, hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    _, _, _, _, _, _, _, hpl1, hplM, _, hValid, hArch⟩ :=
    pwq_l0_checker_rashomon_archimedean_of_post.{u} outLen hi hpBytes hdecP hcBytes
      hpoolM1.symm hout' hpost hrc
  have hplEq : poolLen = 1 := Nat.le_antisymm hplM hpl1
  subst hplEq
  refine ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    houts, hows, by simpa using hpHi, by simpa using hpBeta, hTolW, hFlagsW, hKW, hDmW,
    hNcW, hNeW, hValid, fun {R} _ => ?_⟩
  obtain ⟨hEnt, hDom, hPerS⟩ := hArch (R := R)
  have h0 := hEnt 0 (by simp [decodePool, TopMPool.len])
  refine ⟨h0.1, h0.2, fun β' hβ' => ?_⟩
  by_cases hs : suppEqR β' (fun j => ofRat (R := R)
      ((decodePool D.prob.p pHiWs pBetaWs 1).beta 0 j))
  · exact hPerS 0 (by simp [decodePool, TopMPool.len]) β' hβ' hs
  · have hnot : ∀ a < (decodePool D.prob.p pHiWs pBetaWs 1).len,
        ¬ suppEqR β' (fun j => ofRat (R := R)
          ((decodePool D.prob.p pHiWs pBetaWs 1).beta a j)) := fun a ha => by
      simp only [decodePool, TopMPool.len, List.length_map, List.length_range] at ha
      have ha0 : a = 0 := Nat.lt_one_iff.mp ha
      subst ha0; exact hs
    have h2 := hDom β' hβ' hnot
    exact ⟨h2.2.2.1, h2.2.2.2⟩

#assert_std3 bwenPwqL0CheckerUnit
#assert_std3 bwenPwqL0CheckerInterpReal
#assert_std3 bwenPwqL0Checker_callSpec
#assert_std3 bwenPwqL0CheckerProc
#assert_std3 pwq_l0_checker_rashomon_sound
#assert_std3 pwq_l0_checker_global_opt_sound
#assert_std3 pwq_l0_checker_min_effect_rashomon_sound
#assert_std3 PwqCheckerArchPost
#assert_std3 bwenPwqL0CheckerPost_to_arch
#assert_std3 pwq_l0_checker_rashomon_archimedean_of_post
#assert_std3 pwq_l0_checker_global_opt_archimedean_of_post

end LeanQbe.T.Examples.NumOpt
