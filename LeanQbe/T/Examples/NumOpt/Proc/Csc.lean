/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscChecker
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
# `NumOpt.CscProc`: Arch-Free Verified `BWN2` Sparse CSC Checker & Duality Soundness (`<= std3`)

Packages the verified 33-function `BWN2` sparse CSC Stage-2 checker (`bwen_csc_checker.h`) as an
arch-free `QbeUnit`, `@[interp_realization]`, and `NativeProc` compatible with BOTH `InterpVM` and
closed x86-64 `byteSem` JIT (`LeanQbe.Attest.runExec`):

- `bwenCscCheckerUnit` / `bwenCscCheckerProc` / `bwenCscCheckerOutProc`
- `bwen_csc_checker_duality_sound`: returning `1#64` proves BOTH Tier-1 `BwenProblem` optimality
  gap + universal dual sphere AND Tier-2 Elitist/Group-SGL weak-duality optimality gap
  (`≤ gap_hi ≤ tol`) directly from `decodeBwn2ProbWords pws = some P`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CscSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CscChecker
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Verified `QbeUnit` & `@[interp_realization]` -/

/-- Closed verified 33-function QBE unit for `iv64.h` + `bwen_csc_checker.h`. -/
@[expose] public def bwenCscCheckerUnit : QbeUnit :=
  ⟨Src.CscChecker.bwenCscCheckerMod, bwenCscCheckerEnv, bwenCscCheckerModule_ok⟩

/-- Certified interpreter realization of `bwenCscCheckerUnit`. -/
@[expose, interp_realization] public def bwenCscCheckerInterpReal :
    InterpRealization bwenCscCheckerUnit :=
  InterpRealization.ofUnit bwenCscCheckerUnit rfl

/-! ## 2. ABIs, Arena Domains, & Byte-Level Postconditions -/

/-- Zero-copyback 6-argument ABI for `bwen_csc_check_bytes(prob, plen, cert, clen, work, wlen)`. -/
@[expose] public def bwenCscCheckerAbi (workLen : Nat) : NativeAbi :=
  NativeAbi.buf2Work workLen

/-- Header-readback 6-argument ABI for `bwen_csc_check_bytes` (`outLen` bytes from `work`,
default `64` bytes for `[status, D_lo, P_hi, gap_hi, err_code, screened, n, p]`). -/
@[expose] public def bwenCscCheckerOutAbi (workLen : Nat) (outLen : Nat := bwenOutHdrBytes) :
    NativeAbi :=
  NativeAbi.buf2Out workLen outLen

@[expose] public def bwenCscCheckerDom (workLen : Nat) : NativeDom :=
  nativeArenaDom (bwenCscCheckerAbi workLen) maxNativeArenaBytes

@[expose] public def bwenCscCheckerOutDom (workLen : Nat) (outLen : Nat := bwenOutHdrBytes) :
    NativeDom :=
  nativeArenaDom (bwenCscCheckerOutAbi workLen outLen) maxNativeArenaBytes

/-- Zero-copyback byte-level optimality postcondition for `bwen_csc_check_bytes`. -/
@[expose] public def bwenCscCheckerPost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 → (h : 1 < ins.size) →
    ∃ wb' : List UInt8, BwenCscCheckBytesWitness ins[0] ins[1] wb')

/-- Header-readback byte-level optimality postcondition for `bwen_csc_check_bytes`. -/
@[expose] public def bwenCscCheckerOutPost (outLen : Nat := bwenOutHdrBytes) : NativePost :=
  fun ins obs =>
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 1#64 → (h : 1 < ins.size) →
      ∃ (outBs wb' : List UInt8),
        obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
        BwenCscCheckBytesWitness ins[0] ins[1] wb')

/-! ## 3. Arch-Free `QbeCallSpec` Proofs & Packaged `NativeProc`s -/

private theorem bwen_csc_check_bytes_mem :
    Src.CscChecker.bwen_csc_check_bytes ∈ bwenCscCheckerUnit.mod.fns := by
  change Src.CscChecker.bwen_csc_check_bytes ∈ Src.CscChecker.bwenCscCheckerMod.fns
  rw [bwenCscCheckerFns_eq]
  simp [cscCheckerFns]

private theorem csc_sep_rearr5 (A B C D E : Mem 64 → Prop) :
    (A ⋆ B ⋆ (C ⋆ D) ⋆ E) = (C ⋆ (D ⋆ A ⋆ B ⋆ E)) := by
  ac_rfl

private theorem bwenCscCheckerEnv_wp_check_bytes :
    ∀ xs m Q X, bwenCscCheckBytesSpec xs m Q X →
      Func.wp bwenCscCheckerEnv Src.CscChecker.bwen_csc_check_bytes_body xs m Q X := by
  have hmem : Src.CscChecker.bwen_csc_check_bytes ∈ Src.CscChecker.bwenCscCheckerMod.fns :=
    bwen_csc_check_bytes_mem
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenCscCheckerModule_ok.fnsOk pre Src.CscChecker.bwen_csc_check_bytes post hsp).2.2
  exact fun xs m Q X hs => hfn xs m Q X (bwenCscCheckerEnv_has_check_bytes xs m Q X hs)

/-- Arch-free `QbeCallSpec` for `bwen_csc_check_bytes` under zero-copyback `bwenCscCheckerAbi`. -/
public theorem bwenCscChecker_callSpec (workLen : Nat) :
    QbeCallSpec bwenCscCheckerUnit "bwen_csc_check_bytes"
      (bwenCscCheckerAbi workLen) (bwenCscCheckerDom workLen) bwenCscCheckerPost :=
  callSpec_of_bytes3_wp (body := Src.CscChecker.bwen_csc_check_bytes_body)
    bwen_csc_check_bytes_mem (fun _ h => h) fun _ hi _ _ _ _ _ h0 h1 hw h0l h1l hwl hm =>
      bwenCscCheckerEnv_wp_check_bytes _ _ _ _
        ⟨_, _, _, _, hm, h0, h1, hw, by omega, by omega, by omega,
          fun rc wb' _ _ h01 _ hok => ⟨h01, fun h1 _ => ⟨wb', hok h1⟩⟩⟩

/-- Arch-free `QbeCallSpec` for `bwen_csc_check_bytes` with `outLen`-byte header readback. -/
public theorem bwenCscCheckerOut_callSpec (workLen : Nat) (outLen : Nat := bwenOutHdrBytes)
    (hout : outLen ≤ workLen) :
    QbeCallSpec bwenCscCheckerUnit "bwen_csc_check_bytes"
      (bwenCscCheckerOutAbi workLen outLen) (bwenCscCheckerOutDom workLen outLen)
      (bwenCscCheckerOutPost outLen) := by
  refine QbeCallSpec.ofBuf2Out (body := Src.CscChecker.bwen_csc_check_bytes_body) hout
    bwen_csc_check_bytes_mem (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  exact bwenCscCheckerEnv_wp_check_bytes _ _ _ _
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
            exact (csc_sep_rearr5 (Eq (ins[0].At p0)) (Eq (ins[1].At p1))
              (Eq ((wb'.take outLen).At ps))
              (Eq ((wb'.drop outLen).At (ps + BitVec.ofNat 64 outLen))) R) ▸ hmOut,
          ⟨h01, fun h1 _ => ⟨wb'.take outLen, wb', rfl, rfl, hok h1⟩⟩⟩⟩

/-- Zero-copyback verified `NativeProc` for `bwen_csc_check_bytes`. -/
@[expose] public def bwenCscCheckerProc (workLen : Nat) : NativeProc where
  unit := bwenCscCheckerUnit
  fn := "bwen_csc_check_bytes"
  abi := bwenCscCheckerAbi workLen
  dom := bwenCscCheckerDom workLen
  post := bwenCscCheckerPost
  spec := bwenCscChecker_callSpec workLen

/-- Header-readback verified `NativeProc` for `bwen_csc_check_bytes`. -/
@[expose] public def bwenCscCheckerOutProc (workLen : Nat) (outLen : Nat := bwenOutHdrBytes)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenCscCheckerUnit
  fn := "bwen_csc_check_bytes"
  abi := bwenCscCheckerOutAbi workLen outLen
  dom := bwenCscCheckerOutDom workLen outLen
  post := bwenCscCheckerOutPost outLen
  spec := bwenCscCheckerOut_callSpec workLen outLen hout

/-! ## 4. Top-Level `BWN2` Sparse CSC Duality Soundness (`<= std3`) -/

private theorem csc_bytes64_inj {xs ys : List (BitVec 64)} (h : bytes64 xs = bytes64 ys) :
    xs = ys :=
  bytesOf64_inj ((bytesOf_i64_eq_bytes64 xs).trans (h.trans (bytesOf_i64_eq_bytes64 ys).symm))

/-- **Top-Level Sparse CSC Checker Duality Soundness (`bwen_csc_checker_duality_sound`,
`<= std3`):**
Whenever `bwen_csc_check_bytes` returns `1#64` on a `BWN2` sparse CSC problem buffer `ins[0]`
decoding to `P` (`decodeBwn2ProbWords pws = some P`) and certificate buffer `ins[1]` decoding to
`ci`, the certified primal vector `β` simultaneously satisfies:
1. Tier-2 unified weak-duality optimality gap (`P.unifiedObj β sβ - P.unifiedObj β' s' ≤ ci.tol`);
2. Tier-1 `BwenProblem` optimality gap AND universal dual sphere
   (`‖r(β*) - θ‖₂² ≤ 2 · ci.tol`) for every `BwenProblem` specialization. -/
public theorem bwen_csc_checker_duality_sound {workLen : Nat} {ins : NativeInputs}
    {obs : NativeObs} {pws cws : List (BitVec 64)} {P : UnifiedProb} {ci : CertInput}
    (hret : (bwenCscCheckerProc workLen).Returns ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeBwn2ProbWords pws = some P)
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
  have hpEq : pws' = pws := csc_bytes64_inj (hp'.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdecP'
  subst hdecP'
  have hcEq : cws' = cws := csc_bytes64_inj (hc'.trans hcBytes.symm)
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

#assert_std3 bwenCscChecker_callSpec
#assert_std3 bwenCscCheckerOut_callSpec
#assert_std3 bwen_csc_checker_duality_sound

end LeanQbe.T.Examples.NumOpt
