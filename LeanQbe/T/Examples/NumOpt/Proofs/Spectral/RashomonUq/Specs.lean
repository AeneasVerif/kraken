/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Spectral.RashomonUq
public import LeanQbe.T.Examples.NumOpt.Src.Spectral.RashomonUq
public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.RatBridge
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.RashomonUq.Specs`: Canonical Contracts for `bwen_rashomon_uq_checker.h`

Decouples all `Proofs/Spectral/RashomonUq/*` WP proofs by hosting:
1. Non-vacuous standalone byte-level witness `BwenRuqCheckBytesWitness` (binding `P`, `C`, `O`
   directly to raw bytes with every decoded `f64` guarded by `f64IsFinite = true`).
2. Negative non-vacuity audit theorems (`ruq_empty_pool_impossible`, `ruq_empty_cert_impossible`,
   `ruq_empty_out_impossible`, `#assert_std3`).
3. Canonical FrameCalc V2 `Spec` contracts for all `6` functions of `bwen_rashomon_uq_checker.h`
   on top of `iv64Specs` (`18` fns, `24` fns total).
4. `ruqFns`, `ruqSpecs`, `bwenRuqSpecs`, `bwenRuqEnv`, `bwenRuqFns_eq`, `checkAcyclicTrie`,
   `allWf`, and `O(1)` capability extractor `bwenRuqEnv_has_check_bytes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Src.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.RatBridge

public section

/-! ## 1. Structured Header, Dedup, EBIC, & Byte-Level Witness Predicates -/

/-- Validated `RUP1` pool header predicate on word array `pws`. -/
@[expose] public def PoolHdrValid (pws : List (BitVec 64)) : Prop :=
  ruqPoolHdrWords ≤ pws.length ∧
  pws.getD 0 0#64 = ruqPoolMagic ∧
  pws.getD 1 0#64 = ruqWireVer ∧
  let nRaw := (pws.getD 2 0#64).toNat
  let p := (pws.getD 3 0#64).toNat
  let nComps := (pws.getD 4 0#64).toNat
  let nPool := (pws.getD 5 0#64).toNat
  let kCap := (pws.getD 6 0#64).toNat
  let flags := pws.getD 7 0#64
  let nEffBit := pws.getD 8 0#64
  let gammaBit := pws.getD 9 0#64
  let unseenBit := pws.getD 10 0#64
  let kMin := (pws.getD 11 0#64).toNat
  1 ≤ nRaw ∧ nRaw ≤ ruqMaxNRaw ∧
  1 ≤ p ∧ p ≤ ruqMaxComps ∧
  1 ≤ nComps ∧ nComps ≤ ruqMaxComps ∧
  1 ≤ nPool ∧ nPool ≤ ruqMaxPool ∧
  kCap ≤ ruqMaxK ∧ kCap ≤ nComps ∧ kCap ≤ p ∧
  (flags &&& ~~~ruqFlagTailBound) = 0#64 ∧
  f64IsFinite nEffBit = true ∧ (2 : Rat) ≤ f64ValRat nEffBit ∧
  f64IsFinite gammaBit = true ∧ (0 : Rat) ≤ f64ValRat gammaBit ∧
  ((flags &&& ruqFlagTailBound) != 0#64 →
    f64IsFinite unseenBit = true ∧ (0 : Rat) < f64ValRat unseenBit ∧ kMin ≤ kCap) ∧
  ((flags &&& ruqFlagTailBound) = 0#64 → unseenBit = 0#64 ∧ kMin = 0) ∧
  pws.length * 8 = ruqPoolBytesSize p nPool kCap

/-- Validated `RUQ1` certificate header predicate on word arrays `pws` and `cws`. -/
@[expose] public def CertHdrValid (pws cws : List (BitVec 64)) : Prop :=
  let nPool := (pws.getD 5 0#64).toNat
  let kCap := (pws.getD 6 0#64).toNat
  let mDedup := (cws.getD 2 0#64).toNat
  let bestIdx := (cws.getD 3 0#64).toNat
  let tolBit := cws.getD 4 0#64
  ruqCertHdrWords ≤ cws.length ∧
  cws.getD 0 0#64 = ruqCertMagic ∧
  cws.getD 1 0#64 = ruqWireVer ∧
  1 ≤ mDedup ∧ mDedup ≤ nPool ∧ bestIdx < mDedup ∧
  f64IsFinite tolBit = true ∧ (0 : Rat) ≤ f64ValRat tolBit ∧
  cws.getD 5 0#64 = 0#64 ∧ cws.getD 6 0#64 = 0#64 ∧
  (cws.getD 7 0#64).toNat = cws.length * 8 ∧
  cws.length * 8 = ruqCertBytesSize nPool mDedup kCap

/-- Validated deduplication & payload predicate established by `ruq_check_dedup`. -/
@[expose] public def DedupValid (pws cws : List (BitVec 64)) : Prop :=
  let p := (pws.getD 3 0#64).toNat
  let nComps := (pws.getD 4 0#64).toNat
  let nPool := (pws.getD 5 0#64).toNat
  let kCap := (pws.getD 6 0#64).toNat
  let mDedup := (cws.getD 2 0#64).toNat
  let cidOff := ruqPoolHdrWords
  let prssOff := cidOff + p
  let pkOff := prssOff + nPool
  let psuppOff := pkOff + nPool
  let mapOff := ruqCertHdrWords
  let repOff := mapOff + nPool
  let drssOff := repOff + mDedup
  let dkOff := drssOff + mDedup
  let dcsetOff := dkOff + mDedup
  let compId : Fin p → Nat := fun j => (pws.getD (cidOff + j.val) 0#64).toNat
  let pSupp (a : Nat) : List Nat :=
    let ka := (pws.getD (pkOff + a) 0#64).toNat
    (List.range ka).map fun i => (pws.getD (psuppOff + a * kCap + i) 0#64).toNat
  let dCset (m : Nat) : List Nat :=
    let km := (cws.getD (dkOff + m) 0#64).toNat
    (List.range km).map fun t => (cws.getD (dcsetOff + m * kCap + t) 0#64).toNat
  (∀ j : Fin p, compId j < nComps) ∧
  (∀ m < mDedup,
    f64IsFinite (cws.getD (drssOff + m) 0#64) = true ∧
    (0 : Rat) < f64ValRat (cws.getD (drssOff + m) 0#64) ∧
    (cws.getD (dkOff + m) 0#64).toNat ≤ kCap ∧
    StrictlySorted (dCset m) ∧ (∀ c ∈ dCset m, c < nComps)) ∧
  (∀ m : Nat, m + 1 < mDedup → ShortlexLt (dCset m) (dCset (m + 1))) ∧
  (∀ a < nPool,
    f64IsFinite (pws.getD (prssOff + a) 0#64) = true ∧
    (0 : Rat) < f64ValRat (pws.getD (prssOff + a) 0#64) ∧
    (pws.getD (pkOff + a) 0#64).toNat ≤ kCap ∧
    (∀ i < (pws.getD (pkOff + a) 0#64).toNat,
      (pws.getD (psuppOff + a * kCap + i) 0#64).toNat < p) ∧
    let ma := (cws.getD (mapOff + a) 0#64).toNat
    ma < mDedup ∧
    f64ValRat (cws.getD (drssOff + ma) 0#64) ≤ f64ValRat (pws.getD (prssOff + a) 0#64) ∧
    csetOf nComps compId (pSupp a) = dCset ma) ∧
  (∀ m < mDedup,
    let rep := (cws.getD (repOff + m) 0#64).toNat
    rep < nPool ∧ (cws.getD (mapOff + rep) 0#64).toNat = m ∧
    cws.getD (drssOff + m) 0#64 = pws.getD (prssOff + rep) 0#64)

/-- Validated `EBIC_γ` interval & winner optimality predicate established by `ruq_check_ebic`. -/
@[expose] public def EbicValid (pws cws wws : List (BitVec 64)) : Prop :=
  let nRaw := (pws.getD 2 0#64).toNat
  let nComps := (pws.getD 4 0#64).toNat
  let nPool := (pws.getD 5 0#64).toNat
  let nEff := f64ValRat (pws.getD 8 0#64)
  let gamma := f64ValRat (pws.getD 9 0#64)
  let mDedup := (cws.getD 2 0#64).toNat
  let bestIdx := (cws.getD 3 0#64).toNat
  let tieTol := f64ValRat (cws.getD 4 0#64)
  let drssOff := ruqCertHdrWords + nPool + mDedup
  let dkOff := drssOff + mDedup
  let eloOff := ruqOutHdrWords
  let ehiOff := eloOff + mDedup
  let eRefBit := wws.getD 4 0#64
  f64IsFinite eRefBit = true ∧
  ∀ m < mDedup,
    let elBit := wws.getD (eloOff + m) 0#64
    let ehBit := wws.getD (ehiOff + m) 0#64
    f64IsFinite elBit = true ∧ f64IsFinite ehBit = true ∧
    f64ValRat eRefBit ≤ f64ValRat elBit ∧ f64ValRat elBit ≤ f64ValRat ehBit ∧
    EbicBracket nRaw nEff nComps gamma
      (f64ValRat (cws.getD (drssOff + m) 0#64)) (cws.getD (dkOff + m) 0#64).toNat
      (f64ValRat elBit) (f64ValRat ehBit) ∧
    (m ≠ bestIdx →
      f64ValRat (wws.getD (ehiOff + bestIdx) 0#64) ≤ f64ValRat elBit + tieTol)

/-- Standalone non-vacuous byte-level certificate produced by `bwen_ruq_check_bytes` (`rc = 1#64`).
Every decoded input (`P`, `C`) and output (`O`) is bound directly to raw bytes with all `f64`
fields guarded by `f64IsFinite = true`, and carries the full monomorphic `RuqRatCert P C O`
(lifting universally to `RuqCheckWitness.{u} P C O` across every `[OrderedExpLogField R]`)! -/
@[expose] public def BwenRuqCheckBytesWitness (pb cb wb' : List UInt8) : Prop :=
  ∃ (pws cws ows : List (BitVec 64)) (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C),
    bytes64 pws = pb ∧
    decodeRuqPoolWords pws = some P ∧
    bytes64 cws = cb ∧
    decodeRuqCertWords P cws = some C ∧
    ruqWorkBytesSize C.mDedup P.nComps ≤ wb'.length ∧
    bytes64 ows = wb'.take ((ruqOutHdrWords + 4 * C.mDedup + 2 * P.nComps) * 8) ∧
    decodeRuqOutWords P C ows = some O ∧
    RuqRatCert P C O

/-- Negative non-vacuity theorem 1: empty `RUP1` pool buffer can NEVER satisfy
`BwenRuqCheckBytesWitness` (`<= std3`). -/
public theorem ruq_empty_pool_impossible (cb wb' : List UInt8) :
    ¬ BwenRuqCheckBytesWitness [] cb wb' := by
  rintro ⟨pws, _, _, _, _, _, hpB, hdecP, _⟩
  have hlen : pws.length = 0 := by
    have h := congrArg List.length hpB
    rw [bytes64_length] at h; simp at h; omega
  have hnil : pws = [] := List.eq_nil_of_length_eq_zero hlen
  rw [hnil] at hdecP
  simp [decodeRuqPoolWords, ruqPoolHdrWords] at hdecP

/-- Negative non-vacuity theorem 2: empty output work buffer can NEVER satisfy
`BwenRuqCheckBytesWitness` (`<= std3`). -/
public theorem ruq_empty_out_impossible (pb cb : List UInt8) :
    ¬ BwenRuqCheckBytesWitness pb cb [] := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, hfit, _⟩
  unfold ruqWorkBytesSize ruqOutHdrWords at hfit
  simp at hfit

/-- Negative non-vacuity theorem 3: empty `RUQ1` cert buffer can NEVER satisfy
`BwenRuqCheckBytesWitness` (`<= std3`). -/
public theorem ruq_empty_cert_impossible (pb wb' : List UInt8) :
    ¬ BwenRuqCheckBytesWitness pb [] wb' := by
  rintro ⟨_, cws, _, _, _, _, _, _, hcB, hdecC, _⟩
  have hlen : cws.length = 0 := by
    have h := congrArg List.length hcB
    rw [bytes64_length] at h; simp at h; omega
  have hnil : cws = [] := List.eq_nil_of_length_eq_zero hlen
  rw [hnil] at hdecC
  simp [decodeRuqCertWords, ruqCertHdrWords] at hdecC

#assert_std3 ruq_empty_pool_impossible
#assert_std3 ruq_empty_out_impossible
#assert_std3 ruq_empty_cert_impossible

/-! ## 2. Canonical Contracts for All `6` Functions of `bwen_rashomon_uq_checker.h` -/

/-- Contract for `iv_ln_f64(x, lo_out, hi_out)`. -/
@[expose] public def ivLnF64Spec : Spec [f64, i64, i64] [.bool] :=
  fun (x, loPtr, hiPtr, ()) m Q _ =>
    ∃ (lo0 hi0 : BitVec 64) (R : Mem 64 → Prop),
      (cell64 loPtr lo0 ⋆ cell64 hiPtr hi0 ⋆ R) m ∧
      ∀ (ok : Bool) (lo' hi' : BitVec 64) (m' : Mem 64),
        (cell64 loPtr lo' ⋆ cell64 hiPtr hi' ⋆ R) m' →
        (ok = true →
          f64IsFinite x = true ∧ (0 : Rat) < f64ValRat x ∧
          f64IsFinite lo' = true ∧ f64IsFinite hi' = true ∧
          LnBracket (f64ValRat x) (f64ValRat lo') (f64ValRat hi')) →
        Q (ok, ()) m'

/-- Contract for `iv_exp_neg_f64(x_lo, x_hi, lo_out, hi_out)`. -/
@[expose] public def ivExpNegF64Spec : Spec [f64, f64, i64, i64] [.bool] :=
  fun (xLo, xHi, loPtr, hiPtr, ()) m Q _ =>
    ∃ (lo0 hi0 : BitVec 64) (R : Mem 64 → Prop),
      (cell64 loPtr lo0 ⋆ cell64 hiPtr hi0 ⋆ R) m ∧
      ∀ (ok : Bool) (lo' hi' : BitVec 64) (m' : Mem 64),
        (cell64 loPtr lo' ⋆ cell64 hiPtr hi' ⋆ R) m' →
        (ok = true →
          f64IsFinite xLo = true ∧ f64IsFinite xHi = true ∧
          f64IsFinite lo' = true ∧ f64IsFinite hi' = true ∧
          ExpNegBracket (f64ValRat xLo) (f64ValRat xHi) (f64ValRat lo') (f64ValRat hi')) →
        Q (ok, ()) m'

/-- Contract for `ruq_check_dedup(pool_buf, cert_buf)`. -/
@[expose] public def ruqCheckDedupSpec : Spec [i64, i64] [.bool] :=
  fun (poolPtr, certPtr, ()) m Q _ =>
    ∃ (pws cws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ R) m ∧
      PoolHdrValid pws ∧ CertHdrValid pws cws ∧
      ∀ ok : Bool,
        (ok = true → DedupValid pws cws) →
        Q (ok, ()) m

/-- Contract for `ruq_check_ebic(pool_buf, cert_buf, work)`. -/
@[expose] public def ruqCheckEbicSpec : Spec [i64, i64, i64] [.bool] :=
  fun (poolPtr, certPtr, workPtr, ()) m Q _ =>
    ∃ (pws cws wws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) m ∧
      PoolHdrValid pws ∧ CertHdrValid pws cws ∧ DedupValid pws cws ∧
      ruqOutHdrWords + 4 * (cws.getD 2 0#64).toNat + 2 * (pws.getD 4 0#64).toNat + 4 ≤ wws.length ∧
      ∀ (ok : Bool) (wws' : List (BitVec 64)) (m' : Mem 64),
        wws'.length = wws.length →
        (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) m' →
        (ok = true → EbicValid pws cws wws') →
        Q (ok, ()) m'

/-- Contract for `ruq_check_boltzmann_pips(pool_buf, cert_buf, work)`. -/
@[expose] public def ruqCheckBoltzmannPipsSpec : Spec [i64, i64, i64] [.bool] :=
  fun (poolPtr, certPtr, workPtr, ()) m Q _ =>
    ∃ (pws cws wws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) m ∧
      PoolHdrValid pws ∧ CertHdrValid pws cws ∧ DedupValid pws cws ∧ EbicValid pws cws wws ∧
      ruqOutHdrWords + 4 * (cws.getD 2 0#64).toNat + 2 * (pws.getD 4 0#64).toNat + 4 ≤ wws.length ∧
      ∀ (ok : Bool) (wws' : List (BitVec 64)) (m' : Mem 64),
        wws'.length = wws.length →
        (array64 poolPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) m' →
        (ok = true →
          ∃ (P : RuqPoolSpec) (C : RuqCertSpec P) (O : RuqOutSpec P C),
            decodeRuqPoolWords pws = some P ∧
            decodeRuqCertWords P cws = some C ∧
            let hdrOut : List (BitVec 64) :=
              [1#64, 0#64, BitVec.ofNat 64 C.mDedup, BitVec.ofNat 64 C.bestIdx.val] ++
                (wws'.drop 4).take (4 + 4 * C.mDedup + 2 * P.nComps)
            decodeRuqOutWords P C hdrOut = some O ∧
            RuqRatCert P C O) →
        Q (ok, ()) m'

/-- Top-level byte-buffer contract for `bwen_ruq_check_bytes`. -/
@[expose] public def bwenRuqCheckBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, plen, certPtr, clen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb cb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes poolPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb ⋆ R) m ∧
      plen.toNat = pb.length ∧ clen.toNat = cb.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes poolPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenRuqCheckBytesWitness pb cb wb') →
        Q (rc, ()) m'

/-! ## 3. Canonical Segment Lists, Environment, & `O(1)` Capability Extractors -/

@[expose] public def ruqFns : List Fn :=
  [iv_ln_f64, iv_exp_neg_f64, ruq_check_dedup, ruq_check_ebic,
   ruq_check_boltzmann_pips, bwen_ruq_check_bytes]

@[expose] public def ruqSpecs : List SpecEntry :=
  [⟨"iv_ln_f64", [f64, i64, i64], [.bool], ivLnF64Spec, true⟩,
   ⟨"iv_exp_neg_f64", [f64, f64, i64, i64], [.bool], ivExpNegF64Spec, true⟩,
   ⟨"ruq_check_dedup", [i64, i64], [.bool], ruqCheckDedupSpec, true⟩,
   ⟨"ruq_check_ebic", [i64, i64, i64], [.bool], ruqCheckEbicSpec, true⟩,
   ⟨"ruq_check_boltzmann_pips", [i64, i64, i64], [.bool], ruqCheckBoltzmannPipsSpec, true⟩,
   ⟨"bwen_ruq_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], bwenRuqCheckBytesSpec, true⟩]

@[expose] public def bwenRuqSpecs : List SpecEntry :=
  iv64Specs ++ ruqSpecs

@[expose] public def bwenRuqEnv : Env :=
  Env.ofTable bwenRuqSpecs

public theorem ruqSpecs_sigs :
    ruqSpecs.map SpecEntry.sig = ruqFns.map Fn.sig := rfl

public theorem bwenRuqFns_eq :
    Src.Spectral.RashomonUq.bwenRashomonUqMod.fns = iv64Fns ++ ruqFns := by
  c0_kernel_rfl

public theorem bwenRuqSpecs_sigs :
    bwenRuqSpecs.map SpecEntry.sig = Src.Spectral.RashomonUq.bwenRashomonUqMod.fns.map Fn.sig := by
  rw [bwenRuqFns_eq]
  simp only [bwenRuqSpecs, List.map_append, iv64Specs_sigs, ruqSpecs_sigs]

public theorem bwenRuqSpecs_names :
    bwenRuqSpecs.map SpecEntry.name = Src.Spectral.RashomonUq.bwenRashomonUqMod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenRuqSpecs_sigs

public theorem bwenRuqMod_checkAcyclicTrie :
    Src.Spectral.RashomonUq.bwenRashomonUqMod.checkAcyclicTrie = true := by
  t_kernel_rfl

public theorem bwenRuqMod_allWf :
    AllFns Fn.Wf Src.Spectral.RashomonUq.bwenRashomonUqMod.fns :=
  allFns_of_mem Src.Spectral.RashomonUq.fns_wf

public theorem bwenRuqSpecs_nodup :
    (bwenRuqSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenRuqMod_checkAcyclicTrie bwenRuqSpecs_names

public theorem bwenRuqEnv_sat :
    bwenRuqEnv.Sat bwenRuqSpecs :=
  Env.Sat.ofTable bwenRuqSpecs_nodup (fun _ h => h)

public theorem bwenRuqEnv_has_check_bytes :
    bwenRuqEnv.Has "bwen_ruq_check_bytes" bwenRuqCheckBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_ruq_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenRuqCheckBytesSpec, true⟩)
    bwenRuqEnv_sat (by simp [bwenRuqSpecs, ruqSpecs]) (by xfree)

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
