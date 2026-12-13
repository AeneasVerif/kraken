/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Spec
public import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit

/-!
# Scalar-Parameterized `LIA1` Rule Semantics (`GrindCheckers.Cutsat.RuleSemantics`)

Defines `GrindScalarCoeff` abstracting Mode 0 (`I64` / `u128` signed-magnitude accumulator) and
Mode 1 (`BigNum` / `LcnfC0BigNum` arbitrary-precision signed slots), together with shared
signed-magnitude arithmetic algebra and unified soundness/invariant-transition theorems for all
`LIA1` checker rules (`Load`, `Farkas`, `CeilDiv`, `DvdComb`, `DvdTight`, `Branch`, `Unsat`,
and `Check` replay dispatch).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

/-! ## 1. `GrindScalarCoeff`: Unified `I64` vs `BigNum` Table, Stack, & Accumulator Interface -/

/-- Parameterizes dense `Fact` / `BranchFrame` / `(pos, neg)` accumulator representation across
Mode 0 (`GrindScalarCoeff.i64`) and Mode 1 (`GrindScalarCoeff.bigNum`). -/
public structure GrindScalarCoeff where
  nVars : Nat
  maxFacts : Nat
  maxDepth : Nat
  factStride : Nat
  accStride : Nat
  decodeFact : List (BitVec 64) → Nat → Fact
  decodeFrame : List (BitVec 64) → Nat → BranchFrame
  factWf : List (BitVec 64) → Nat → Prop
  frameWf : List (BitVec 64) → Nat → Prop
  accVal : List (BitVec 64) → Nat → Int
  accWf : List (BitVec 64) → Nat → Prop
  decodeFact_coeffs_len : ∀ fs idx, (decodeFact fs idx).coeffs.length = nVars
  decodeFrame_savedN : ∀ bs j,
    (decodeFrame bs j).savedN = (bs.getD (j * (factStride + 1)) 0#64).toNat

/-- Mode 0 (`i64` coefficients + 4-word `u128` signed-magnitude accumulator) instance. -/
@[expose] public def GrindScalarCoeff.i64 (nVars maxFacts maxDepth stride : Nat) :
    GrindScalarCoeff where
  nVars := nVars
  maxFacts := maxFacts
  maxDepth := maxDepth
  factStride := stride
  accStride := 4
  decodeFact := fun fs idx => decodeFastFact fs nVars stride idx
  decodeFrame := fun bs j => decodeFastFrame bs nVars stride j
  factWf := fun _ _ => True
  frameWf := fun _ _ => True
  accVal := acc128Val
  accWf := fun _ _ => True
  decodeFact_coeffs_len := fun fs idx => by simp [decodeFastFact]
  decodeFrame_savedN := fun _ _ => rfl

/-- Mode 1 (`LcnfC0BigNum` arbitrary-precision signed slots) instance. -/
@[expose] public def GrindScalarCoeff.bigNum
    (nVars maxFacts maxDepth maxLimbs ss fstr cap astr : Nat) : GrindScalarCoeff where
  nVars := nVars
  maxFacts := maxFacts
  maxDepth := maxDepth
  factStride := fstr
  accStride := astr
  decodeFact := fun fs idx => decodeBnFact fs nVars ss fstr idx
  decodeFrame := fun bs j => decodeBnFrame bs nVars ss fstr j
  factWf := fun fs idx => bnFactSlotsWf fs nVars maxLimbs ss fstr idx
  frameWf := fun bs j => bnFrameSlotsWf bs nVars maxLimbs ss fstr j
  accVal := fun as s => accBnVal as (s * astr) cap
  accWf := fun as s => accBnWf as (s * astr) cap
  decodeFact_coeffs_len := fun fs idx => by simp [decodeBnFact]
  decodeFrame_savedN := fun _ _ => rfl

namespace GrindScalarCoeff

/-- Decode all `maxFacts` fact slots (`rfl` with `decodeFastFacts` and `decodeBnFacts`). -/
@[expose] public def decodeFacts (C : GrindScalarCoeff) (fs : List (BitVec 64)) : List Fact :=
  (List.range C.maxFacts).map (C.decodeFact fs)

/-- Decode all `maxDepth` branch frames (`rfl` with `decodeFastBStack` and `decodeBnBStack`). -/
@[expose] public def decodeBStack (C : GrindScalarCoeff) (bs : List (BitVec 64)) :
    List BranchFrame :=
  (List.range C.maxDepth).map (C.decodeFrame bs)

/-- Linear form value of an `(nVars + 1)`-slot accumulator array under `ctx`. -/
@[expose] public def accEval (C : GrindScalarCoeff) (ctx : Context)
    (as : List (BitVec 64)) : Int :=
  C.accVal as 0 + dotEval ctx ((List.range C.nVars).map fun v => C.accVal as (v + 1))

/-- Combined slot well-formedness + `BStackWf` + `StackInv` semantic state invariant. -/
@[expose] public def SemInv (C : GrindScalarCoeff) (ctx : Context)
    (fs : List (BitVec 64)) (nFacts : Nat) (bs : List (BitVec 64)) (sp : Nat) : Prop :=
  (∀ i, i < nFacts → C.factWf fs i) ∧
  (∀ j, j < sp → C.frameWf bs j) ∧
  BStackWf nFacts (C.decodeBStack bs) sp ∧
  StackInv ctx (C.decodeFacts fs) nFacts (C.decodeBStack bs) sp

/-- Active branch frames have `savedN < maxFacts`. -/
@[expose] public def BStackLtMax (C : GrindScalarCoeff) (bs : List (BitVec 64)) (sp : Nat) : Prop :=
  ∀ j, j < sp → (bs.getD (j * (C.factStride + 1)) 0#64).toNat < C.maxFacts

private theorem decodeFacts_getD (C : GrindScalarCoeff) (fs : List (BitVec 64)) {i : Nat}
    (hi : i < C.maxFacts) :
    (C.decodeFacts fs).getD i ⟨99, 0, 0, []⟩ = C.decodeFact fs i := by
  unfold decodeFacts
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem decodeBStack_getD (C : GrindScalarCoeff) (bs : List (BitVec 64)) {j : Nat}
    (hj : j < C.maxDepth) :
    (C.decodeBStack bs).getD j ⟨0, ⟨99, 0, 0, []⟩⟩ = C.decodeFrame bs j := by
  unfold decodeBStack
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

private theorem decodeBStack_length (C : GrindScalarCoeff) (bs : List (BitVec 64)) :
    (C.decodeBStack bs).length = C.maxDepth := by
  simp [decodeBStack]

public theorem fastSemInv_iff (ctx : Context) (ms fs bs : List (BitVec 64)) :
    FastSemInv ctx ms fs bs ↔
      (GrindScalarCoeff.i64 (ms.getD 0 0#64).toNat (ms.getD 2 0#64).toNat
        (ms.getD 4 0#64).toNat (ms.getD 5 0#64).toNat).SemInv
        ctx fs (ms.getD 1 0#64).toNat bs (ms.getD 3 0#64).toNat := by
  unfold FastSemInv SemInv GrindScalarCoeff.i64 decodeFacts decodeBStack
  dsimp only
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun _ _ => trivial, fun _ _ => trivial, h1, h2⟩,
    fun ⟨_, _, h1, h2⟩ => ⟨h1, h2⟩⟩

public theorem bnSemInv_eq (ctx : Context) (ms fs bs : List (BitVec 64)) :
    BnSemInv ctx ms fs bs =
      (GrindScalarCoeff.bigNum (ms.getD 0 0#64).toNat (ms.getD 2 0#64).toNat
        (ms.getD 4 0#64).toNat (ms.getD 5 0#64).toNat (ms.getD 6 0#64).toNat
        (ms.getD 7 0#64).toNat (ms.getD 8 0#64).toNat (ms.getD 9 0#64).toNat).SemInv
        ctx fs (ms.getD 1 0#64).toNat bs (ms.getD 3 0#64).toNat := rfl

/-! ## 2. Accumulator Evaluation Laws (`accEval`) -/

public theorem accEval_zero (C : GrindScalarCoeff) (ctx : Context) (as : List (BitVec 64))
    (hz : ∀ s, s < C.nVars + 1 → C.accVal as s = 0) :
    C.accEval ctx as = 0 := by
  unfold accEval
  rw [hz 0 (Nat.zero_lt_succ _), dotEval_zero_of_forall]
  · rfl
  · intro v hv
    simp only [List.length_map, List.length_range] at hv
    simp only [List.getElem_map, List.getElem_range]
    exact hz (v + 1) (Nat.succ_lt_succ hv)

public theorem accEval_add_mul (C : GrindScalarCoeff) (ctx : Context) (as as' : List (BitVec 64))
    (f : Fact) (w : Int) (hfLen : f.coeffs.length = C.nVars)
    (h0 : C.accVal as' 0 = C.accVal as 0 + w * f.const)
    (hv : ∀ v, v < C.nVars → C.accVal as' (v + 1) = C.accVal as (v + 1) + w * f.coeffs.getD v 0) :
    C.accEval ctx as' = C.accEval ctx as + w * f.eval ctx := by
  unfold accEval Fact.eval
  have hdot : dotEval ctx ((List.range C.nVars).map fun v => C.accVal as' (v + 1)) =
      dotEval ctx ((List.range C.nVars).map fun v => C.accVal as (v + 1)) +
        w * dotEval ctx f.coeffs := by
    refine dotEval_add_mul ctx w _ f.coeffs _ (by simp [hfLen]) (by simp [hfLen]) fun v hvLt => ?_
    have hvN : v < C.nVars := hfLen ▸ hvLt
    simp only [List.getElem_map, List.getElem_range]
    have hget : f.coeffs.getD v 0 = f.coeffs[v]'hvLt := by
      simp [List.getD_eq_getElem?_getD, hvLt]
    rw [← hget]
    exact hv v hvN
  rw [h0, hdot, Int.mul_add]
  omega

private theorem accEval_eq_fact (C : GrindScalarCoeff) (ctx : Context) (as fs : List (BitVec 64))
    (idx : Nat)
    (h0 : (C.decodeFact fs idx).const = C.accVal as 0)
    (hv : ∀ v, v < C.nVars → (C.decodeFact fs idx).coeffs.getD v 0 = C.accVal as (v + 1)) :
    (C.decodeFact fs idx).eval ctx = C.accEval ctx as := by
  unfold Fact.eval accEval
  rw [h0]
  congr 1
  have hlen := C.decodeFact_coeffs_len fs idx
  refine dotEval_ext ctx _ _ (by simp [hlen]) fun v hvLt => ?_
  have hvN : v < C.nVars := hlen ▸ hvLt
  simp only [List.getElem_map, List.getElem_range]
  have hget : (C.decodeFact fs idx).coeffs.getD v 0 = (C.decodeFact fs idx).coeffs[v]'hvLt := by
    simp [List.getD_eq_getElem?_getD, hvLt]
  rw [← hget]
  exact hv v hvN

private theorem accEval_dvd_mod_fact (C : GrindScalarCoeff) (ctx : Context)
    (as fs : List (BitVec 64)) (idx : Nat) (d : Int)
    (h0 : (C.decodeFact fs idx).const = (C.accVal as 0).emod d)
    (hv : ∀ v, v < C.nVars →
      (C.decodeFact fs idx).coeffs.getD v 0 = (C.accVal as (v + 1)).emod d)
    (hdvd : d ∣ C.accEval ctx as) :
    d ∣ (C.decodeFact fs idx).eval ctx := by
  have hmodSub : ∀ x : Int, d ∣ (x.emod d - x) := fun x => by
    have := Int.mul_ediv_add_emod x d
    exact ⟨-(x / d), by change (x % d) - x = d * -(x / d); rw [Int.mul_neg]; omega⟩
  have hsplit : (C.decodeFact fs idx).eval ctx =
      C.accEval ctx as + ((C.decodeFact fs idx).eval ctx - C.accEval ctx as) := by omega
  rw [hsplit]
  apply Int.dvd_add hdvd
  unfold Fact.eval accEval
  let csA := (List.range C.nVars).map fun v => C.accVal as (v + 1)
  have hlen := C.decodeFact_coeffs_len fs idx
  rw [show ((C.decodeFact fs idx).const + dotEval ctx (C.decodeFact fs idx).coeffs) -
      (C.accVal as 0 + dotEval ctx csA) =
      ((C.decodeFact fs idx).const - C.accVal as 0) +
      (dotEval ctx (C.decodeFact fs idx).coeffs - dotEval ctx csA) by omega]
  refine Int.dvd_add (by rw [h0]; exact hmodSub _)
    (dotEval_dvd_sub ctx d _ csA (by simp [csA, hlen]) fun v hvLt => ?_)
  have hvN : v < C.nVars := hlen ▸ hvLt
  simp only [csA, List.getElem_map, List.getElem_range]
  have hget : (C.decodeFact fs idx).coeffs.getD v 0 = (C.decodeFact fs idx).coeffs[v]'hvLt := by
    simp [List.getD_eq_getElem?_getD, hvLt]
  rw [← hget, hv v hvN]
  exact hmodSub _

/-! ## 3. Unified Rules 1–4 (`Farkas`, `CeilDiv`, `DvdComb`, `DvdTight`) -/

public theorem farkas_weight_step_holds (ctx : Context) (f : Fact) (w : Int)
    (outKind : Nat) (accOld : Int) (hfHolds : f.holds ctx)
    (hok : (outKind = 0 ∧ ((f.kind = 0 ∧ 0 ≤ w) ∨ f.kind = 1)) ∨ (outKind = 1 ∧ f.kind = 1))
    (hInv : (outKind = 0 → accOld ≤ 0) ∧ (outKind = 1 → accOld = 0)) :
    (outKind = 0 → accOld + w * f.eval ctx ≤ 0) ∧
    (outKind = 1 → accOld + w * f.eval ctx = 0) := by
  refine ⟨fun hk0 => ?_, fun hk1 => ?_⟩
  · have hle := hInv.1 hk0
    rcases hok with ⟨_, ⟨hfk0, hw0⟩ | hfk1⟩ | ⟨hk1, _⟩
    · have hfLe : f.eval ctx ≤ 0 := by simpa [Fact.holds, hfk0] using hfHolds
      have := Int.mul_nonpos_of_nonneg_of_nonpos hw0 hfLe; omega
    · have hfEq : f.eval ctx = 0 := by simpa [Fact.holds, hfk1] using hfHolds
      rw [hfEq, Int.mul_zero]; omega
    · omega
  · have heq := hInv.2 hk1
    rcases hok with ⟨hk0, _⟩ | ⟨_, hfk1⟩
    · omega
    · have hfEq : f.eval ctx = 0 := by simpa [Fact.holds, hfk1] using hfHolds
      rw [hfEq, Int.mul_zero, heq]; rfl

public theorem farkas_rule_holds (C : GrindScalarCoeff) (ctx : Context)
    (as fs : List (BitVec 64)) (idx outKind : Nat)
    (hokLe : outKind ≤ 1)
    (hkind : (C.decodeFact fs idx).kind = outKind)
    (h0 : (C.decodeFact fs idx).const = C.accVal as 0)
    (hv : ∀ v, v < C.nVars → (C.decodeFact fs idx).coeffs.getD v 0 = C.accVal as (v + 1))
    (hInv : (outKind = 0 → C.accEval ctx as ≤ 0) ∧ (outKind = 1 → C.accEval ctx as = 0)) :
    (C.decodeFact fs idx).holds ctx := by
  have heval := C.accEval_eq_fact ctx as fs idx h0 hv
  unfold Fact.holds; rw [hkind, heval]
  by_cases hk0 : outKind = 0
  · simp only [hk0, ↓reduceIte]; exact hInv.1 hk0
  · have hk1 : outKind = 1 := by omega
    simp only [hk1, Nat.one_ne_zero, ↓reduceIte]; exact hInv.2 hk1

public theorem dvdcomb_weight_step_holds (ctx : Context) (f : Fact) (w dVal accOld : Int)
    (hfHolds : f.holds ctx)
    (hok : (f.kind = 2 ∧ dVal ∣ w * f.div) ∨ f.kind = 1)
    (hInv : dVal ∣ accOld) :
    dVal ∣ accOld + w * f.eval ctx := by
  apply Int.dvd_add hInv
  rcases hok with ⟨hfk2, hdvdWfd⟩ | hfk1
  · have ⟨_, hfdDvd⟩ : 0 < f.div ∧ f.div ∣ f.eval ctx := by simpa [Fact.holds, hfk2] using hfHolds
    exact Int.dvd_trans hdvdWfd (Int.mul_dvd_mul_left w hfdDvd)
  · have hfEq : f.eval ctx = 0 := by simpa [Fact.holds, hfk1] using hfHolds
    rw [hfEq, Int.mul_zero]; exact Int.dvd_zero _

public theorem dvdcomb_rule_holds (C : GrindScalarCoeff) (ctx : Context)
    (as fs : List (BitVec 64)) (idx : Nat) (d : Int) (modMode : Bool)
    (hdPos : 0 < d)
    (hkind : (C.decodeFact fs idx).kind = 2)
    (hdiv : (C.decodeFact fs idx).div = d)
    (h0 : (C.decodeFact fs idx).const =
      if modMode then (C.accVal as 0).emod d else C.accVal as 0)
    (hv : ∀ v, v < C.nVars → (C.decodeFact fs idx).coeffs.getD v 0 =
      if modMode then (C.accVal as (v + 1)).emod d else C.accVal as (v + 1))
    (hDvdAcc : d ∣ C.accEval ctx as) :
    (C.decodeFact fs idx).holds ctx := by
  unfold Fact.holds
  simp only [hkind, hdiv, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
  refine ⟨hdPos, ?_⟩
  cases modMode
  · rw [C.accEval_eq_fact ctx as fs idx (by simpa using h0) (fun v hv' => by simpa using hv v hv')]
    exact hDvdAcc
  · exact C.accEval_dvd_mod_fact ctx as fs idx d
      (by simpa using h0) (fun v hv' => by simpa using hv v hv') hDvdAcc

public theorem ceildiv_rule_holds (C : GrindScalarCoeff) (ctx : Context)
    (fs0 fs' : List (BitVec 64)) (srcId dstIdx : Nat) (d : Int)
    (hdPos : 0 < d)
    (hsrcHolds : (C.decodeFact fs0 srcId).holds ctx)
    (hkind : (C.decodeFact fs' dstIdx).kind = (C.decodeFact fs0 srcId).kind)
    (hcoeffs : ∀ v, v < C.nVars →
      (C.decodeFact fs0 srcId).coeffs.getD v 0 = d * (C.decodeFact fs' dstIdx).coeffs.getD v 0)
    (hbody :
      ((C.decodeFact fs0 srcId).kind = 0 ∧
        (C.decodeFact fs' dstIdx).const = ceilDivInt (C.decodeFact fs0 srcId).const d) ∨
      ((C.decodeFact fs0 srcId).kind = 1 ∧
        (C.decodeFact fs0 srcId).const = d * (C.decodeFact fs' dstIdx).const) ∨
      ((C.decodeFact fs0 srcId).kind = 2 ∧
        (C.decodeFact fs0 srcId).const = d * (C.decodeFact fs' dstIdx).const ∧
        (C.decodeFact fs0 srcId).div = d * (C.decodeFact fs' dstIdx).div ∧
        0 < (C.decodeFact fs' dstIdx).div)) :
    (C.decodeFact fs' dstIdx).holds ctx := by
  have hl0 := C.decodeFact_coeffs_len fs0 srcId
  have hl1 := C.decodeFact_coeffs_len fs' dstIdx
  refine ceilDiv_sound ctx (C.decodeFact fs0 srcId) (C.decodeFact fs' dstIdx) d
    hdPos hsrcHolds hkind (hl0.trans hl1.symm) (fun v hv => ?_) hbody
  have hvN : v < C.nVars := hl0 ▸ hv
  have hv1 : v < (C.decodeFact fs' dstIdx).coeffs.length := hl1.symm ▸ hvN
  have h := hcoeffs v hvN
  simpa [List.getD_eq_getElem?_getD, hv, hv1] using h

public theorem dvdtight_rule_holds (C : GrindScalarCoeff) (ctx : Context)
    (fs0 fs' : List (BitVec 64)) (idDvd idLe dstIdx : Nat) (t g : Int)
    (hgPos : 0 < g)
    (hkDvd : (C.decodeFact fs0 idDvd).kind = 2)
    (hkLe : (C.decodeFact fs0 idLe).kind = 0)
    (hkOut : (C.decodeFact fs' dstIdx).kind = 0)
    (hDvdHolds : (C.decodeFact fs0 idDvd).holds ctx)
    (hLeHolds : (C.decodeFact fs0 idLe).holds ctx)
    (hgd : g ∣ (C.decodeFact fs0 idDvd).div)
    (houtCoeffs : ∀ v, v < C.nVars →
      (C.decodeFact fs' dstIdx).coeffs.getD v 0 = (C.decodeFact fs0 idLe).coeffs.getD v 0)
    (hcoeffDvd : ∀ v, v < C.nVars →
      g ∣ ((C.decodeFact fs0 idLe).coeffs.getD v 0 -
        t * (C.decodeFact fs0 idDvd).coeffs.getD v 0))
    (hconst : (C.decodeFact fs' dstIdx).const = (C.decodeFact fs0 idLe).const +
      let r := ((C.decodeFact fs0 idLe).const - t * (C.decodeFact fs0 idDvd).const).emod g
      if r = 0 then 0 else g - r) :
    (C.decodeFact fs' dstIdx).holds ctx := by
  have hlLe := C.decodeFact_coeffs_len fs0 idLe
  have hlDvd := C.decodeFact_coeffs_len fs0 idDvd
  have hlOut := C.decodeFact_coeffs_len fs' dstIdx
  refine dvdTight_sound ctx (C.decodeFact fs0 idDvd) (C.decodeFact fs0 idLe)
    (C.decodeFact fs' dstIdx) t g hgPos hkDvd hkLe hkOut hDvdHolds hLeHolds hgd
    (hlLe.trans hlDvd.symm) ?_ ?_ hconst
  · refine List.ext_getElem (hlOut.trans hlLe.symm) fun v hv1 hv2 => ?_
    have hvN : v < C.nVars := hlOut ▸ hv1
    have h := houtCoeffs v hvN
    simpa [List.getD_eq_getElem?_getD, hv1, hv2] using h
  · intro v hvLe
    have hvN : v < C.nVars := hlLe ▸ hvLe
    have hvDvd : v < (C.decodeFact fs0 idDvd).coeffs.length := hlDvd.symm ▸ hvN
    have h := hcoeffDvd v hvN
    simpa [List.getD_eq_getElem?_getD, hvLe, hvDvd] using h

/-! ## 4. Unified Rules 5–6 (`Branch`, `Unsat`, & Derived-Fact `SemInv` Transitions) -/

public theorem semInv_append_fact (C : GrindScalarCoeff) (ctx : Context)
    (fs fs' bs : List (BitVec 64)) (nFacts sp : Nat)
    (hnfLt : nFacts < C.maxFacts)
    (hFPre : ∀ i, i < nFacts → C.decodeFact fs' i = C.decodeFact fs i)
    (hFWf' : ∀ i, i < nFacts + 1 → C.factWf fs' i)
    (hSound : (∀ i, i < nFacts → (C.decodeFact fs i).holds ctx) →
      (C.decodeFact fs' nFacts).holds ctx)
    (hInv : C.SemInv ctx fs nFacts bs sp) :
    C.SemInv ctx fs' (nFacts + 1) bs sp := by
  rcases hInv with ⟨_, hBWf, hStackWf, hSInv⟩
  have ⟨hStackWf', hSInv'⟩ := stackInv_append_derived ctx
    (C.decodeFacts fs) (C.decodeFacts fs') nFacts (C.decodeBStack bs) sp
    (C.decodeFact fs' nFacts) hStackWf hSInv
    (fun i hi => by
      rw [C.decodeFacts_getD fs' (Nat.lt_trans hi hnfLt),
        C.decodeFacts_getD fs (Nat.lt_trans hi hnfLt)]
      exact hFPre i hi)
    (C.decodeFacts_getD fs' hnfLt)
    (fun hAll => hSound fun i hi => by
      have h := hAll i hi
      rwa [C.decodeFacts_getD fs (Nat.lt_trans hi hnfLt)] at h)
  exact ⟨hFWf', hBWf, hStackWf', hSInv'⟩

public theorem branch_rule_sem (C : GrindScalarCoeff) (ctx : Context)
    (fs fs' bs bs' : List (BitVec 64)) (nFacts sp : Nat)
    (hnfLt : nFacts < C.maxFacts) (hspLt : sp < C.maxDepth)
    (hFPre : ∀ i, i < nFacts → C.decodeFact fs' i = C.decodeFact fs i)
    (hBPre : ∀ j, j < sp → C.decodeFrame bs' j = C.decodeFrame bs j)
    (hFWf' : ∀ i, i < nFacts + 1 → C.factWf fs' i)
    (hBWf' : ∀ j, j < sp + 1 → C.frameWf bs' j)
    (hLhsKind : (C.decodeFact fs' nFacts).kind = 0)
    (hRhsSaved : (C.decodeFrame bs' sp).savedN = nFacts)
    (hRhsKind : (C.decodeFrame bs' sp).rhs.kind = 0)
    (hRhsConst : (C.decodeFrame bs' sp).rhs.const = -(C.decodeFact fs' nFacts).const + 1)
    (hRhsLen : (C.decodeFrame bs' sp).rhs.coeffs.length = C.nVars)
    (hRhsNeg : ∀ v, v < C.nVars →
      (C.decodeFrame bs' sp).rhs.coeffs.getD v 0 = -(C.decodeFact fs' nFacts).coeffs.getD v 0)
    (hInv : C.SemInv ctx fs nFacts bs sp) :
    C.SemInv ctx fs' (nFacts + 1) bs' (sp + 1) := by
  rcases hInv with ⟨_, _, hStackWf, hSInv⟩
  have hlLhs := C.decodeFact_coeffs_len fs' nFacts
  have ⟨hStackWf', hSInv'⟩ := branch_sound ctx
    (C.decodeFacts fs) (C.decodeFacts fs') nFacts
    (C.decodeBStack bs) (C.decodeBStack bs') sp
    (C.decodeFact fs' nFacts) (C.decodeFrame bs' sp).rhs
    hStackWf hSInv (by rw [C.decodeBStack_length]; exact hspLt)
    hLhsKind hRhsKind hRhsConst (hlLhs.trans hRhsLen.symm)
    (fun v hv => by
      have hvN : v < C.nVars := hlLhs ▸ hv
      have hvR : v < (C.decodeFrame bs' sp).rhs.coeffs.length := hRhsLen.symm ▸ hvN
      have h := hRhsNeg v hvN
      simpa [List.getD_eq_getElem?_getD, hv, hvR] using h)
    (fun i hi => by
      rw [C.decodeFacts_getD fs' (Nat.lt_trans hi hnfLt),
        C.decodeFacts_getD fs (Nat.lt_trans hi hnfLt)]
      exact hFPre i hi)
    (C.decodeFacts_getD fs' hnfLt)
    (fun j hj => by
      rw [C.decodeBStack_getD bs' (Nat.lt_trans hj hspLt),
        C.decodeBStack_getD bs (Nat.lt_trans hj hspLt)]
      exact hBPre j hj)
    (by
      rw [C.decodeBStack_getD bs' hspLt]
      cases hfr : C.decodeFrame bs' sp with
      | mk sn rhs =>
        have h1 : sn = nFacts := by rw [← hRhsSaved, hfr]
        rw [h1])
  exact ⟨hFWf', hBWf', hStackWf', hSInv'⟩

public theorem bstackLtMax_push (C : GrindScalarCoeff) (bs bs' : List (BitVec 64))
    (nFacts sp : Nat) (hnfLt : nFacts < C.maxFacts)
    (hBPre : ∀ j, j < sp → C.decodeFrame bs' j = C.decodeFrame bs j)
    (hNew : (bs'.getD (sp * (C.factStride + 1)) 0#64).toNat = nFacts)
    (hPre : C.BStackLtMax bs sp) :
    C.BStackLtMax bs' (sp + 1) := by
  intro j hj
  by_cases hlt : j < sp
  · have hfr := congrArg BranchFrame.savedN (hBPre j hlt)
    rw [C.decodeFrame_savedN bs' j, C.decodeFrame_savedN bs j] at hfr
    rw [hfr]; exact hPre j hlt
  · have heq : j = sp := by omega
    rw [heq, hNew]; exact hnfLt

public theorem bnBStackBounds_push (bs bs' : List (BitVec 64)) (nVars ss fstr nFacts sp : Nat)
    (hBPre : ∀ j, j < sp → decodeBnFrame bs' nVars ss fstr j = decodeBnFrame bs nVars ss fstr j)
    (hNew : (bs'.getD (sp * (fstr + 1)) 0#64).toNat = nFacts)
    (hPre : BnBStackBounds bs fstr nFacts sp) :
    BnBStackBounds bs' fstr (nFacts + 1) (sp + 1) := by
  have hSaved : ∀ j, j < sp →
      (bs'.getD (j * (fstr + 1)) 0#64).toNat = (bs.getD (j * (fstr + 1)) 0#64).toNat :=
    fun j hj => congrArg BranchFrame.savedN (hBPre j hj)
  refine ⟨fun j hj => ?_, fun j k hjk hk => ?_⟩
  · by_cases hlt : j < sp
    · rw [hSaved j hlt]; exact Nat.lt_succ_of_lt (hPre.1 j hlt)
    · rw [show j = sp by omega, hNew]; exact Nat.lt_succ_self _
  · by_cases hlt : k < sp
    · rw [hSaved j (Nat.lt_trans hjk hlt), hSaved k hlt]; exact hPre.2 j k hjk hlt
    · rw [hSaved j (by omega), show k = sp by omega, hNew]; exact hPre.1 j (by omega)

public theorem bnBStackBounds_pop (bs : List (BitVec 64)) (fstr nFacts sp : Nat)
    (hspPos : 0 < sp) (hPre : BnBStackBounds bs fstr nFacts sp) :
    let savedN := (bs.getD ((sp - 1) * (fstr + 1)) 0#64).toNat
    savedN < nFacts ∧ BnBStackBounds bs fstr (savedN + 1) (sp - 1) := by
  refine ⟨hPre.1 (sp - 1) (by omega),
    ⟨fun j hj => Nat.lt_succ_of_lt (hPre.2 j (sp - 1) hj (by omega)),
      fun j k hjk hk => hPre.2 j k hjk (by omega)⟩⟩

public theorem unsat_fact_contra (C : GrindScalarCoeff) (fs : List (BitVec 64)) (id : Nat)
    (hZero : ∀ v, v < C.nVars → (C.decodeFact fs id).coeffs.getD v 0 = 0)
    (hContra :
      ((C.decodeFact fs id).kind = 0 ∧ 0 < (C.decodeFact fs id).const) ∨
      ((C.decodeFact fs id).kind = 1 ∧ (C.decodeFact fs id).const ≠ 0) ∨
      ((C.decodeFact fs id).kind = 2 ∧
        0 < (C.decodeFact fs id).div ∧ ¬ ((C.decodeFact fs id).div ∣ (C.decodeFact fs id).const))) :
    ∀ ctx, ¬ (C.decodeFact fs id).holds ctx := by
  intro ctx
  have hlen := C.decodeFact_coeffs_len fs id
  refine Cutsat.unsat_fact_false ctx (C.decodeFact fs id) (fun v hv => ?_) hContra
  have hvN : v < C.nVars := hlen ▸ hv
  have h := hZero v hvN
  simpa [List.getD_eq_getElem?_getD, hv] using h

public theorem unsat_root_sem (C : GrindScalarCoeff) (ctx : Context)
    (fs bs : List (BitVec 64)) (nFacts id : Nat)
    (hidLt : id < nFacts) (hnfLe : nFacts ≤ C.maxFacts)
    (hContra : ¬ (C.decodeFact fs id).holds ctx)
    (hInv : C.SemInv ctx fs nFacts bs 0) : False :=
  Cutsat.unsat_root_false ctx (C.decodeFacts fs) nFacts (C.decodeBStack bs) id hidLt hInv.2.2.2
    (by rw [C.decodeFacts_getD fs (Nat.lt_of_lt_of_le hidLt hnfLe)]; exact hContra)

public theorem unsat_pop_sem (C : GrindScalarCoeff) (ctx : Context)
    (fs fs' bs : List (BitVec 64)) (nFacts sp id savedN : Nat)
    (hspPos : 0 < sp) (hspLe : sp ≤ C.maxDepth)
    (hidLt : id < nFacts) (hnfLe : nFacts ≤ C.maxFacts) (hsnLt : savedN < C.maxFacts)
    (hSavedEq : (C.decodeFrame bs (sp - 1)).savedN = savedN)
    (hContra : ¬ (C.decodeFact fs id).holds ctx)
    (hFPre : ∀ i, i < savedN → C.decodeFact fs' i = C.decodeFact fs i)
    (hFNew : C.decodeFact fs' savedN = (C.decodeFrame bs (sp - 1)).rhs)
    (hFWf' : ∀ i, i < savedN + 1 → C.factWf fs' i)
    (hInv : C.SemInv ctx fs nFacts bs sp) :
    C.SemInv ctx fs' (savedN + 1) bs (sp - 1) := by
  rcases hInv with ⟨_, hBWf, hStackWf, hSInv⟩
  have hTopEq := C.decodeBStack_getD bs (j := sp - 1) (by omega)
  have hPop := Cutsat.unsat_pop_sound ctx
    (C.decodeFacts fs) (C.decodeFacts fs') nFacts (C.decodeBStack bs) sp id
    hspPos hidLt hStackWf hSInv
    (by rw [C.decodeFacts_getD fs (Nat.lt_of_lt_of_le hidLt hnfLe)]; exact hContra)
    (fun i hi => by
      rw [hTopEq, hSavedEq] at hi
      rw [C.decodeFacts_getD fs' (Nat.lt_trans hi hsnLt),
        C.decodeFacts_getD fs (Nat.lt_trans hi hsnLt)]
      exact hFPre i hi)
    (by rw [hTopEq, hSavedEq, C.decodeFacts_getD fs' hsnLt]; exact hFNew)
  rw [hTopEq, hSavedEq] at hPop
  exact ⟨hFWf', fun j hj => hBWf j (by omega), hPop.1, hPop.2⟩

public theorem check_init_semInv (C : GrindScalarCoeff) (ctx : Context)
    (fs bs : List (BitVec 64)) (nHyps : Nat)
    (hnhLe : nHyps ≤ C.maxFacts)
    (hFWf : ∀ i, i < nHyps → C.factWf fs i)
    (hHolds : ∀ i, i < nHyps → (C.decodeFact fs i).holds ctx) :
    C.SemInv ctx fs nHyps bs 0 :=
  ⟨hFWf, fun _ hj => absurd hj (Nat.not_lt_zero _),
    ⟨by rw [C.decodeBStack_length]; exact Nat.zero_le _,
      fun _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩,
    Or.inl fun i hi => by
      rw [C.decodeFacts_getD fs (Nat.lt_of_lt_of_le hi hnhLe)]
      exact hHolds i hi⟩

end GrindScalarCoeff

/-! ## 5. Shared Signed-Magnitude Arithmetic & `Prob` Wire-Loading Lemmas -/

/-- Canonical `(neg, mag)` signed integer value used by both `BitVec 64` and `LcnfC0BigNum`. -/
@[expose] public def signedInt (neg : Bool) (mag : Nat) : Int :=
  if neg then -Int.ofNat mag else Int.ofNat mag

public theorem signedInt_pos {mag : Nat} (hpos : 0 < mag) :
    0 < signedInt false mag := Int.ofNat_lt.mpr hpos

public theorem signedInt_ne_zero (neg : Bool) {mag : Nat} (hpos : 0 < mag) :
    signedInt neg mag ≠ 0 := by
  have hne : (mag : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hpos)
  cases neg
  · exact hne
  · exact Int.neg_ne_zero.mpr hne

public theorem signedInt_not_dvd_of_mod_ne (neg : Bool) {mag d : Nat} (hmod : mag % d ≠ 0) :
    ¬ (Int.ofNat d ∣ signedInt neg mag) := by
  have hnd : ¬ (d ∣ mag) := fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)
  intro hdvd
  cases neg
  · exact hnd (Int.ofNat_dvd.mp hdvd)
  · exact hnd (Int.ofNat_dvd.mp (Int.dvd_neg.mp hdvd))

public theorem signedInt_dvd_mul_of_mag_eq (wNeg : Bool) {wMag fDiv qMag dMag : Nat}
    (hmul : wMag * fDiv = qMag * dMag) :
    Int.ofNat dMag ∣ signedInt wNeg wMag * Int.ofNat fDiv := by
  have hZ : (wMag : Int) * (fDiv : Int) = (dMag : Int) * (qMag : Int) := by
    change ((wMag * fDiv : Nat) : Int) = ((dMag * qMag : Nat) : Int)
    rw [hmul, Nat.mul_comm]
  cases wNeg
  · exact ⟨Int.ofNat qMag, hZ⟩
  · exact ⟨-Int.ofNat qMag, by
      change -(wMag : Int) * (fDiv : Int) = (dMag : Int) * -(qMag : Int)
      rw [Int.neg_mul, Int.mul_neg, hZ]⟩

public theorem signedInt_exact_div (aNeg : Bool) {aMag dVal : Nat} (hrem : aMag % dVal = 0) :
    signedInt aNeg aMag = Int.ofNat dVal * signedInt aNeg (aMag / dVal) := by
  have hdm : dVal * (aMag / dVal) = aMag := by have := Nat.div_add_mod aMag dVal; omega
  cases aNeg
  · dsimp [signedInt]
    change (aMag : Int) = (dVal : Int) * ((aMag / dVal : Nat) : Int)
    rw [← Int.natCast_mul, hdm]
  · dsimp [signedInt]
    change -(aMag : Int) = (dVal : Int) * -((aMag / dVal : Nat) : Int)
    rw [Int.mul_neg, ← Int.natCast_mul, hdm]

public theorem signedInt_zero_eq (neg : Bool) : signedInt neg 0 = 0 := by
  cases neg <;> rfl

public theorem signedInt_ceilDiv_pos_rem {cMag dVal : Nat} (hdPos : 0 < dVal)
    (hremNe : cMag % dVal ≠ 0) :
    Int.ofNat (cMag / dVal + 1) = ceilDivInt (signedInt false cMag) (Int.ofNat dVal) := by
  have hdm : Int.ofNat cMag =
      Int.ofNat (cMag / dVal) * Int.ofNat dVal + Int.ofNat (cMag % dVal) := by
    have h := Nat.div_add_mod cMag dVal; rw [Nat.mul_comm] at h; exact (congrArg Int.ofNat h).symm
  have hrNe : Int.ofNat (cMag % dVal) ≠ 0 := fun h => hremNe (Int.ofNat.inj h)
  have hdInt : (0 : Int) < Int.ofNat dVal := Int.ofNat_lt.mpr hdPos
  have hr0 : (0 : Int) ≤ Int.ofNat (cMag % dVal) := Int.natCast_nonneg _
  have hrd : Int.ofNat (cMag % dVal) < Int.ofNat dVal := Int.ofNat_lt.mpr (Nat.mod_lt cMag hdPos)
  change Int.ofNat (cMag / dVal + 1) = ceilDivInt (Int.ofNat cMag) (Int.ofNat dVal)
  rw [ceilDivInt_of_nonneg hdInt hr0 hrd hdm]
  simp only [hrNe, ↓reduceIte]; rfl

public theorem signedInt_ceilDiv_else (cNeg : Bool) {cMag dVal : Nat} (hdPos : 0 < dVal)
    (hElse : cNeg = true ∨ cMag % dVal = 0) :
    signedInt cNeg (cMag / dVal) = ceilDivInt (signedInt cNeg cMag) (Int.ofNat dVal) := by
  have hdInt : (0 : Int) < Int.ofNat dVal := Int.ofNat_lt.mpr hdPos
  cases cNeg
  · have hrem0 : cMag % dVal = 0 := hElse.resolve_left Bool.false_ne_true
    have hdm : Int.ofNat cMag = Int.ofNat (cMag / dVal) * Int.ofNat dVal + 0 := by
      have h := Nat.div_add_mod cMag dVal; rw [hrem0, Nat.add_zero, Nat.mul_comm] at h
      rw [Int.add_zero]; exact (congrArg Int.ofNat h).symm
    change Int.ofNat (cMag / dVal) = ceilDivInt (Int.ofNat cMag) (Int.ofNat dVal)
    rw [ceilDivInt_of_nonneg hdInt (Int.le_refl _) hdInt hdm]; simp only [↓reduceIte]
  · have hdm : -(-Int.ofNat cMag) =
        Int.ofNat (cMag / dVal) * Int.ofNat dVal + Int.ofNat (cMag % dVal) := by
      rw [Int.neg_neg]; have h := Nat.div_add_mod cMag dVal; rw [Nat.mul_comm] at h
      exact (congrArg Int.ofNat h).symm
    have hr0 : (0 : Int) ≤ Int.ofNat (cMag % dVal) := Int.natCast_nonneg _
    have hrd : Int.ofNat (cMag % dVal) < Int.ofNat dVal := Int.ofNat_lt.mpr (Nat.mod_lt cMag hdPos)
    change -Int.ofNat (cMag / dVal) = ceilDivInt (-Int.ofNat cMag) (Int.ofNat dVal)
    rw [ceilDivInt_of_neg hdInt hr0 hrd hdm]

public theorem parseTermsW_succ_right (ws : List (BitVec 64)) :
    ∀ (off n : Nat),
      parseTermsW ws off (n + 1) =
        parseTermsW ws off n ++
          [((ws.getD (off + 2 * n) 0#64).toNat, (ws.getD (off + 2 * n + 1) 0#64).toInt)]
  | off, 0 => by simp [parseTermsW]
  | off, n + 1 => by
    unfold parseTermsW
    rw [parseTermsW_succ_right ws (off + 2) n]
    simp only [List.cons_append, show off + 2 + 2 * n = off + 2 * (n + 1) by omega]

public theorem evalTermsList_append (ctx : Context) :
    ∀ (c : Int) (ts : List (Nat × Int)) (v : Nat) (a : Int),
      evalTermsList ctx c (ts ++ [(v, a)]) = evalTermsList ctx c ts + a * ctx.get v
  | _, [], _, _ => by simp [evalTermsList]; omega
  | c, (_, _) :: rest, v, a => by
    simp only [List.cons_append, evalTermsList, evalTermsList_append ctx c rest v a]; omega

public theorem parseHypsW_append (ws : List (BitVec 64)) (nVars : Nat) :
    ∀ (n1 n2 off1 off2 off3 : Nat) (hs1 hs2 : List LiaHyp),
      parseHypsW ws nVars off1 n1 = some (hs1, off2) →
      parseHypsW ws nVars off2 n2 = some (hs2, off3) →
      parseHypsW ws nVars off1 (n1 + n2) = some (hs1 ++ hs2, off3)
  | 0, n2, off1, off2, off3, hs1, hs2, h1, h2 => by
    simp only [parseHypsW, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩; simpa [Nat.zero_add] using h2
  | n1 + 1, n2, off1, off2, off3, hs1, hs2, h1, h2 => by
    rw [show n1 + 1 + n2 = (n1 + n2) + 1 by omega]
    unfold parseHypsW at h1 ⊢; dsimp only at h1 ⊢
    split at h1
    · rename_i h3
      split at h1
      · rename_i hcond
        split at h1
        · rename_i hall
          cases hm : parseHypsW ws nVars
            (off1 + 3 + 2 * ((ws.getD off1 0#64).toNat / 256)) n1 with
          | none => rw [hm] at h1; cases h1
          | some p =>
            rcases p with ⟨rest, end1⟩
            rw [hm] at h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl⟩
            have hih := parseHypsW_append ws nVars n1 n2
              (off1 + 3 + 2 * ((ws.getD off1 0#64).toNat / 256)) end1 off3 rest hs2 hm h2
            rw [ite_eq_left_of_eq_true _ _ (eq_true h3),
              ite_eq_left_of_eq_true _ _ (eq_true hcond),
              ite_eq_left_of_eq_true _ _ (eq_true hall), hih]
            rfl
        · cases h1
      · cases h1
    · cases h1

public theorem parseHypsW_one (ws : List (BitVec 64)) (nVars off : Nat)
    (h3 : off + 3 ≤ ws.length)
    (hkind : (ws.getD off 0#64).toNat % 256 ≤ 2)
    (hdiv : (ws.getD off 0#64).toNat % 256 = 2 → 0 < (ws.getD (off + 2) 0#64).toNat)
    (hbnd : off + 3 + 2 * ((ws.getD off 0#64).toNat / 256) ≤ ws.length)
    (hall : (parseTermsW ws (off + 3) ((ws.getD off 0#64).toNat / 256)).all
      (fun p => decide (p.1 < nVars)) = true) :
    parseHypsW ws nVars off 1 =
      some ([⟨(ws.getD off 0#64).toNat % 256,
              (ws.getD (off + 2) 0#64).toNat,
              (ws.getD (off + 1) 0#64).toInt,
              parseTermsW ws (off + 3) ((ws.getD off 0#64).toNat / 256)⟩],
            off + 3 + 2 * ((ws.getD off 0#64).toNat / 256)) := by
  unfold parseHypsW; dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true h3),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨hkind, hdiv, hbnd⟩),
    ite_eq_left_of_eq_true _ _ (eq_true hall)]
  rfl

public theorem hw0_kind_nterms (hw0 : BitVec 64) :
    (hw0 &&& 255#64).toNat = hw0.toNat % 256 ∧
    (hw0 >>> 8#64).toNat = hw0.toNat / 256 := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  · change (hw0 >>> (8 : Nat)).toNat = hw0.toNat / 2 ^ 8
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

end LeanQbe.T.Examples.GrindCheckers.Cutsat
