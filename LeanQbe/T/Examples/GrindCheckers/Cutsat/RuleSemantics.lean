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

private theorem ite_T {α : Type _} {p : Prop} [inst : Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  cases inst with | isTrue _ => rfl | isFalse hc => exact absurd h hc

private theorem ite_F {α : Type _} {p : Prop} [inst : Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := by
  cases inst with | isTrue hc => exact absurd hc h | isFalse _ => rfl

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
  dsimp only [decodeFacts]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

private theorem decodeBStack_getD (C : GrindScalarCoeff) (bs : List (BitVec 64)) {j : Nat}
    (hj : j < C.maxDepth) :
    (C.decodeBStack bs).getD j ⟨0, ⟨99, 0, 0, []⟩⟩ = C.decodeFrame bs j := by
  dsimp only [decodeBStack]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl

private theorem decodeBStack_length (C : GrindScalarCoeff) (bs : List (BitVec 64)) :
    (C.decodeBStack bs).length = C.maxDepth := by
  dsimp only [decodeBStack]; rw [List.length_map, List.length_range]

private theorem getD0_eq_getElem_int (xs : List Int) {v : Nat} (hv : v < xs.length) :
    xs.getD v 0 = xs[v] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]; rfl

private theorem int_add_swap4 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc, Int.add_left_comm b c d, ← Int.add_assoc]

private theorem int_sub_add_distrib (a b c d : Int) : (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [Int.sub_eq_add_neg, Int.neg_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    int_add_swap4]

private theorem int_emod_sub_self (x d : Int) : x % d - x = d * -(x / d) := by
  rw [Int.mul_neg, Int.sub_eq_iff_eq_add, Int.add_comm, ← Int.sub_eq_add_neg]
  exact (Int.sub_eq_iff_eq_add.mpr (Int.add_comm _ _ ▸ (Int.mul_ediv_add_emod x d).symm)).symm

public theorem fastSemInv_iff (ctx : Context) (ms fs bs : List (BitVec 64)) :
    FastSemInv ctx ms fs bs ↔
      (GrindScalarCoeff.i64 (ms.getD 0 0#64).toNat (ms.getD 2 0#64).toNat
        (ms.getD 4 0#64).toNat (ms.getD 5 0#64).toNat).SemInv
        ctx fs (ms.getD 1 0#64).toNat bs (ms.getD 3 0#64).toNat :=
  ⟨fun h => ⟨fun _ _ => trivial, fun _ _ => trivial, h.1, h.2⟩, fun h => ⟨h.2.2.1, h.2.2.2⟩⟩

public theorem bnSemInv_eq (ctx : Context) (ms fs bs : List (BitVec 64)) :
    BnSemInv ctx ms fs bs =
      (GrindScalarCoeff.bigNum (ms.getD 0 0#64).toNat (ms.getD 2 0#64).toNat
        (ms.getD 4 0#64).toNat (ms.getD 5 0#64).toNat (ms.getD 6 0#64).toNat
        (ms.getD 7 0#64).toNat (ms.getD 8 0#64).toNat (ms.getD 9 0#64).toNat).SemInv
        ctx fs (ms.getD 1 0#64).toNat bs (ms.getD 3 0#64).toNat := rfl

/-! ## 2. Accumulator Evaluation Laws (`accEval`) -/

public theorem accEval_zero (C : GrindScalarCoeff) (ctx : Context) (as : List (BitVec 64))
    (hz : ∀ s, s < C.nVars + 1 → C.accVal as s = 0) : C.accEval ctx as = 0 := by
  dsimp only [accEval]
  rw [hz 0 (Nat.zero_lt_succ _), dotEval_zero_of_forall]
  · rfl
  · intro v hv
    rw [List.length_map, List.length_range] at hv
    rw [List.getElem_map, List.getElem_range]; exact hz (v + 1) (Nat.succ_lt_succ hv)

public theorem accEval_add_mul (C : GrindScalarCoeff) (ctx : Context) (as as' : List (BitVec 64))
    (f : Fact) (w : Int) (hfLen : f.coeffs.length = C.nVars)
    (h0 : C.accVal as' 0 = C.accVal as 0 + w * f.const)
    (hv : ∀ v, v < C.nVars → C.accVal as' (v + 1) = C.accVal as (v + 1) + w * f.coeffs.getD v 0) :
    C.accEval ctx as' = C.accEval ctx as + w * f.eval ctx := by
  dsimp only [accEval, Fact.eval]
  have hlen : ((List.range C.nVars).map fun v => C.accVal as (v + 1)).length = f.coeffs.length := by
    rw [List.length_map, List.length_range, hfLen]
  have hlen' : ((List.range C.nVars).map fun v => C.accVal as' (v + 1)).length =
      f.coeffs.length := by rw [List.length_map, List.length_range, hfLen]
  have hdot : dotEval ctx ((List.range C.nVars).map fun v => C.accVal as' (v + 1)) =
      dotEval ctx ((List.range C.nVars).map fun v => C.accVal as (v + 1)) +
        w * dotEval ctx f.coeffs := by
    refine dotEval_add_mul ctx w _ f.coeffs _ hlen hlen' fun v hvLt => ?_
    rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_range,
      ← getD0_eq_getElem_int f.coeffs hvLt]
    exact hv v (hfLen ▸ hvLt)
  rw [h0, hdot, Int.mul_add]; exact int_add_swap4 _ _ _ _

private theorem accEval_eq_fact (C : GrindScalarCoeff) (ctx : Context) (as fs : List (BitVec 64))
    (idx : Nat) (h0 : (C.decodeFact fs idx).const = C.accVal as 0)
    (hv : ∀ v, v < C.nVars → (C.decodeFact fs idx).coeffs.getD v 0 = C.accVal as (v + 1)) :
    (C.decodeFact fs idx).eval ctx = C.accEval ctx as := by
  dsimp only [Fact.eval, accEval]; rw [h0]; congr 1
  have hlen := C.decodeFact_coeffs_len fs idx
  refine dotEval_ext ctx _ _ (by rw [hlen, List.length_map, List.length_range]) fun v hvLt => ?_
  rw [List.getElem_map, List.getElem_range, ← getD0_eq_getElem_int _ hvLt]
  exact hv v (hlen ▸ hvLt)

private theorem accEval_dvd_mod_fact (C : GrindScalarCoeff) (ctx : Context)
    (as fs : List (BitVec 64)) (idx : Nat) (d : Int)
    (h0 : (C.decodeFact fs idx).const = (C.accVal as 0).emod d)
    (hv : ∀ v, v < C.nVars →
      (C.decodeFact fs idx).coeffs.getD v 0 = (C.accVal as (v + 1)).emod d)
    (hdvd : d ∣ C.accEval ctx as) :
    d ∣ (C.decodeFact fs idx).eval ctx := by
  have hmodSub : ∀ x : Int, d ∣ (x.emod d - x) := fun x => ⟨-(x / d), int_emod_sub_self x d⟩
  rw [← Int.sub_add_cancel ((C.decodeFact fs idx).eval ctx) (C.accEval ctx as), Int.add_comm]
  apply Int.dvd_add hdvd
  dsimp only [Fact.eval, accEval]; rw [int_sub_add_distrib]
  have hlen := C.decodeFact_coeffs_len fs idx
  refine Int.dvd_add (h0.symm ▸ hmodSub _)
    (dotEval_dvd_sub ctx d _ _ (by rw [hlen, List.length_map, List.length_range]) fun v hvLt => ?_)
  rw [List.getElem_map, List.getElem_range, ← getD0_eq_getElem_int _ hvLt, hv v (hlen ▸ hvLt)]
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
    · dsimp only [Fact.holds] at hfHolds; rw [hfk0] at hfHolds
      exact Int.add_nonpos hle (Int.mul_nonpos_of_nonneg_of_nonpos hw0 hfHolds)
    · dsimp only [Fact.holds] at hfHolds; rw [hfk1] at hfHolds
      rw [hfHolds, Int.mul_zero, Int.add_zero]; exact hle
    · exact absurd (hk0.symm.trans hk1) (by decide)
  · have heq := hInv.2 hk1
    rcases hok with ⟨hk0, _⟩ | ⟨_, hfk1⟩
    · exact absurd (hk0.symm.trans hk1) (by decide)
    · dsimp only [Fact.holds] at hfHolds; rw [hfk1] at hfHolds
      rw [hfHolds, Int.mul_zero, heq]; rfl

public theorem farkas_rule_holds (C : GrindScalarCoeff) (ctx : Context)
    (as fs : List (BitVec 64)) (idx outKind : Nat)
    (hokLe : outKind ≤ 1) (hkind : (C.decodeFact fs idx).kind = outKind)
    (h0 : (C.decodeFact fs idx).const = C.accVal as 0)
    (hv : ∀ v, v < C.nVars → (C.decodeFact fs idx).coeffs.getD v 0 = C.accVal as (v + 1))
    (hInv : (outKind = 0 → C.accEval ctx as ≤ 0) ∧ (outKind = 1 → C.accEval ctx as = 0)) :
    (C.decodeFact fs idx).holds ctx := by
  dsimp only [Fact.holds]; rw [hkind, C.accEval_eq_fact ctx as fs idx h0 hv]
  match outKind, hokLe, hInv with
  | 0, _, hI => exact hI.1 rfl
  | 1, _, hI => exact hI.2 rfl
  | n + 2, hle, _ => exact absurd (Nat.le_trans (Nat.le_add_left 2 n) hle) (by decide)

public theorem dvdcomb_weight_step_holds (ctx : Context) (f : Fact) (w dVal accOld : Int)
    (hfHolds : f.holds ctx) (hok : (f.kind = 2 ∧ dVal ∣ w * f.div) ∨ f.kind = 1)
    (hInv : dVal ∣ accOld) : dVal ∣ accOld + w * f.eval ctx := by
  apply Int.dvd_add hInv
  dsimp only [Fact.holds] at hfHolds
  rcases hok with ⟨hfk2, hdvdWfd⟩ | hfk1
  · rw [hfk2] at hfHolds; exact Int.dvd_trans hdvdWfd (Int.mul_dvd_mul_left w hfHolds.2)
  · rw [hfk1] at hfHolds; rw [hfHolds, Int.mul_zero]; exact Int.dvd_zero _

public theorem dvdcomb_rule_holds (C : GrindScalarCoeff) (ctx : Context)
    (as fs : List (BitVec 64)) (idx : Nat) (d : Int) (modMode : Bool)
    (hdPos : 0 < d) (hkind : (C.decodeFact fs idx).kind = 2) (hdiv : (C.decodeFact fs idx).div = d)
    (h0 : (C.decodeFact fs idx).const =
      if modMode then (C.accVal as 0).emod d else C.accVal as 0)
    (hv : ∀ v, v < C.nVars → (C.decodeFact fs idx).coeffs.getD v 0 =
      if modMode then (C.accVal as (v + 1)).emod d else C.accVal as (v + 1))
    (hDvdAcc : d ∣ C.accEval ctx as) :
    (C.decodeFact fs idx).holds ctx := by
  dsimp only [Fact.holds]; rw [hkind, hdiv]
  refine ⟨hdPos, ?_⟩
  cases modMode
  · rw [C.accEval_eq_fact ctx as fs idx h0 hv]; exact hDvdAcc
  · exact C.accEval_dvd_mod_fact ctx as fs idx d h0 hv hDvdAcc

public theorem ceildiv_rule_holds (C : GrindScalarCoeff) (ctx : Context)
    (fs0 fs' : List (BitVec 64)) (srcId dstIdx : Nat) (d : Int)
    (hdPos : 0 < d) (hsrcHolds : (C.decodeFact fs0 srcId).holds ctx)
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
  have hl0 := C.decodeFact_coeffs_len fs0 srcId; have hl1 := C.decodeFact_coeffs_len fs' dstIdx
  refine ceilDiv_sound ctx (C.decodeFact fs0 srcId) (C.decodeFact fs' dstIdx) d
    hdPos hsrcHolds hkind (hl0.trans hl1.symm) (fun v hv => ?_) hbody
  rw [← getD0_eq_getElem_int _ hv, ← getD0_eq_getElem_int _ (hl1.symm ▸ hl0 ▸ hv)]
  exact hcoeffs v (hl0 ▸ hv)

public theorem dvdtight_rule_holds (C : GrindScalarCoeff) (ctx : Context)
    (fs0 fs' : List (BitVec 64)) (idDvd idLe dstIdx : Nat) (t g : Int)
    (hgPos : 0 < g) (hkDvd : (C.decodeFact fs0 idDvd).kind = 2)
    (hkLe : (C.decodeFact fs0 idLe).kind = 0) (hkOut : (C.decodeFact fs' dstIdx).kind = 0)
    (hDvdHolds : (C.decodeFact fs0 idDvd).holds ctx) (hLeHolds : (C.decodeFact fs0 idLe).holds ctx)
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
    rw [← getD0_eq_getElem_int _ hv1, ← getD0_eq_getElem_int _ hv2]
    exact houtCoeffs v (hlOut ▸ hv1)
  · intro v hvLe
    rw [← getD0_eq_getElem_int _ hvLe, ← getD0_eq_getElem_int _ (hlDvd.symm ▸ hlLe ▸ hvLe)]
    exact hcoeffDvd v (hlLe ▸ hvLe)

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
      rw [← getD0_eq_getElem_int _ (hRhsLen.symm ▸ hlLhs ▸ hv), ← getD0_eq_getElem_int _ hv]
      exact hRhsNeg v (hlLhs ▸ hv))
    (fun i hi => by
      rw [C.decodeFacts_getD fs' (Nat.lt_trans hi hnfLt),
        C.decodeFacts_getD fs (Nat.lt_trans hi hnfLt)]; exact hFPre i hi)
    (C.decodeFacts_getD fs' hnfLt)
    (fun j hj => by
      rw [C.decodeBStack_getD bs' (Nat.lt_trans hj hspLt),
        C.decodeBStack_getD bs (Nat.lt_trans hj hspLt)]; exact hBPre j hj)
    (by
      rw [C.decodeBStack_getD bs' hspLt]
      cases hfr : C.decodeFrame bs' sp with
      | mk sn rhs => rw [show sn = nFacts from by rw [← hRhsSaved, hfr]])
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
  · rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hlt), hNew]; exact hnfLt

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
    · rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hlt), hNew]
      exact Nat.lt_succ_self _
  · by_cases hlt : k < sp
    · rw [hSaved j (Nat.lt_trans hjk hlt), hSaved k hlt]; exact hPre.2 j k hjk hlt
    · have hkEq : k = sp := Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt hlt)
      have hjLt : j < sp := hkEq ▸ hjk
      rw [hSaved j hjLt, hkEq, hNew]; exact hPre.1 j hjLt

public theorem bnBStackBounds_pop (bs : List (BitVec 64)) (fstr nFacts sp : Nat)
    (hspPos : 0 < sp) (hPre : BnBStackBounds bs fstr nFacts sp) :
    let savedN := (bs.getD ((sp - 1) * (fstr + 1)) 0#64).toNat
    savedN < nFacts ∧ BnBStackBounds bs fstr (savedN + 1) (sp - 1) :=
  have hsp1 : sp - 1 < sp := Nat.sub_lt hspPos (by decide)
  ⟨hPre.1 (sp - 1) hsp1,
    ⟨fun j hj => Nat.lt_succ_of_lt (hPre.2 j (sp - 1) hj hsp1),
     fun j k hjk hk => hPre.2 j k hjk (Nat.lt_trans hk hsp1)⟩⟩

public theorem unsat_fact_contra (C : GrindScalarCoeff) (fs : List (BitVec 64)) (id : Nat)
    (hZero : ∀ v, v < C.nVars → (C.decodeFact fs id).coeffs.getD v 0 = 0)
    (hContra :
      ((C.decodeFact fs id).kind = 0 ∧ 0 < (C.decodeFact fs id).const) ∨
      ((C.decodeFact fs id).kind = 1 ∧ (C.decodeFact fs id).const ≠ 0) ∨
      ((C.decodeFact fs id).kind = 2 ∧
        0 < (C.decodeFact fs id).div ∧ ¬ ((C.decodeFact fs id).div ∣ (C.decodeFact fs id).const))) :
    ∀ ctx, ¬ (C.decodeFact fs id).holds ctx := fun ctx => by
  have hlen := C.decodeFact_coeffs_len fs id
  refine Cutsat.unsat_fact_false ctx (C.decodeFact fs id) (fun v hv => ?_) hContra
  rw [← getD0_eq_getElem_int _ hv]; exact hZero v (hlen ▸ hv)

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
  have hsp1 : sp - 1 < sp := Nat.sub_lt hspPos (by decide)
  have hTopEq := C.decodeBStack_getD bs (j := sp - 1) (Nat.lt_of_lt_of_le hsp1 hspLe)
  have hPop := Cutsat.unsat_pop_sound ctx
    (C.decodeFacts fs) (C.decodeFacts fs') nFacts (C.decodeBStack bs) sp id
    hspPos hidLt hStackWf hSInv
    (by rw [C.decodeFacts_getD fs (Nat.lt_of_lt_of_le hidLt hnfLe)]; exact hContra)
    (fun i hi => by
      rw [hTopEq, hSavedEq] at hi
      rw [C.decodeFacts_getD fs' (Nat.lt_trans hi hsnLt),
        C.decodeFacts_getD fs (Nat.lt_trans hi hsnLt)]; exact hFPre i hi)
    (by rw [hTopEq, hSavedEq, C.decodeFacts_getD fs' hsnLt]; exact hFNew)
  rw [hTopEq, hSavedEq] at hPop
  exact ⟨hFWf', fun j hj => hBWf j (Nat.lt_trans hj hsp1), hPop.1, hPop.2⟩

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
  have hdm : dVal * (aMag / dVal) = aMag := by
    have h := Nat.div_add_mod aMag dVal; rwa [hrem, Nat.add_zero] at h
  cases aNeg
  · dsimp only [signedInt]
    change (aMag : Int) = (dVal : Int) * ((aMag / dVal : Nat) : Int)
    rw [← Int.natCast_mul, hdm]
  · dsimp only [signedInt]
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
  rw [ceilDivInt_of_nonneg hdInt hr0 hrd hdm, ite_F hrNe]; rfl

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
    rw [ceilDivInt_of_nonneg hdInt (Int.le_refl _) hdInt hdm, ite_T rfl]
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
  | off, 0 => by dsimp only [parseTermsW, Nat.mul_zero, Nat.add_zero, List.nil_append]
  | off, n + 1 => by
    change (_, _) :: parseTermsW ws (off + 2) (n + 1) =
      (_, _) :: parseTermsW ws (off + 2) n ++ _
    rw [parseTermsW_succ_right ws (off + 2) n, List.cons_append,
      show off + 2 + 2 * n = off + 2 * (n + 1) from by
        rw [Nat.mul_succ, Nat.add_comm (2 * n) 2, Nat.add_assoc]]

public theorem evalTermsList_append (ctx : Context) :
    ∀ (c : Int) (ts : List (Nat × Int)) (v : Nat) (a : Int),
      evalTermsList ctx c (ts ++ [(v, a)]) = evalTermsList ctx c ts + a * ctx.get v
  | c, [], v, a => by dsimp only [List.nil_append, evalTermsList]; exact Int.add_comm _ _
  | c, (_, _) :: rest, v, a => by
    dsimp only [List.cons_append, evalTermsList]
    rw [evalTermsList_append ctx c rest v a, Int.add_assoc]

public theorem parseHypsW_append (ws : List (BitVec 64)) (nVars : Nat) :
    ∀ (n1 n2 off1 off2 off3 : Nat) (hs1 hs2 : List LiaHyp),
      parseHypsW ws nVars off1 n1 = some (hs1, off2) →
      parseHypsW ws nVars off2 n2 = some (hs2, off3) →
      parseHypsW ws nVars off1 (n1 + n2) = some (hs1 ++ hs2, off3)
  | 0, n2, off1, off2, off3, hs1, hs2, h1, h2 => by
    dsimp only [parseHypsW] at h1
    rcases Prod.mk.inj (Option.some.inj h1) with ⟨rfl, rfl⟩
    rw [Nat.zero_add]; exact h2
  | n1 + 1, n2, off1, off2, off3, hs1, hs2, h1, h2 => by
    rw [Nat.succ_add]
    dsimp only [parseHypsW] at h1 ⊢
    by_cases h3 : off1 + 3 ≤ ws.length
    · rw [ite_T h3] at h1 ⊢
      by_cases hcond : (ws.getD off1 0#64).toNat % 256 ≤ 2 ∧
          ((ws.getD off1 0#64).toNat % 256 = 2 → 0 < (ws.getD (off1 + 2) 0#64).toNat) ∧
          off1 + 3 + 2 * ((ws.getD off1 0#64).toNat / 256) ≤ ws.length
      · rw [ite_T hcond] at h1 ⊢
        by_cases hall : (parseTermsW ws (off1 + 3) ((ws.getD off1 0#64).toNat / 256)).all
            (fun p => decide (p.1 < nVars)) = true
        · rw [ite_T hall] at h1 ⊢
          cases hm : parseHypsW ws nVars
            (off1 + 3 + 2 * ((ws.getD off1 0#64).toNat / 256)) n1 with
          | none => rw [hm] at h1; cases h1
          | some p =>
            rcases p with ⟨rest, end1⟩
            rw [hm] at h1; rcases Prod.mk.inj (Option.some.inj h1) with ⟨rfl, rfl⟩
            rw [parseHypsW_append ws nVars n1 n2
              (off1 + 3 + 2 * ((ws.getD off1 0#64).toNat / 256)) end1 off3 rest hs2 hm h2]
            rfl
        · rw [ite_F hall] at h1; cases h1
      · rw [ite_F hcond] at h1; cases h1
    · rw [ite_F h3] at h1; cases h1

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
  dsimp only [parseHypsW]
  rw [ite_T h3, ite_T ⟨hkind, hdiv, hbnd⟩, ite_T hall]

public theorem hw0_kind_nterms (hw0 : BitVec 64) :
    (hw0 &&& 255#64).toNat = hw0.toNat % 256 ∧
    (hw0 >>> 8#64).toNat = hw0.toNat / 256 := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  · change (hw0 >>> (8 : Nat)).toNat = hw0.toNat / 2 ^ 8
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

end LeanQbe.T.Examples.GrindCheckers.Cutsat
