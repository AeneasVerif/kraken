/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Groebner
public import LeanQbe.T.Examples.Flint.Spec.Groebner
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerMath
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerCert
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerComb
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof for `fmpz_mpoly_scalar_mul_fmpz` (`Flint/Proofs/GroebnerScale.lean`)

`Γ`-parametric FrameCalc WP soundness (`<= std3`, `0` `sorry`) for:
* `fmpz_mpoly_scalar_mul_fmpz_wp`: proves `fmpz_mpoly_scalar_mul_fmpz` satisfies
  `fmpzMpolyScalarMulSpec` (aliasing-safe `res = a` or disjoint, delegating to verified
  `mpoly_exp_zero` + `fmpz_mpoly_mul_term` + `fmpz_mpoly_set`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Groebner
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

private theorem mpolyMulTermSpec_zero_exp_eq_gbScale (A : FmpzMpoly) (c : Int)
    (hA : mpolyIsCanonical A) :
    mpolyMulTermSpec A c ((List.replicate A.nvars (0#32)).map BitVec.toNat) = gbScale c A := by
  unfold mpolyMulTermSpec gbScale
  congr 1; congr 1
  apply List.map_congr_left
  intro t ht
  have hlen : t.exp.length = A.nvars := (hA.1 t ht).2
  have hrep : (List.replicate A.nvars (0#32)).map BitVec.toNat = List.replicate A.nvars 0 := by
    simp [List.map_replicate]
  rw [hrep, ← hlen, mpolyExpAdd_zero_right, Int.mul_comm t.coeff c]

private theorem mpolyAtCap_load_nvars {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {alloc : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyAtCap st p P alloc ⋆ R) m) :
    mpolyIsCanonical P ∧ loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 P.nvars) := by
  obtain ⟨mA, mB, hu, hd, ⟨hcan, cPtr, ePtr, hs, cTail, eTail, _, _, _, _, _, _, _, _, hcs⟩, hB⟩ :=
    sep_iff.mp hm
  have h0 : (cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
       array64 cPtr (hs ++ cTail) ⋆
       array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail))) mA := by
    framecalc using hcs
  exact ⟨hcan, loadVal_cell64 (by
    have h1 := sep_iff.mpr ⟨mA, mB, hu, hd, h0, hB⟩
    framecalc using h1)⟩

private theorem unpack_unary_self {st : PoolState} {resPtr : BitVec 64} {A : FmpzMpoly}
    {nvRes allocRes allocA : Nat} {dRes dA : BitVec 64 → Prop} {P R : Mem 64 → Prop} {m : Mem 64}
    (hm : (P ⋆ FmpzMpolyUnaryCapPre st resPtr resPtr A nvRes allocRes allocA dRes dA ⋆ R) m) :
    nvRes = A.nvars ∧ (P ⋆ WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes ⋆ R) m := by
  simp only [FmpzMpolyUnaryCapPre, ↓reduceIte] at hm
  obtain ⟨m1, mR, hu1, hd1, hm1, hR⟩ := sep_iff.mp hm
  obtain ⟨mP, mA, hu2, hd2, hP, ⟨hnv, hDom⟩⟩ := sep_iff.mp hm1
  exact ⟨hnv, sep_iff.mpr ⟨m1, mR, hu1, hd1, sep_iff.mpr ⟨mP, mA, hu2, hd2, hP, hDom⟩, hR⟩⟩

theorem region_to_optExpArrayAt {p : BitVec 64} {nv : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hpos : 0 < nv) (hnv56 : nv < 2 ^ 56)
    (hm : (region p ((4 * nv + 7) / 8 * 8) ⋆ R) m) :
    ∃ (es : List (BitVec 32)) (Dpad : BitVec 64 → Prop),
      es.length = nv ∧
      (optExpArrayAt p nv es ⋆ MemDom Dpad ⋆ R) m ∧
      (∀ (es' : List (BitVec 32)) (R' : Mem 64 → Prop) (m' : Mem 64),
        es'.length = nv → (optExpArrayAt p nv es' ⋆ MemDom Dpad ⋆ R') m' →
        ∃ Dfull : BitVec 64 → Prop, (MemDom Dfull ⋆ R') m') := by
  have hnvNe : nv ≠ 0 := Nat.ne_of_gt hpos
  let pad := (4 * nv + 7) / 8 * 8 - 4 * nv
  have hsplit : (4 * nv + 7) / 8 * 8 = 4 * nv + pad := by omega
  rw [hsplit] at hm
  obtain ⟨mReg, mRest, hu, hd, hReg, hRest⟩ := sep_iff.mp hm
  rw [region_split (a := p) (n1 := 4 * nv) (n2 := pad) (by omega)] at hReg
  have hmSp := sep_iff.mpr ⟨mReg, mRest, hu, hd, hReg, hRest⟩
  obtain ⟨es, hlen, hmArr⟩ := region_to_array32_sep (a := p) (n := nv) (by omega)
    (by framecalc using hmSp :
      (region p (4 * nv) ⋆ (region (p + BitVec.ofNat 64 (4 * nv)) pad ⋆ R)) m)
  rw [region_eq_memDom (a := p + BitVec.ofNat 64 (4 * nv)) (n := pad) (by omega)] at hmArr
  refine ⟨es, inRange (p + BitVec.ofNat 64 (4 * nv)) pad, hlen, ?_,
    fun es' R' m' hlen' hm' => ?_⟩
  · simp only [optExpArrayAt, hnvNe, ↓reduceIte]
    framecalc using hmArr
  · simp only [optExpArrayAt, hnvNe, ↓reduceIte] at hm'
    obtain ⟨m1, m2, hu1, hd1, hArr', h2⟩ := sep_iff.mp (by framecalc using hm' :
      (array (t := i32) p es' ⋆
        (MemDom (inRange (p + BitVec.ofNat 64 (4 * nv)) pad) ⋆ R')) m')
    have hReg' : region p (4 * nv) m1 := by
      have h0 := array_to_region (by rw [show i32.bytes = 4 from rfl, hlen']; omega) hArr'
      rw [show i32.bytes = 4 from rfl, hlen'] at h0
      exact h0
    rw [region_eq_memDom (a := p) (n := 4 * nv) (by omega)] at hReg'
    have hDomPair := sep_iff.mpr ⟨m1, m2, hu1, hd1, hReg', h2⟩
    have hMerged := memDom_merge (by framecalc using hDomPair :
      (MemDom (inRange p (4 * nv)) ⋆
        MemDom (inRange (p + BitVec.ofNat 64 (4 * nv)) pad) ⋆ R') m')
    exact ⟨_, hMerged⟩

/-- **WP Soundness of `fmpz_mpoly_scalar_mul_fmpz` (`<= std3`):**
`fmpz_mpoly_scalar_mul_fmpz(ctx, res, a, c)` computes `gbScale cv A` (aliasing-safe). -/
theorem fmpz_mpoly_scalar_mul_fmpz_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hExpZero : Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec)
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec) :
    ∀ xs m Q X, fmpzMpolyScalarMulSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_scalar_mul_fmpz.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, aPtr, cH, ⟨⟩⟩ m Q X
    ⟨poolPtr, arenaPtr, st, ar, A, cv, nvRes, allocRes, allocA, dRes, dA, R,
      hst, har, hnv56, hcDen, hm, hQ⟩
  have hnv64 : A.nvars < 2 ^ 64 := by omega
  have ⟨hACan, hldNv⟩ : mpolyIsCanonical A ∧
      loadVal m i64 (aPtr + 32#64) = some (BitVec.ofNat 64 A.nvars) := by
    by_cases hEq : resPtr = aPtr
    · subst hEq
      have ⟨_, hm0⟩ := unpack_unary_self hm
      exact mpolyAtCap_load_nvars (withDom_elim (by framecalc using hm0 :
        (WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes ⋆ _) m))
    · simp only [FmpzMpolyUnaryCapPre, hEq, ↓reduceIte] at hm
      exact mpolyAtCap_load_nvars (withDom_elim (by framecalc using hm :
        (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ _) m))
  have hmUnp := mpolyCtxPtrs_unpack (by framecalc using hm :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
  have hldArena : loadVal m i64 (ctxPtr + 8#64) = some arenaPtr :=
    loadVal_cell64 (by framecalc using hmUnp)
  have hResEq : mpolyMulTermSpec A cv ((List.replicate A.nvars (0#32)).map BitVec.toNat) =
      gbScale cv A := mpolyMulTermSpec_zero_exp_eq_gbScale A cv hACan
  dsimp only [Func.wp, fmpz_mpoly_scalar_mul_fmpz, fmpz_mpoly_scalar_mul_fmpz_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 A.nvars, hldNv, arenaPtr, hldArena, ?_⟩
  intro Js hJs
  -- Common continuation inside `Js` once `zexp` is allocated (or `0` when `A.nvars = 0`)
  have hJoin : ∀ (arZ : ArenaState) (zexp : BitVec 64) (esInit : List (BitVec 32))
      (Dpad : BitVec 64 → Prop) (mZ : Mem 64),
      arZ.Wf → ar.Extends arZ →
      esInit.length = A.nvars →
      (A.nvars > 0 → zexp ≠ 0#64) →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st arZ ⋆
       optExpArrayAt zexp A.nvars esInit ⋆ MemDom Dpad ⋆
       FmpzMpolyUnaryCapPre st resPtr aPtr A nvRes allocRes allocA dRes dA ⋆ R) mZ →
      (∀ (es' : List (BitVec 32)) (R' : Mem 64 → Prop) (m' : Mem 64),
        es'.length = A.nvars → (optExpArrayAt zexp A.nvars es' ⋆ MemDom Dpad ⋆ R') m' →
        ∃ Dfull : BitVec 64 → Prop, (MemDom Dfull ⋆ R') m') →
      Js.1 (zexp, ()) mZ := by
    intro arZ zexp esInit Dpad mZ harZ hExtArZ hesLen hzNe hmZ hRetZexp
    apply hJs.1 (zexp, ()) mZ
    intro Js2 hJs2
    have hAfterNull : Js2.1 () mZ := by
      apply hJs2.1 () mZ
      intro Js3 hJs3
      have hRunAfter : ∀ (m2 : Mem 64),
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st arZ ⋆
           optExpArrayAt zexp A.nvars (List.replicate A.nvars 0#32) ⋆ MemDom Dpad ⋆
           FmpzMpolyUnaryCapPre st resPtr aPtr A nvRes allocRes allocA dRes dA ⋆ R) m2 →
          Js3.1 () m2 := by
        intro m2 hm2
        apply hJs3.1 () m2
        fbranch hNe hEq
        · -- Disjoint `resPtr ≠ aPtr`
          simp only [FmpzMpolyUnaryCapPre, hNe, ↓reduceIte] at hm2
          have hmResSl := withDom_mono_pred (fun _ h => fmpzMpolySlotCapNv_to_slotCap h)
            (by framecalc using hm2 :
              (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆ _) m2)
          refine wp_call_spec hMulTerm ?_; dsimp only [vals, Arg.val]
          refine ⟨poolPtr, arenaPtr, st, arZ, A, cv, allocRes, allocA,
            List.replicate A.nvars 0#32, dRes, dA, MemDom Dpad ⋆ R,
            hst, harZ, hcDen, List.length_replicate, by framecalc using hmResSl, ?_⟩
          dsimp only
          intro rcM stM arM alResM dResM mM hrcM hstM hExtStM harM hExtArM _
          have hExtAr0M := ArenaState.Extends.trans hExtArZ hExtArM
          rw [hResEq]
          refine ⟨fun h1M hmM => ?_, fun h0M hmM => ?_⟩
          · subst h1M
            obtain ⟨Dfull, hmD⟩ := hRetZexp (List.replicate A.nvars 0#32) _ mM List.length_replicate
              (by framecalc using hmM)
            have hmUnpM := mpolyCtxPtrs_unpack (by framecalc using hmD :
              (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM arM ⋆ _) mM)
            have hmRet := arena_absorb_memDom (by framecalc using hmUnpM :
              (FlintArenaAt arenaPtr arM ⋆ MemDom Dfull ⋆ _) mM)
            have hmFin := mpolyCtxPtrs_pack (by framecalc using hmRet :
              (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stM ⋆
                FlintArenaAt arenaPtr (arM.retire Dfull) ⋆ _) mM)
            exact (hQ 1#64 stM (arM.retire Dfull) alResM dResM mM (Or.inr rfl) hstM hExtStM
              (ArenaState.Wf.retire harM)
              (ArenaState.Extends.trans hExtAr0M (ArenaState.Extends.retire _ _))).1 rfl (by
              simp only [FmpzMpolyUnaryCapPost, FmpzMpolyUnaryCapRest, hNe, ↓reduceIte]
              framecalc using hmFin)
          · subst h0M
            obtain ⟨Dfull, hmD⟩ := hRetZexp (List.replicate A.nvars 0#32) _ mM List.length_replicate
              (by framecalc using hmM)
            have hmUnpM := mpolyCtxPtrs_unpack (by framecalc using hmD :
              (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM arM ⋆ _) mM)
            have hmRet := arena_absorb_memDom (by framecalc using hmUnpM :
              (FlintArenaAt arenaPtr arM ⋆ MemDom Dfull ⋆ _) mM)
            have hmFin := mpolyCtxPtrs_pack (by framecalc using hmRet :
              (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stM ⋆
                FlintArenaAt arenaPtr (arM.retire Dfull) ⋆ _) mM)
            exact (hQ 0#64 stM (arM.retire Dfull) alResM dResM mM (Or.inl rfl) hstM hExtStM
              (ArenaState.Wf.retire harM)
              (ArenaState.Extends.trans hExtAr0M (ArenaState.Extends.retire _ _))).2 rfl (by
              simp only [FmpzMpolyUnaryCapFail, FmpzMpolyUnaryCapRest, hNe, ↓reduceIte]
              framecalc using hmFin)
        · -- In-place `resPtr = aPtr`
          subst hEq
          have ⟨_, hm20⟩ := unpack_unary_self (by framecalc using hm2 :
            ((MpolyCtxPtrs ctxPtr poolPtr arenaPtr st arZ ⋆
              optExpArrayAt zexp A.nvars (List.replicate A.nvars 0#32) ⋆ MemDom Dpad) ⋆
             FmpzMpolyUnaryCapPre st resPtr resPtr A nvRes allocRes allocA dRes dA ⋆ R) m2)
          have hm2Unp := mpolyCtxPtrs_unpack (by framecalc using hm20 :
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st arZ ⋆ _) m2)
          have hal40 : ((if BitVec.toNat (40 : BitVec 64) = 0 then 8
              else BitVec.toNat (40 : BitVec 64)) + 7) / 8 * 8 = 40 := by decide
          refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
          refine ⟨arZ,
            cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
            optExpArrayAt zexp A.nvars (List.replicate A.nvars 0#32) ⋆ MemDom Dpad ⋆
            WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes ⋆ R,
            harZ, by framecalc using hm2Unp, ?_⟩
          dsimp only; intro tmpPtr mT hAllocT
          rcases hAllocT with ⟨rfl, hmT⟩ | ⟨_, hTmpNe, h40T, harT, hExtArT, hmT⟩
          · fbranch h1 h2
            · obtain ⟨Dfull, hmD⟩ := hRetZexp (List.replicate A.nvars 0#32) _ mT
                List.length_replicate (by framecalc using hmT)
              have hmRet := arena_absorb_memDom (by framecalc using hmD :
                (FlintArenaAt arenaPtr arZ ⋆ MemDom Dfull ⋆ _) mT)
              have hmFin := mpolyCtxPtrs_pack (by framecalc using hmRet :
                (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
                  FlintArenaAt arenaPtr (arZ.retire Dfull) ⋆ _) mT)
              have hmSl := withDom_mono_pred (fun _ h => fmpzMpolyAtCap_to_slotCap h)
                (by framecalc using hmFin :
                  (WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes ⋆ _) mT)
              exact (hQ 0#64 st (arZ.retire Dfull) allocRes dRes mT (Or.inl rfl) hst
                (PoolState.Extends.refl st) (ArenaState.Wf.retire harZ)
                (ArenaState.Extends.trans hExtArZ (ArenaState.Extends.retire _ _))).2 rfl (by
                simp only [FmpzMpolyUnaryCapFail, FmpzMpolyUnaryCapRest, ↓reduceIte]
                framecalc using hmSl)
            · exact absurd rfl h2
          · rw [hal40] at h40T harT hExtArT hmT
            have hExtAr0T := ArenaState.Extends.trans hExtArZ hExtArT
            fbranch h1 h2
            · exact absurd h1 hTmpNe
            obtain ⟨t0, t1, t2, t3, t4, hmTHdr⟩ := region_to_fmpzMpolyHdr_sep
              (by framecalc using hmT : (region tmpPtr 40 ⋆ _) mT)
            have hmTP := mpolyCtxPtrs_pack (m := mT) (by framecalc using hmTHdr :
              (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
                FlintArenaAt arenaPtr (arZ.bump 40) ⋆ _) mT)
            wp_unfold
            obtain ⟨hs0, hs1, hs2, hs3, hs4, dTmp, hmTmp⟩ :=
              gb_store_hdr5 (p := tmpPtr) (m := mT) hnv64 (by framecalc using hmTP)
            refine ⟨hs0, hs1, hs2, hs3, hs4, ?_⟩
            have hmTmpSl := withDom_mono_pred (fun _ h => fmpzMpolySlotCapNv_to_slotCap h) hmTmp
            refine wp_call_spec hMulTerm ?_; dsimp only [vals, Arg.val]
            refine ⟨poolPtr, arenaPtr, st, arZ.bump 40, A, cv, 0, allocRes,
              List.replicate A.nvars 0#32, dTmp, dRes, MemDom Dpad ⋆ R,
              hst, harT, hcDen, List.length_replicate, by framecalc using hmTmpSl, ?_⟩
            dsimp only
            intro rcM stM arM alTmpM dTmpM mM hrcM hstM hExtStM harM hExtArM _
            have hExtAr0M := ArenaState.Extends.trans hExtAr0T hExtArM
            rw [hResEq]
            refine ⟨fun h1M hmM => ?_, fun h0M hmM => ?_⟩
            · subst h1M
              fbranch hMeq0 hMne0
              · exact absurd hMeq0 (by decide)
              have hResNeTmp : resPtr ≠ tmpPtr := by
                have h1 := fmpzMpolyAtCap_to_at_sep (withDom_elim (by framecalc using hmM :
                  (WithDom (FmpzMpolyAtCap stM resPtr A allocRes) dRes ⋆ _) mM))
                have h2 := fmpzMpolyAtCap_to_at_sep (withDom_elim (by framecalc using h1 :
                  (WithDom (FmpzMpolyAtCap stM tmpPtr (gbScale cv A) alTmpM) dTmpM ⋆ _) mM))
                exact fmpzMpolyAt_at_ne (by framecalc using h2 :
                  (FmpzMpolyAt stM resPtr A ⋆ FmpzMpolyAt stM tmpPtr (gbScale cv A) ⋆ _) mM)
              have hmResSlNv := withDom_mono_pred (fun _ h => fmpzMpolyAtCap_to_slotCapNv h)
                (by framecalc using hmM :
                  (WithDom (FmpzMpolyAtCap stM resPtr A allocRes) dRes ⋆ _) mM)
              have hmUnpM := mpolyCtxPtrs_unpack (by framecalc using hmResSlNv :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM arM ⋆ _) mM)
              refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
              refine ⟨stM, arM, gbScale cv A, A.nvars, allocRes, alTmpM, dRes, dTmpM,
                cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stM ⋆
                optExpArrayAt zexp A.nvars (List.replicate A.nvars 0#32) ⋆ MemDom Dpad ⋆ R,
                hstM, harM, ?_, ?_⟩
              · simp only [FmpzMpolyUnaryCapPre, hResNeTmp, ↓reduceIte]
                framecalc using hmUnpM
              · dsimp only
                intro rcS arS alResS dResS mS hrcS harS hExtArS _ _
                have hExtAr0S := ArenaState.Extends.trans hExtAr0M hExtArS
                refine ⟨fun h1S hmS => ?_, fun h0S hmS => ?_⟩
                · subst h1S
                  simp only [FmpzMpolyUnaryCapPost, FmpzMpolyUnaryCapRest, hResNeTmp,
                    ↓reduceIte] at hmS
                  obtain ⟨Dfull, hmD⟩ := hRetZexp (List.replicate A.nvars 0#32) _ mS
                    List.length_replicate (by framecalc using hmS)
                  have hmRet1 := arena_absorb_memDom (by framecalc using hmD :
                    (FlintArenaAt arenaPtr arS ⋆ MemDom Dfull ⋆ _) mS)
                  have hmSP := mpolyCtxPtrs_pack (by framecalc using hmRet1 :
                    (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                      BiPool.At poolPtr stM ⋆
                      FlintArenaAt arenaPtr (arS.retire Dfull) ⋆ _) mS)
                  have hmRet2 := gb_retire_withDom (by framecalc using hmSP :
                    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM (arS.retire Dfull) ⋆
                      WithDom (FmpzMpolyAtCap stM tmpPtr (gbScale cv A) alTmpM) dTmpM ⋆ _) mS)
                  exact (hQ 1#64 stM ((arS.retire Dfull).retire dTmpM) alResS dResS mS (Or.inr rfl)
                    hstM hExtStM (ArenaState.Wf.retire (ArenaState.Wf.retire harS))
                    (ArenaState.Extends.trans hExtAr0S
                      (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                        (ArenaState.Extends.retire _ _)))).1 rfl (by
                    simp only [FmpzMpolyUnaryCapPost, FmpzMpolyUnaryCapRest, ↓reduceIte]
                    framecalc using hmRet2)
                · subst h0S
                  simp only [FmpzMpolyUnaryCapFail, FmpzMpolyUnaryCapRest, hResNeTmp,
                    ↓reduceIte] at hmS
                  obtain ⟨Dfull, hmD⟩ := hRetZexp (List.replicate A.nvars 0#32) _ mS
                    List.length_replicate (by framecalc using hmS)
                  have hmRet1 := arena_absorb_memDom (by framecalc using hmD :
                    (FlintArenaAt arenaPtr arS ⋆ MemDom Dfull ⋆ _) mS)
                  have hmSP := mpolyCtxPtrs_pack (by framecalc using hmRet1 :
                    (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                      BiPool.At poolPtr stM ⋆
                      FlintArenaAt arenaPtr (arS.retire Dfull) ⋆ _) mS)
                  have hmRet2 := gb_retire_withDom (by framecalc using hmSP :
                    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM (arS.retire Dfull) ⋆
                      WithDom (FmpzMpolyAtCap stM tmpPtr (gbScale cv A) alTmpM) dTmpM ⋆ _) mS)
                  exact (hQ 0#64 stM ((arS.retire Dfull).retire dTmpM) alResS dResS mS (Or.inl rfl)
                    hstM hExtStM (ArenaState.Wf.retire (ArenaState.Wf.retire harS))
                    (ArenaState.Extends.trans hExtAr0S
                      (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                        (ArenaState.Extends.retire _ _)))).2 rfl (by
                    simp only [FmpzMpolyUnaryCapFail, FmpzMpolyUnaryCapRest, ↓reduceIte]
                    framecalc using hmRet2)
            · subst h0M
              fbranch hMeq0 hMne0
              · obtain ⟨Dfull, hmD⟩ := hRetZexp (List.replicate A.nvars 0#32) _ mM
                  List.length_replicate (by framecalc using hmM)
                have hmUnpM := mpolyCtxPtrs_unpack (by framecalc using hmD :
                  (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM arM ⋆ _) mM)
                have hmRet1 := arena_absorb_memDom (by framecalc using hmUnpM :
                  (FlintArenaAt arenaPtr arM ⋆ MemDom Dfull ⋆ _) mM)
                have hmSP := mpolyCtxPtrs_pack (by framecalc using hmRet1 :
                  (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stM ⋆
                    FlintArenaAt arenaPtr (arM.retire Dfull) ⋆ _) mM)
                have hmRet2 := gb_retire_withDom (by framecalc using hmSP :
                  (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM (arM.retire Dfull) ⋆
                    WithDom (FmpzMpolySlotCap tmpPtr alTmpM) dTmpM ⋆ _) mM)
                have hmSl := withDom_mono_pred (fun _ h => fmpzMpolyAtCap_to_slotCap h)
                  (by framecalc using hmRet2 :
                    (WithDom (FmpzMpolyAtCap stM resPtr A allocRes) dRes ⋆ _) mM)
                exact (hQ 0#64 stM ((arM.retire Dfull).retire dTmpM) allocRes dRes mM (Or.inl rfl)
                  hstM hExtStM (ArenaState.Wf.retire (ArenaState.Wf.retire harM))
                  (ArenaState.Extends.trans hExtAr0M
                    (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                      (ArenaState.Extends.retire _ _)))).2 rfl (by
                  simp only [FmpzMpolyUnaryCapFail, FmpzMpolyUnaryCapRest, ↓reduceIte]
                  framecalc using hmSl)
              · exact absurd rfl hMne0
    -- Branch on `nv > 0` for `mpoly_exp_zero` inside `hAfterNull`, then null-check outside
      by_cases hnv0 : A.nvars = 0
      · fbranch hP2 hZ2
        · simp [hnv0] at hP2
        have hesNil : esInit = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hesNil
        exact hRunAfter mZ (by simpa [hnv0] using hmZ)
      · have hnvPos : 0 < A.nvars := Nat.pos_of_ne_zero hnv0
        fbranch hP2 hZ2
        · simp only [optExpArrayAt, hnv0, ↓reduceIte] at hmZ
          refine wp_call_spec hExpZero ?_; dsimp only [vals, Arg.val]
          refine ⟨esInit,
            MpolyCtxPtrs ctxPtr poolPtr arenaPtr st arZ ⋆ MemDom Dpad ⋆
              FmpzMpolyUnaryCapPre st resPtr aPtr A nvRes allocRes allocA dRes dA ⋆ R,
            by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64]; exact hesLen,
            by framecalc using hmZ, ?_⟩
          dsimp only; intro m2 hm2
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64] at hm2
          have hm2Opt : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st arZ ⋆
              optExpArrayAt zexp A.nvars (List.replicate A.nvars 0#32) ⋆ MemDom Dpad ⋆
              FmpzMpolyUnaryCapPre st resPtr aPtr A nvRes allocRes allocA dRes dA ⋆ R) m2 := by
            simp only [optExpArrayAt, hnv0, ↓reduceIte]
            framecalc using hm2
          exact hRunAfter m2 hm2Opt
        · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64] at hZ2; omega
    by_cases hnv0 : A.nvars = 0
    · fbranch hP1 hZ1
      · simp [hnv0] at hP1
      exact hAfterNull
    · have hnvPos : 0 < A.nvars := Nat.pos_of_ne_zero hnv0
      fbranch hP1 hZ1
      · fbranch hEq0 hNe0
        · exact absurd hEq0 (hzNe hnvPos)
        exact hAfterNull
      · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64] at hZ1; omega
  -- Outer ternary `zexp = (nv > 0) ? alloc(nv * 4) : 0`
  by_cases hnv0 : A.nvars = 0
  · fbranch hPos hZero
    · simp only [hnv0, BitVec.toNat_ofNat] at hPos
      have h0z : (0 : BitVec 64).toNat = 0 := rfl
      omega
    refine hJoin ar 0#64 [] (fun _ => False) m har (ArenaState.Extends.refl ar)
      (by simp [hnv0]) (fun h => by omega) ?_ (fun _ R' m' _ hm' => ⟨fun _ => False, by
        simp only [optExpArrayAt, hnv0, ↓reduceIte, emp_sep] at hm'
        exact hm'⟩)
    simp only [optExpArrayAt, hnv0, ↓reduceIte, memDom_empty, sep_emp]
    exact hm
  · have hnvPos : 0 < A.nvars := Nat.pos_of_ne_zero hnv0
    fbranch hPos hZero
    · refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar,
        cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
        FmpzMpolyUnaryCapPre st resPtr aPtr A nvRes allocRes allocA dRes dA ⋆ R,
        har, by framecalc using hmUnp, ?_⟩
      dsimp only; intro zexp m1 hAllocZ
      rcases hAllocZ with ⟨rfl, hm1⟩ | ⟨_, hzNe, _, har1, hExtAr1, hm1⟩
      · wp_unfold
        apply hJs.1 (0#64, ()) m1
        intro Js2 hJs2
        fbranch hP1 hZ1
        · fbranch hEq0 hNe0
          · have hmP := mpolyCtxPtrs_pack (by framecalc using hm1 :
              (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
                FlintArenaAt arenaPtr ar ⋆ _) m1)
            by_cases hEq : resPtr = aPtr
            · subst hEq
              have hmP0 := (unpack_unary_self (by framecalc using hmP :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
                 FmpzMpolyUnaryCapPre st resPtr resPtr A nvRes allocRes allocA dRes dA ⋆ R) m1)).2
              have hmSl := withDom_mono_pred (fun _ h => fmpzMpolyAtCap_to_slotCap h)
                (by framecalc using hmP0 :
                  (WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes ⋆ _) m1)
              exact (hQ 0#64 st ar allocRes dRes m1 (Or.inl rfl) hst
                (PoolState.Extends.refl st) har (ArenaState.Extends.refl ar)).2 rfl (by
                simp only [FmpzMpolyUnaryCapFail, FmpzMpolyUnaryCapRest, ↓reduceIte]
                framecalc using hmSl)
            · simp only [FmpzMpolyUnaryCapPre, hEq, ↓reduceIte] at hmP
              have hmSl := withDom_mono_pred (fun _ h => fmpzMpolySlotCapNv_to_slotCap h)
                (by framecalc using hmP :
                  (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆ _) m1)
              exact (hQ 0#64 st ar allocRes dRes m1 (Or.inl rfl) hst
                (PoolState.Extends.refl st) har (ArenaState.Extends.refl ar)).2 rfl (by
                simp only [FmpzMpolyUnaryCapFail, FmpzMpolyUnaryCapRest, hEq, ↓reduceIte]
                framecalc using hmSl)
          · exact absurd rfl hNe0
        · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64] at hZ1; omega
      · have h4nv : (BitVec.ofNat 64 A.nvars * 4).toNat = 4 * A.nvars := by
          simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hBumpEq : ((if BitVec.toNat (lift2 (fun {n} x1 x2 => x1 * x2) (fun x1 x2 => x1 && x2)
            i64 (BitVec.ofNat 64 A.nvars) 4) = 0 then 8
            else BitVec.toNat (lift2 (fun {n} x1 x2 => x1 * x2) (fun x1 x2 => x1 && x2)
            i64 (BitVec.ofNat 64 A.nvars) 4)) + 7) / 8 * 8 =
            (4 * A.nvars + 7) / 8 * 8 := by
          dsimp only [lift2]
          simp only [h4nv, show 4 * A.nvars ≠ 0 by omega, ↓reduceIte]
        rw [hBumpEq] at hm1 har1 hExtAr1
        obtain ⟨es, Dpad, hesLen, hmArr, hRetZexp⟩ :=
          region_to_optExpArrayAt hnvPos hnv56 (by framecalc using hm1 :
            (region zexp ((4 * A.nvars + 7) / 8 * 8) ⋆ _) m1)
        have hm1P := mpolyCtxPtrs_pack (by framecalc using hmArr :
          (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
            FlintArenaAt arenaPtr (ar.bump ((4 * A.nvars + 7) / 8 * 8)) ⋆ _) m1)
        wp_unfold
        exact hJoin (ar.bump ((4 * A.nvars + 7) / 8 * 8)) zexp es Dpad m1 har1 hExtAr1 hesLen
          (fun _ => hzNe) (by framecalc using hm1P) hRetZexp
    · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64] at hZero; omega

#assert_std3 fmpz_mpoly_scalar_mul_fmpz_wp

end

end LeanQbe.T.Examples.Flint.Proofs
