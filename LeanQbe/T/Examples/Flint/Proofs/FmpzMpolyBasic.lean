/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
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

/-!
# FrameCalc WP Proofs for FLINT `fmpz_mpoly` Basic Ops (`Flint/Proofs/FmpzMpolyBasic.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `6` core `fmpz_mpoly` operations (`15`, `18`–`20`, `22`, `30`):
* `fmpz_mpoly_set` (aliasing-safe `res = a` ∨ `res ≠ a`, zero-realloc fast-path)
* `fmpz_mpoly_equal` (dual-mode disjoint ∨ aliased `a = b`)
* `fmpz_mpoly_content` (exact integer content `gcd_i |c_i|`, `WithDom`/`AtCap`-preserving)
* `fmpz_mpoly_scalar_divexact_fmpz` (in-place exact division by `c ≠ 0`)
* `fmpz_mpoly_neg` (aliasing-safe `res = -a`, zero-realloc when `res = a` or enough room)
* `fmpz_mpoly_primitive_part_inplace` (positive-lead primitive part `k * P' = P`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## 1. Pure Content & Scalar Helpers -/

private theorem mpolyContent_foldl_one : ∀ ts : List MpolyTerm,
    ts.foldl (fun g t => Nat.gcd g t.coeff.natAbs) 1 = 1
  | [] => rfl
  | _ :: ts => by simp only [List.foldl_cons, Nat.gcd_one_left, mpolyContent_foldl_one ts]

private theorem mpolyContent_foldl_step (ts : List MpolyTerm) (i : Nat) (hi : i < ts.length) :
    (ts.take (i + 1)).foldl (fun g t => Nat.gcd g t.coeff.natAbs) 0 =
      Nat.gcd ((ts.take i).foldl (fun g t => Nat.gcd g t.coeff.natAbs) 0)
        (ts[i]'hi).coeff.natAbs := by
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append]; rfl

private theorem int_ediv_neg_one (a : Int) : a.ediv (-1) = -a := by
  have h1 : (-1 : Int) ≠ 0 := by decide
  have h2 : a = (-1) * (-a) := by omega
  have h3 : a.ediv (-1) = ((-1 : Int) * (-a)) / (-1) := by
    change a / (-1) = ((-1 : Int) * (-a)) / (-1); rw [← h2]
  rw [h3]
  exact Int.mul_ediv_cancel_left (-a) h1

private theorem mpolyScalarDivSpec_one (P : FmpzMpoly) : mpolyScalarDivSpec P 1 = P := by
  unfold mpolyScalarDivSpec
  cases P with
  | mk nv ts =>
    dsimp only; congr 1
    induction ts with
    | nil => rfl
    | cons t rest ih =>
      simp only [List.map_cons]
      have h1 : t.coeff.ediv 1 = t.coeff := Int.ediv_one t.coeff
      cases t; simp at h1 ⊢; exact ⟨h1, ih⟩

/-! ## 2. `fmpz_mpoly_set` (`15`) & `fmpz_mpoly_equal` (`18`) -/

public section

/-- `fmpz_mpoly_set(arena, res, a) -> {0, 1}`: aliasing-safe copy `res = A`, zero-realloc when
`res = a` or `(nvRes = A.nvars ∧ A.terms.length ≤ allocRes)`. -/
theorem fmpz_mpoly_set_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec) :
    ∀ xs m Q X, fmpzMpolySetSpec xs m Q X → Func.wp Γ fmpz_mpoly_set.body xs m Q X := by
  rintro ⟨arena, resPtr, aPtr, ⟨⟩⟩ m Q X
    ⟨st, ar, A, nvRes, allocRes, allocA, dRes, dA, R, hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, fmpz_mpoly_set, fmpz_mpoly_set_body]
  fbranch hEqPtr hNePtr
  · subst hEqPtr
    unfold FmpzMpolyUnaryCapPre at hm
    simp only [↓reduceIte] at hm
    have hm0 : ((fun m1 =>
          nvRes = A.nvars ∧ WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes m1) ⋆
        (FlintArenaAt arena ar ⋆ R)) m := by framecalc using hm
    rcases sep_iff.mp hm0 with ⟨m1, m2, hu, hd, ⟨_, hAt⟩, hr⟩
    have hmPost : (FlintArenaAt arena ar ⋆
        FmpzMpolyUnaryCapPost st resPtr resPtr A A allocRes allocA dRes dA ⋆ R) m := by
      unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest
      simp only [↓reduceIte]
      have h12 := sep_iff.mpr ⟨m1, m2, hu, hd, hAt, hr⟩
      framecalc using h12
    exact (hQ 1#64 ar allocRes dRes m (Or.inr rfl) hwfAr (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)).1 rfl hmPost
  · unfold FmpzMpolyUnaryCapPre at hm
    simp only [hNePtr, ↓reduceIte] at hm
    obtain ⟨cA, eA, hsA, cTailA, eTailA, hlenEA, hu32A, hnvALt, hlenA, halA, hltA, hetA,
      hesABytesLt, hdenA, hDA, hflatA⟩ := fmpzMpolyRawAtCap_withDom_unpack
      (by have h : (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
            (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
              R)) m :=
            by framecalc using hm
          exact withDom_mono_pred (fun _ ha => ha.2) h)
    have hcanA : mpolyIsCanonical A := by
      have h : (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
          (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
            R)) m :=
        by framecalc using hm
      rcases sep_iff.mp h with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    have hBufRes : ∃ nR csR esR, csR.length = allocRes ∧
        (WithDom (FmpzMpolyBufAt resPtr nvRes nR csR esR) dRes ⋆
         (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)) m := by
      have h : (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
          (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)) m := by
        framecalc using hm
      rcases sep_iff.mp h with ⟨m1, m2, hu, hd, ⟨⟨nR, csR, esR, hlenR, hbuf⟩, hdom⟩, hr⟩
      exact ⟨nR, csR, esR, hlenR, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hr⟩⟩
    obtain ⟨nR, csR, esR, hcsRLen, hmBufRes⟩ := hBufRes
    obtain ⟨cR, eR, hnRle, hcsRLt, hnvRLt, hesRLen, hesRBytesLt, hDR, hflatR⟩ :=
      fmpzMpolyBufAt_withDom_unpack hmBufRes
    have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
    have hnvRNat : (BitVec.ofNat 64 nvRes).toNat = nvRes := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvRLt]
    have hlenANat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hldNvA : loadVal m i64 (aPtr + 32#64) = some (BitVec.ofNat 64 A.nvars) :=
      loadVal_cell64 (by framecalc using hflatA)
    have hldNvR : loadVal m i64 (resPtr + 32#64) = some (BitVec.ofNat 64 nvRes) :=
      loadVal_cell64 (by framecalc using hflatR)
    refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, ?_⟩
    refine wp_join0 (fun m1 =>
      ∃ (ar1 : ArenaState) (n1 : Nat) (cs1 : List (BitVec 64)) (es1 : List (BitVec 32))
        (dRes1 : BitVec 64 → Prop),
        ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dRes dRes1 ∧
        (nvRes = A.nvars → ar1 = ar ∧ dRes1 = dRes ∧ cs1.length = allocRes) ∧
        (FlintArenaAt arena ar1 ⋆
         WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes1 ⋆
         WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R) m1)
      (fun _ m1 hInv1 => ?_) (fun J1 hJ1 => ?_)
    · rcases hInv1 with ⟨ar1, n1, cs1, es1, dRes1, hwf1, hExt1, hCons1, hSameNv, hm1⟩
      simp only [Blocks.get]; wp_unfold
      obtain ⟨cA1, eA1, hsA1, cTailA1, eTailA1, _, _, _, hlenA1, halA1, _, hetA1, _, hdenA1,
        _, hflatA1⟩ := fmpzMpolyRawAtCap_withDom_unpack (by
          have h : (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
              (FlintArenaAt arena ar1 ⋆ WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes1 ⋆
                R)) m1 := by framecalc using hm1
          exact withDom_mono_pred (fun _ ha => ha.2) h)
      have hldLenA : loadVal m1 i64 (aPtr + 16#64) = some (BitVec.ofNat 64 A.terms.length) :=
        loadVal_cell64 (by framecalc using hflatA1)
      refine ⟨BitVec.ofNat 64 A.terms.length, hldLenA, ?_⟩
      fbranch hLenZ hLenNz
      · have hAZ : A.terms = [] := by
          have := congrArg BitVec.toNat hLenZ; rw [hlenANat] at this
          exact List.eq_nil_of_length_eq_zero (by simpa using this)
        obtain ⟨cR1, eR1, _, hcs1Lt, _, hes1Len, _, hDR1, hflatR1⟩ :=
          fmpzMpolyBufAt_withDom_unpack (by framecalc using hm1 :
            (WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes1 ⋆ _) m1)
        obtain ⟨hstL, hm2⟩ := store_cell64 (m := m1) 0#64
          (by framecalc using hflatR1 : (cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆ _) m1)
        have hpack : (WithDom (FmpzMpolyAtCap st resPtr A cs1.length) dRes1 ⋆
            (FlintArenaAt arena ar1 ⋆ WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R))
            (storeMem m1 i64 (resPtr + 16#64) 0#64) :=
          fmpzMpolyAtCap_withDom_pack (p := resPtr) (cPtr := cR1) (ePtr := eR1)
            (hs := []) (cTail := cs1) (eTail := es1) hcanA hu32A hnvALt (by simp [hAZ])
            (by simp) hcs1Lt hes1Len (by simp [hAZ, BigIntListDenotes])
            (by intro k; rw [hDR1 k, hes1Len])
            (by simp only [hAZ, List.length_nil, List.nil_append, mpolyEncodeExps_nil];
                framecalc using hm2)
        refine ⟨hstL, ?_⟩
        have hmPost : (FlintArenaAt arena ar1 ⋆
            FmpzMpolyUnaryCapPost st resPtr aPtr A A cs1.length allocA dRes1 dA ⋆ R)
            (storeMem m1 i64 (resPtr + 16#64) 0#64) := by
          unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest
          simp only [hNePtr, ↓reduceIte]; framecalc using hpack
        exact (hQ 1#64 ar1 cs1.length dRes1 _ (Or.inr rfl) hwf1 hExt1 hCons1
          (fun hcond => by
            rcases hcond with hEq | ⟨hnvEq, _⟩
            · exact absurd hEq hNePtr
            · have ⟨hA, hD, hL⟩ := hSameNv hnvEq; exact ⟨rfl, hA, hD, hL⟩)).1 rfl hmPost
      · refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
        refine ⟨ar1, A.nvars, n1, cs1, es1, dRes1,
          WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R, hwf1, by framecalc using hm1, ?_⟩
        dsimp only; intro rc ar2 cs2 es2 dRes2 m2 hrc hwf2 hExt12 hCons12 hNoRealloc
        have hExt02 := ArenaState.Extends.trans hExt1 hExt12
        have hCons02 := ArenaState.Conserves.trans hExt1 hExt12 hwf2 hCons1 hCons12
        refine ⟨fun h1 hle1 hALe _ _ hm2 => ?_, fun h0 hdEq hm2 => ?_⟩
        · subst h1
          rw [hlenANat] at hALe
          obtain ⟨cR2, eR2, _, hcs2Lt, _, hes2Len, hes2BytesLt, hDR2, hflatR2⟩ :=
            fmpzMpolyBufAt_withDom_unpack (by framecalc using hm2 :
              (WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs2 es2) dRes2 ⋆ _) m2)
          have hStepA : (WithDom (FmpzMpolyRawAtCap st aPtr A allocA) dA ⋆
              (FlintArenaAt arena ar2 ⋆ cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
               cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
               cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
               cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
               array64 cR2 cs2 ⋆ array (t := i32) eR2 es2 ⋆ R)) m2 :=
            withDom_mono_pred (fun _ ha => ha.2) (by framecalc using hflatR2 :
              (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ _) m2)
          obtain ⟨cA2, eA2, hsA2, cTailA2, eTailA2, _, _, _, hlenA2, halA2, hltA2, hetA2,
            hesA2BytesLt, hdenA2, hDA2, hflatAll⟩ := fmpzMpolyRawAtCap_withDom_unpack hStepA
          wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          fwhile_vars (μ := fun i => A.terms.length - i.toNat)
            (inv := fun i ml =>
              ∃ (csL : List (BitVec 64)) (esL : List (BitVec 32)),
                i.toNat ≤ A.terms.length ∧ csL.length = cs2.length ∧
                esL.length = cs2.length * A.nvars ∧
                csL.take i.toNat = hsA2.take i.toNat ∧
                esL.take (i.toNat * A.nvars) = (mpolyEncodeExps A.terms).take (i.toNat * A.nvars) ∧
                (FlintArenaAt arena ar2 ⋆
                 cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                 cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
                 cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
                 cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                 array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆
                 cell64 aPtr cA2 ⋆ cell64 (aPtr + 8#64) eA2 ⋆
                 cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
                 cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆
                 cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                 array64 cA2 (hsA2 ++ cTailA2) ⋆
                 array (t := i32) eA2 (mpolyEncodeExps A.terms ++ eTailA2) ⋆ R) ml)
          · rintro ⟨csL, esL, hile, hcsLLen, hesLLen, htkC, htkE, hml⟩
            fbranch hilt hige
            · rw [hlenANat] at hilt
              have hldCR : loadVal ml i64 resPtr = some cR2 :=
                loadVal_cell64 (by framecalc using hml)
              have hldCA : loadVal ml i64 aPtr = some cA2 :=
                loadVal_cell64 (by framecalc using hml)
              have hldAi : loadVal ml i64 (cA2 + i * 8#64) =
                  some ((hsA2 ++ cTailA2)[i.toNat]'(by simp [hlenA2]; omega)) :=
                array64_load_idx_mp (by simp [hlenA2]; omega) (by framecalc using hml)
              have hAiEq : (hsA2 ++ cTailA2)[i.toNat]'(by simp [hlenA2]; omega) =
                  hsA2[i.toNat]'(by omega) := List.getElem_append_left (by omega)
              rw [hAiEq] at hldAi
              obtain ⟨hstC, hml1⟩ := array64_store_idx_mp (i := i) (v := hsA2[i.toNat]'(by omega))
                (by omega) (by framecalc using hml : (array64 cR2 csL ⋆ _) ml)
              have hcsL'Len : (csL.set i.toNat (hsA2[i.toNat]'(by omega))).length = cs2.length := by
                simp [hcsLLen]
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have htkC' : (csL.set i.toNat (hsA2[i.toNat]'(by omega))).take (i + 1#64).toNat =
                  hsA2.take (i + 1#64).toNat := by
                rw [hi1, List.take_succ_eq_append_getElem (by omega),
                  List.take_succ_eq_append_getElem (by omega), List.getElem_set_self]
                have htk : (csL.set i.toNat (hsA2[i.toNat]'(by omega))).take i.toNat =
                    csL.take i.toNat := by
                  apply List.ext_getElem (by simp [hcsLLen])
                  intro k hk1 hk2
                  have hki : k < i.toNat := by
                    simp [List.length_take_of_le (by omega : i.toNat ≤ csL.length)] at hk2
                    exact hk2
                  simp [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                rw [htk, htkC]
              refine ⟨cR2, hldCR, cA2, hldCA, hsA2[i.toNat]'(by omega), hldAi, hstC, ?_⟩
              refine wp_join0 (fun ml2 =>
                ∃ esL' : List (BitVec 32),
                  esL'.length = cs2.length * A.nvars ∧
                  esL'.take ((i.toNat + 1) * A.nvars) =
                    (mpolyEncodeExps A.terms).take ((i.toNat + 1) * A.nvars) ∧
                  (FlintArenaAt arena ar2 ⋆
                   cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                   cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
                   cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
                   cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                   array64 cR2 (csL.set i.toNat (hsA2[i.toNat]'(by omega))) ⋆
                   array (t := i32) eR2 esL' ⋆
                   cell64 aPtr cA2 ⋆ cell64 (aPtr + 8#64) eA2 ⋆
                   cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
                   cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆
                   cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                   array64 cA2 (hsA2 ++ cTailA2) ⋆
                   array (t := i32) eA2 (mpolyEncodeExps A.terms ++ eTailA2) ⋆ R) ml2)
                (fun _ ml2 hInv2 => ?_) (fun J2 hJ2 => ?_)
              · rcases hInv2 with ⟨esL', hesL'Len, htkE', hml2⟩
                simp only [Blocks.get]; wp_unfold
                exact hBack (i + 1#64) ml2 (by omega)
                  ⟨csL.set i.toNat (hsA2[i.toNat]'(by omega)), esL', by omega, hcsL'Len, hesL'Len,
                    htkC', by rw [hi1]; exact htkE', hml2⟩
              · fbranch hnvPos hnvZero
                · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
                  have hldER : loadVal (storeMem ml i64 (cR2 + i * 8#64) (hsA2[i.toNat]'(by omega)))
                      i64 (resPtr + 8#64) = some eR2 := loadVal_cell64 (by framecalc using hml1)
                  have hldEA : loadVal (storeMem ml i64 (cR2 + i * 8#64) (hsA2[i.toNat]'(by omega)))
                      i64 (aPtr + 8#64) = some eA2 := loadVal_cell64 (by framecalc using hml1)
                  have hsumNv : i.toNat * A.nvars + A.nvars = (i.toNat + 1) * A.nvars := by
                    rw [Nat.add_mul, Nat.one_mul]
                  have hmulB1 : (i.toNat + 1) * A.nvars ≤ cs2.length * A.nvars :=
                    Nat.mul_le_mul_right A.nvars (by omega)
                  have hmulBA : (i.toNat + 1) * A.nvars ≤ A.terms.length * A.nvars :=
                    Nat.mul_le_mul_right A.nvars (by omega)
                  have heA2Len : (mpolyEncodeExps A.terms ++ eTailA2).length = allocA * A.nvars :=
                    by
                    rw [List.length_append, mpolyEncodeExps_length hlenEA, hetA2, ← hlenA2,
                      ← Nat.add_mul, halA2]
                  have hmulBA' : (i.toNat + 1) * A.nvars ≤ allocA * A.nvars :=
                    Nat.mul_le_mul_right A.nvars (by omega)
                  have hptrR : eR2 + i * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
                      eR2 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars)) := by
                    congr 1; apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvANat,
                      show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : i.toNat * A.nvars < 2 ^ 64), Nat.mul_comm]
                  have hptrA : eA2 + i * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
                      eA2 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars)) := by
                    congr 1; apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvANat,
                      show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : i.toNat * A.nvars < 2 ^ 64), Nat.mul_comm]
                  have hFocR := array32_slice_focus (a := eR2) (xs := esL)
                    (off := i.toNat * A.nvars) (len := A.nvars) (by rw [hesLLen]; omega)
                  have hFocA := array32_slice_focus (a := eA2)
                    (xs := mpolyEncodeExps A.terms ++ eTailA2)
                    (off := i.toNat * A.nvars) (len := A.nvars) (by rw [heA2Len]; omega)
                  have hmFoc := hml1
                  rw [hFocR, hFocA] at hmFoc
                  refine ⟨eR2, hldER, eA2, hldEA, ?_⟩
                  wp_unfold; refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val]
                  rw [hptrR, hptrA]
                  refine ⟨(esL.drop (i.toNat * A.nvars)).take A.nvars,
                    ((mpolyEncodeExps A.terms ++ eTailA2).drop (i.toNat * A.nvars)).take A.nvars,
                    _, by rw [List.length_take_of_le (by simp [hesLLen]; omega), hnvANat],
                    by rw [List.length_take_of_le (by simp [heA2Len]; omega), hnvANat],
                    by framecalc using hmFoc, ?_⟩
                  intro ml2 hml2
                  let row :=
                    ((mpolyEncodeExps A.terms ++ eTailA2).drop (i.toNat * A.nvars)).take A.nvars
                  have hrowLen : row.length = A.nvars :=
                    List.length_take_of_le (by simp [heA2Len]; omega)
                  have hRepR := array32_slice_repack (a := eR2) (xs := esL) (ys := row)
                    (off := i.toNat * A.nvars) (len := A.nvars) (by rw [hesLLen]; omega) hrowLen
                  have hml2' : ((array (t :=
                        i32) (eR2 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars))) row ⋆
                      (array (t := i32) eR2 (esL.take (i.toNat * A.nvars)) ⋆
                       array (t := i32) (eR2 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars + A.nvars)))
                         (esL.drop (i.toNat * A.nvars + A.nvars)))) ⋆
                      ((array (t := i32) (eA2 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars))) row ⋆
                        (array (t :=
                              i32) eA2 ((mpolyEncodeExps A.terms ++
                                    eTailA2).take (i.toNat * A.nvars)) ⋆
                         array (t :=
                               i32) (eA2 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars + A.nvars)))
                           ((mpolyEncodeExps A.terms ++
                             eTailA2).drop (i.toNat * A.nvars + A.nvars)))) ⋆
                       (FlintArenaAt arena ar2 ⋆
                        cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                        cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
                        cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
                        cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                        array64 cR2 (csL.set i.toNat (hsA2[i.toNat]'(by omega))) ⋆
                        cell64 aPtr cA2 ⋆ cell64 (aPtr + 8#64) eA2 ⋆
                        cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
                        cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆
                        cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                        array64 cA2 (hsA2 ++ cTailA2) ⋆ R))) ml2 := by framecalc using hml2
                  rw [hRepR, ← hFocA] at hml2'
                  let esL' := esL.take (i.toNat * A.nvars) ++ row ++
                    esL.drop (i.toNat * A.nvars + A.nvars)
                  have hesL'Len : esL'.length = cs2.length * A.nvars := by
                    dsimp only [esL']
                    rw [List.length_append, List.length_append,
                      List.length_take_of_le (by omega), List.length_drop, hesLLen, hrowLen]; omega
                  have hrowEqEnc : row =
                      ((mpolyEncodeExps A.terms).drop (i.toNat * A.nvars)).take A.nvars := by
                    dsimp only [row]
                    rw [List.drop_append_of_le_length
                        (by rw [mpolyEncodeExps_length hlenEA]; omega),
                      List.take_append_of_le_length
                        (by rw [List.length_drop, mpolyEncodeExps_length hlenEA]; omega)]
                  have htkE' : esL'.take ((i.toNat + 1) * A.nvars) =
                      (mpolyEncodeExps A.terms).take ((i.toNat + 1) * A.nvars) := by
                    have hprefLen : (esL.take (i.toNat * A.nvars) ++ row).length =
                        i.toNat * A.nvars + A.nvars := by
                      rw [List.length_append, List.length_take_of_le (by omega), hrowLen]
                    rw [← hsumNv, show esL' = (esL.take (i.toNat * A.nvars) ++ row) ++
                        esL.drop (i.toNat * A.nvars + A.nvars) from rfl,
                      List.take_left' hprefLen, htkE, hrowEqEnc, ← List.take_add]
                  exact hJ2 ml2 ⟨esL', hesL'Len, htkE', by framecalc using hml2'⟩
                · have hnvEq0 : A.nvars = 0 := by
                    have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                    rw [hnvANat] at this; exact this
                  exact hJ2 (storeMem ml i64 (cR2 + i * 8#64) (hsA2[i.toNat]'(by omega)))
                    ⟨esL, hesLLen, by simp [hnvEq0], by framecalc using hml1⟩
            · rw [hlenANat] at hige
              have hiEq : i.toNat = A.terms.length := by omega
              rw [hiEq] at htkC htkE
              rw [← hlenA2, List.take_length, hlenA2] at htkC
              rw [← mpolyEncodeExps_length hlenEA, List.take_length,
                mpolyEncodeExps_length hlenEA] at htkE
              obtain ⟨hstL, hmlEnd⟩ := store_cell64 (m := ml) (BitVec.ofNat 64 A.terms.length)
                (by framecalc using hml : (cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆ _) ml)
              have hcsSplit : csL = hsA2 ++ csL.drop A.terms.length := by
                rw [← htkC, List.take_append_drop]
              have hesSplit :
                esL = mpolyEncodeExps A.terms ++ esL.drop (A.terms.length * A.nvars) := by
                rw [← htkE, List.take_append_drop]
              have hpackA : (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
                  (FlintArenaAt arena ar2 ⋆
                   cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                   cell64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
                   cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
                   cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                   array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆ R))
                  (storeMem ml i64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length)) :=
                fmpzMpolyAtCap_withDom_pack (p := aPtr) (cPtr := cA2) (ePtr := eA2)
                  (hs := hsA2) (cTail := cTailA2) (eTail := eTailA2)
                  hcanA hu32A hnvALt hlenA2 halA2 hltA2 hetA2 hdenA2 hDA2
                    (by framecalc using hmlEnd)
              have hpackR : (WithDom (FmpzMpolyAtCap st resPtr A cs2.length) dRes2 ⋆
                  (FlintArenaAt arena ar2 ⋆ WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R))
                  (storeMem ml i64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length)) := by
                rw [hcsSplit, hesSplit] at hpackA
                refine fmpzMpolyAtCap_withDom_pack (p := resPtr) (cPtr := cR2) (ePtr := eR2)
                  (hs := hsA2) (cTail := csL.drop A.terms.length)
                  (eTail := esL.drop (A.terms.length * A.nvars))
                  hcanA hu32A hnvALt hlenA2 (by rw [List.length_drop, hcsLLen, hlenA2]; omega)
                  hcs2Lt (by rw [List.length_drop, List.length_drop, hesLLen, hcsLLen, Nat.sub_mul])
                  hdenA2 (by intro k; rw [hDR2 k, hes2Len]) (by framecalc using hpackA)
              refine ⟨hstL, ?_⟩
              have hmPost : (FlintArenaAt arena ar2 ⋆
                  FmpzMpolyUnaryCapPost st resPtr aPtr A A cs2.length allocA dRes2 dA ⋆ R)
                  (storeMem ml i64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length)) := by
                unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest
                simp only [hNePtr, ↓reduceIte]; framecalc using hpackR
              exact (hQ 1#64 ar2 cs2.length dRes2 _ (Or.inr rfl) hwf2 hExt02 hCons02
                (fun hcond => by
                  rcases hcond with hEq | ⟨hnvEq, hleA⟩
                  · exact absurd hEq hNePtr
                  · have ⟨hA1, hD1, hL1⟩ := hSameNv hnvEq
                    have ⟨_, hA2, hD2, hC2, _⟩ := hNoRealloc (by rw [hlenANat, hL1]; exact hleA)
                    exact ⟨rfl, hA2.trans hA1, hD2.trans hD1, by rw [hC2, hL1]⟩)).1 rfl hmPost
          · wp_unfold
            exact hJ 0#64 m2 ⟨cs2, es2, Nat.zero_le _, rfl, hes2Len, by simp, by simp,
              by framecalc using hflatAll⟩
        · subst h0; subst hdEq
          wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hmFail : (FlintArenaAt arena ar2 ⋆
              FmpzMpolyUnaryCapFail st resPtr aPtr A cs1.length allocA dRes2 dA ⋆ R) m2 := by
            unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest
            simp only [hNePtr, ↓reduceIte]
            have hSl := withDom_mono_pred (P' := FmpzMpolySlotCap resPtr cs1.length)
              (fun _ hb => fmpzMpolySlotCapNv_to_slotCap ⟨n1, cs1, es1, rfl, hb⟩)
              (by framecalc using hm2 : (WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes2 ⋆
                    _) m2)
            framecalc using hSl
          exact (hQ 0#64 ar2 cs1.length dRes2 m2 (Or.inl rfl) hwf2 hExt02 hCons02
            (fun hcond => by
              rcases hcond with hEq | ⟨hnvEq, hleA⟩
              · exact absurd hEq hNePtr
              · have ⟨_, _, hL⟩ := hSameNv hnvEq
                have ⟨hrc, _⟩ := hNoRealloc (by rw [hlenANat, hL]; exact hleA)
                exact absurd hrc (by decide))).2 rfl hmFail
    · wp_unfold; refine ⟨BitVec.ofNat 64 nvRes, hldNvR, ?_⟩
      fbranch hnvNe hnvEq
      · obtain ⟨hs0, hmA⟩ := store_cell64 (m := m)
          (R := cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) eR ⋆
            cell64 (resPtr + 16#64) (BitVec.ofNat 64 nR) ⋆
            cell64 (resPtr + 24#64) (BitVec.ofNat 64 csR.length) ⋆
            array64 cR csR ⋆ array (t := i32) eR esR ⋆
            FlintArenaAt arena ar ⋆ WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)
          (BitVec.ofNat 64 A.nvars) (by framecalc using hflatR)
        obtain ⟨hs1, hmB⟩ := store_cell64
          (m := storeMem m i64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars))
          (R := cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) eR ⋆
            cell64 (resPtr + 16#64) (BitVec.ofNat 64 nR) ⋆
            cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
            array64 cR csR ⋆ array (t := i32) eR esR ⋆
            FlintArenaAt arena ar ⋆ WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)
          0#64 (by framecalc using hmA)
        obtain ⟨hs2, hmC⟩ := store_cell64
          (m := storeMem (storeMem m i64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars))
            i64 (resPtr + 24#64) 0#64)
          (R := cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) eR ⋆
            cell64 (resPtr + 24#64) 0#64 ⋆ cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
            array64 cR csR ⋆ array (t := i32) eR esR ⋆
            FlintArenaAt arena ar ⋆ WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)
          0#64 (by framecalc using hmB)
        let mEnd := storeMem (storeMem (storeMem m i64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars))
          i64 (resPtr + 24#64) 0#64) i64 (resPtr + 16#64) 0#64
        have hmCEnd : (cell64 (resPtr + 16#64) 0#64 ⋆ cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) eR ⋆
            cell64 (resPtr + 24#64) 0#64 ⋆ cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
            array64 cR csR ⋆ array (t := i32) eR esR ⋆
            FlintArenaAt arena ar ⋆ WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R) mEnd := by
          dsimp only [mEnd]; framecalc using hmC
        have hAbs1 := arena_absorb_array64 (by omega : 8 * csR.length ≤ 2 ^ 64)
          (by framecalc using hmCEnd : (FlintArenaAt arena ar ⋆ array64 cR csR ⋆ _) mEnd)
        have hAbs2 := arena_absorb_array32 (Nat.le_of_lt hesRBytesLt)
          (by framecalc using hAbs1 : (FlintArenaAt arena _ ⋆ array (t := i32) eR esR ⋆ _) mEnd)
        let ar1 := (ar.retire (inRange cR (8 * csR.length))).retire (inRange eR (4 * esR.length))
        let dRes1 : BitVec 64 → Prop := inRange resPtr 40
        have hpack1 : (WithDom (FmpzMpolyBufAt resPtr A.nvars 0 [] []) dRes1 ⋆
            (FlintArenaAt arena ar1 ⋆ WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)) mEnd := by
          refine fmpzMpolyBufAt_withDom_pack (p := resPtr) (cPtr := cR) (ePtr := eR)
            (nv := A.nvars) (n := 0) (cs := []) (es := []) (D := dRes1)
            (Nat.le_refl 0) (by decide) hnvALt (by simp)
            (fun k => by simp [dRes1, inRange_zero]) ?_
          rw [array64_nil, array_nil]; framecalc using hAbs2
        have hcons1 : ar.Conserves ar1 dRes dRes1 := by
          intro k; have hd := hDR k
          dsimp only [ar1, dRes1, ArenaState.retire, ArenaState.Delta]
          simp only [Nat.sub_self, inRange_zero]
          grind
        have hnvNeNat : nvRes ≠ A.nvars := fun h => hnvNe (by rw [h])
        refine ⟨hs0, hs1, hs2, ?_⟩
        exact hJ1 mEnd ⟨ar1, 0, [], [], dRes1, ArenaState.Wf.retire (ArenaState.Wf.retire hwfAr),
          ArenaState.Extends.trans (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _),
          hcons1, fun h => absurd h hnvNeNat, by framecalc using hpack1⟩
      · have hnvEqNat : nvRes = A.nvars := by
          have := congrArg BitVec.toNat hnvEq; rw [hnvRNat, hnvANat] at this; exact this
        subst hnvEqNat
        exact hJ1 m ⟨ar, nR, csR, esR, dRes, hwfAr, ArenaState.Extends.refl ar,
          ArenaState.Conserves.refl ar dRes, fun _ => ⟨rfl, rfl, hcsRLen⟩,
          by framecalc using hmBufRes⟩

private theorem fmpz_mpoly_equal_disj_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hExpCmp : Γ.Has "mpoly_exp_cmp" mpolyExpCmpSpec) :
    ∀ xs m Q X, fmpzMpolyEqualDisjSpec xs m Q X → Func.wp Γ fmpz_mpoly_equal.body xs m Q X := by
  rintro ⟨pool, aPtr, bPtr, ⟨⟩⟩ m Q X ⟨st, A, B, R, hwfSt, hnvALt, hnvBLt, hm, hQ⟩
  have hmA0 : (FmpzMpolyAt st aPtr A ⋆ (BiPool.At pool st ⋆ FmpzMpolyAt st bPtr B ⋆ R)) m := by
    framecalc using hm
  rcases sep_iff.mp hmA0 with ⟨mA, mR1, huA, hdA,
    ⟨cA, eA, hsA, cTailA, eTailA, hcanA, hu32A, hlenA, hltA, hetA, hdenA, hmA⟩, hmR1⟩
  have hmB0 : (FmpzMpolyAt st bPtr B ⋆ (BiPool.At pool st ⋆ R)) mR1 := by framecalc using hmR1
  rcases sep_iff.mp hmB0 with ⟨mB, mR2, huB, hdB,
    ⟨cB, eB, hsB, cTailB, eTailB, hcanB, hu32B, hlenB, hltB, hetB, hdenB, hmB⟩, hmR2⟩
  have hflat : (BiPool.At pool st ⋆
      cell64 aPtr cA ⋆ cell64 (aPtr + 8#64) eA ⋆
      cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 (hsA.length + cTailA.length)) ⋆
      cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
      array64 cA (hsA ++ cTailA) ⋆ array (t := i32) eA (mpolyEncodeExps A.terms ++ eTailA) ⋆
      cell64 bPtr cB ⋆ cell64 (bPtr + 8#64) eB ⋆
      cell64 (bPtr + 16#64) (BitVec.ofNat 64 B.terms.length) ⋆
      cell64 (bPtr + 24#64) (BitVec.ofNat 64 (hsB.length + cTailB.length)) ⋆
      cell64 (bPtr + 32#64) (BitVec.ofNat 64 B.nvars) ⋆
      array64 cB (hsB ++ cTailB) ⋆ array (t := i32) eB (mpolyEncodeExps B.terms ++ eTailB) ⋆ R) m :=
        by
    have h1 := sep_iff.mpr ⟨mA, mR1, huA, hdA, hmA, sep_iff.mpr ⟨mB, mR2, huB, hdB, hmB, hmR2⟩⟩
    framecalc using h1
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hnvBNat : (BitVec.ofNat 64 B.nvars).toNat = B.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvBLt]
  have hlenANat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlenBNat : (BitVec.ofNat 64 B.terms.length).toNat = B.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldNvA : loadVal m i64 (aPtr + 32#64) = some (BitVec.ofNat 64 A.nvars) :=
    loadVal_cell64 (by framecalc using hflat)
  have hldNvB : loadVal m i64 (bPtr + 32#64) = some (BitVec.ofNat 64 B.nvars) :=
    loadVal_cell64 (by framecalc using hflat)
  have hldLenA : loadVal m i64 (aPtr + 16#64) = some (BitVec.ofNat 64 A.terms.length) :=
    loadVal_cell64 (by framecalc using hflat)
  have hldLenB : loadVal m i64 (bPtr + 16#64) = some (BitVec.ofNat 64 B.terms.length) :=
    loadVal_cell64 (by framecalc using hflat)
  have hesALen : (mpolyEncodeExps A.terms ++ eTailA).length =
    (hsA.length + cTailA.length) * A.nvars := by
    rw [List.length_append, mpolyEncodeExps_length (fun t ht => (hcanA.1 t ht).2), hetA,
      ← hlenA, Nat.add_mul]
  have hesBLen : (mpolyEncodeExps B.terms ++ eTailB).length =
    (hsB.length + cTailB.length) * B.nvars := by
    rw [List.length_append, mpolyEncodeExps_length (fun t ht => (hcanB.1 t ht).2), hetB,
      ← hlenB, Nat.add_mul]
  have hesABytesLt : 4 * ((hsA.length + cTailA.length) * A.nvars) < 2 ^ 64 := by
    have h := array32_sep_cell64_lt (by framecalc using hflat :
      (cell64 aPtr cA ⋆ array (t := i32) eA (mpolyEncodeExps A.terms ++ eTailA) ⋆ _) m)
    rw [hesALen] at h; exact h
  dsimp only [Func.wp, fmpz_mpoly_equal, fmpz_mpoly_equal_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, BitVec.ofNat 64 B.nvars, hldNvB, ?_⟩
  fbranch hnvNe hnvEq
  · have hne : A ≠ B := fun h => hnvNe (by rw [h])
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hQ; exact hQ
  · have hnvAB : A.nvars = B.nvars := by
      have := congrArg BitVec.toNat hnvEq; rw [hnvANat, hnvBNat] at this; exact this
    refine ⟨BitVec.ofNat 64 A.terms.length, hldLenA, BitVec.ofNat 64 B.terms.length, hldLenB, ?_⟩
    fbranch hlenNe hlenEq
    · have hne : A ≠ B := fun h => hlenNe (by rw [h])
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hQ; exact hQ
    · have hlenAB : A.terms.length = B.terms.length := by
        have := congrArg BitVec.toNat hlenEq; rw [hlenANat, hlenBNat] at this; exact this
      refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, ?_⟩
      fwhile_vars (μ := fun i => A.terms.length - i.toNat)
        (inv := fun i ml =>
          ml = m ∧ ∃ hile : i.toNat ≤ A.terms.length,
          ∀ k, (hk : k < i.toNat) → A.terms[k]'(by omega) = B.terms[k]'(by omega))
      · rintro ⟨rfl, hile, hpref⟩
        wp_unfold; refine ⟨BitVec.ofNat 64 A.terms.length, hldLenA, ?_⟩
        fbranch hilt hige
        · rw [hlenANat] at hilt
          have hldCA : loadVal ml i64 aPtr = some cA := loadVal_cell64 (by framecalc using hflat)
          have hldCB : loadVal ml i64 bPtr = some cB := loadVal_cell64 (by framecalc using hflat)
          have hldAi : loadVal ml i64 (cA + i * 8#64) = some (hsA[i.toNat]'(by omega)) := by
            have h := array64_load_idx_mp (m := ml) (a := cA) (xs := hsA ++ cTailA) (i := i)
              (by rw [List.length_append, hlenA]; omega) (by framecalc using hflat)
            rwa [List.getElem_append_left (by omega)] at h
          have hldBi : loadVal ml i64 (cB + i * 8#64) = some (hsB[i.toNat]'(by omega)) := by
            have h := array64_load_idx_mp (m := ml) (a := cB) (xs := hsB ++ cTailB) (i := i)
              (by rw [List.length_append, hlenB]; omega) (by framecalc using hflat)
            rwa [List.getElem_append_left (by omega)] at h
          have hdAi : BigInt.Denotes st (hsA[i.toNat]'(by omega)) (A.terms[i.toNat]'hilt).coeff :=
            by
            have h := BigIntListDenotes.getElem hdenA i.toNat (by omega) (by simp [hilt])
            simpa [List.getElem_map] using h
          have hdBi : BigInt.Denotes st (hsB[i.toNat]'(by omega))
              (B.terms[i.toNat]'(by omega)).coeff := by
            have h := BigIntListDenotes.getElem hdenB i.toNat (by omega) (by simp; omega)
            simpa [List.getElem_map] using h
          refine ⟨cA, hldCA, hsA[i.toNat]'(by omega), hldAi,
            cB, hldCB, hsB[i.toNat]'(by omega), hldBi, ?_⟩
          refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
          refine ⟨st, (A.terms[i.toNat]'hilt).coeff, (B.terms[i.toNat]'(by omega)).coeff, _,
            hwfSt, hdAi, hdBi, by framecalc using hflat, ?_⟩
          fbranch hcmpNe hcmpEq
          · have hcNe : (A.terms[i.toNat]'hilt).coeff ≠ (B.terms[i.toNat]'(by omega)).coeff :=
              fun h => hcmpNe ((cmpInt64_eq_zero_iff_kit _ _).mpr h)
            have hABne : A ≠ B := by
              intro hEq; apply hcNe; subst hEq; rfl
            rw [ite_eq_right_iff.mpr (fun h => absurd h hABne)] at hQ; exact hQ
          · have hcEq : (A.terms[i.toNat]'hilt).coeff = (B.terms[i.toNat]'(by omega)).coeff :=
              (cmpInt64_eq_zero_iff_kit _ _).mp hcmpEq
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            refine wp_join0 (fun ml' =>
                  ml' = ml ∧ A.terms[i.toNat]'hilt = B.terms[i.toNat]'(by omega))
              (fun _ ml' ⟨hmlEq, htEq⟩ => by
                rw [hmlEq]; simp only [Blocks.get]; wp_unfold
                refine hBack (i + 1#64) ml (by omega) ⟨rfl, by omega, fun k hk => ?_⟩
                by_cases hki : k < i.toNat
                · exact hpref k hki
                · have hkeq : k = i.toNat := by omega
                  subst hkeq; exact htEq)
              (fun J1 hJ1 => ?_)
            fbranch hnvPos hnvZero
            · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
              have hldEA : loadVal ml i64 (aPtr + 8#64) = some eA :=
                loadVal_cell64 (by framecalc using hflat)
              have hldEB : loadVal ml i64 (bPtr + 8#64) = some eB :=
                loadVal_cell64 (by framecalc using hflat)
              have hsumNv : i.toNat * A.nvars + A.nvars = (i.toNat + 1) * A.nvars := by
                rw [Nat.add_mul, Nat.one_mul]
              have hboundA : (i.toNat + 1) * A.nvars ≤ (hsA.length + cTailA.length) * A.nvars :=
                Nat.mul_le_mul_right A.nvars (by omega)
              have hboundB : (i.toNat + 1) * A.nvars ≤ (hsB.length + cTailB.length) * B.nvars := by
                rw [← hnvAB]; exact Nat.mul_le_mul_right A.nvars (by omega)
              have hptrA : eA + i * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
                  eA + BitVec.ofNat 64 (4 * (i.toNat * A.nvars)) := by
                congr 1; apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvANat,
                  show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : i.toNat * A.nvars < 2 ^ 64), Nat.mul_comm]
              have hptrB : eB + i * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
                  eB + BitVec.ofNat 64 (4 * (i.toNat * A.nvars)) := by
                congr 1; apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvANat,
                  show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : i.toNat * A.nvars < 2 ^ 64), Nat.mul_comm]
              have hFocA := array32_slice_focus (a := eA)
                (xs := mpolyEncodeExps A.terms ++ eTailA)
                (off := i.toNat * A.nvars) (len := A.nvars) (by rw [hesALen]; omega)
              have hFocB := array32_slice_focus (a := eB)
                (xs := mpolyEncodeExps B.terms ++ eTailB)
                (off := i.toNat * A.nvars) (len := A.nvars) (by rw [hesBLen]; omega)
              have hmFoc := hflat
              rw [hFocA, hFocB] at hmFoc
              have hrowA :
                ((mpolyEncodeExps A.terms ++ eTailA).drop (i.toNat * A.nvars)).take A.nvars =
                  (A.terms[i.toNat]'hilt).exp.map (BitVec.ofNat 32) :=
                mpolyEncodeExps_row (fun t ht => (hcanA.1 t ht).2) i.toNat hilt
              have hrowB :
                ((mpolyEncodeExps B.terms ++ eTailB).drop (i.toNat * A.nvars)).take A.nvars =
                  (B.terms[i.toNat]'(by omega)).exp.map (BitVec.ofNat 32) := by
                rw [hnvAB]
                exact mpolyEncodeExps_row (fun t ht => (hcanB.1 t ht).2) i.toNat (by omega)
              have hdecA :
                (((mpolyEncodeExps A.terms ++ eTailA).drop (i.toNat * A.nvars)).take A.nvars).map
                  BitVec.toNat = (A.terms[i.toNat]'hilt).exp := by
                rw [hrowA]; exact bv32_map_ofNat_toNat (hu32A _ (List.getElem_mem hilt))
              have hdecB :
                (((mpolyEncodeExps B.terms ++ eTailB).drop (i.toNat * A.nvars)).take A.nvars).map
                  BitVec.toNat = (B.terms[i.toNat]'(by omega)).exp := by
                rw [hrowB]; exact bv32_map_ofNat_toNat (hu32B _ (List.getElem_mem (by omega)))
              refine ⟨eA, hldEA, eB, hldEB, ?_⟩
              wp_unfold; refine wp_call_spec hExpCmp ?_; dsimp only [vals, Arg.val]
              rw [hptrA, hptrB]
              refine ⟨((mpolyEncodeExps A.terms ++ eTailA).drop (i.toNat * A.nvars)).take A.nvars,
                ((mpolyEncodeExps B.terms ++ eTailB).drop (i.toNat * A.nvars)).take A.nvars, _,
                by rw [List.length_take_of_le (by simp [hesALen]; omega), hnvANat],
                by rw [List.length_take_of_le (by simp [hesBLen]; omega), hnvANat],
                by framecalc using hmFoc, ?_⟩
              rw [hdecA, hdecB]
              fbranch hecmpNe hecmpEq
              · have hexpNe : (A.terms[i.toNat]'hilt).exp ≠ (B.terms[i.toNat]'(by omega)).exp := by
                  intro heq; apply hecmpNe; rw [heq, mpolyExpCmp_refl]; rfl
                have hABne : A ≠ B := fun h => hexpNe (by subst h; rfl)
                rw [ite_eq_right_iff.mpr (fun h => absurd h hABne)] at hQ; exact hQ
              · have hexpEq : (A.terms[i.toNat]'hilt).exp = (B.terms[i.toNat]'(by omega)).exp := by
                  apply (mpolyExpCmp_eq_iff _ _).mp
                  cases hord :
                    mpolyExpCmp (A.terms[i.toNat]'hilt).exp (B.terms[i.toNat]'(by omega)).exp with
                  | eq => rfl
                  | lt => rw [hord] at hecmpEq; cases hecmpEq
                  | gt => rw [hord] at hecmpEq; cases hecmpEq
                have htEq : A.terms[i.toNat]'hilt = B.terms[i.toNat]'(by omega) := by
                  cases h1 : A.terms[i.toNat]'hilt; cases h2 : B.terms[i.toNat]'(by omega)
                  rw [h1, h2] at hcEq hexpEq; dsimp only at hcEq hexpEq; subst hcEq; subst hexpEq;
                  rfl
                exact hJ1 ml ⟨rfl, htEq⟩
            · have hnvEq0 : A.nvars = 0 := by
                have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                rw [hnvANat] at this; exact this
              have hexpA0 : (A.terms[i.toNat]'hilt).exp = [] :=
                List.eq_nil_of_length_eq_zero ((hcanA.1 _ (List.getElem_mem hilt)).2.trans hnvEq0)
              have hexpB0 : (B.terms[i.toNat]'(by omega)).exp = [] :=
                List.eq_nil_of_length_eq_zero
                  ((hcanB.1 _ (List.getElem_mem (by omega))).2.trans (hnvAB.symm.trans hnvEq0))
              have htEq : A.terms[i.toNat]'hilt = B.terms[i.toNat]'(by omega) := by
                cases h1 : A.terms[i.toNat]'hilt; cases h2 : B.terms[i.toNat]'(by omega)
                rw [h1] at hexpA0; rw [h2] at hexpB0; rw [h1, h2] at hcEq
                dsimp only at hcEq hexpA0 hexpB0; subst hcEq; subst hexpA0; subst hexpB0; rfl
              exact hJ1 ml ⟨rfl, htEq⟩
        · rw [hlenANat] at hige
          have htsEq : A.terms = B.terms :=
            List.ext_getElem hlenAB (fun k h1 h2 => hpref k (by omega))
          have hAB : A = B := by
            cases A; cases B; dsimp only at hnvAB htsEq; subst hnvAB; subst htsEq; rfl
          rw [ite_eq_left_iff.mpr (fun h => absurd hAB h)] at hQ; exact hQ
      · wp_unfold; exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

private theorem fmpz_mpoly_equal_self_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hExpCmp : Γ.Has "mpoly_exp_cmp" mpolyExpCmpSelfSpec) :
    ∀ xs m Q X, fmpzMpolyEqualSelfSpec xs m Q X → Func.wp Γ fmpz_mpoly_equal.body xs m Q X := by
  rintro ⟨pool, aPtr, bPtr, ⟨⟩⟩ m Q X ⟨st, A, R, rfl, hwfSt, hnvALt, hm, hQ⟩
  have hmA0 : (FmpzMpolyAt st aPtr A ⋆ (BiPool.At pool st ⋆ R)) m := by framecalc using hm
  rcases sep_iff.mp hmA0 with ⟨mA, mR1, huA, hdA,
    ⟨cA, eA, hsA, cTailA, eTailA, hcanA, hu32A, hlenA, hltA, hetA, hdenA, hmA⟩, hmR1⟩
  have hflat : (BiPool.At pool st ⋆
      cell64 aPtr cA ⋆ cell64 (aPtr + 8#64) eA ⋆
      cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 (hsA.length + cTailA.length)) ⋆
      cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
      array64 cA (hsA ++ cTailA) ⋆ array (t := i32) eA (mpolyEncodeExps A.terms ++ eTailA) ⋆
      R) m := by
    have h1 := sep_iff.mpr ⟨mA, mR1, huA, hdA, hmA, hmR1⟩; framecalc using h1
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hlenANat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldNvA : loadVal m i64 (aPtr + 32#64) = some (BitVec.ofNat 64 A.nvars) :=
    loadVal_cell64 (by framecalc using hflat)
  have hldLenA : loadVal m i64 (aPtr + 16#64) = some (BitVec.ofNat 64 A.terms.length) :=
    loadVal_cell64 (by framecalc using hflat)
  have hesALen : (mpolyEncodeExps A.terms ++ eTailA).length =
    (hsA.length + cTailA.length) * A.nvars := by
    rw [List.length_append, mpolyEncodeExps_length (fun t ht => (hcanA.1 t ht).2), hetA,
      ← hlenA, Nat.add_mul]
  have hesABytesLt : 4 * ((hsA.length + cTailA.length) * A.nvars) < 2 ^ 64 := by
    have h := array32_sep_cell64_lt (by framecalc using hflat :
      (cell64 aPtr cA ⋆ array (t := i32) eA (mpolyEncodeExps A.terms ++ eTailA) ⋆ _) m)
    rw [hesALen] at h; exact h
  dsimp only [Func.wp, fmpz_mpoly_equal, fmpz_mpoly_equal_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, BitVec.ofNat 64 A.nvars, hldNvA, ?_⟩
  fbranch hnvNe hnvEq
  · exact absurd rfl hnvNe
  · refine ⟨BitVec.ofNat 64 A.terms.length, hldLenA, BitVec.ofNat 64 A.terms.length, hldLenA, ?_⟩
    fbranch hlenNe hlenEq
    · exact absurd rfl hlenNe
    · refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, ?_⟩
      fwhile_vars (μ := fun i => A.terms.length - i.toNat)
        (inv := fun i ml => ml = m ∧ i.toNat ≤ A.terms.length)
      · rintro ⟨rfl, hile⟩
        wp_unfold; refine ⟨BitVec.ofNat 64 A.terms.length, hldLenA, ?_⟩
        fbranch hilt hige
        · rw [hlenANat] at hilt
          have hldCA : loadVal ml i64 aPtr = some cA := loadVal_cell64 (by framecalc using hflat)
          have hldAi : loadVal ml i64 (cA + i * 8#64) = some (hsA[i.toNat]'(by omega)) := by
            have h := array64_load_idx_mp (m := ml) (a := cA) (xs := hsA ++ cTailA) (i := i)
              (by rw [List.length_append, hlenA]; omega) (by framecalc using hflat)
            rwa [List.getElem_append_left (by omega)] at h
          have hdAi : BigInt.Denotes st (hsA[i.toNat]'(by omega)) (A.terms[i.toNat]'hilt).coeff :=
            by
            have h := BigIntListDenotes.getElem hdenA i.toNat (by omega) (by simp [hilt])
            simpa [List.getElem_map] using h
          refine ⟨cA, hldCA, hsA[i.toNat]'(by omega), hldAi,
            cA, hldCA, hsA[i.toNat]'(by omega), hldAi, ?_⟩
          refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
          refine ⟨st, (A.terms[i.toNat]'hilt).coeff, (A.terms[i.toNat]'hilt).coeff, _,
            hwfSt, hdAi, hdAi, by framecalc using hflat, ?_⟩
          fbranch hcmpNe hcmpEq
          · exact absurd ((cmpInt64_eq_zero_iff_kit _ _).mpr rfl) hcmpNe
          · have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            refine wp_join0 (fun ml' => ml' = ml)
              (fun _ ml' hmlEq => by
                rw [hmlEq]; simp only [Blocks.get]; wp_unfold
                exact hBack (i + 1#64) ml (by omega) ⟨rfl, by omega⟩)
              (fun J1 hJ1 => ?_)
            fbranch hnvPos hnvZero
            · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
              have hldEA : loadVal ml i64 (aPtr + 8#64) = some eA :=
                loadVal_cell64 (by framecalc using hflat)
              have hsumNv : i.toNat * A.nvars + A.nvars = (i.toNat + 1) * A.nvars := by
                rw [Nat.add_mul, Nat.one_mul]
              have hboundA : (i.toNat + 1) * A.nvars ≤ (hsA.length + cTailA.length) * A.nvars :=
                Nat.mul_le_mul_right A.nvars (by omega)
              have hptrA : eA + i * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
                  eA + BitVec.ofNat 64 (4 * (i.toNat * A.nvars)) := by
                congr 1; apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvANat,
                  show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : i.toNat * A.nvars < 2 ^ 64), Nat.mul_comm]
              have hFocA := array32_slice_focus (a := eA)
                (xs := mpolyEncodeExps A.terms ++ eTailA)
                (off := i.toNat * A.nvars) (len := A.nvars) (by rw [hesALen]; omega)
              have hmFoc := hflat; rw [hFocA] at hmFoc
              refine ⟨eA, hldEA, eA, hldEA, ?_⟩
              wp_unfold; refine wp_call_spec hExpCmp ?_; dsimp only [vals, Arg.val]
              rw [hptrA]
              refine ⟨((mpolyEncodeExps A.terms ++ eTailA).drop (i.toNat * A.nvars)).take A.nvars,
                _, rfl, by rw [List.length_take_of_le (by simp [hesALen]; omega), hnvANat],
                by framecalc using hmFoc, ?_⟩
              fbranch h0Ne h0Eq
              · exact absurd rfl h0Ne
              · exact hJ1 ml rfl
            · exact hJ1 ml rfl
        · exact hQ
      · wp_unfold; exact hJ 0#64 m ⟨rfl, Nat.zero_le _⟩

/-- `fmpz_mpoly_equal(pool, a, b) -> 1` iff `A = B` (dual-mode `a ≠ b` ∨ `a = b`). -/
theorem fmpz_mpoly_equal_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hExpCmp : Γ.Has "mpoly_exp_cmp" mpolyExpCmpSpec)
    (hExpCmpSelf : Γ.Has "mpoly_exp_cmp" mpolyExpCmpSelfSpec) :
    ∀ xs m Q X, fmpzMpolyEqualSpec xs m Q X → Func.wp Γ fmpz_mpoly_equal.body xs m Q X :=
  Spec.impl_or (fmpz_mpoly_equal_disj_wp Γ hCmp hExpCmp)
    (fmpz_mpoly_equal_self_wp Γ hCmp hExpCmpSelf)

/-! ## 3. `fmpz_mpoly_content` (`19`), `scalar_divexact_fmpz` (`20`), `neg` (`22`),
  `primitive_part_inplace` (`30`) -/

/-- `fmpz_mpoly_content(pool, p) -> h`: `BI_OOM` or handle denoting `(mpolyContentSpec P : Int)`,
preserving exact backing capacity `alloc` and domain `dP`. -/
theorem fmpz_mpoly_content_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hGcdOom : Γ.Has "bi_gcd" biGcdOomSpec) :
    ∀ xs m Q X, fmpzMpolyContentSpec xs m Q X → Func.wp Γ fmpz_mpoly_content.body xs m Q X := by
  rintro ⟨pool, p, ⟨⟩⟩ m Q X ⟨st, P, alloc, dP, R, hwfSt, hm, hQ⟩
  have hcan : mpolyIsCanonical P := by
    have h : (WithDom (FmpzMpolyAtCap st p P alloc) dP ⋆ (BiPool.At pool st ⋆ R)) m := by
      framecalc using hm
    rcases sep_iff.mp h with ⟨_, _, _, _, ⟨hp, _⟩, _⟩; exact hp.1
  obtain ⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hnvLt, hlen, hal, hlt, het, _, hden,
      hD, hflat⟩ := fmpzMpolyRawAtCap_withDom_unpack (by
        have h : (WithDom (FmpzMpolyAtCap st p P alloc) dP ⋆ (BiPool.At pool st ⋆ R)) m := by
          framecalc using hm
        exact withDom_mono_pred (fun _ hp => hp.2) h)
  have hPAt : ∀ (stl : PoolState) (ml : Mem 64), st.Extends stl →
      (BiPool.At pool stl ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
       cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
       array64 cPtr (hs ++ cTail) ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆
       R) ml → (BiPool.At pool stl ⋆ WithDom (FmpzMpolyAtCap stl p P alloc) dP ⋆ R) ml := by
    intro stl ml hExt hml
    have hpack : (WithDom (FmpzMpolyAtCap stl p P alloc) dP ⋆ (BiPool.At pool stl ⋆ R)) ml :=
      fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
        (hs := hs) (cTail := cTail) (eTail := eTail) hcan hu32 hnvLt hlen hal hlt het
        (BigIntListDenotes.mono hExt hden) hD (by framecalc using hml)
    framecalc using hpack
  have hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_mpoly_content, fmpz_mpoly_content_body]
  fwhile_vars (μ := fun _ i => P.terms.length - i.toNat)
    (inv := fun g i ml =>
      ∃ (stl : PoolState),
        stl.Wf ∧ st.Extends stl ∧ i.toNat ≤ P.terms.length ∧
        BigInt.Denotes stl g
          (((P.terms.take i.toNat).foldl (fun acc t => Nat.gcd acc t.coeff.natAbs) 0 : Nat) : Int) ∧
        (BiPool.At pool stl ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
         cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
         cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
         cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
         array64 cPtr (hs ++ cTail) ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆
         R) ml)
  · rintro ⟨stl, hwfL, hExtL, hile, hdg, hml⟩
    have hldLen : loadVal ml i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
      loadVal_cell64 (by framecalc using hml)
    wp_unfold; refine ⟨BitVec.ofNat 64 P.terms.length, hldLen, ?_⟩
    fbranch hilt hige
    · rw [hlenNat] at hilt
      have hldC : loadVal ml i64 p = some cPtr := loadVal_cell64 (by framecalc using hml)
      have hldCi : loadVal ml i64 (cPtr + i * 8#64) = some (hs[i.toNat]'(by omega)) := by
        have h := array64_load_idx_mp (m := ml) (a := cPtr) (xs := hs ++ cTail) (i := i)
          (by rw [List.length_append, hlen]; omega) (by framecalc using hml)
        rwa [List.getElem_append_left (by omega)] at h
      have hdCi : BigInt.Denotes stl (hs[i.toNat]'(by omega)) (P.terms[i.toNat]'hilt).coeff := by
        have h := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hden) i.toNat
          (by omega) (by simp [hilt])
        simpa [List.getElem_map] using h
      have hciNz : (P.terms[i.toNat]'hilt).coeff ≠ 0 := (hcan.1 _ (List.getElem_mem hilt)).1
      have hciNe1 : hs[i.toNat]'(by omega) ≠ 1#64 :=
        fun h => hciNz ((BigInt.Denotes.eq_one_iff hdCi).mp h)
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine ⟨cPtr, hldC, hs[i.toNat]'(by omega), hldCi, ?_⟩
      let gNat := (P.terms.take i.toNat).foldl (fun acc t => Nat.gcd acc t.coeff.natAbs) 0
      let gNext := Nat.gcd gNat (P.terms[i.toNat]'hilt).coeff.natAbs
      have hstepEq : (P.terms.take (i.toNat + 1)).foldl (fun acc t =>
            Nat.gcd acc t.coeff.natAbs) 0 =
          gNext := mpolyContent_foldl_step P.terms i.toNat hilt
      fjoin_vars (inv := fun g' ml2 =>
        ∃ stl2 : PoolState,
          stl2.Wf ∧ st.Extends stl2 ∧
          BigInt.Denotes stl2 g' (gNext : Int) ∧
          (BiPool.At pool stl2 ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
           cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
           cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
           cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
           array64 cPtr (hs ++ cTail) ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆
           R) ml2)
      · rintro ⟨stl2, hwf2, hExt2, hdg2, hml2⟩
        wp_unfold
        exact hBack g' (i + 1#64) ml2 (by omega)
          ⟨stl2, hwf2, hExt2, by omega, by rw [hi1, hstepEq]; exact hdg2, hml2⟩
      · fbranch hne0 hEq0
        · fjoin_vars (inv := fun g1 ml1 =>
            ∃ stl1 : PoolState,
              stl1.Wf ∧ st.Extends stl1 ∧
              (g1 = 0#64 ∨ BigInt.Denotes stl1 g1 (gNext : Int)) ∧
              (BiPool.At pool stl1 ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
               cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
               cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
               cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
               array64 cPtr (hs ++ cTail) ⋆
               array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R) ml1)
          · rintro ⟨stl1, hwf1, hExt1, hdg1, hml1⟩
            fbranch hoom hnn
            · exact hQ 0#64 stl1 ml1 hwf1 hExt1 (Or.inl rfl) (hPAt stl1 ml1 hExt1 hml1)
            · have hd1 : BigInt.Denotes stl1 g1 (gNext : Int) := by
                rcases hdg1 with h0 | hd; exact absurd h0 hnn; exact hd
              fbranch h1 hne1
              · have hgNext1 : gNext = 1 := by
                  have h := (BigInt.Denotes.eq_three_iff hd1).mp h1; omega
                have hcont1 : mpolyContentSpec P = 1 := by
                  unfold mpolyContentSpec
                  have hsp : P.terms = P.terms.take (i.toNat + 1) ++ P.terms.drop (i.toNat + 1) :=
                    (List.take_append_drop _ _).symm
                  rw [hsp, List.foldl_append, hstepEq, hgNext1, mpolyContent_foldl_one]
                rw [hcont1] at hQ
                exact hQ 3#64 stl1 ml1 hwf1 hExt1 (Or.inr (BigInt.Denotes.one stl1))
                  (hPAt stl1 ml1 hExt1 hml1)
              · exact hJ g1 ml1 ⟨stl1, hwf1, hExt1, hd1, hml1⟩
          · fbranch hg0 hgNz
            · have hgNat0 : gNat = 0 := by
                have := (BigInt.Denotes.eq_one_iff hdg).mp hg0; omega
              have hgNextAbs : gNext = (P.terms[i.toNat]'hilt).coeff.natAbs := by
                dsimp [gNext]; rw [hgNat0, Nat.gcd_zero_left]
              fjoin_vars (inv := fun g1 ml1 =>
                ∃ stl1 : PoolState,
                  stl1.Wf ∧ st.Extends stl1 ∧
                  (g1 = 0#64 ∨ BigInt.Denotes stl1 g1 (gNext : Int)) ∧
                  (BiPool.At pool stl1 ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
                   cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
                   cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
                   cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
                   array64 cPtr (hs ++ cTail) ⋆
                   array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R) ml1)
              · exact hJ g1 ml1
              · refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
                refine ⟨stl, (P.terms[i.toNat]'hilt).coeff, _, hwfL, hdCi,
                  by framecalc using hml, ?_⟩
                fbranch hneg hnonneg
                · have hlt0 : (P.terms[i.toNat]'hilt).coeff < 0 := by
                    by_cases h : (P.terms[i.toNat]'hilt).coeff < 0
                    · exact h
                    · simp [h] at hneg
                  refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
                  refine ⟨stl, (P.terms[i.toNat]'hilt).coeff, _, hwfL, hdCi,
                    by framecalc using hml, ?_⟩
                  dsimp only; intro res stl1 ml1 hwf1 hExtL1 hres hml1
                  have hnegEq : -(P.terms[i.toNat]'hilt).coeff = (gNext : Int) := by
                    rw [hgNextAbs]; omega
                  rw [hnegEq] at hres
                  exact hJ res ml1 ⟨stl1, hwf1, PoolState.Extends.trans hExtL hExtL1, hres,
                    by framecalc using hml1⟩
                · have hge0 : 0 ≤ (P.terms[i.toNat]'hilt).coeff := by
                    by_cases h : (P.terms[i.toNat]'hilt).coeff < 0
                    · simp [h] at hnonneg
                    · omega
                  have hposEq : (P.terms[i.toNat]'hilt).coeff = (gNext : Int) := by
                    rw [hgNextAbs]; omega
                  exact hJ (hs[i.toNat]'(by omega)) ml
                    ⟨stl, hwfL, hExtL, Or.inr (hposEq ▸ hdCi), hml⟩
            · refine wp_call_spec hGcdOom ?_; dsimp only [vals, Arg.val]
              refine ⟨stl, (gNat : Int), (P.terms[i.toNat]'hilt).coeff, _, hwfL, hdg, hdCi,
                by framecalc using hml, ?_⟩
              dsimp only; intro res stl1 ml1 hwf1 hExtL1 hres hml1
              have hnatAbs : (gNat : Int).natAbs = gNat := Int.natAbs_natCast gNat
              rw [hnatAbs] at hres
              exact hJ res ml1 ⟨stl1, hwf1, PoolState.Extends.trans hExtL hExtL1, hres,
                by framecalc using hml1⟩
        · exact absurd hEq0 hciNe1
    · rw [hlenNat] at hige
      have hiEq : i.toNat = P.terms.length := by omega
      rw [hiEq, List.take_length] at hdg
      exact hQ g stl ml hwfL hExtL (Or.inr hdg) (hPAt stl ml hExtL hml)
  · wp_unfold
    exact hJ 1#64 0#64 m ⟨st, hwfSt, PoolState.Extends.refl st, Nat.zero_le _,
      by simp [BigInt.Denotes.zero], by framecalc using hflat⟩

/-- `fmpz_mpoly_scalar_divexact_fmpz(pool, p, c) -> {0, 1}`: in-place exact division by `c ≠ 0`. -/
theorem fmpz_mpoly_scalar_divexact_fmpz_wp (Γ : Env)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec) :
    ∀ xs m Q X, fmpzMpolyScalarDivexactFmpzSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_scalar_divexact_fmpz.body xs m Q X := by
  rintro ⟨pool, p, cH, ⟨⟩⟩ m Q X ⟨st, P, c, alloc, dP, R, hwfSt, hdc, hdvd, hm, hQ⟩
  have hcan : mpolyIsCanonical P := by
    have h : (WithDom (FmpzMpolyAtCap st p P alloc) dP ⋆ (BiPool.At pool st ⋆ R)) m := by
      framecalc using hm
    rcases sep_iff.mp h with ⟨_, _, _, _, ⟨hp, _⟩, _⟩; exact hp.1
  obtain ⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hnvLt, hlen, hal, hlt, het, _, hden,
      hD, hflat⟩ := fmpzMpolyRawAtCap_withDom_unpack (by
        have h : (WithDom (FmpzMpolyAtCap st p P alloc) dP ⋆ (BiPool.At pool st ⋆ R)) m := by
          framecalc using hm
        exact withDom_mono_pred (fun _ hp => hp.2) h)
  have hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldLen : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
    loadVal_cell64 (by framecalc using hflat)
  have hSlotPack : ∀ (stl : PoolState) (hsL : List (BitVec 64)) (ml : Mem 64),
      hsL.length = P.terms.length →
      (BiPool.At pool stl ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
       cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
       array64 cPtr (hsL ++ cTail) ⋆
       array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R) ml →
      (BiPool.At pool stl ⋆ WithDom (FmpzMpolySlotCapNv p P.nvars alloc) dP ⋆ R) ml := by
    intro stl hsL ml hlenL hml
    have hbuf : (WithDom (FmpzMpolyBufAt p P.nvars P.terms.length (hsL ++ cTail)
        (mpolyEncodeExps P.terms ++ eTail)) dP ⋆ (BiPool.At pool stl ⋆ R)) ml :=
      fmpzMpolyBufAt_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr) (nv := P.nvars)
        (n := P.terms.length) (cs := hsL ++ cTail) (es := mpolyEncodeExps P.terms ++ eTail)
        (D := dP) (by simp [hlenL]) (by simp [hlenL, ← hlen, hal, hlt]) hnvLt
        (by rw [List.length_append, mpolyEncodeExps_length hlenE, het, List.length_append,
              hlenL, ← hlen, Nat.add_mul])
        (by intro k; rw [hD k]; simp only [List.length_append, hlenL, ← hlen, hal,
              mpolyEncodeExps_length hlenE, het, ← Nat.add_mul])
        (by simp only [List.length_append, hlenL, ← hlen, hal]; framecalc using hml)
    have hSl := withDom_mono_pred (P' := FmpzMpolySlotCapNv p P.nvars alloc)
      (fun _ hb => ⟨P.terms.length, hsL ++ cTail, mpolyEncodeExps P.terms ++ eTail,
        by simp [hlenL, ← hlen, hal], hb⟩) hbuf
    framecalc using hSl
  dsimp only [Func.wp, fmpz_mpoly_scalar_divexact_fmpz, fmpz_mpoly_scalar_divexact_fmpz_body]
  fbranch hc0 hcNz
  · exact (hQ 0#64 st m (Or.inl rfl) hwfSt (PoolState.Extends.refl st)).2 rfl
      (hSlotPack st hs m hlen (by framecalc using hflat))
  · have hcIntNz : c ≠ 0 := fun h => hcNz ((BigInt.Denotes.eq_one_iff hdc).mpr h)
    have hdvdAll : ∀ t ∈ P.terms, c ∣ t.coeff := hdvd hcIntNz
    fbranch hc1 hcNe1
    · have hcEq1 : c = 1 := (BigInt.Denotes.eq_three_iff hdc).mp hc1
      have hDiv1 : mpolyScalarDivSpec P c = P := by rw [hcEq1]; exact mpolyScalarDivSpec_one P
      rw [hDiv1] at hQ
      exact (hQ 1#64 st m (Or.inr rfl) hwfSt (PoolState.Extends.refl st)).1 rfl hcIntNz hm
    · wp_unfold; refine ⟨BitVec.ofNat 64 P.terms.length, hldLen, ?_⟩
      fbranch hlen0 hlenNz
      · have hnil : P.terms = [] := by
          have := congrArg BitVec.toNat hlen0; rw [hlenNat] at this
          exact List.eq_nil_of_length_eq_zero (by simpa using this)
        have hDiv0 : mpolyScalarDivSpec P c = P := by
          unfold mpolyScalarDivSpec
          cases P; dsimp only at hnil ⊢; subst hnil; rfl
        rw [hDiv0] at hQ
        exact (hQ 1#64 st m (Or.inr rfl) hwfSt (PoolState.Extends.refl st)).1 rfl hcIntNz hm
      · fwhile_vars (μ := fun i => P.terms.length - i.toNat)
          (inv := fun i ml =>
            ∃ (stl : PoolState) (hsL : List (BitVec 64)),
              stl.Wf ∧ st.Extends stl ∧ i.toNat ≤ P.terms.length ∧
              hsL.length = P.terms.length ∧
              BigIntListDenotes stl (hsL.take i.toNat)
                ((P.terms.take i.toNat).map fun t => t.coeff.ediv c) ∧
              hsL.drop i.toNat = hs.drop i.toNat ∧
              (BiPool.At pool stl ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
               cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
               cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
               cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
               array64 cPtr (hsL ++ cTail) ⋆
               array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R) ml)
        · rintro ⟨stl, hsL, hwfL, hExtL, hile, hlenL, hdenPref, hdropEq, hml⟩
          have hldL : loadVal ml i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
            loadVal_cell64 (by framecalc using hml)
          wp_unfold; refine ⟨BitVec.ofNat 64 P.terms.length, hldL, ?_⟩
          fbranch hilt hige
          · rw [hlenNat] at hilt
            have hldC : loadVal ml i64 p = some cPtr := loadVal_cell64 (by framecalc using hml)
            have hAiEq : hsL[i.toNat]'(by omega) = hs[i.toNat]'(by omega) := by
              have h1 := congrArg (·.head?) hdropEq
              rw [List.drop_eq_getElem_cons (by omega : i.toNat < hsL.length),
                  List.drop_eq_getElem_cons (by omega : i.toNat < hs.length)] at h1
              exact Option.some.inj h1
            have hldCi : loadVal ml i64 (cPtr + i * 8#64) = some (hs[i.toNat]'(by omega)) := by
              have h := array64_load_idx_mp (m := ml) (a := cPtr) (xs := hsL ++ cTail) (i := i)
                (by rw [List.length_append, hlenL]; omega) (by framecalc using hml)
              rw [List.getElem_append_left (by omega), hAiEq] at h; exact h
            have hdCi : BigInt.Denotes stl (hs[i.toNat]'(by omega)) (P.terms[i.toNat]'hilt).coeff :=
              by
              have h := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hden) i.toNat
                (by omega) (by simp [hilt])
              simpa [List.getElem_map] using h
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            fjoin_vars (inv := fun qh ml1 =>
              ∃ stl1 : PoolState,
                stl1.Wf ∧ stl.Extends stl1 ∧
                (qh = 0#64 ∨ BigInt.Denotes stl1 qh ((P.terms[i.toNat]'hilt).coeff.ediv c)) ∧
                (BiPool.At pool stl1 ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
                 cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
                 cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
                 cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
                 array64 cPtr (hsL ++ cTail) ⋆
                 array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R) ml1)
            · rintro ⟨stl1, hwf1, hExtL1, hqRes, hml1⟩
              have hExt1 := PoolState.Extends.trans hExtL hExtL1
              fbranch hq0 hqNz
              · exact (hQ 0#64 stl1 ml1 (Or.inl rfl) hwf1 hExt1).2 rfl
                  (hSlotPack stl1 hsL ml1 hlenL hml1)
              · have hdq : BigInt.Denotes stl1 qh ((P.terms[i.toNat]'hilt).coeff.ediv c) := by
                  rcases hqRes with h0 | hd; exact absurd h0 hqNz; exact hd
                have hldC1 : loadVal ml1 i64 p = some cPtr :=
                  loadVal_cell64 (by framecalc using hml1)
                obtain ⟨hst, hml2⟩ := array64_store_idx_mp (i := i) (v := qh)
                  (by rw [List.length_append, hlenL]; omega)
                  (by framecalc using hml1 : (array64 cPtr (hsL ++ cTail) ⋆ _) ml1)
                rw [List.set_append_left (h := (by omega : i.toNat < hsL.length))] at hml2
                have hdenPref' : BigIntListDenotes stl1 ((hsL.set i.toNat qh).take (i + 1#64).toNat)
                    ((P.terms.take (i + 1#64).toNat).map fun t => t.coeff.ediv c) := by
                  rw [hi1, List.take_succ_eq_append_getElem (by simp [hlenL]; omega),
                    List.take_succ_eq_append_getElem hilt, List.map_append, List.map_cons,
                    List.map_nil, List.getElem_set_self]
                  have htk : (hsL.set i.toNat qh).take i.toNat = hsL.take i.toNat := by
                    apply List.ext_getElem (by simp [hlenL])
                    intro k hk1 hk2
                    have hki : k < i.toNat := by
                      simp [List.length_take_of_le (by omega : i.toNat ≤ hsL.length)] at hk2
                      exact hk2
                    simp [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                  rw [htk]
                  exact BigIntListDenotes.append (BigIntListDenotes.mono hExtL1 hdenPref)
                    ⟨hdq, trivial⟩
                have hdrop' : (hsL.set i.toNat qh).drop (i + 1#64).toNat =
                    hs.drop (i + 1#64).toNat := by
                  rw [hi1, show hs.drop (i.toNat + 1) = (hs.drop i.toNat).drop 1 by
                      simp [List.drop_drop, Nat.add_comm], ← hdropEq, List.drop_drop]
                  apply List.ext_getElem (by simp [hlenL])
                  intro k hk1 hk2
                  have hne : i.toNat ≠ i.toNat + 1 + k := by omega
                  simp [List.getElem_set_ne hne]
                refine ⟨cPtr, hldC1, hst, ?_⟩
                exact hBack (i + 1#64) (storeMem ml1 i64 (cPtr + i * 8#64) qh) (by omega)
                  ⟨stl1, hsL.set i.toNat qh, hwf1, hExt1,
                   by omega, by simp [hlenL], hdenPref', hdrop', by framecalc using hml2⟩
            · fbranch hcNeg1 hcOther
              · have hcEqNeg1 : c = -1 := by
                  have hdNeg1 : BigInt.Denotes stl (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF) (-1) :=
                    Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
                  have hdcL := BigInt.Denotes.mono hExtL hdc
                  rw [hcNeg1] at hdcL
                  exact BigInt.Denotes.eq_unique hdcL hdNeg1
                refine ⟨cPtr, hldC, hs[i.toNat]'(by omega), hldCi, ?_⟩
                refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
                refine ⟨stl, (P.terms[i.toNat]'hilt).coeff, _, hwfL, hdCi, by framecalc using hml,
                      ?_⟩
                dsimp only; intro res stl1 ml1 hwf1 hExtL1 hres hml1
                have hed : -(P.terms[i.toNat]'hilt).coeff = (P.terms[i.toNat]'hilt).coeff.ediv c :=
                  by
                  rw [hcEqNeg1]; exact (int_ediv_neg_one _).symm
                rw [hed] at hres
                exact hJ res ml1 ⟨stl1, hwf1, hExtL1, hres, by framecalc using hml1⟩
              · refine ⟨cPtr, hldC, hs[i.toNat]'(by omega), hldCi, ?_⟩
                refine wp_call_spec hDivOom ?_; dsimp only [vals, Arg.val]
                have hopt : (BiPool.At pool stl ⋆ optCell64 0#64 0#64 ⋆
                    (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
                     cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
                     cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
                     cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
                     array64 cPtr (hsL ++ cTail) ⋆
                     array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R)) ml := by
                  unfold optCell64; simp only [↓reduceIte]; framecalc using hml
                refine ⟨stl, (P.terms[i.toNat]'hilt).coeff, c, 0#64, _, hwfL, hdCi,
                  BigInt.Denotes.mono hExtL hdc, hopt, ?_⟩
                dsimp only; intro qh rh stl1 ml1 hwf1 hExtL1 hqRes hml1
                unfold optCell64 at hml1
                have hml1' : (BiPool.At pool stl1 ⋆ emp ⋆
                    (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
                     cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
                     cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
                     cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
                     array64 cPtr (hsL ++ cTail) ⋆
                     array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R)) ml1 := by
                  simpa using hml1
                exact hJ qh ml1 ⟨stl1, hwf1, hExtL1,
                  hqRes.elim Or.inl (fun h => Or.inr h.2.1), by framecalc using hml1'⟩
          · rw [hlenNat] at hige
            have hiEq : i.toNat = P.terms.length := by omega
            rw [hiEq, List.take_of_length_le (by omega), List.take_length] at hdenPref
            have hcanDiv : mpolyIsCanonical (mpolyScalarDivSpec P c) :=
              mpolyScalarDiv_isCanonical hcan hcIntNz hdvdAll
            have hu32Div : mpolyExpsU32 (mpolyScalarDivSpec P c).terms := by
              intro u hu; unfold mpolyScalarDivSpec at hu; simp only [List.mem_map] at hu
              rcases hu with ⟨t, ht, rfl⟩; exact hu32 t ht
            have hencDiv : mpolyEncodeExps (mpolyScalarDivSpec P c).terms =
              mpolyEncodeExps P.terms := by
              unfold mpolyScalarDivSpec mpolyEncodeExps
              simp [List.flatMap_map]
            have hlenDiv : (mpolyScalarDivSpec P c).terms.length = P.terms.length := by
              simp [mpolyScalarDivSpec]
            have hdenDiv : BigIntListDenotes stl hsL
                ((mpolyScalarDivSpec P c).terms.map fun t => t.coeff) := by
              unfold mpolyScalarDivSpec; rw [List.map_map]; exact hdenPref
            have hnvDiv : (mpolyScalarDivSpec P c).nvars = P.nvars := rfl
            have hpack : (WithDom (FmpzMpolyAtCap stl p (mpolyScalarDivSpec P c) alloc) dP ⋆
                (BiPool.At pool stl ⋆ R)) ml :=
              fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
                (hs := hsL) (cTail := cTail) (eTail := eTail) hcanDiv hu32Div hnvLt
                (by rw [hlenL, hlenDiv]) (by omega) hlt het hdenDiv hD
                (by rw [hnvDiv, hlenDiv, hencDiv]; framecalc using hml)
            exact (hQ 1#64 stl ml (Or.inr rfl) hwfL hExtL).1 rfl hcIntNz (by framecalc using hpack)
        · wp_unfold
          exact hJ 0#64 m ⟨st, hs, hwfSt, PoolState.Extends.refl st, Nat.zero_le _, hlen,
            by simp [BigIntListDenotes], by simp, by framecalc using hflat⟩

/-- `fmpz_mpoly_neg(ctx, res, a) -> {0, 1}`: aliasing-safe `res = -A`, zero-realloc when
`res = a` or `(nvRes = A.nvars ∧ A.terms.length ≤ allocRes)`. -/
theorem fmpz_mpoly_neg_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec) :
    ∀ xs m Q X, fmpzMpolyNegSpec xs m Q X → Func.wp Γ fmpz_mpoly_neg.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, nvRes, allocRes, allocA, dRes, dA, R, hwfSt, hwfAr, hm, hQ⟩
  have hUnp :=
    mpolyCtxPtrs_unpack (by framecalc using hm : (MpolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (by framecalc using hUnp)
  dsimp only [Func.wp, fmpz_mpoly_neg, fmpz_mpoly_neg_body]
  wp_unfold; refine ⟨arena, hldAr, ?_⟩
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, nvRes, allocRes, allocA, dRes, dA,
    cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R,
    hwfSt, hwfAr, by framecalc using hUnp, ?_⟩
  dsimp only; intro rc ar1 allocRes1 dRes1 m1 hrc hwfAr1 hExtAr1 hCons1 hNoRealloc
  refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
  · subst h1
    wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    unfold FmpzMpolyUnaryCapPost at hm1
    have hcanA : mpolyIsCanonical A := by
      have h : (WithDom (FmpzMpolyAtCap st resPtr A allocRes1) dRes1 ⋆
          (FlintArenaAt arena ar1 ⋆ FmpzMpolyUnaryCapRest st resPtr aPtr A allocA dA ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R)) m1 := by
        framecalc using hm1
      rcases sep_iff.mp h with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    obtain ⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hnvLt, hlen, hal, hlt, het, _, hden,
        hD, hflat⟩ := fmpzMpolyRawAtCap_withDom_unpack (by
          have h : (WithDom (FmpzMpolyAtCap st resPtr A allocRes1) dRes1 ⋆
              (FlintArenaAt arena ar1 ⋆ FmpzMpolyUnaryCapRest st resPtr aPtr A allocA dA ⋆
               cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R)) m1 := by
            framecalc using hm1
          exact withDom_mono_pred (fun _ ha => ha.2) h)
    have hldPool : loadVal m1 i64 ctx = some pool := loadVal_cell64 (by framecalc using hflat)
    have hlenNat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨pool, hldPool, ?_⟩
    fwhile_vars (μ := fun i => A.terms.length - i.toNat)
      (inv := fun i ml =>
        ∃ (stl : PoolState) (hsL : List (BitVec 64)),
          stl.Wf ∧ st.Extends stl ∧ i.toNat ≤ A.terms.length ∧ hsL.length = A.terms.length ∧
          BigIntListDenotes stl (hsL.take i.toNat)
            ((A.terms.take i.toNat).map fun t => -t.coeff) ∧
          hsL.drop i.toNat = hs.drop i.toNat ∧
          (MpolyCtxPtrs ctx pool arena stl ar1 ⋆
           cell64 resPtr cPtr ⋆ cell64 (resPtr + 8#64) ePtr ⋆
           cell64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
           cell64 (resPtr + 24#64) (BitVec.ofNat 64 allocRes1) ⋆
           cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
           array64 cPtr (hsL ++ cTail) ⋆
           array (t := i32) ePtr (mpolyEncodeExps A.terms ++ eTail) ⋆
           FmpzMpolyUnaryCapRest stl resPtr aPtr A allocA dA ⋆ R) ml)
    · rintro ⟨stl, hsL, hwfL, hExtL, hile, hlenL, hdenPref, hdropEq, hml⟩
      have hldLen : loadVal ml i64 (resPtr + 16#64) = some (BitVec.ofNat 64 A.terms.length) :=
        loadVal_cell64 (by framecalc using hml)
      wp_unfold; refine ⟨BitVec.ofNat 64 A.terms.length, hldLen, ?_⟩
      fbranch hilt hige
      · rw [hlenNat] at hilt
        have hldC : loadVal ml i64 resPtr = some cPtr := loadVal_cell64 (by framecalc using hml)
        have hAiEq : hsL[i.toNat]'(by omega) = hs[i.toNat]'(by omega) := by
          have h1 := congrArg (·.head?) hdropEq
          rw [List.drop_eq_getElem_cons (by omega : i.toNat < hsL.length),
              List.drop_eq_getElem_cons (by omega : i.toNat < hs.length)] at h1
          exact Option.some.inj h1
        have hldCi : loadVal ml i64 (cPtr + i * 8#64) = some (hs[i.toNat]'(by omega)) := by
          have h := array64_load_idx_mp (m := ml) (a := cPtr) (xs := hsL ++ cTail) (i := i)
            (by rw [List.length_append, hlenL]; omega) (by framecalc using hml)
          rw [List.getElem_append_left (by omega), hAiEq] at h; exact h
        have hdCi : BigInt.Denotes stl (hs[i.toNat]'(by omega)) (A.terms[i.toNat]'hilt).coeff := by
          have h := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hden) i.toNat
            (by omega) (by simp [hilt])
          simpa [List.getElem_map] using h
        have hUnpL := mpolyCtxPtrs_unpack (by framecalc using hml :
          (MpolyCtxPtrs ctx pool arena stl ar1 ⋆ _) ml)
        refine ⟨cPtr, hldC, hs[i.toNat]'(by omega), hldCi, ?_⟩
        refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, (A.terms[i.toNat]'hilt).coeff, _, hwfL, hdCi, by framecalc using hUnpL, ?_⟩
        dsimp only; intro ch stl1 ml1 hwf1 hExtL1 hcRes hml1
        have hExt01 := PoolState.Extends.trans hExtL hExtL1
        have hCtx1 := mpolyCtxPtrs_pack (by framecalc using hml1 :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl1 ⋆
           FlintArenaAt arena ar1 ⋆ _) ml1)
        have hRest1 : (FmpzMpolyUnaryCapRest stl1 resPtr aPtr A allocA dA ⋆
            (MpolyCtxPtrs ctx pool arena stl1 ar1 ⋆ cell64 resPtr cPtr ⋆
             cell64 (resPtr + 8#64) ePtr ⋆
             cell64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
             cell64 (resPtr + 24#64) (BitVec.ofNat 64 allocRes1) ⋆
             cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
             array64 cPtr (hsL ++ cTail) ⋆
             array (t := i32) ePtr (mpolyEncodeExps A.terms ++ eTail) ⋆ R)) ml1 := by
          have h0 : (FmpzMpolyUnaryCapRest stl resPtr aPtr A allocA dA ⋆
              (MpolyCtxPtrs ctx pool arena stl1 ar1 ⋆ cell64 resPtr cPtr ⋆
               cell64 (resPtr + 8#64) ePtr ⋆
               cell64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
               cell64 (resPtr + 24#64) (BitVec.ofNat 64 allocRes1) ⋆
               cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
               array64 cPtr (hsL ++ cTail) ⋆
               array (t := i32) ePtr (mpolyEncodeExps A.terms ++ eTail) ⋆ R)) ml1 := by
            framecalc using hCtx1
          exact sep_mono (fun _ hr => FmpzMpolyUnaryCapRest.mono hExtL1 hr) h0
        fbranch hc0 hcNz
        · have hbuf : (WithDom (FmpzMpolyBufAt resPtr A.nvars A.terms.length (hsL ++ cTail)
              (mpolyEncodeExps A.terms ++ eTail)) dRes1 ⋆
              (MpolyCtxPtrs ctx pool arena stl1 ar1 ⋆
               FmpzMpolyUnaryCapRest stl1 resPtr aPtr A allocA dA ⋆ R)) ml1 :=
            fmpzMpolyBufAt_withDom_pack (p := resPtr) (cPtr := cPtr) (ePtr := ePtr)
              (nv := A.nvars) (n := A.terms.length) (cs := hsL ++ cTail)
              (es := mpolyEncodeExps A.terms ++ eTail) (D := dRes1)
              (by simp [hlenL]) (by simp [hlenL, ← hlen, hal, hlt]) hnvLt
              (by rw [List.length_append, mpolyEncodeExps_length hlenE, het, List.length_append,
                    hlenL, ← hlen, Nat.add_mul])
              (by intro k; rw [hD k]; simp only [List.length_append, hlenL, ← hlen, hal,
                    mpolyEncodeExps_length hlenE, het, ← Nat.add_mul])
              (by simp only [List.length_append, hlenL, ← hlen, hal]; framecalc using hRest1)
          have hFail : (MpolyCtxPtrs ctx pool arena stl1 ar1 ⋆
              FmpzMpolyUnaryCapFail stl1 resPtr aPtr A allocRes1 allocA dRes1 dA ⋆ R) ml1 := by
            unfold FmpzMpolyUnaryCapFail
            have hSl := withDom_mono_pred (P' := FmpzMpolySlotCap resPtr allocRes1)
              (fun _ hb => fmpzMpolySlotCapNv_to_slotCap
                ⟨A.terms.length, hsL ++ cTail, mpolyEncodeExps A.terms ++ eTail,
                 by simp [hlenL, ← hlen, hal], hb⟩) hbuf
            framecalc using hSl
          exact (hQ 0#64 stl1 ar1 allocRes1 dRes1 ml1 (Or.inl rfl) hwf1 hExt01 hwfAr1 hExtAr1
            hCons1 (fun hcond => let ⟨_, hA, hD, hL⟩ := hNoRealloc hcond; ⟨hA, hD, hL⟩)).2
            rfl hFail
        · have hdch : BigInt.Denotes stl1 ch (-(A.terms[i.toNat]'hilt).coeff) := by
            rcases hcRes with h0 | hd; exact absurd h0 hcNz; exact hd
          have hldC1 : loadVal ml1 i64 resPtr = some cPtr :=
            loadVal_cell64 (by framecalc using hRest1)
          obtain ⟨hst, hml2⟩ := array64_store_idx_mp (i := i) (v := ch)
            (by rw [List.length_append, hlenL]; omega)
            (by framecalc using hRest1 : (array64 cPtr (hsL ++ cTail) ⋆ _) ml1)
          rw [List.set_append_left (h := (by omega : i.toNat < hsL.length))] at hml2
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hdenPref' : BigIntListDenotes stl1 ((hsL.set i.toNat ch).take (i + 1#64).toNat)
              ((A.terms.take (i + 1#64).toNat).map fun t => -t.coeff) := by
            rw [hi1, List.take_succ_eq_append_getElem (by simp [hlenL]; omega),
              List.take_succ_eq_append_getElem hilt, List.map_append, List.map_cons,
              List.map_nil, List.getElem_set_self]
            have htk : (hsL.set i.toNat ch).take i.toNat = hsL.take i.toNat := by
              apply List.ext_getElem (by simp [hlenL])
              intro k hk1 hk2
              have hki : k < i.toNat := by
                simp [List.length_take_of_le (by omega : i.toNat ≤ hsL.length)] at hk2; exact hk2
              simp [List.getElem_set_ne (by omega : i.toNat ≠ k)]
            rw [htk]
            exact BigIntListDenotes.append (BigIntListDenotes.mono hExtL1 hdenPref) ⟨hdch, trivial⟩
          have hdrop' : (hsL.set i.toNat ch).drop (i + 1#64).toNat = hs.drop (i + 1#64).toNat := by
            rw [hi1, show hs.drop (i.toNat + 1) = (hs.drop i.toNat).drop 1 by
                simp [List.drop_drop, Nat.add_comm], ← hdropEq, List.drop_drop]
            apply List.ext_getElem (by simp [hlenL])
            intro k hk1 hk2
            have hne : i.toNat ≠ i.toNat + 1 + k := by omega
            simp [List.getElem_set_ne hne]
          refine ⟨cPtr, hldC1, hst, ?_⟩
          exact hBack (i + 1#64) (storeMem ml1 i64 (cPtr + i * 8#64) ch) (by omega)
            ⟨stl1, hsL.set i.toNat ch, hwf1, hExt01,
             by omega, by simp [hlenL], hdenPref', hdrop', by framecalc using hml2⟩
      · rw [hlenNat] at hige
        have hiEq : i.toNat = A.terms.length := by omega
        rw [hiEq, List.take_of_length_le (by omega), List.take_length] at hdenPref
        have hnegEq := mpolyNeg_direct hcanA
        have hcanNeg : mpolyIsCanonical (mpolyNeg A) :=
          mpolyNeg_isCanonical (fun t ht => (hcanA.1 t ht).2)
        have hu32Neg : mpolyExpsU32 (mpolyNeg A).terms := by
          rw [hnegEq]; intro u hu; simp only [List.mem_map] at hu
          rcases hu with ⟨t, ht, rfl⟩; exact hu32 t ht
        have hencNeg : mpolyEncodeExps (mpolyNeg A).terms = mpolyEncodeExps A.terms := by
          rw [hnegEq]; simp [mpolyEncodeExps, List.flatMap_map]
        have hlenNeg : (mpolyNeg A).terms.length = A.terms.length := by rw [hnegEq]; simp
        have hdenNeg : BigIntListDenotes stl hsL ((mpolyNeg A).terms.map fun t => t.coeff) := by
          rw [hnegEq]; rw [List.map_map]; exact hdenPref
        have hnvNeg : (mpolyNeg A).nvars = A.nvars := by rw [hnegEq]
        have hpack : (WithDom (FmpzMpolyAtCap stl resPtr (mpolyNeg A) allocRes1) dRes1 ⋆
            (MpolyCtxPtrs ctx pool arena stl ar1 ⋆
             FmpzMpolyUnaryCapRest stl resPtr aPtr A allocA dA ⋆ R)) ml :=
          fmpzMpolyAtCap_withDom_pack (p := resPtr) (cPtr := cPtr) (ePtr := ePtr)
            (hs := hsL) (cTail := cTail) (eTail := eTail) hcanNeg hu32Neg hnvLt
            (by rw [hlenL, hlenNeg]) (by omega) hlt het hdenNeg hD
            (by rw [hnvNeg, hlenNeg, hencNeg]; framecalc using hml)
        have hmPost : (MpolyCtxPtrs ctx pool arena stl ar1 ⋆
            FmpzMpolyUnaryCapPost stl resPtr aPtr A (mpolyNeg A) allocRes1 allocA dRes1 dA ⋆
              R) ml := by
          unfold FmpzMpolyUnaryCapPost; framecalc using hpack
        exact (hQ 1#64 stl ar1 allocRes1 dRes1 ml (Or.inr rfl) hwfL hExtL hwfAr1 hExtAr1 hCons1
          (fun hcond => let ⟨_, hA, hD, hL⟩ := hNoRealloc hcond; ⟨hA, hD, hL⟩)).1 rfl hmPost
    · wp_unfold
      have hCtx0 := mpolyCtxPtrs_pack (by framecalc using hflat :
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
         FlintArenaAt arena ar1 ⋆ _) m1)
      exact hJ 0#64 m1 ⟨st, hs, hwfSt, PoolState.Extends.refl st, Nat.zero_le _, hlen,
        by simp [BigIntListDenotes], by simp, by framecalc using hCtx0⟩
  · subst h0
    wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hCtx1 := mpolyCtxPtrs_pack (by framecalc using hm1 :
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
       FlintArenaAt arena ar1 ⋆ _) m1)
    exact (hQ 0#64 st ar1 allocRes1 dRes1 m1 (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
      hwfAr1 hExtAr1 hCons1
      (fun hcond => let ⟨hrc, _⟩ := hNoRealloc hcond; absurd hrc (by decide))).2
      rfl (by framecalc using hCtx1)

/-- `fmpz_mpoly_primitive_part_inplace(pool, p) -> {0, 1}`: positive-lead primitive part. -/
theorem fmpz_mpoly_primitive_part_inplace_wp (Γ : Env)
    (hCont : Γ.Has "fmpz_mpoly_content" fmpzMpolyContentSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hSdiv : Γ.Has "fmpz_mpoly_scalar_divexact_fmpz" fmpzMpolyScalarDivexactFmpzSpec) :
    ∀ xs m Q X, fmpzMpolyPrimitivePartInplaceSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_primitive_part_inplace.body xs m Q X := by
  rintro ⟨pool, p, ⟨⟩⟩ m Q X ⟨st, P, alloc, dP, R, hwfSt, hm, hQ⟩
  have hcan : mpolyIsCanonical P := by
    have h : (WithDom (FmpzMpolyAtCap st p P alloc) dP ⋆ (BiPool.At pool st ⋆ R)) m := by
      framecalc using hm
    rcases sep_iff.mp h with ⟨_, _, _, _, ⟨hp, _⟩, _⟩; exact hp.1
  obtain ⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hnvLt, hlen, hal, hlt, het, _, hden,
      hD, hflat⟩ := fmpzMpolyRawAtCap_withDom_unpack (by
        have h : (WithDom (FmpzMpolyAtCap st p P alloc) dP ⋆ (BiPool.At pool st ⋆ R)) m := by
          framecalc using hm
        exact withDom_mono_pred (fun _ hp => hp.2) h)
  have hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldLen : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
    loadVal_cell64 (by framecalc using hflat)
  dsimp only [Func.wp, fmpz_mpoly_primitive_part_inplace, fmpz_mpoly_primitive_part_inplace_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 P.terms.length, hldLen, ?_⟩
  fbranch hlen0 hlenNz
  · have hnil : P.terms = [] := by
      have := congrArg BitVec.toNat hlen0; rw [hlenNat] at this
      exact List.eq_nil_of_length_eq_zero (by simpa using this)
    have hsc1 : mpolyScaleSpec 1 P = P := by
      unfold mpolyScaleSpec; cases P; dsimp only at hnil ⊢; subst hnil; rfl
    exact (hQ 1#64 st m (Or.inr rfl) hwfSt (PoolState.Extends.refl st)).1 rfl P rfl (fun _ => rfl)
      (fun h => absurd hnil h) ⟨1, by decide, hsc1⟩ hm
  · have hne : P.terms ≠ [] := fun h0 => hlenNz (by rw [h0]; rfl)
    have hcontPos : 0 < mpolyContentSpec P := mpolyContent_pos_of_ne_nil hcan hne
    refine wp_call_spec hCont ?_; dsimp only [vals, Arg.val]
    refine ⟨st, P, alloc, dP, R, hwfSt, hm, ?_⟩
    dsimp only; intro cH st1 m1 hwf1 hExt1 hcRes hm1
    fbranch hc0 hcNz
    · have hSl := withDom_mono_pred (P' := FmpzMpolySlotCapNv p P.nvars alloc)
        (fun _ ha => fmpzMpolyAtCap_to_slotCapNv ha)
        (by framecalc using hm1 : (WithDom (FmpzMpolyAtCap st1 p P alloc) dP ⋆ _) m1)
      exact (hQ 0#64 st1 m1 (Or.inl rfl) hwf1 hExt1).2 rfl (by framecalc using hSl)
    · have hdc1 : BigInt.Denotes st1 cH (mpolyContentSpec P : Int) := by
        rcases hcRes with h0 | hd; exact absurd h0 hcNz; exact hd
      cases hts : P.terms with
      | nil => exact absurd hts hne
      | cons t0 tRest =>
        obtain ⟨cPtr1, ePtr1, hs1, cTail1, eTail1, _, _, _, hlen1, _, _, _, _, hden1, _,
            hflat1⟩ := fmpzMpolyRawAtCap_withDom_unpack (by
              have h : (WithDom (FmpzMpolyAtCap st1 p P alloc) dP ⋆ (BiPool.At pool st1 ⋆ R)) m1 :=
                by framecalc using hm1
              exact withDom_mono_pred (fun _ hp => hp.2) h)
        cases hs1 with
        | nil => simp [hts] at hlen1
        | cons h0 hsRest =>
          have hd0 : BigInt.Denotes st1 h0 t0.coeff := by rw [hts] at hden1; exact hden1.1
          have ht0Nz : t0.coeff ≠ 0 := (hcan.1 t0 (by rw [hts]; exact List.mem_cons_self ..)).1
          have hldC1 : loadVal m1 i64 p = some cPtr1 := loadVal_cell64 (by framecalc using hflat1)
          have hldH0 : loadVal m1 i64 (cPtr1 + 0#64 * 8#64) = some h0 :=
            array64_load_idx_mp (m := m1) (a := cPtr1) (xs := (h0 :: hsRest) ++ cTail1) (i := 0#64)
              (by simp) (by framecalc using hflat1)
          fjoin_vars (inv := fun cH2 m2 =>
            ∃ (st2 : PoolState) (cVal : Int),
              st2.Wf ∧ st.Extends st2 ∧
              BigInt.Denotes st2 cH2 cVal ∧
              cVal ≠ 0 ∧
              (∀ t ∈ P.terms, cVal ∣ t.coeff) ∧
              0 < t0.coeff.ediv cVal ∧
              (BiPool.At pool st2 ⋆ WithDom (FmpzMpolyAtCap st2 p P alloc) dP ⋆ R) m2)
          · rintro ⟨st2, cVal, hwf2, hExt2, hdc2, hcValNz, hdvd2, hleadPos, hm2⟩
            wp_unfold; refine wp_call_spec hSdiv ?_; dsimp only [vals, Arg.val]
            refine ⟨st2, P, cVal, alloc, dP, R, hwf2, hdc2, fun _ => hdvd2, hm2, ?_⟩
            dsimp only; intro rc st3 m3 hrc hwf3 hExt23
            have hExt03 := PoolState.Extends.trans hExt2 hExt23
            refine ⟨fun h1 _ hm3 => ?_, fun h0 hm3 => ?_⟩
            · subst h1
              let P' := mpolyScalarDivSpec P cVal
              have hP'Terms : P'.terms = ⟨t0.coeff.ediv cVal, t0.exp⟩ ::
                  (tRest.map fun t => ⟨t.coeff.ediv cVal, t.exp⟩) := by
                simp [P', mpolyScalarDivSpec, hts]
              have hscale : mpolyScaleSpec cVal P' = P :=
                mpolyScale_scalarDiv_cancel hcan hcValNz hdvd2
              exact (hQ 1#64 st3 m3 (Or.inr rfl) hwf3 hExt03).1 rfl P' rfl
                (fun h => absurd h hne)
                (fun _ => ⟨(by rw [hP'Terms]; intro h; cases h),
                      (by rw [hP'Terms]; exact hleadPos)⟩)
                ⟨cVal, hcValNz, hscale⟩ hm3
            · subst h0
              exact (hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03).2 rfl hm3
          · refine ⟨cPtr1, hldC1, h0, hldH0, ?_⟩
            refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
            refine ⟨st1, t0.coeff, _, hwf1, hd0, by framecalc using hflat1, ?_⟩
            fbranch hneg hnonneg
            · have ht0Neg : t0.coeff < 0 := by
                by_cases h : t0.coeff < 0; exact h; simp [h] at hneg
              refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
              refine ⟨st1, (mpolyContentSpec P : Int), _, hwf1, hdc1, by framecalc using hm1, ?_⟩
              dsimp only; intro cNeg st2 m2 hwf2 hExt12 hcNegRes hm2
              have hExt02 := PoolState.Extends.trans hExt1 hExt12
              have hm2Mono : (BiPool.At pool st2 ⋆ WithDom (FmpzMpolyAtCap st2 p P alloc) dP ⋆
                    R) m2 := by
                have h := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt12 ha)
                  (by framecalc using hm2 :
                    (WithDom (FmpzMpolyAtCap st1 p P alloc) dP ⋆ (BiPool.At pool st2 ⋆ R)) m2)
                framecalc using h
              fbranch hcn0 hcnNz
              · have hSl := withDom_mono_pred (P' := FmpzMpolySlotCapNv p P.nvars alloc)
                  (fun _ ha => fmpzMpolyAtCap_to_slotCapNv ha)
                  (by framecalc using hm2Mono : (WithDom (FmpzMpolyAtCap st2 p P alloc) dP ⋆ _) m2)
                exact (hQ 0#64 st2 m2 (Or.inl rfl) hwf2 hExt02).2 rfl (by framecalc using hSl)
              · have hdcNeg : BigInt.Denotes st2 cNeg (-(mpolyContentSpec P : Int)) := by
                  rcases hcNegRes with h0 | hd; exact absurd h0 hcnNz; exact hd
                have hdvdNeg : ∀ t ∈ P.terms, (-(mpolyContentSpec P : Int)) ∣ t.coeff := by
                  intro t ht
                  have ⟨k, hk⟩ := mpolyContent_dvd ht
                  have hce : mpolyContent P = mpolyContentSpec P := rfl
                  rw [hce] at hk
                  exact ⟨-k, by rw [hk, Int.neg_mul_neg]⟩
                have hleadPos : 0 < t0.coeff.ediv (-(mpolyContentSpec P : Int)) := by
                  have ⟨k, hk⟩ := hdvdNeg t0 (by rw [hts]; exact List.mem_cons_self ..)
                  have hq : t0.coeff.ediv (-(mpolyContentSpec P : Int)) = k := by
                    rw [hk];
                    change ((-(mpolyContentSpec P : Int)) * k) / (-(mpolyContentSpec P : Int)) = k
                    exact Int.mul_ediv_cancel_left k (by omega)
                  rw [hq]
                  have hkPos : 0 < k := Classical.byContradiction fun hkLe => by
                    have hle : k ≤ 0 := by omega
                    have hmul : 0 ≤ (-(mpolyContentSpec P : Int)) * k :=
                      Int.mul_nonneg_of_nonpos_of_nonpos (by omega) hle
                    omega
                  exact hkPos
                exact hJ cNeg m2 ⟨st2, -(mpolyContentSpec P : Int), hwf2, hExt02, hdcNeg,
                  by omega, hdvdNeg, hleadPos, hm2Mono⟩
            · have ht0Pos : 0 < t0.coeff := by
                by_cases h : t0.coeff < 0
                · simp [h] at hnonneg
                · omega
              have hleadPos : 0 < t0.coeff.ediv (mpolyContentSpec P : Int) := by
                have ⟨k, hk⟩ :=
                  mpolyContent_dvd (p := P) (t := t0) (by rw [hts]; exact List.mem_cons_self ..)
                have hce : mpolyContent P = mpolyContentSpec P := rfl
                rw [hce] at hk
                have hq : t0.coeff.ediv (mpolyContentSpec P : Int) = k := by
                  rw [hk]; change ((mpolyContentSpec P : Int) * k) / (mpolyContentSpec P : Int) = k
                  exact Int.mul_ediv_cancel_left k (by omega)
                rw [hq]
                have hkPos : 0 < k := by
                  exact Classical.byContradiction fun hle => by
                    have hmul : (mpolyContentSpec P : Int) * k ≤ 0 :=
                      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
                    omega
                exact hkPos
              exact hJ cH m1 ⟨st1, (mpolyContentSpec P : Int), hwf1, hExt1, hdc1, by omega,
                fun t ht => mpolyContent_dvd ht, hleadPos, hm1⟩

end

end LeanQbe.T.Examples.Flint.Proofs
