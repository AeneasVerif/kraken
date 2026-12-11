/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldIdeal
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldIdealBuild
import LeanQbe.T.Examples.Flint.Proofs.CaFieldMpolyHelpers
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import Init.Grind.Ordered.Rat

/-!
# FrameCalc WP Proofs for Calcium Multivariate Field & Ideal Construction (`14`–`17`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `Flint/Src/CaField.lean` functions 14–17:
* `ca_mpoly_remap` (Fn 14)
* `ca_mpoly_from_fmpz_poly_var` (Fn 15)
* `ca_arg_to_integral_mpoly` (Fn 16)
* `ca_field_build_ideal_algebraic` (Fn 17).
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
open LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## Pure Algebra, Exponent Encoding, & List Helpers -/

private theorem bigInt_denotes_one_mp (st : PoolState) : BigInt.Denotes st 3#64 1 :=
  Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩

private theorem bigIntListDenotes_getElem_mp {st : PoolState} {hs : List (BitVec 64)}
    {zs : List Int} (h : BigIntListDenotes st hs zs) {k : Nat} (hk : k < zs.length) :
    ∃ hlt : k < hs.length, BigInt.Denotes st (hs[k]'hlt) (zs[k]'hk) := by
  induction hs generalizing zs k with
  | nil => cases zs with | nil => simp at hk | cons _ _ => exact False.elim h
  | cons x xs ih =>
    cases zs with
    | nil => exact False.elim h
    | cons z zs =>
      cases k with
      | zero => exact ⟨Nat.zero_lt_succ _, h.1⟩
      | succ k' =>
        obtain ⟨hlt, hd⟩ := ih h.2 (Nat.lt_of_succ_lt_succ hk)
        exact ⟨Nat.succ_lt_succ hlt, hd⟩

private theorem bigIntListDenotes_of_getElem_mp {st : PoolState} {hs : List (BitVec 64)}
    {zs : List Int} (hlen : hs.length = zs.length)
    (h : ∀ (k : Nat) (hk : k < zs.length), BigInt.Denotes st (hs[k]'(by omega)) (zs[k]'hk)) :
    BigIntListDenotes st hs zs := by
  induction hs generalizing zs with
  | nil => cases zs with | nil => trivial | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases zs with
    | nil => simp at hlen
    | cons z zs =>
      refine ⟨h 0 (Nat.zero_lt_succ _), ih (by simpa using hlen) fun k hk => ?_⟩
      exact h (k + 1) (Nat.succ_lt_succ hk)

private theorem mpolyEncodeExps_length {nv : Nat} : ∀ {ts : List MpolyTerm},
    (∀ t ∈ ts, t.exp.length = nv) → (mpolyEncodeExps ts).length = ts.length * nv
  | [], _ => by simp [mpolyEncodeExps]
  | t :: ts, h => by
    simp only [mpolyEncodeExps, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [h t (List.mem_cons_self ..)]
    have ih := mpolyEncodeExps_length (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [mpolyEncodeExps] at ih; rw [ih]; omega

private theorem mpolyEncodeExps_append (ts1 ts2 : List MpolyTerm) :
    mpolyEncodeExps (ts1 ++ ts2) = mpolyEncodeExps ts1 ++ mpolyEncodeExps ts2 := by
  simp [mpolyEncodeExps, List.flatMap_append]

private theorem mpolyEncodeExps_getElem_mp {nv : Nat} : ∀ {ts : List MpolyTerm}
    (hlen : ∀ t ∈ ts, t.exp.length = nv) {i v : Nat} (hi : i < ts.length) (hv : v < nv),
    ∃ hidx : i * nv + v < (mpolyEncodeExps ts).length,
      (mpolyEncodeExps ts)[i * nv + v]'hidx =
        BitVec.ofNat 32 ((ts[i]'hi).exp[v]'(by rw [hlen _ (List.getElem_mem hi)]; exact hv))
  | [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | t :: ts, hlen, 0, v, _, hv => by
    have htl : t.exp.length = nv := hlen t (List.mem_cons_self ..)
    have hidx : 0 * nv + v < (mpolyEncodeExps (t :: ts)).length := by
      rw [mpolyEncodeExps_length hlen]
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    refine ⟨hidx, ?_⟩
    simp only [mpolyEncodeExps, List.flatMap_cons, Nat.zero_mul, Nat.zero_add]
    rw [List.getElem_append_left (by simp [htl, hv]), List.getElem_map]; rfl
  | t :: ts, hlen, i + 1, v, hi, hv => by
    have htl : t.exp.length = nv := hlen t (List.mem_cons_self ..)
    have hts : ∀ u ∈ ts, u.exp.length = nv := fun u hu => hlen u (List.mem_cons_of_mem _ hu)
    obtain ⟨hidx', hget'⟩ := mpolyEncodeExps_getElem_mp hts (Nat.lt_of_succ_lt_succ hi) hv
    have hltSub : i * nv + v < ts.length * nv := by
      rw [← mpolyEncodeExps_length hts]; exact hidx'
    have hidx : (i + 1) * nv + v < (mpolyEncodeExps (t :: ts)).length := by
      rw [mpolyEncodeExps_length hlen]
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    refine ⟨hidx, ?_⟩
    simp only [mpolyEncodeExps, List.flatMap_cons]
    have hge : (t.exp.map (BitVec.ofNat 32)).length ≤ (i + 1) * nv + v := by
      simp only [List.length_map, htl, Nat.add_mul, Nat.one_mul]; omega
    rw [List.getElem_append_right hge]
    have hsub : (i + 1) * nv + v - (t.exp.map (BitVec.ofNat 32)).length = i * nv + v := by
      simp only [List.length_map, htl, Nat.add_mul, Nat.one_mul]; omega
    simp only [hsub]
    exact hget'

private theorem mpolyExpCmp_single_var {nv pos d1 d2 : Nat} (hpos : pos < nv) (hgt : d2 < d1) :
    mpolyExpCmp (List.ofFn fun j : Fin nv => if j.1 = pos then d1 else 0)
      (List.ofFn fun j : Fin nv => if j.1 = pos then d2 else 0) = .gt := by
  induction nv generalizing pos with
  | zero => omega
  | succ n ih =>
    simp only [List.ofFn_succ, Fin.val_zero, Fin.val_succ, mpolyExpCmp]
    cases pos with
    | zero =>
      simp only [↓reduceIte]
      have hnl : ¬(d1 < d2) := by omega
      simp [hnl, hgt]
    | succ p' =>
      have hne : (0 : Nat) ≠ p' + 1 := by omega
      simp only [hne, ↓reduceIte, Nat.lt_irrefl]
      have h1 : (List.ofFn fun j : Fin n => if j.1 + 1 = p' + 1 then d1 else 0) =
          (List.ofFn fun j : Fin n => if j.1 = p' then d1 else 0) := by
        congr 1; funext j; simp
      have h2 : (List.ofFn fun j : Fin n => if j.1 + 1 = p' + 1 then d2 else 0) =
          (List.ofFn fun j : Fin n => if j.1 = p' then d2 else 0) := by
        congr 1; funext j; simp
      rw [h1, h2]; exact ih (by omega)

private theorem caFieldEntry_env_eq {cs : CaCtxState} {f : CaFieldEntry} {k : Nat}
    (hSc : f.scale = 1) (hIn : ∀ i ∈ f.extIdxs, i < cs.exts.length)
    (hk : k < f.extIdxs.length) :
    (f.toRef cs.exts).env k =
      (cs.exts[(f.extIdxs[k]'hk)]'(hIn _ (List.getElem_mem hk))).kind.denote := by
  unfold CaFieldRef.env
  cases f with
  | qq => simp [CaFieldEntry.extIdxs] at hk
  | nf e nfMod =>
    simp only [CaFieldEntry.extIdxs, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    have he : e < cs.exts.length := hIn e (by simp [CaFieldEntry.extIdxs])
    simp only [CaFieldEntry.toRef, List.getElem?_eq_getElem he, List.getElem?_cons_zero,
      CaFieldEntry.extIdxs, List.getElem_cons_zero]
  | mpoly es ideal isVieta s vp =>
    simp only [CaFieldEntry.extIdxs] at hk ⊢
    have he : es[k]'hk < cs.exts.length := hIn _ (List.getElem_mem hk)
    cases isVieta with
    | false =>
      simp only [CaFieldEntry.toRef, Bool.false_eq_true, ↓reduceIte, List.getElem?_map,
        List.getElem?_eq_getElem hk, List.getElem?_eq_getElem he, Option.map_some]
    | true =>
      simp only [CaFieldEntry.scale] at hSc; subst hSc
      simp only [CaFieldEntry.toRef, ↓reduceIte, List.getElem?_map, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem he, Option.map_some, CaExtKind.denote, Rat.intCast_one,
        CReal.ofRat_one]
      exact one_cMul_pair (cs.exts[es[k]'hk]'he).kind.denote

private theorem evalMpolyC_remap_terms {srcP : FmpzMpoly} {nvDst : Nat} {map : Nat → Nat}
    {vSrc vDst : Nat → CComplex}
    (hLen : ∀ t ∈ srcP.terms, t.exp.length = srcP.nvars)
    (hMap : ∀ i, i < srcP.nvars → vDst (map i) = vSrc i)
    (hInj : ∀ i j, i < srcP.nvars → j < srcP.nvars → map i = map j → i = j)
    (hLt : ∀ i, i < srcP.nvars → map i < nvDst) :
    let dstTerms : List MpolyTerm := srcP.terms.map fun t =>
      ⟨t.coeff, List.ofFn fun idx : Fin nvDst =>
        (List.range srcP.nvars).foldl
          (fun acc v => if map v = idx.1 then t.exp.getD v 0 else acc) 0⟩
    evalMpolyC ⟨nvDst, dstTerms⟩ vDst = evalMpolyC srcP vSrc := by
  intro dstTerms
  unfold evalMpolyC; dsimp only [dstTerms]
  rw [List.foldl_map]
  suffices h : ∀ (ts : List MpolyTerm) (acc : CComplex),
      (∀ t ∈ ts, t.exp.length = srcP.nvars) →
      ts.foldl (fun a t => CComplex.cAdd a (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
        (evalMonomialCAux vDst 0 (List.ofFn fun idx : Fin nvDst =>
          (List.range srcP.nvars).foldl
            (fun acc v => if map v = idx.1 then t.exp.getD v 0 else acc) 0)))) acc =
      ts.foldl (fun a t => CComplex.cAdd a (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
        (evalMonomialCAux vSrc 0 t.exp))) acc from h srcP.terms (0, 0) hLen
  intro ts
  induction ts with
  | nil => intro _ _; rfl
  | cons t rest ih =>
    intro acc hts
    simp only [List.foldl_cons]
    have htl : t.exp.length = srcP.nvars := hts t (List.mem_cons_self ..)
    have hmon := evalMonomialCAux_remap t.exp
      (fun i hi => hMap i (htl ▸ hi))
      (fun i j hi hj => hInj i j (htl ▸ hi) (htl ▸ hj))
      nvDst (fun i hi => hLt i (htl ▸ hi))
    rw [htl] at hmon; rw [hmon]
    exact ih _ (fun u hu => hts u (List.mem_cons_of_mem _ hu))

/-! ## Shared Heap, `CaCtxCoreAt`, `WithDom`, & Arena-Rollback Helpers -/

private theorem caCtxCoreAt_load_pool {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    loadVal m i64 L.polyPtr = some L.poolPtr := by
  obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack hm
  obtain ⟨_, _, _, hq⟩ := caQqbarCtxPtrs_unpack
    (by framecalc using hu :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap
        st ar ⋆ _) m)
  exact loadVal_cell64 (by framecalc using hq)

private theorem caCtxCoreAt_load_exts {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    loadVal m i64 (ctxPtr + 24#64) = some L.extsPtr := by
  obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack hm
  exact loadVal_cell64 (by framecalc using hu)

private theorem caCtxCoreAt_split_poly {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ F st ⋆ R) m ∧
      (∀ s1 s2 m0, s1.Extends s2 → F s1 m0 → F s2 m0) ∧
      ∀ (st' : PoolState) (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st' ar' ⋆ F st' ⋆ R') m' →
        (CaCtxCoreAt L ctxPtr st' ar' cs fSkip aSkip ⋆ R') m' := by
  obtain ⟨hwf, hfs, has, hu⟩ := caCtxCoreAt_unpack hm
  obtain ⟨mQ, mT, rfl, hdQ, ⟨h1, h2, h3, hQm⟩, hT⟩ := sep_iff.mp
    (by framecalc using hu :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap
        st ar ⋆ _) m)
  let F : PoolState → Mem 64 → Prop := fun s =>
    cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
    cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆ region L.scrPtr L.scrCap ⋆
    cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆ cell64 (ctxPtr + 16#64) L.qctxPtr ⋆
    cell64 (ctxPtr + 24#64) L.extsPtr ⋆ cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆ cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆ cell64 (ctxPtr + 96#64) cs.precLim ⋆
    cell64 (ctxPtr + 104#64) cs.vietaLim ⋆ cell64 (ctxPtr + 112#64) cs.trigForm ⋆
    CaExtArrayAt s L.extsPtr cs.exts ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆
    CaFieldArrayAt s L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + fSkip)))
      (96 * (L.fieldCap - (cs.fields.length + fSkip))) ⋆
    CaArgArrayAt s L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * (cs.args.length + aSkip)))
      (144 * (L.argCap - (cs.args.length + aSkip)))
  refine ⟨F, ?_, fun s1 s2 m0 hExt hF => ?_, fun st' ar' R' m' hm' => ?_⟩
  · have hTot := sep_iff.mpr ⟨mQ, mT, rfl, hdQ, hQm, hT⟩
    have hraw : ((cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
        BiPool.At L.poolPtr st ⋆ FlintArenaAt L.arenaPtr ar) ⋆ (F st ⋆ R)) (mQ.union mT) := by
      dsimp only [F]; framecalc using hTot
    have hp := sep_mono (P' := CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar)
      (fun _ hx => by unfold CaPolyCtxPtrs; framecalc using hx) hraw
    framecalc using hp
  · dsimp only [F] at hF ⊢
    have hE := sep_mono (P' := CaExtArrayAt s2 L.extsPtr cs.exts)
      (fun _ h => CaExtArrayAt.mono hExt h) (by framecalc using hF : (CaExtArrayAt s1 _ _ ⋆ _) m0)
    have hFl := sep_mono (P' := CaFieldArrayAt s2 L.fieldsPtr cs.fields)
      (fun _ h => CaFieldArrayAt.mono hExt h)
      (by framecalc using hE : (CaFieldArrayAt s1 _ _ ⋆ _) m0)
    have hA := sep_mono (P' := CaArgArrayAt s2 L.argsPtr cs.args cs.argSnap)
      (fun _ h => CaArgArrayAt.mono hExt h)
      (by framecalc using hFl : (CaArgArrayAt s1 _ _ _ ⋆ _) m0)
    framecalc using hA
  · dsimp only [F] at hm'
    have huP := sep_mono (P' := cell64 L.polyPtr L.poolPtr ⋆
        cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ BiPool.At L.poolPtr st' ⋆
        FlintArenaAt L.arenaPtr ar') (fun _ hx => hx)
      (by framecalc using hm' : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st' ar' ⋆ _) m')
    have hq' := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
      (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap) (m := m')
      h1 h2 h3 (by framecalc using huP)
    exact caCtxCoreAt_pack hwf hfs has (by framecalc using hq')

private theorem caFieldReadable_to_reads {L : CaCtxLayout} {ctxPtr fPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {f : CaFieldEntry}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R1 ⋆
      (fun mR => CaFieldReadable L st cs mR fPtr f ∧ R2 mR)) m) :
    CaFieldReads st m fPtr f := by
  obtain ⟨mCR, m1, rfl, hd1, hCR, _⟩ := sep_iff.mp
    (by framecalc using hm :
      ((CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆
        (fun mR => CaFieldReadable L st cs mR fPtr f ∧ R2 mR)) ⋆ R1) m)
  obtain ⟨mC, mR, rfl, hd, hC, hRd, _⟩ := sep_iff.mp hCR
  rcases hRd with ⟨mSub, hsub, hAt⟩ | ⟨fi, hget, rfl⟩
  · exact ⟨mSub, memSub_trans hsub (memSub_trans memSub_union_right (memSub_union_left hd1)), hAt⟩
  · have hlt : fi < cs.fields.length := by
      apply Classical.byContradiction; intro h
      rw [List.getElem?_eq_none (by omega)] at hget; cases hget
    have hfeq : cs.fields[fi]'hlt = f :=
      Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
    obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack (R := emp) (by rw [sep_emp]; exact hC)
    obtain ⟨_, hs, _, _⟩ := caFieldArrayAt_split_idx hlt
      (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) mC)
    rw [hfeq] at hs
    obtain ⟨mF, _, huF, hdF, hF, _⟩ := sep_iff.mp hs
    exact ⟨mF, memSub_trans (by rw [← huF]; exact memSub_union_left hdF)
      (memSub_trans (memSub_union_left hd) (memSub_union_left hd1)), hF⟩

private theorem caFieldReads_load_len {st : PoolState} {m : Mem 64} {p : BitVec 64}
    {f : CaFieldEntry} (h : CaFieldReads st m p f) :
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 f.extIdxs.length) := by
  obtain ⟨mSub, hsub, hAt⟩ := h
  cases f with
  | qq =>
    unfold CaFieldFullAt at hAt; dsimp only at hAt
    simp only [CaFieldEntry.extIdxs, List.length_nil]
    exact loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hAt))
  | nf _ _ =>
    obtain ⟨_, hAt⟩ := hAt
    simp only [CaFieldEntry.extIdxs, List.length_singleton]
    exact loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hAt))
  | mpoly _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, hAt⟩ := hAt
    simp only [CaFieldEntry.extIdxs]
    exact loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hAt))

private theorem caFieldReads_load_extIdx {st : PoolState} {m : Mem 64} {p : BitVec 64}
    {f : CaFieldEntry} {v : Nat} (hv : v < f.extIdxs.length) (h : CaFieldReads st m p f) :
    ∃ extPtr : BitVec 64,
      loadVal m i64 (p + 16#64) = some extPtr ∧
      loadVal m i64 (extPtr + BitVec.ofNat 64 (8 * v)) =
        some (BitVec.ofNat 64 (f.extIdxs[v]'hv)) := by
  obtain ⟨mSub, hsub, hAt⟩ := h
  cases f with
  | qq => simp [CaFieldEntry.extIdxs] at hv
  | nf e _ =>
    obtain ⟨extPtr, hAt⟩ := hAt
    have hv0 : v = 0 := by simp [CaFieldEntry.extIdxs] at hv; omega
    subst hv0
    refine ⟨extPtr, loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hAt)), ?_⟩
    simp only [Nat.mul_zero, BitVec.add_zero, CaFieldEntry.extIdxs, List.getElem_cons_zero]
    simp only [array64] at hAt
    exact loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hAt))
  | mpoly es _ _ _ _ =>
    obtain ⟨extPtr, _, _, _, _, _, _, hAt⟩ := hAt
    refine ⟨extPtr, loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hAt)), ?_⟩
    have hlt : v < (es.map (BitVec.ofNat 64)).length := by simpa [CaFieldEntry.extIdxs] using hv
    have hld := loadVal_array64 hlt (by framecalc using hAt : (array64 extPtr _ ⋆ _) mSub)
    rw [List.getElem_map] at hld
    exact loadVal_of_memSub hsub hld

private theorem fmpzPolyAt_to_reads_mp {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyAt st p P ⋆ F) m) :
    FmpzPolyReads st m p P := by
  obtain ⟨mP, mF, rfl, hd, ⟨hnorm, cPtr, hs, tail, hlen, halt, hden, hcells⟩, hF⟩ := sep_iff.mp hm
  have hP0 := sep_iff.mpr ⟨mP, mF, rfl, hd, hcells, hF⟩
  refine ⟨cPtr, hs, hs.length + tail.length, hnorm, hlen, by omega, halt, hden,
    loadVal_cell64 (by framecalc using hP0),
    loadVal_cell64 (by rw [← hlen]; framecalc using hP0),
    loadVal_cell64 (by framecalc using hP0), fun i hi => ?_⟩
  have hlt : i < (hs ++ tail).length := by simp; omega
  have hld := loadVal_array64 hlt
    (by framecalc using hP0 : (array64 cPtr (hs ++ tail) ⋆ _) (mP.union mF))
  rw [List.getElem_append_left hi] at hld; exact hld

private theorem fmpzPolyReads_mono_mem {st : PoolState} {m1 m2 : Mem 64} {p : BitVec 64}
    {P : FmpzPoly} (hsub : memSub m1 m2) (h : FmpzPolyReads st m1 p P) :
    FmpzPolyReads st m2 p P := by
  obtain ⟨c, hs, al, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  exact ⟨c, hs, al, a1, a2, a3, a4, a5, loadVal_of_memSub hsub a6, loadVal_of_memSub hsub a7,
    loadVal_of_memSub hsub a8, fun k hk => loadVal_of_memSub hsub (a9 k hk)⟩

private theorem caPolyReadable_to_reads {L : CaCtxLayout} {ctxPtr pPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {P : FmpzPoly}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R1 ⋆
      (fun mR => CaPolyReadable L st cs mR pPtr P ∧ R2 mR)) m) :
    FmpzPolyReads st m pPtr P := by
  obtain ⟨mCR, m1, rfl, hd1, hCR, _⟩ := sep_iff.mp
    (by framecalc using hm :
      ((CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆
        (fun mR => CaPolyReadable L st cs mR pPtr P ∧ R2 mR)) ⋆ R1) m)
  obtain ⟨mC, mR, rfl, hd, hC, hRd, _⟩ := sep_iff.mp hCR
  have hsubCR : memSub (mC.union mR) ((mC.union mR).union m1) := memSub_union_left hd1
  rcases hRd with hDirect | ⟨ei, e, z, hget, hk, rfl⟩ | ⟨ai, fi, Q, halt, hget, _, hUnion⟩
  · exact fmpzPolyReads_mono_mem (memSub_trans memSub_union_right hsubCR) hDirect
  · have hlt : ei < cs.exts.length := by
      apply Classical.byContradiction; intro h
      rw [List.getElem?_eq_none (by omega)] at hget; cases hget
    have heEq : cs.exts[ei]'hlt = e :=
      Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
    obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack (R := emp) (by rw [sep_emp]; exact hC)
    obtain ⟨_, hs, _, _⟩ := caExtArrayAt_split_idx hlt
      (by framecalc using hu : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) mC)
    rw [heEq] at hs
    obtain ⟨mE, _, huE, hdE, ⟨_, _, hE⟩, _⟩ := sep_iff.mp hs
    rw [hk] at hE; dsimp only at hE
    have hPR := fmpzPolyAt_to_reads_mp (by framecalc using hE : (FmpzPolyAt st _ P ⋆ _) mE)
    exact fmpzPolyReads_mono_mem
      (memSub_trans (memSub_trans (by rw [← huE]; exact memSub_union_left hdE)
        (memSub_union_left hd)) hsubCR) hPR
  · obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack (R := emp) (by rw [sep_emp]; exact hC)
    obtain ⟨hsubSnap, _⟩ := caArgArrayAt_extract_snap halt
      (by framecalc using hu : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mC)
    have hsubU : memSub ((cs.argSnap ai).union mR) (mC.union mR) := by
      intro k v hv
      rw [union_eq, getElem?_union] at hv ⊢
      cases hmR : mR[k]? with
      | some vR => rw [hmR] at hv; exact hv
      | none => rw [hmR] at hv; exact hsubSnap k v hv
    exact fmpzPolyReads_mono_mem (memSub_trans hsubU hsubCR) hUnion

private theorem caMpolyReadable_to_reads {L : CaCtxLayout} {ctxPtr srcPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {srcP : FmpzMpoly}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R1 ⋆
      (fun mR =>
        (FmpzMpolyReads st mR srcPtr srcP ∨
         ∃ xPtr fi Nx Dx, CaReadable L st cs mR xPtr (.mpolyQ fi Nx Dx) ∧
           ((srcPtr = xPtr + 64#64 ∧ srcP = Nx) ∨ (srcPtr = xPtr + 104#64 ∧ srcP = Dx))) ∧
        R2 mR)) m) :
    FmpzMpolyReads st m srcPtr srcP := by
  obtain ⟨mCR, m1, rfl, hd1, hCR, _⟩ := sep_iff.mp
    (by framecalc using hm :
      ((CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆
        (fun mR =>
          (FmpzMpolyReads st mR srcPtr srcP ∨
           ∃ xPtr fi Nx Dx, CaReadable L st cs mR xPtr (.mpolyQ fi Nx Dx) ∧
             ((srcPtr = xPtr + 64#64 ∧ srcP = Nx) ∨ (srcPtr = xPtr + 104#64 ∧ srcP = Dx))) ∧
          R2 mR)) ⋆ R1) m)
  obtain ⟨mC, mR, rfl, hd, hC, hRd, hR⟩ := sep_iff.mp hCR
  have hsubCR : memSub (mC.union mR) ((mC.union mR).union m1) := memSub_union_left hd1
  rcases hRd with ⟨mSub, hsub, hAt⟩ | ⟨xPtr, fi, Nx, Dx, hX, hCase⟩
  · exact ⟨mSub, memSub_trans hsub (memSub_trans memSub_union_right hsubCR), hAt⟩
  · have hCrd := caReadable_to_caReads_core
      (sep_iff.mpr ⟨mC, mR, rfl, hd, hC, ⟨hX, hR⟩⟩)
    obtain ⟨_, _, _, _, ⟨mN, hsubN, hAtN⟩, ⟨mD, hsubD, hAtD⟩⟩ := hCrd
    rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨mN, memSub_trans hsubN hsubCR, hAtN⟩
    · rw [show xPtr + 64#64 + 40#64 = xPtr + 104#64 by rw [BitVec.add_assoc]; rfl] at hAtD
      exact ⟨mD, memSub_trans hsubD hsubCR, hAtD⟩

private theorem fmpzMpolyHdr_memDom {p w0 w1 w2 w3 w4 : BitVec 64} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4) m) : MemDom (inRange p 40) m := by
  have ha : array64 p [w0, w1, w2, w3, w4] m := by
    simp only [array64]
    rw [show p + 8 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
        show p + 24#64 + 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl]
    framecalc using hm
  exact region_to_memDom (by decide) (array64_to_region (by simp) ha)

private theorem fmpzMpolyBufCells_memDom {p cPtr ePtr v2 v3 v4 : BitVec 64}
    {cs : List (BitVec 64)} {es : List (BitVec 32)} {m : Mem 64}
    (hcs : 8 * cs.length ≤ 2 ^ 64) (hes : 4 * es.length ≤ 2 ^ 64)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) v2 ⋆
      cell64 (p + 24#64) v3 ⋆ cell64 (p + 32#64) v4 ⋆
      array64 cPtr cs ⋆ array (t := i32) ePtr es) m) :
    MemDom (fun k => inRange p 40 k ∨ inRange cPtr (8 * cs.length) k ∨
      inRange ePtr (4 * es.length) k) m := by
  obtain ⟨mH, mCE, rfl, hd1, hH, hCE⟩ := sep_iff.mp
    (by framecalc using hm :
      ((cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) v2 ⋆
        cell64 (p + 24#64) v3 ⋆ cell64 (p + 32#64) v4) ⋆
       (array64 cPtr cs ⋆ array (t := i32) ePtr es)) m)
  obtain ⟨mC, mE, rfl, hd2, hC, hE⟩ := sep_iff.mp hCE
  have dH := fmpzMpolyHdr_memDom hH
  have dC : MemDom (inRange cPtr (8 * cs.length)) mC :=
    region_to_memDom hcs (array64_to_region hcs hC)
  have dE : MemDom (inRange ePtr (4 * es.length)) mE :=
    region_to_memDom hes (array_bits_to_region (b := 4) hes hE)
  intro k
  simp only [union_eq, mem_union_iff, dH k, dC k, dE k]

private theorem memDom_iff_both_mp {D1 D2 : BitVec 64 → Prop} {m : Mem 64}
    (h1 : MemDom D1 m) (h2 : MemDom D2 m) (k : BitVec 64) : D1 k ↔ D2 k :=
  (h1 k).symm.trans (h2 k)

private theorem fmpzMpolyInitSlot_withDom_unpack {p : BitVec 64} {dP : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (WithDom (FmpzMpolyInitSlot p) dP ⋆ R) m) :
    ∃ w0 w1 w2 w3 w4 : BitVec 64,
      (∀ k, dP k ↔ inRange p 40 k) ∧
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ R) m := by
  obtain ⟨mP, mR, rfl, hd, ⟨hInit, hdP⟩, hR⟩ := sep_iff.mp hm
  have h5 : ∃ w0 w1 w2 w3 w4 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4) mP := by
    rcases hInit with ⟨c, e, nv, hEmp⟩ | hReg
    · exact ⟨c, e, 0#64, 0#64, nv, hEmp⟩
    · obtain ⟨ws, hlen, harr⟩ := region_to_array64 5 p (by decide) hReg
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | _⟩⟩⟩⟩⟩
      all_goals first | simp at hlen | skip
      simp only [array64] at harr
      exact ⟨w0, w1, w2, w3, w4, by framecalc using harr⟩
  obtain ⟨w0, w1, w2, w3, w4, hC⟩ := h5
  have hdom2 := fmpzMpolyHdr_memDom hC
  refine ⟨w0, w1, w2, w3, w4, memDom_iff_both_mp hdP hdom2, ?_⟩
  have h0 := sep_iff.mpr ⟨mP, mR, rfl, hd, hC, hR⟩; framecalc using h0

private theorem fmpzMpolyHdr_withDom_pack {p w0 w1 w2 w3 w4 : BitVec 64}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hD : ∀ k, dP k ↔ inRange p 40 k)
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ R) m) :
    (WithDom (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4) dP ⋆ R) m := by
  obtain ⟨mP, mR, rfl, hd, hP, hR⟩ := sep_iff.mp
    (by framecalc using hm : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4) ⋆ R) m)
  exact sep_iff.mpr ⟨mP, mR, rfl, hd,
    ⟨hP, fun k => (fmpzMpolyHdr_memDom hP k).trans (hD k).symm⟩, hR⟩

private theorem ca_store5_flat {p w0 w1 w2 w3 w4 v0 v1 v2 v3 v4 : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
      cell64 (p + 32#64) w4 ⋆ F) m) :
    let m1 := storeMem m i64 p v0
    let m2 := storeMem m1 i64 (p + 8#64) v1
    let m3 := storeMem m2 i64 (p + 16#64) v2
    let m4 := storeMem m3 i64 (p + 24#64) v3
    let m5 := storeMem m4 i64 (p + 32#64) v4
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧
    (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆ cell64 (p + 24#64) v3 ⋆
     cell64 (p + 32#64) v4 ⋆ F) m5 := by
  dsimp only
  obtain ⟨ok0, s0⟩ := store_cell64 v0 (by framecalc using hm : (cell64 p w0 ⋆ _) m)
  obtain ⟨ok1, s1⟩ := store_cell64 v1 (by framecalc using s0 : (cell64 (p + 8#64) w1 ⋆ _)
    (storeMem m i64 p v0))
  obtain ⟨ok2, s2⟩ := store_cell64 v2 (by framecalc using s1 : (cell64 (p + 16#64) w2 ⋆ _)
    (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1))
  obtain ⟨ok3, s3⟩ := store_cell64 v3 (by framecalc using s2 : (cell64 (p + 24#64) w3 ⋆ _)
    (storeMem (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1) i64 (p + 16#64) v2))
  obtain ⟨ok4, s4⟩ := store_cell64 v4 (by framecalc using s3 : (cell64 (p + 32#64) w4 ⋆ _)
    (storeMem (storeMem (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1)
      i64 (p + 16#64) v2) i64 (p + 24#64) v3))
  exact ⟨ok0, ok1, ok2, ok3, ok4, by framecalc using s4⟩

private theorem fmpzMpolyEmpty_to_at {st : PoolState} {p : BitVec 64} {nv : Nat} {m : Mem 64}
    (h : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv)) m) :
    FmpzMpolyAt st p ⟨nv, []⟩ m :=
  ⟨0#64, 0#64, [], [], [], ⟨(fun _ ht => by cases ht), trivial⟩, (fun _ ht => by cases ht),
    rfl, by decide, by simp, trivial, by
      simp only [List.append_nil, List.length_nil, array64_nil, array, mpolyEncodeExps,
        List.flatMap_nil]
      framecalc using h⟩

private theorem fmpzMpolyBuf_to_withDom_at {st : PoolState} {p cPtr ePtr : BitVec 64}
    {P : FmpzMpoly} {alloc : Nat} {cs : List (BitVec 64)} {es : List (BitVec 32)}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hCan : mpolyIsCanonical P) (hU32 : mpolyExpsU32 P.terms)
    (hLe : P.terms.length ≤ alloc) (hAl56 : alloc < 2 ^ 56)
    (hcs : cs.length = alloc) (hes : es.length = alloc * P.nvars)
    (hesFit : 4 * (alloc * P.nvars) ≤ 2 ^ 64)
    (hDen : BigIntListDenotes st (cs.take P.terms.length) (P.terms.map fun t => t.coeff))
    (hEnc : es.take (P.terms.length * P.nvars) = mpolyEncodeExps P.terms)
    (hD : ∀ k, dP k ↔ inRange p 40 k ∨ inRange cPtr (8 * alloc) k ∨
      inRange ePtr (4 * (alloc * P.nvars)) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr cs ⋆ array (t := i32) ePtr es ⋆ R) m) :
    (WithDom (FmpzMpolyAt st p P) dP ⋆ R) m := by
  obtain ⟨mP, mR, rfl, hd, hP, hR⟩ := sep_iff.mp
    (by framecalc using hm : ((cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr cs ⋆ array (t := i32) ePtr es) ⋆ R) m)
  have hdom := fmpzMpolyBufCells_memDom (by omega) (by rw [hes]; exact hesFit) hP
  rw [hcs, hes] at hdom
  have hAt : FmpzMpolyAt st p P mP := by
    refine ⟨cPtr, ePtr, cs.take P.terms.length, cs.drop P.terms.length,
      es.drop (P.terms.length * P.nvars), hCan, hU32, by simp [hcs, hLe], by simp [hcs]; omega,
      by simp [hes, hcs, Nat.sub_mul], hDen, ?_⟩
    have hcsSp : cs.take P.terms.length ++ cs.drop P.terms.length = cs := List.take_append_drop _ _
    have hesSp : mpolyEncodeExps P.terms ++ es.drop (P.terms.length * P.nvars) = es := by
      rw [← hEnc, List.take_append_drop]
    have hallocEq : (cs.take P.terms.length).length + (cs.drop P.terms.length).length = alloc := by
      rw [← List.length_append, hcsSp, hcs]
    rw [hcsSp, hesSp, hallocEq]; exact hP
  exact sep_iff.mpr ⟨mP, mR, rfl, hd, ⟨hAt, fun k => (hdom k).trans (hD k).symm⟩, hR⟩

private theorem arena_rollback_array64 {arenaPtr mapPtr : BitVec 64} {ar : ArenaState}
    {al : Nat} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : ar.Wf) (hle : al ≤ ar.cap - ar.top) (hmap : mapPtr = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hlen : 8 * ws.length = al)
    (hm : (FlintArenaAt arenaPtr (ar.bump al) ⋆ array64 mapPtr ws ⋆ R) m) :
    storeOk m i64 (arenaPtr + 8#64) ∧
    (FlintArenaAt arenaPtr ar ⋆ R)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  obtain ⟨htop, hcap, _, _, _⟩ := hwf
  have hReg := sep_mono (P' := region mapPtr al)
    (fun _ ha => by rw [← hlen]; exact array64_to_region (by omega) ha)
    (by framecalc using hm : (array64 mapPtr ws ⋆ _) m)
  unfold FlintArenaAt at hReg ⊢
  dsimp only [ArenaState.bump] at hReg
  have hPtr : mapPtr + BitVec.ofNat 64 al = ar.bufPtr + BitVec.ofNat 64 (ar.top + al) := by
    rw [hmap, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hMrg := region_merge_step (p := mapPtr) (a := al) (b := ar.cap - (ar.top + al))
    (m := m) (by omega) (by rw [hPtr]; framecalc using hReg)
  rw [hmap, show al + (ar.cap - (ar.top + al)) = ar.cap - ar.top by omega] at hMrg
  obtain ⟨hok, hst⟩ := store_cell64 (BitVec.ofNat 64 ar.top)
    (by framecalc using hMrg : (cell64 (arenaPtr + 8#64) (BitVec.ofNat 64 (ar.top + al)) ⋆ _) m)
  exact ⟨hok, by framecalc using hst⟩

private theorem zPolyNormalise_getLast?_ne_zero : ∀ (p : FmpzPoly) (c : Int),
    (zPolyNormalise p).getLast? = some c → c ≠ 0
  | [], _, h => by simp [zPolyNormalise] at h
  | a :: cs, c, h => by
    simp only [zPolyNormalise] at h
    cases hn : zPolyNormalise cs with
    | nil =>
      rw [hn] at h
      by_cases ha : a = 0
      · simp [ha] at h
      · simp only [ha, ↓reduceIte, List.getLast?_singleton, Option.some.injEq] at h
        subst h; exact ha
    | cons b rest =>
      rw [hn] at h
      simp only [List.getLast?_cons, Option.getD_some] at h
      exact zPolyNormalise_getLast?_ne_zero cs c (by rw [hn, List.getLast?_cons]; exact h)

private theorem polyLastD_eq_getLast : ∀ (p : FmpzPoly) (h : p ≠ []),
    polyLastD p 0 = p.getLast h
  | [], h => absurd rfl h
  | [x], _ => rfl
  | _ :: b :: rest, _ => by
    simp only [polyLastD]
    have hne : b :: rest ≠ [] := by intro hc; cases hc
    rw [polyLastD_eq_getLast (b :: rest) hne, List.getLast_cons hne]

private theorem ca_mpoly_from_zpoly_canon {P : FmpzPoly} {varPos nvars : Nat}
    (hPnorm : zPolyIsNormal P) (hvpLt : varPos < nvars) (hPlt32 : P.length < 2 ^ 32) :
    let terms := (List.range P.length).reverse.filterMap fun idx =>
      let c := P.getD idx 0
      if c = 0 then none
      else some ⟨c, List.ofFn fun j : Fin nvars => if j.1 = varPos then idx else 0⟩
    mpolyIsCanonical ⟨nvars, terms⟩ ∧ mpolyExpsU32 terms ∧
    (∀ t, terms.head? = some t → P ≠ [] → t.coeff = polyLastD P 0) := by
  intro terms
  let f : Nat → Option MpolyTerm := fun idx =>
    let c := P.getD idx 0
    if c = 0 then none
    else some ⟨c, List.ofFn fun j : Fin nvars => if j.1 = varPos then idx else 0⟩
  have hU32 : mpolyExpsU32 terms := by
    intro t ht e he
    dsimp only [terms] at ht; rw [List.mem_filterMap] at ht
    obtain ⟨idx, hidx, hsome⟩ := ht
    have hidxLt : idx < P.length := List.mem_range.mp (List.mem_reverse.mp hidx)
    by_cases hc : P[idx]?.getD 0 = 0
    · simp [List.getD_eq_getElem?_getD, hc] at hsome
    · simp only [List.getD_eq_getElem?_getD, hc, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome; simp only [List.mem_ofFn] at he
      obtain ⟨j, rfl⟩ := he; split <;> omega
  have hCan : mpolyIsCanonical ⟨nvars, terms⟩ := by
    refine ⟨fun t ht => ?_, ?_⟩
    · dsimp only [terms] at ht; rw [List.mem_filterMap] at ht
      obtain ⟨idx, _, hsome⟩ := ht
      by_cases hc : P[idx]?.getD 0 = 0
      · simp [List.getD_eq_getElem?_getD, hc] at hsome
      · simp only [List.getD_eq_getElem?_getD, hc, ↓reduceIte, Option.some.injEq] at hsome
        subst hsome; exact ⟨hc, by simp⟩
    · have hGen : ∀ (l : List Nat), l.Pairwise (· > ·) → mpolyTermsSorted (l.filterMap f) := by
        intro l hp
        induction l with
        | nil => trivial
        | cons a rest ih =>
          rw [List.pairwise_cons] at hp; rw [List.filterMap_cons]
          by_cases hc : P[a]?.getD 0 = 0
          · have hfa : f a = none := by simp [f, List.getD_eq_getElem?_getD, hc]
            rw [hfa]; exact ih hp.2
          · have hfa : f a = some ⟨P[a]?.getD 0,
                List.ofFn fun j : Fin nvars => if j.1 = varPos then a else 0⟩ := by
              simp [f, List.getD_eq_getElem?_getD, hc]
            rw [hfa]
            cases hrf : rest.filterMap f with
            | nil => trivial
            | cons b bs =>
              have hih := ih hp.2; rw [hrf] at hih
              refine ⟨?_, hih⟩
              have hbMem : b ∈ rest.filterMap f := by rw [hrf]; exact List.mem_cons_self ..
              rw [List.mem_filterMap] at hbMem
              obtain ⟨idxB, hidxB, hsomeB⟩ := hbMem
              by_cases hcB : P[idxB]?.getD 0 = 0
              · simp [f, List.getD_eq_getElem?_getD, hcB] at hsomeB
              · simp only [f, List.getD_eq_getElem?_getD, hcB, ↓reduceIte,
                  Option.some.injEq] at hsomeB
                subst hsomeB
                exact mpolyExpCmp_single_var hvpLt (hp.1 idxB hidxB)
      exact hGen _ (List.pairwise_reverse.mpr List.pairwise_lt_range)
  have hHead : ∀ t, terms.head? = some t → P ≠ [] → t.coeff = polyLastD P 0 := by
    intro t ht hPne
    have hPos : 0 < P.length := by
      cases P with | nil => exact absurd rfl hPne | cons _ _ => exact Nat.zero_lt_succ _
    have hgl : P.getLast? = some (P[P.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hPne, List.getLast_eq_getElem hPne]
    have hLastNz : P[P.length - 1]'(by omega) ≠ 0 :=
      zPolyNormalise_getLast?_ne_zero P _ (by rw [← hPnorm]; exact hgl)
    let n := P.length - 1
    have hlen : P.length = n + 1 := by omega
    have hRange : (List.range P.length).reverse = n :: (List.range n).reverse := by
      rw [hlen, List.range_succ, List.reverse_append]; rfl
    dsimp only [terms] at ht; rw [hRange, List.filterMap_cons] at ht
    have hgetL : P.getD n 0 = P[n]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hgetL, ite_eq_right_iff.mpr (fun h => absurd h hLastNz)] at ht
    simp only [List.head?_cons, Option.some.injEq] at ht; subst ht
    rw [polyLastD_eq_getLast P hPne, List.getLast_eq_getElem hPne]
  exact ⟨hCan, hU32, hHead⟩

public section

/-! ## 15. `ca_mpoly_from_fmpz_poly_var_wp` -/

theorem ca_mpoly_from_fmpz_poly_var_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec) :
    ∀ xs m Q X, caMpolyFromFmpzPolyVarFullSpec xs m Q X →
      Func.wp Γ ca_mpoly_from_fmpz_poly_var.body xs m Q X := by
  rintro ⟨ctx, dst, pPtr, varPos, nvars, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, fSkip, P, dDst, R, hst, har, hvpLt, hnv24, hm, hQ⟩
  obtain ⟨w0, w1, w2, w3, w4, hdDst, hm5⟩ := fmpzMpolyInitSlot_withDom_unpack
    (by framecalc using hm : (WithDom (FmpzMpolyInitSlot dst) dDst ⋆ _) m)
  obtain ⟨ok0, ok1, ok2, ok3, ok4, s4⟩ := ca_store5_flat
    (v0 := 0#64) (v1 := 0#64) (v2 := 0#64) (v3 := 0#64) (v4 := nvars) hm5
  let m1 := storeMem (storeMem (storeMem (storeMem (storeMem m i64 dst 0#64) i64 (dst + 8#64) 0#64)
    i64 (dst + 16#64) 0#64) i64 (dst + 24#64) 0#64) i64 (dst + 32#64) nvars
  have hm1W : (CaCtxCoreAt L ctx st ar cs fSkip 0 ⋆
      WithDom (cell64 dst 0#64 ⋆ cell64 (dst + 8#64) 0#64 ⋆ cell64 (dst + 16#64) 0#64 ⋆
        cell64 (dst + 24#64) 0#64 ⋆ cell64 (dst + 32#64) nvars) dDst ⋆
      (fun mR => CaPolyReadable L st cs mR pPtr P ∧ R mR)) m1 := by
    have h0 := fmpzMpolyHdr_withDom_pack hdDst
      (by dsimp only [m1]; framecalc using s4 : (cell64 dst 0#64 ⋆ cell64 (dst + 8#64) 0#64 ⋆
        cell64 (dst + 16#64) 0#64 ⋆ cell64 (dst + 24#64) 0#64 ⋆ cell64 (dst + 32#64) nvars ⋆ _) m1)
    framecalc using h0
  have hPR1 : FmpzPolyReads st m1 pPtr P := caPolyReadable_to_reads hm1W
  obtain ⟨cP, hsP, alP, hPnorm, hhsLen, hPlenAl, hAl58, hPden, hldPC, hldPL, _, hldPArr⟩ := hPR1
  have hPnat : (BitVec.ofNat 64 P.length).toNat = P.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnvNat : BitVec.ofNat 64 nvars.toNat = nvars := bv64_ofNat_toNat_eq nvars
  dsimp only [Func.wp, ca_mpoly_from_fmpz_poly_var, ca_mpoly_from_fmpz_poly_var_body]
  rw [wp_load]; dsimp only [Arg.val]
  refine ⟨L.polyPtr, caCtxCoreAt_load_poly (by framecalc using hm), ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_load]; dsimp only [Arg.val]
  refine ⟨L.arenaPtr, caCtxCoreAt_load_arena (by framecalc using hm), ?_⟩
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok0, ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok1, ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok2, ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok3, ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok4, ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_load]; dsimp only [Arg.val]
  refine ⟨BitVec.ofNat 64 P.length, hldPL, ?_⟩
  fbranch hPzero hPnz
  · have hPnil : P = [] := by
      have h0 : P.length = 0 := by
        have := congrArg BitVec.toNat hPzero
        rw [hPnat, show (0 : BitVec 64).toNat = 0 from rfl] at this; exact this
      exact List.eq_nil_of_length_eq_zero h0
    subst hPnil
    have hAt0 := withDom_mono_pred (fun _ hx => fmpzMpolyEmpty_to_at (st := st) (nv := nvars.toNat)
        (by rw [hnvNat]; exact hx))
      (by framecalc using hm1W : (WithDom _ dDst ⋆ _) m1)
    have hDrop := sep_mono (P' := R) (fun _ h => h.2)
      (by framecalc using hAt0 : ((fun mR => CaPolyReadable L st cs mR pPtr [] ∧ R mR) ⋆ _) m1)
    exact (hQ 1#64 ar dDst ⟨nvars.toNat, []⟩ m1 (Or.inr rfl) har (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dDst)).1 rfl rfl (fun _ => rfl) (fun _ ht => by cases ht)
      (by framecalc using hDrop)
  · rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_load]; dsimp only [Arg.val]
    refine ⟨BitVec.ofNat 64 P.length, hldPL, ?_⟩
    obtain ⟨FA, hSpA, hReA⟩ := caCtxCoreAt_split_arena (m := m1)
      (by framecalc using hm1W : (CaCtxCoreAt L ctx st ar cs fSkip 0 ⋆ _) m1)
    have hFitPre : (FlintArenaAt L.arenaPtr ar ⋆
        WithDom (fun m0 => ∃ c e : BitVec 64, (cell64 dst c ⋆ cell64 (dst + 8#64) e ⋆
          cell64 (dst + 16#64) 0#64 ⋆ cell64 (dst + 24#64) 0#64 ⋆
          cell64 (dst + 32#64) (BitVec.ofNat 64 nvars.toNat)) m0) dDst ⋆
        (FA ⋆ (fun mR => CaPolyReadable L st cs mR pPtr P ∧ R mR))) m1 := by
      have h0 := withDom_mono_pred
        (P' := fun m0 => ∃ c e : BitVec 64, (cell64 dst c ⋆ cell64 (dst + 8#64) e ⋆
          cell64 (dst + 16#64) 0#64 ⋆ cell64 (dst + 24#64) 0#64 ⋆
          cell64 (dst + 32#64) (BitVec.ofNat 64 nvars.toNat)) m0)
        (fun _ hx => ⟨0#64, 0#64, by rw [hnvNat]; exact hx⟩)
        (by framecalc using hSpA : (WithDom _ dDst ⋆ _) m1)
      framecalc using h0
    refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, nvars.toNat, dDst, FA ⋆ (fun mR => CaPolyReadable L st cs mR pPtr P ∧ R mR),
      har, hnv24, hFitPre, fun rcF ar1 dDst1 cDst eDst alloc cs0 es0 m2 hrcF har1 hEA1 hCons1 => ?_⟩
    dsimp only; refine ⟨fun h1f hLenAl hAl28 hcs0Len hes0Len hm2 => ?_, fun h0f hm2 => ?_⟩
    · subst h1f; fbranch hbadf _hf; · exact absurd hbadf (by decide)
      rw [hPnat] at hLenAl
      have hCtx2W := hReA ar1 (WithDom (cell64 dst cDst ⋆ cell64 (dst + 8#64) eDst ⋆
          cell64 (dst + 16#64) 0#64 ⋆ cell64 (dst + 24#64) (BitVec.ofNat 64 alloc) ⋆
          cell64 (dst + 32#64) (BitVec.ofNat 64 nvars.toNat) ⋆ array64 cDst cs0 ⋆
          array (t := i32) eDst es0) dDst1 ⋆
          (fun mR => CaPolyReadable L st cs mR pPtr P ∧ R mR)) m2 (by framecalc using hm2)
      obtain ⟨mP2, mRest2, huP2, hdP2, ⟨hBuf2, hdDst1⟩, hRest2⟩ := sep_iff.mp
        (by framecalc using hCtx2W : (WithDom _ dDst1 ⋆ _) m2)
      have hDomBuf2 := fmpzMpolyBufCells_memDom (by omega) (by
        rw [hes0Len]
        have : alloc * nvars.toNat < 2 ^ 28 * 2 ^ 24 :=
          Nat.mul_lt_mul_of_lt_of_lt hAl28 hnv24
        omega) hBuf2
      rw [hcs0Len, hes0Len] at hDomBuf2
      have hD1Eq : ∀ k, dDst1 k ↔ inRange dst 40 k ∨ inRange cDst (8 * alloc) k ∨
          inRange eDst (4 * (alloc * nvars.toNat)) k := memDom_iff_both_mp hdDst1 hDomBuf2
      have hCtx2Flat : (CaCtxCoreAt L ctx st ar1 cs fSkip 0 ⋆
          (cell64 dst cDst ⋆ cell64 (dst + 8#64) eDst ⋆ cell64 (dst + 16#64) 0#64 ⋆
           cell64 (dst + 24#64) (BitVec.ofNat 64 alloc) ⋆
           cell64 (dst + 32#64) (BitVec.ofNat 64 nvars.toNat) ⋆
           array64 cDst cs0 ⋆ array (t := i32) eDst es0) ⋆
          (fun mR => CaPolyReadable L st cs mR pPtr P ∧ R mR)) m2 := by
        have h0 := sep_iff.mpr ⟨mP2, mRest2, huP2, hdP2, hBuf2, hRest2⟩; framecalc using h0
      have hPR2 : FmpzPolyReads st m2 pPtr P := caPolyReadable_to_reads hCtx2Flat
      obtain ⟨_, _, _, _, _, _, _, _, _, hldPL2, _, _⟩ := hPR2
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
      rw [wp_load]; dsimp only [Arg.val]
      refine ⟨BitVec.ofNat 64 P.length, hldPL2, ?_⟩
      let mkTerms : Nat → List MpolyTerm := fun k =>
        ((List.range P.length).drop k).reverse.filterMap fun idx =>
          let c := P.getD idx 0
          if c = 0 then none
          else some ⟨c, List.ofFn fun j : Fin nvars.toNat => if j.1 = varPos.toNat then idx else 0⟩
      fwhile_vars (μ := fun _ i => i.toNat)
        (inv := fun out i ml =>
          i.toNat ≤ P.length ∧ out.toNat = (mkTerms i.toNat).length ∧
          out.toNat + i.toNat ≤ P.length ∧
          ∃ (csL : List (BitVec 64)) (esL : List (BitVec 32)),
            csL.length = alloc ∧ esL.length = alloc * nvars.toNat ∧
            BigIntListDenotes st (csL.take out.toNat) ((mkTerms i.toNat).map fun t => t.coeff) ∧
            esL.take (out.toNat * nvars.toNat) = mpolyEncodeExps (mkTerms i.toNat) ∧
            (CaCtxCoreAt L ctx st ar1 cs fSkip 0 ⋆
             (cell64 dst cDst ⋆ cell64 (dst + 8#64) eDst ⋆ cell64 (dst + 16#64) 0#64 ⋆
              cell64 (dst + 24#64) (BitVec.ofNat 64 alloc) ⋆
              cell64 (dst + 32#64) (BitVec.ofNat 64 nvars.toNat) ⋆
              array64 cDst csL ⋆ array (t := i32) eDst esL) ⋆
             (fun mR => CaPolyReadable L st cs mR pPtr P ∧ R mR)) ml)
      · rintro ⟨hile, houtLen, houtSum, csL, esL, hcsLen, hesLen, hDenL, hEncL, hml⟩
        fbranch hipos hizero
        · rw [show (0 : BitVec 64).toNat = 0 from rfl] at hipos
          have hiPred : (i - 1#64).toNat = i.toNat - 1 := by
            rw [BitVec.toNat_sub, show (1#64 : BitVec 64).toNat = 1 from rfl]
            have : i.toNat < 2 ^ 64 := by omega
            omega
          let idx := i.toNat - 1
          have hidxLt : idx < P.length := by omega
          have hPRL : FmpzPolyReads st ml pPtr P := caPolyReadable_to_reads hml
          obtain ⟨cPL, hsL, _, _, hlenL, _, _, hdenL, hldCL, _, _, hldArrL⟩ := hPRL
          have hltHsL : idx < hsL.length := by omega
          have hldCoeff : loadVal ml i64 (cPL + (i - 1#64) * 8#64) = some (hsL[idx]'hltHsL) := by
            have hEq : (i - 1#64) * 8#64 = BitVec.ofNat 64 (8 * idx) := by
              rw [← bv64_mul_nat_ofNat 8 idx]
              dsimp only [idx]; rw [← hiPred, bv64_ofNat_toNat_eq]
            rw [hEq]; exact hldArrL idx hltHsL
          have hcDen : BigInt.Denotes st (hsL[idx]'hltHsL) (P[idx]'hidxLt) :=
            (bigIntListDenotes_getElem_mp hdenL hidxLt).2
          have hPget : P.getD idx 0 = P[idx]'hidxLt := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt]
          have hStepTerms : mkTerms idx = mkTerms i.toNat ++
              (if P.getD idx 0 = 0 then [] else
                [⟨P.getD idx 0, List.ofFn fun j : Fin nvars.toNat =>
                  if j.1 = varPos.toNat then idx else 0⟩]) := by
            dsimp only [mkTerms]
            have hdrop : (List.range P.length).drop idx =
                idx :: (List.range P.length).drop i.toNat := by
              have hltR : idx < (List.range P.length).length := by simp [hidxLt]
              have h1 := List.drop_eq_getElem_cons hltR
              simp only [List.getElem_range] at h1
              rw [show idx + 1 = i.toNat by omega] at h1; exact h1
            rw [hdrop, List.reverse_cons, List.filterMap_append, List.filterMap_cons,
              List.filterMap_nil]
            by_cases hc : P.getD idx 0 = 0
            · simp only [hc, ↓reduceIte, List.append_nil]
            · simp only [hc, ↓reduceIte]
          rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
          rw [wp_load]; dsimp only [Arg.val]; refine ⟨cPL, hldCL, ?_⟩
          rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
          rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
          rw [wp_load]; dsimp only [Arg.val]
          refine ⟨hsL[idx]'hltHsL, by
            rw [show (8 : BitVec 64) = 8#64 from rfl] at *; exact hldCoeff, ?_⟩
          refine wp_join_state1 (t := i64) (α := BitVec 64) id
            (fun out' m' =>
              out'.toNat = (mkTerms idx).length ∧ out'.toNat + idx ≤ P.length ∧
              ∃ (cs' : List (BitVec 64)) (es' : List (BitVec 32)),
                cs'.length = alloc ∧ es'.length = alloc * nvars.toNat ∧
                BigIntListDenotes st (cs'.take out'.toNat) ((mkTerms idx).map fun t => t.coeff) ∧
                es'.take (out'.toNat * nvars.toNat) = mpolyEncodeExps (mkTerms idx) ∧
                (CaCtxCoreAt L ctx st ar1 cs fSkip 0 ⋆
                 (cell64 dst cDst ⋆ cell64 (dst + 8#64) eDst ⋆ cell64 (dst + 16#64) 0#64 ⋆
                  cell64 (dst + 24#64) (BitVec.ofNat 64 alloc) ⋆
                  cell64 (dst + 32#64) (BitVec.ofNat 64 nvars.toNat) ⋆
                  array64 cDst cs' ⋆ array (t := i32) eDst es') ⋆
                 (fun mR => CaPolyReadable L st cs mR pPtr P ∧ R mR)) m')
            (fun _ out' m' ⟨h1, h2, h3⟩ => by
              wp_unfold; exact hBack out' (i - 1#64) m' (by rw [hiPred]; omega)
                ⟨by rw [hiPred]; omega, by rw [hiPred]; exact h1, by rw [hiPred]; exact h2,
                 by rw [hiPred]; exact h3⟩)
            (fun J hJout => ?_)
          fbranch hcNz hcZero
          · have hPnzI : P[idx]'hidxLt ≠ 0 := by
              intro hz; exact hcNz ((BigInt.Denotes.eq_one_iff hcDen).mpr hz)
            have houtLt : out.toNat < alloc := by omega
            obtain ⟨okC, hStC⟩ := store_array64 (hsL[idx]'hltHsL) (i := out.toNat) (by omega)
              (by framecalc using hml : (array64 cDst csL ⋆ _) ml)
            let cs1 := csL.set out.toNat (hsL[idx]'hltHsL)
            let mC1 := storeMem ml i64 (cDst + BitVec.ofNat 64 (8 * out.toNat)) (hsL[idx]'hltHsL)
            have hcAddr : cDst + out * (8 : BitVec 64) =
                cDst + BitVec.ofNat 64 (8 * out.toNat) := by
              rw [show (8 : BitVec 64) = 8#64 from rfl, ← bv64_mul_nat_ofNat 8 out.toNat,
                bv64_ofNat_toNat_eq]
            rw [wp_load]; dsimp only [Arg.val]
            refine ⟨cDst, loadVal_cell64 (by framecalc using hml), ?_⟩
            rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
            rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
            simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
            rw [hcAddr, wp_store]; dsimp only [Arg.val]; refine ⟨okC, ?_⟩
            fwhile_vars (μ := fun v => nvars.toNat - v.toNat)
              (inv := fun v mv => v.toNat ≤ nvars.toNat ∧
                ∃ esV : List (BitVec 32), esV.length = alloc * nvars.toNat ∧
                  esV.take (out.toNat * nvars.toNat) = mpolyEncodeExps (mkTerms i.toNat) ∧
                  (∀ (j : Nat) (_ : j < v.toNat) (h1 : out.toNat * nvars.toNat + j < esV.length),
                    esV[out.toNat * nvars.toNat + j]'h1 =
                      BitVec.ofNat 32 (if j = varPos.toNat then idx else 0)) ∧
                  (CaCtxCoreAt L ctx st ar1 cs fSkip 0 ⋆
                   (cell64 dst cDst ⋆ cell64 (dst + 8#64) eDst ⋆ cell64 (dst + 16#64) 0#64 ⋆
                    cell64 (dst + 24#64) (BitVec.ofNat 64 alloc) ⋆
                    cell64 (dst + 32#64) (BitVec.ofNat 64 nvars.toNat) ⋆
                    array64 cDst cs1 ⋆ array (t := i32) eDst esV) ⋆
                   (fun mR => CaPolyReadable L st cs mR pPtr P ∧ R mR)) mv)
            · rintro ⟨hvle, esV, hesVLen, hPreV, hRowV, hmv⟩
              fbranch hvlt hvge
              · have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hposLt : out.toNat * nvars.toNat + v.toNat < esV.length := by
                  have : (out.toNat + 1) * nvars.toNat ≤ alloc * nvars.toNat :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at this; omega
                have hIdxNat : (out * nvars + v).toNat = out.toNat * nvars.toNat + v.toNat := by
                  have hmul : (out * nvars).toNat = out.toNat * nvars.toNat := by
                    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by
                      have : out.toNat * nvars.toNat < 2 ^ 28 * 2 ^ 24 :=
                        Nat.mul_lt_mul_of_lt_of_lt (by omega) hnv24
                      omega)]
                  rw [BitVec.toNat_add, hmul, Nat.mod_eq_of_lt (by
                    have : out.toNat * nvars.toNat < 2 ^ 28 * 2 ^ 24 :=
                      Nat.mul_lt_mul_of_lt_of_lt (by omega) hnv24
                    omega)]
                have heAddr : eDst + (out * nvars + v) * (4 : BitVec 64) =
                    eDst + BitVec.ofNat 64 (4 * (out.toNat * nvars.toNat + v.toNat)) := by
                  rw [show (4 : BitVec 64) = 4#64 from rfl, ← bv64_mul_nat_ofNat 4 _, ← hIdxNat,
                    bv64_ofNat_toNat_eq]
                let wExp : BitVec 32 := BitVec.ofNat 32 (if v.toNat = varPos.toNat then idx else 0)
                rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                rw [wp_load]; dsimp only [Arg.val]
                refine ⟨eDst, loadVal_cell64 (by framecalc using hmv), ?_⟩
                rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
                refine wp_join_state1 (t := i32) (α := BitVec 32) id
                  (fun w32 m' => m' = mv ∧ w32 = wExp)
                  (fun _ w32 m' ⟨hmEq, hwEq⟩ => by
                    subst m'; subst w32; wp_unfold
                    obtain ⟨okE, hStE⟩ := store_array (t := i32) wExp (by decide) hposLt
                      (by framecalc using hmv : (array (t := i32) eDst esV ⋆ _) mv)
                    rw [heAddr]; refine ⟨okE, ?_⟩
                    refine hBack (v + 1#64) _ (by rw [hv1]; omega)
                      ⟨by rw [hv1]; omega, esV.set (out.toNat * nvars.toNat + v.toNat) wExp,
                       by simp [hesVLen], ?_, fun j hj h1 => ?_,
                       by dsimp only [id]; framecalc using hStE⟩
                    · have htk : (esV.set (out.toNat * nvars.toNat + v.toNat) wExp).take
                          (out.toNat * nvars.toNat) = esV.take (out.toNat * nvars.toNat) :=
                        List.take_set_of_le (by omega)
                      rw [htk, hPreV]
                    · by_cases hjv : j = v.toNat
                      · subst hjv; rw [List.getElem_set_self (by simp [hposLt])]
                      · rw [List.getElem_set_ne (by omega)]
                        exact hRowV j (by rw [hv1] at hj; omega) (by simpa using h1))
                  (fun Jv hJv => by
                    wp_unfold; fbranch hveq hvne
                    · exact hJv ((i - 1#64).truncate 32) mv ⟨rfl, by
                        have hvn : v.toNat = varPos.toNat := congrArg BitVec.toNat hveq
                        dsimp only [wExp]; simp only [hvn, ↓reduceIte]
                        apply BitVec.eq_of_toNat_eq
                        simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                        rw [hiPred]⟩
                    · exact hJv 0#32 mv ⟨rfl, by
                        have hvn : v.toNat ≠ varPos.toNat := fun h => hvne (BitVec.eq_of_toNat_eq h)
                        dsimp only [wExp]; simp only [hvn, ↓reduceIte]⟩)
              · have hvEq : v.toNat = nvars.toNat := by omega
                have hout1 : (out + 1#64).toNat = out.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hTkStep : mkTerms idx = mkTerms i.toNat ++
                    [⟨P[idx]'hidxLt, List.ofFn fun j : Fin nvars.toNat =>
                      if j.1 = varPos.toNat then idx else 0⟩] := by
                  rw [hStepTerms, hPget]; simp [hPnzI]
                have hDenNext : BigIntListDenotes st (cs1.take (out + 1#64).toNat)
                    ((mkTerms idx).map fun t => t.coeff) := by
                  rw [hout1, hTkStep]
                  simp only [List.map_append, List.map_singleton]
                  have hLenEq : (cs1.take (out.toNat + 1)).length =
                      ((mkTerms i.toNat).map (fun t => t.coeff) ++ [P[idx]'hidxLt]).length := by
                    rw [List.length_take, List.length_append, List.length_map,
                      List.length_singleton]
                    simp only [cs1, List.length_set, hcsLen, ← houtLen]
                    rw [Nat.min_eq_left (by omega)]
                  apply bigIntListDenotes_of_getElem_mp hLenEq
                  intro k hk
                  simp only [List.length_append, List.length_map, List.length_singleton] at hk
                  by_cases hko : k < out.toNat
                  · have h1 :=
                      (bigIntListDenotes_getElem_mp hDenL (by simp [← houtLen]; exact hko)).2
                    have hcsK : (cs1.take (out.toNat + 1))[k]'(by simp [cs1, hcsLen]; omega) =
                        (csL.take out.toNat)[k]'(by simp [hcsLen]; omega) := by
                      simp [cs1, List.getElem_take, List.getElem_set_ne (by omega : out.toNat ≠ k)]
                    rw [hcsK, List.getElem_append_left (by simp [← houtLen]; exact hko)]
                    exact h1
                  · have hke : k = out.toNat := by omega
                    subst hke
                    have hcsK :
                        (cs1.take (out.toNat + 1))[out.toNat]'(by simp [cs1, hcsLen]; omega) =
                        hsL[idx]'hltHsL := by
                      simp only [cs1, List.getElem_take]
                      exact List.getElem_set_self (by simp [hcsLen]; omega)
                    rw [hcsK, List.getElem_append_right (by simp [← houtLen])]
                    simp [← houtLen]; exact hcDen
                have hEncNext : esV.take ((out + 1#64).toNat * nvars.toNat) =
                    mpolyEncodeExps (mkTerms idx) := by
                  rw [hout1, hTkStep, mpolyEncodeExps_append]
                  have hmul : (out.toNat + 1) * nvars.toNat =
                      out.toNat * nvars.toNat + nvars.toNat := by
                    rw [Nat.add_mul, Nat.one_mul]
                  rw [hmul]
                  have hleM : out.toNat * nvars.toNat + nvars.toNat ≤ alloc * nvars.toNat := by
                    rw [← hmul]; exact Nat.mul_le_mul_right _ (by omega)
                  have hlenPre : (mpolyEncodeExps (mkTerms i.toNat)).length =
                      out.toNat * nvars.toNat := by
                    rw [← hPreV, List.length_take, hesVLen, Nat.min_eq_left (by omega)]
                  apply List.ext_getElem
                  · rw [List.length_take, List.length_append, hesVLen, Nat.min_eq_left hleM,
                      hlenPre]
                    simp [mpolyEncodeExps]
                  · intro k hk1 hk2
                    rw [List.getElem_take]
                    by_cases hkl : k < out.toNat * nvars.toNat
                    · rw [List.getElem_append_left (by omega)]
                      have h1 : (esV.take (out.toNat * nvars.toNat))[k]'(by
                          rw [List.length_take, hesVLen, Nat.min_eq_left (by omega)]; exact hkl) =
                          (mpolyEncodeExps (mkTerms i.toNat))[k]'(by omega) := by
                        simp [hPreV]
                      rwa [List.getElem_take] at h1
                    · rw [List.getElem_append_right (by omega)]
                      have hjLt : k - out.toNat * nvars.toNat < nvars.toNat := by
                        rw [List.length_take, hesVLen, Nat.min_eq_left hleM] at hk1; omega
                      have hrow := hRowV (k - out.toNat * nvars.toNat) (by omega) (by omega)
                      simp only [show out.toNat * nvars.toNat + (k - out.toNat * nvars.toNat) = k
                        by omega] at hrow
                      rw [hrow]
                      simp only [mpolyEncodeExps, List.flatMap_cons, List.flatMap_nil,
                        List.append_nil, List.getElem_map, List.getElem_ofFn]
                      have hfl : (List.flatMap (fun t => List.map (BitVec.ofNat 32) t.exp)
                          (mkTerms i.toNat)).length = out.toNat * nvars.toNat := hlenPre
                      simp only [hfl]
                wp_unfold
                exact hJout (out + 1#64) mv ⟨by rw [hout1, hTkStep]; simp [houtLen],
                  by rw [hout1]; omega, cs1, esV, by simp [cs1, hcsLen], hesVLen,
                  hDenNext, hEncNext, hmv⟩
            · wp_unfold; exact hJ 0#64 mC1 ⟨Nat.zero_le _, esL, hesLen, hEncL,
                fun _ hj _ => by simp at hj, by dsimp only [mC1, cs1]; framecalc using hStC⟩
          · have hPz : P[idx]'hidxLt = 0 := (BigInt.Denotes.eq_one_iff hcDen).mp hcZero
            have hTkEq : mkTerms idx = mkTerms i.toNat := by rw [hStepTerms, hPget, hPz]; simp
            wp_unfold; exact hJout out ml ⟨by rw [hTkEq]; exact houtLen, by omega,
              csL, esL, hcsLen, hesLen, by rw [hTkEq]; exact hDenL,
              by rw [hTkEq]; exact hEncL, hml⟩
        · have hi0 : i.toNat = 0 := by
            have := show (0 : BitVec 64).toNat = 0 from rfl; omega
          rw [hi0] at houtLen hDenL hEncL
          have hTk0 : mkTerms 0 = (List.range P.length).reverse.filterMap fun idx =>
              let c := P.getD idx 0
              if c = 0 then none
              else some ⟨c, List.ofFn fun j : Fin nvars.toNat =>
                if j.1 = varPos.toNat then idx else 0⟩ := by simp [mkTerms]
          obtain ⟨okLen, hStLen⟩ := store_cell64 out
            (by framecalc using hml : (cell64 (dst + 16#64) 0#64 ⋆ _) ml)
          wp_unfold; refine ⟨okLen, ?_⟩
          have ⟨hCanon, hAllU32, hHead⟩ :=
            ca_mpoly_from_zpoly_canon hPnorm hvpLt (by omega : P.length < 2 ^ 32)
          rw [← hTk0] at hCanon hAllU32 hHead
          have hAtFin := fmpzMpolyBuf_to_withDom_at (st := st) (P := ⟨nvars.toNat, mkTerms 0⟩)
            (alloc := alloc) (m := storeMem ml i64 (dst + 16#64) out)
            hCanon hAllU32 (by simp; omega) (by omega) hcsLen hesLen (by
              have : alloc * nvars.toNat < 2 ^ 28 * 2 ^ 24 :=
                Nat.mul_lt_mul_of_lt_of_lt hAl28 hnv24
              dsimp only; omega)
            (by dsimp only; rw [← houtLen]; exact hDenL)
            (by dsimp only; rw [← houtLen]; exact hEncL) hD1Eq
            (by dsimp only
                rw [show BitVec.ofNat 64 (mkTerms 0).length = out by
                  rw [← houtLen, bv64_ofNat_toNat_eq]]
                framecalc using hStLen)
          have hDrop := sep_mono (P' := R) (fun _ h => h.2)
            (by framecalc using hAtFin :
              ((fun mR => CaPolyReadable L st cs mR pPtr P ∧ R mR) ⋆ _)
                (storeMem ml i64 (dst + 16#64) out))
          exact (hQ 1#64 ar1 dDst1 ⟨nvars.toNat, mkTerms 0⟩ (storeMem ml i64 (dst + 16#64) out)
            (Or.inr rfl) har1 hEA1 hCons1).1 rfl rfl
            (fun v : Nat → CComplex => by
              rw [hTk0]; exact evalMpolyC_fromZPolyVar P v varPos.toNat nvars.toNat hvpLt)
            hHead (by framecalc using hDrop)
      · have hDropNil : (List.range P.length).drop P.length = [] :=
          List.drop_eq_nil_of_le (by simp)
        wp_unfold
        refine hJ 0#64 (BitVec.ofNat 64 P.length) m2
          ⟨by rw [hPnat]; exact Nat.le_refl _, by simp [mkTerms, hPnat, hDropNil],
           by rw [hPnat]; simp, cs0, es0, hcs0Len, hes0Len, ?_, ?_, hCtx2Flat⟩
        · simp [mkTerms, hPnat, hDropNil, BigIntListDenotes]
        · simp [mkTerms, hPnat, hDropNil, mpolyEncodeExps]
    · subst h0f; fbranch _hf hbadf
      · have hCtx2 := hReA ar1 (WithDom (FmpzMpolySlot dst) dDst1 ⋆
            (fun mR => CaPolyReadable L st cs mR pPtr P ∧ R mR)) m2 (by framecalc using hm2)
        have hDrop := sep_mono (P' := R) (fun _ h => h.2)
          (by framecalc using hCtx2 :
            ((fun mR => CaPolyReadable L st cs mR pPtr P ∧ R mR) ⋆ _) m2)
        exact (hQ 0#64 ar1 dDst1 ⟨0, []⟩ m2 (Or.inl rfl) har1 hEA1 hCons1).2 rfl
          (by framecalc using hDrop)
      · exact absurd rfl hbadf

/-! ## 14. `ca_mpoly_remap_wp` Helpers & Proof -/

private theorem fmpzMpolyBuf_to_withDom_slot {p cPtr ePtr : BitVec 64} {n alloc nv : Nat}
    {cs : List (BitVec 64)} {es : List (BitVec 32)} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (hLe : n ≤ alloc) (hAl56 : alloc < 2 ^ 56) (hnv64 : nv < 2 ^ 64)
    (hcs : cs.length = alloc) (hes : es.length = alloc * nv) (hesFit : 4 * (alloc * nv) ≤ 2 ^ 64)
    (hD : ∀ k, dP k ↔ inRange p 40 k ∨ inRange cPtr (8 * alloc) k ∨
      inRange ePtr (4 * (alloc * nv)) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
      array64 cPtr cs ⋆ array (t := i32) ePtr es ⋆ R) m) :
    (WithDom (FmpzMpolySlot p) dP ⋆ R) m := by
  obtain ⟨mP, mR, rfl, hd, hP, hR⟩ := sep_iff.mp
    (by framecalc using hm : ((cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ array64 cPtr cs ⋆
      array (t := i32) ePtr es) ⋆ R) m)
  have hdom := fmpzMpolyBufCells_memDom (by omega) (by rw [hes]; exact hesFit) hP
  rw [hcs, hes] at hdom
  have hSl : FmpzMpolySlot p mP :=
    ⟨alloc, cPtr, ePtr, BitVec.ofNat 64 nv, n, cs, es, by omega, hcs, hAl56,
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64]; exact hes, hP⟩
  exact sep_iff.mpr ⟨mP, mR, rfl, hd, ⟨hSl, fun k => (hdom k).trans (hD k).symm⟩, hR⟩

private theorem fmpzMpolyBuf_to_withDom_raw {st : PoolState} {p cPtr ePtr : BitVec 64}
    {P : FmpzMpoly} {alloc : Nat} {cs : List (BitVec 64)} {es : List (BitVec 32)}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExpLen : ∀ t ∈ P.terms, t.exp.length = P.nvars) (hU32 : mpolyExpsU32 P.terms)
    (hLe : P.terms.length ≤ alloc) (hAl56 : alloc < 2 ^ 56)
    (hcs : cs.length = alloc) (hes : es.length = alloc * P.nvars)
    (hesFit : 4 * (alloc * P.nvars) ≤ 2 ^ 64)
    (hDen : BigIntListDenotes st (cs.take P.terms.length) (P.terms.map fun t => t.coeff))
    (hEnc : es.take (P.terms.length * P.nvars) = mpolyEncodeExps P.terms)
    (hD : ∀ k, dP k ↔ inRange p 40 k ∨ inRange cPtr (8 * alloc) k ∨
      inRange ePtr (4 * (alloc * P.nvars)) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr cs ⋆ array (t := i32) ePtr es ⋆ R) m) :
    (WithDom (FmpzMpolyRawAt st p P) dP ⋆ R) m := by
  obtain ⟨mP, mR, rfl, hd, hP, hR⟩ := sep_iff.mp
    (by framecalc using hm : ((cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr cs ⋆ array (t := i32) ePtr es) ⋆ R) m)
  have hdom := fmpzMpolyBufCells_memDom (by omega) (by rw [hes]; exact hesFit) hP
  rw [hcs, hes] at hdom
  have hRaw : FmpzMpolyRawAt st p P mP := by
    refine ⟨cPtr, ePtr, cs.take P.terms.length, cs.drop P.terms.length,
      es.drop (P.terms.length * P.nvars), hExpLen, hU32, by simp [hcs, hLe], by simp [hcs]; omega,
      by simp [hes, hcs, Nat.sub_mul], hDen, ?_⟩
    have hcsSp : cs.take P.terms.length ++ cs.drop P.terms.length = cs := List.take_append_drop _ _
    have hesSp : mpolyEncodeExps P.terms ++ es.drop (P.terms.length * P.nvars) = es := by
      rw [← hEnc, List.take_append_drop]
    have hallocEq : (cs.take P.terms.length).length + (cs.drop P.terms.length).length = alloc := by
      rw [← List.length_append, hcsSp, hcs]
    rw [hcsSp, hesSp, hallocEq]; exact hP
  exact sep_iff.mpr ⟨mP, mR, rfl, hd, ⟨hRaw, fun k => (hdom k).trans (hD k).symm⟩, hR⟩

private theorem fmpzMpolyReads_unpack {st : PoolState} {m : Mem 64} {p : BitVec 64} {P : FmpzMpoly}
    (h : FmpzMpolyReads st m p P) :
    ∃ (cPtr ePtr : BitVec 64) (hs : List (BitVec 64)),
      mpolyIsCanonical P ∧ mpolyExpsU32 P.terms ∧ hs.length = P.terms.length ∧
      P.terms.length < 2 ^ 56 ∧ BigIntListDenotes st hs (P.terms.map fun t => t.coeff) ∧
      loadVal m i64 p = some cPtr ∧ loadVal m i64 (p + 8#64) = some ePtr ∧
      loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) ∧
      (∀ (i : Nat) (_ : i < P.terms.length) (h2 : i < hs.length),
        loadVal m i64 (cPtr + BitVec.ofNat 64 (8 * i)) = some (hs[i]'h2)) ∧
      (∀ (i v : Nat) (hi : i < P.terms.length) (_ : v < P.nvars),
        loadVal m i32 (ePtr + BitVec.ofNat 64 (4 * (i * P.nvars + v))) =
          some (BitVec.ofNat 32 ((P.terms[i]'hi).exp.getD v 0))) := by
  obtain ⟨mSub, hsub, cPtr, ePtr, hs, cTail, eTail, hCan, hU32, hhsLen, hAl56, _, hDen, hAt⟩ := h
  refine ⟨cPtr, ePtr, hs, hCan, hU32, hhsLen, by omega, hDen,
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hAt)),
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hAt)),
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hAt)), fun i _ h2 => ?_,
    fun i v hi hv => ?_⟩
  · have hlt : i < (hs ++ cTail).length := by simp; omega
    have hld := loadVal_array64 hlt (by framecalc using hAt : (array64 cPtr (hs ++ cTail) ⋆ _) mSub)
    rw [List.getElem_append_left h2] at hld
    exact loadVal_of_memSub hsub hld
  · have hExpL : ∀ t ∈ P.terms, t.exp.length = P.nvars := fun t ht => (hCan.1 t ht).2
    obtain ⟨hidx, hget⟩ := mpolyEncodeExps_getElem_mp hExpL hi hv
    have hltE : i * P.nvars + v < (mpolyEncodeExps P.terms ++ eTail).length := by
      simp only [List.length_append]; omega
    have hld := loadVal_array (t := i32) (by decide) hltE
      (by framecalc using hAt : (array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ _) mSub)
    rw [List.getElem_append_left hidx, hget] at hld
    have hgetD : (P.terms[i]'hi).exp.getD v 0 =
        (P.terms[i]'hi).exp[v]'(by rw [hExpL _ (List.getElem_mem hi)]; exact hv) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
    rw [hgetD]; exact loadVal_of_memSub hsub hld

private theorem ca_remap_fold_eq_zero_of_not_mem {mapFn : Nat → Nat} {exp : List Nat} {j : Nat} :
    ∀ {k : Nat}, (∀ r, r < k → mapFn r ≠ j) →
      (List.range k).foldl (fun acc r => if mapFn r = j then exp.getD r 0 else acc) 0 = 0
  | 0, _ => rfl
  | k + 1, hno => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hne : mapFn k ≠ j := hno k (Nat.lt_succ_self k)
    simp only [hne, ↓reduceIte]
    exact ca_remap_fold_eq_zero_of_not_mem (fun r hr => hno r (Nat.lt_succ_of_lt hr))

private theorem ca_remap_fold_u32 {mapFn : Nat → Nat} {exp : List Nat}
    (hU : ∀ e ∈ exp, e < 2 ^ 32) {j : Nat} :
    ∀ {k : Nat},
      (List.range k).foldl (fun acc r => if mapFn r = j then exp.getD r 0 else acc) 0 < 2 ^ 32
  | 0 => show 0 < 2 ^ 32 by decide
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split
    · by_cases hk : k < exp.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        exact hU _ (List.getElem_mem hk)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; decide
    · exact ca_remap_fold_u32 hU

private theorem ca_remap_map_props {cs : CaCtxState} {sf df : CaFieldEntry} {srcP : FmpzMpoly}
    {mapFn : Nat → Nat} (hSfIn : ∀ i ∈ sf.extIdxs, i < cs.exts.length)
    (hDfIn : ∀ i ∈ df.extIdxs, i < cs.exts.length) (hNodup : sf.extIdxs.Nodup)
    (hNvSrc : srcP.nvars = sf.extIdxs.length)
    (hCan : mpolyIsCanonical srcP) (hU32 : mpolyExpsU32 srcP.terms)
    (hMap : ∀ (k : Nat) (hk : k < sf.extIdxs.length),
      mapFn k < df.extIdxs.length ∧ df.extIdxs[mapFn k]? = some (sf.extIdxs[k]'hk)) :
    let dstTerms := srcP.terms.map fun t =>
      ⟨t.coeff, List.ofFn fun idx : Fin df.extIdxs.length =>
        (List.range sf.extIdxs.length).foldl
          (fun acc v => if mapFn v = idx.1 then t.exp.getD v 0 else acc) 0⟩
    (∀ i j, i < sf.extIdxs.length → j < sf.extIdxs.length → mapFn i = mapFn j → i = j) ∧
    (∀ t ∈ dstTerms, t.exp.length = df.extIdxs.length) ∧ mpolyExpsU32 dstTerms ∧
    (sf.scale = 1 → df.scale = 1 →
      evalMpolyC ⟨df.extIdxs.length, dstTerms⟩ (df.toRef cs.exts).env =
        evalMpolyC srcP (sf.toRef cs.exts).env) ∧
    (∀ vSrc : Nat → CComplex, ∃ vDst : Nat → CComplex,
      evalMpolyC ⟨df.extIdxs.length, dstTerms⟩ vDst = evalMpolyC srcP vSrc) := by
  intro dstTerms
  have hInj : ∀ i j, i < sf.extIdxs.length → j < sf.extIdxs.length → mapFn i = mapFn j → i = j := by
    intro i j hi hj heq
    have h1 := (hMap i hi).2
    have h2 := (hMap j hj).2
    rw [heq] at h1
    have hval : sf.extIdxs[i]'hi = sf.extIdxs[j]'hj := Option.some.inj (h1.symm.trans h2)
    exact caFieldMpoly_nodup_getElem_inj hNodup hi hj hval
  have hLenD : ∀ t ∈ dstTerms, t.exp.length = df.extIdxs.length := by
    intro t ht; simp only [dstTerms, List.mem_map] at ht
    obtain ⟨u, _, rfl⟩ := ht; simp
  have hU32D : mpolyExpsU32 dstTerms := by
    intro t ht e he; simp only [dstTerms, List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht; simp only [List.mem_ofFn] at he
    obtain ⟨idx, rfl⟩ := he
    exact ca_remap_fold_u32 (hU32 u hu)
  refine ⟨hInj, hLenD, hU32D, fun hSfSc hDfSc => ?_, fun vSrc => ?_⟩
  · have hEnv : ∀ k, k < sf.extIdxs.length →
        (df.toRef cs.exts).env (mapFn k) = (sf.toRef cs.exts).env k := by
      intro k hk
      have hlt := (hMap k hk).1
      have hget := (hMap k hk).2
      have hdfEq : df.extIdxs[mapFn k]'hlt = sf.extIdxs[k]'hk :=
        Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
      rw [caFieldEntry_env_eq hDfSc hDfIn hlt, caFieldEntry_env_eq hSfSc hSfIn hk]
      simp only [hdfEq]
    have hEval := evalMpolyC_remap_terms (srcP := srcP) (nvDst := df.extIdxs.length) (map := mapFn)
      (vSrc := (sf.toRef cs.exts).env) (vDst := (df.toRef cs.exts).env)
      (fun t ht => (hCan.1 t ht).2)
      (fun i hi => hEnv i (hNvSrc ▸ hi))
      (fun i j hi hj => hInj i j (hNvSrc ▸ hi) (hNvSrc ▸ hj))
      (fun i hi => (hMap i (hNvSrc ▸ hi)).1)
    rwa [hNvSrc] at hEval
  · classical
    let vDst : Nat → CComplex := fun j =>
      if h : ∃ k, k < sf.extIdxs.length ∧ mapFn k = j then vSrc (Classical.choose h) else (0, 0)
    refine ⟨vDst, ?_⟩
    have hEnv : ∀ k, k < sf.extIdxs.length → vDst (mapFn k) = vSrc k := by
      intro k hk
      have hex : ∃ k', k' < sf.extIdxs.length ∧ mapFn k' = mapFn k := ⟨k, hk, rfl⟩
      dsimp only [vDst]; simp only [hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      rw [hInj (Classical.choose hex) k hspec.1 hk hspec.2]
    have hEval := evalMpolyC_remap_terms (srcP := srcP) (nvDst := df.extIdxs.length) (map := mapFn)
      (vSrc := vSrc) (vDst := vDst)
      (fun t ht => (hCan.1 t ht).2)
      (fun i hi => hEnv i (hNvSrc ▸ hi))
      (fun i j hi hj => hInj i j (hNvSrc ▸ hi) (hNvSrc ▸ hj))
      (fun i hi => (hMap i (hNvSrc ▸ hi)).1)
    rwa [hNvSrc] at hEval

private theorem ca_remap_outer_step {st : PoolState} {srcP : FmpzMpoly}
    {nvSrc nvDst alloc i : Nat} {mapFn : Nat → Nat} {csL : List (BitVec 64)}
    {esV : List (BitVec 32)} {cH : BitVec 64}
    (hi : i < srcP.terms.length) (hLe : srcP.terms.length ≤ alloc)
    (hcsLen : csL.length = alloc) (hesLen : esV.length = alloc * nvDst)
    (hcDen : BigInt.Denotes st cH (srcP.terms[i]'hi).coeff)
    (dstTerms : List MpolyTerm)
    (hdstEq : dstTerms = srcP.terms.map fun t =>
      ⟨t.coeff, List.ofFn fun idx : Fin nvDst =>
        (List.range nvSrc).foldl (fun acc v => if mapFn v = idx.1 then t.exp.getD v 0 else acc) 0⟩)
    (hDenL : BigIntListDenotes st (csL.take i) ((dstTerms.take i).map fun t => t.coeff))
    (hPreV : esV.take (i * nvDst) = mpolyEncodeExps (dstTerms.take i))
    (hRowV : ∀ (j : Nat) (_ : j < nvDst) (h1 : i * nvDst + j < esV.length),
      esV[i * nvDst + j]'h1 = BitVec.ofNat 32
        ((List.range nvSrc).foldl (fun acc r =>
          if mapFn r = j then (srcP.terms[i]'hi).exp.getD r 0 else acc) 0)) :
    BigIntListDenotes st ((csL.set i cH).take (i + 1))
      ((dstTerms.take (i + 1)).map fun t => t.coeff) ∧
    esV.take ((i + 1) * nvDst) = mpolyEncodeExps (dstTerms.take (i + 1)) := by
  have hdstLen : dstTerms.length = srcP.terms.length := by rw [hdstEq, List.length_map]
  have hti : dstTerms[i]'(by omega) = ⟨(srcP.terms[i]'hi).coeff,
      List.ofFn fun idx : Fin nvDst =>
        (List.range nvSrc).foldl (fun acc r =>
          if mapFn r = idx.1 then (srcP.terms[i]'hi).exp.getD r 0 else acc) 0⟩ := by
    simp [hdstEq]
  have hTkStep : dstTerms.take (i + 1) = dstTerms.take i ++ [dstTerms[i]'(by omega)] :=
    List.take_succ_eq_append_getElem (by omega)
  constructor
  · rw [hTkStep]; simp only [List.map_append, List.map_singleton]
    have hLenEq : ((csL.set i cH).take (i + 1)).length =
        ((dstTerms.take i).map (fun t => t.coeff) ++ [(dstTerms[i]'(by omega)).coeff]).length := by
      rw [List.length_take, List.length_set, hcsLen, List.length_append, List.length_map,
        List.length_take, List.length_singleton, Nat.min_eq_left (by omega),
        Nat.min_eq_left (by omega)]
    apply bigIntListDenotes_of_getElem_mp hLenEq
    intro k hk
    simp only [List.length_append, List.length_map, List.length_take, List.length_singleton] at hk
    by_cases hki : k < i
    · have h1 := (bigIntListDenotes_getElem_mp hDenL (by
        rw [List.length_map, List.length_take, Nat.min_eq_left (by omega)]; exact hki)).2
      have hcsK : ((csL.set i cH).take (i + 1))[k]'(by simp [hcsLen]; omega) =
          (csL.take i)[k]'(by simp [hcsLen]; omega) := by
        simp [List.getElem_take, List.getElem_set_ne (by omega : i ≠ k)]
      rw [hcsK, List.getElem_append_left (by
        rw [List.length_map, List.length_take, Nat.min_eq_left (by omega)]; exact hki)]
      exact h1
    · have hke : k = i := by omega
      subst k
      have hcsK : ((csL.set i cH).take (i + 1))[i]'(by simp [hcsLen]; omega) = cH := by
        simp only [List.getElem_take]; exact List.getElem_set_self (by simp [hcsLen]; omega)
      have hlen1 : ((dstTerms.take i).map (fun t => t.coeff)).length = i := by
        rw [List.length_map, List.length_take, Nat.min_eq_left (by omega)]
      rw [hcsK, List.getElem_append_right (by omega)]
      simp only [hlen1, Nat.sub_self, List.getElem_singleton, hti]; exact hcDen
  · rw [hTkStep, mpolyEncodeExps_append]
    have hmul : (i + 1) * nvDst = i * nvDst + nvDst := by rw [Nat.add_mul, Nat.one_mul]
    rw [hmul]
    have hleM : i * nvDst + nvDst ≤ alloc * nvDst := by
      rw [← hmul]; exact Nat.mul_le_mul_right _ (by omega)
    have hlenPre : (mpolyEncodeExps (dstTerms.take i)).length = i * nvDst := by
      rw [← hPreV, List.length_take, hesLen, Nat.min_eq_left (by omega)]
    apply List.ext_getElem
    · rw [List.length_take, List.length_append, hesLen, Nat.min_eq_left hleM, hlenPre, hti]
      simp [mpolyEncodeExps]
    · intro k hk1 hk2
      rw [List.getElem_take]
      by_cases hkl : k < i * nvDst
      · rw [List.getElem_append_left (by omega)]
        have h1 : (esV.take (i * nvDst))[k]'(by
            rw [List.length_take, hesLen, Nat.min_eq_left (by omega)]; exact hkl) =
            (mpolyEncodeExps (dstTerms.take i))[k]'(by omega) := by simp [hPreV]
        rwa [List.getElem_take] at h1
      · rw [List.getElem_append_right (by omega)]
        have hjLt : k - i * nvDst < nvDst := by
          rw [List.length_take, hesLen, Nat.min_eq_left hleM] at hk1; omega
        have hrow := hRowV (k - i * nvDst) hjLt (by omega)
        simp only [show i * nvDst + (k - i * nvDst) = k by omega] at hrow
        rw [hrow]; simp only [hti, mpolyEncodeExps, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.getElem_map, List.getElem_ofFn]
        have hfl : (List.flatMap (fun t => List.map (BitVec.ofNat 32) t.exp)
            (dstTerms.take i)).length = i * nvDst := hlenPre
        simp only [hfl]

private def CaRemapRead (L : CaCtxLayout) (st : PoolState) (cs : CaCtxState)
    (src srcF dstF : BitVec 64) (srcP : FmpzMpoly) (sf df : CaFieldEntry)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  fun mR =>
    (FmpzMpolyReads st mR src srcP ∨
     ∃ xPtr fi Nx Dx, CaReadable L st cs mR xPtr (.mpolyQ fi Nx Dx) ∧
       ((src = xPtr + 64#64 ∧ srcP = Nx) ∨ (src = xPtr + 104#64 ∧ srcP = Dx))) ∧
    CaFieldReadable L st cs mR srcF sf ∧ CaFieldReadable L st cs mR dstF df ∧ R mR

private theorem caRemapRead_src {L : CaCtxLayout} {ctx src srcF dstF : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fSkip : Nat} {srcP : FmpzMpoly}
    {sf df : CaFieldEntry} {F1 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctx st ar cs fSkip 0 ⋆ F1 ⋆
      CaRemapRead L st cs src srcF dstF srcP sf df R) m) :
    FmpzMpolyReads st m src srcP :=
  caMpolyReadable_to_reads (R1 := F1)
    (R2 := fun mR => CaFieldReadable L st cs mR srcF sf ∧
      CaFieldReadable L st cs mR dstF df ∧ R mR) hm

private theorem caRemapRead_sf {L : CaCtxLayout} {ctx src srcF dstF : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fSkip : Nat} {srcP : FmpzMpoly}
    {sf df : CaFieldEntry} {F1 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctx st ar cs fSkip 0 ⋆ F1 ⋆
      CaRemapRead L st cs src srcF dstF srcP sf df R) m) :
    CaFieldReads st m srcF sf := by
  have h0 := sep_mono (P' := fun mR => CaFieldReadable L st cs mR srcF sf ∧ R mR)
    (fun _ h => ⟨h.2.1, h.2.2.2⟩) (by framecalc using hm : (CaRemapRead _ _ _ _ _ _ _ _ _ _ ⋆ _) m)
  exact caFieldReadable_to_reads (L := L) (ctxPtr := ctx) (ar := ar) (cs := cs) (fSkip := fSkip)
    (aSkip := 0) (R1 := F1) (R2 := R) (m := m) (by framecalc using h0)

private theorem caRemapRead_df {L : CaCtxLayout} {ctx src srcF dstF : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fSkip : Nat} {srcP : FmpzMpoly}
    {sf df : CaFieldEntry} {F1 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctx st ar cs fSkip 0 ⋆ F1 ⋆
      CaRemapRead L st cs src srcF dstF srcP sf df R) m) :
    CaFieldReads st m dstF df := by
  have h0 := sep_mono (P' := fun mR => CaFieldReadable L st cs mR dstF df ∧ R mR)
    (fun _ h => ⟨h.2.2.1, h.2.2.2⟩)
    (by framecalc using hm : (CaRemapRead _ _ _ _ _ _ _ _ _ _ ⋆ _) m)
  exact caFieldReadable_to_reads (L := L) (ctxPtr := ctx) (ar := ar) (cs := cs) (fSkip := fSkip)
    (aSkip := 0) (R1 := F1) (R2 := R) (m := m) (by framecalc using h0)

private theorem caRemapRead_drop {L : CaCtxLayout} {src srcF dstF : BitVec 64}
    {st : PoolState} {cs : CaCtxState} {srcP : FmpzMpoly} {sf df : CaFieldEntry}
    {F1 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (F1 ⋆ CaRemapRead L st cs src srcF dstF srcP sf df R) m) : (F1 ⋆ R) m := by
  have h0 := sep_mono (P' := R) (fun _ h => h.2.2.2)
    (by framecalc using hm : (CaRemapRead _ _ _ _ _ _ _ _ _ _ ⋆ _) m)
  framecalc using h0

private theorem ca_remap_finalize_prep {L : CaCtxLayout} {ctx dst mapPtr cDst eDst : BitVec 64}
    {st : PoolState} {ar1 : ArenaState} {cs : CaCtxState} {fSkip mapN alloc nvDst : Nat}
    {dstTerms : List MpolyTerm} {mapWs csI : List (BitVec 64)} {esI : List (BitVec 32)}
    {dDst1 : BitVec 64 → Prop} {P_rd : Mem 64 → Prop} {mi : Mem 64}
    (har1 : ar1.Wf) (hMapLe : 8 * mapN ≤ ar1.cap - ar1.top)
    (hMapEq : mapPtr = ar1.bufPtr + BitVec.ofNat 64 ar1.top) (hmapLen : mapWs.length = mapN)
    (hLenD : ∀ t ∈ dstTerms, t.exp.length = nvDst) (hU32D : mpolyExpsU32 dstTerms)
    (hLenAl : dstTerms.length ≤ alloc) (hAl56 : alloc < 2 ^ 56)
    (hcsILen : csI.length = alloc) (hesILen : esI.length = alloc * nvDst)
    (hesFit : 4 * (alloc * nvDst) ≤ 2 ^ 64)
    (hDenI : BigIntListDenotes st (csI.take dstTerms.length) (dstTerms.map fun t => t.coeff))
    (hEncI : esI.take (dstTerms.length * nvDst) = mpolyEncodeExps dstTerms)
    (hD1Eq : ∀ k, dDst1 k ↔ inRange dst 40 k ∨ inRange cDst (8 * alloc) k ∨
      inRange eDst (4 * (alloc * nvDst)) k)
    (hmi : (CaCtxCoreAt L ctx st (ar1.bump (8 * mapN)) cs fSkip 0 ⋆ array64 mapPtr mapWs ⋆
      (cell64 dst cDst ⋆ cell64 (dst + 8#64) eDst ⋆ cell64 (dst + 16#64) 0#64 ⋆
       cell64 (dst + 24#64) (BitVec.ofNat 64 alloc) ⋆
       cell64 (dst + 32#64) (BitVec.ofNat 64 nvDst) ⋆
       array64 cDst csI ⋆ array (t := i32) eDst esI) ⋆ P_rd) mi) :
    let mL := storeMem mi i64 (dst + 16#64) (BitVec.ofNat 64 dstTerms.length)
    let mRb := storeMem mL i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar1.top)
    storeOk mi i64 (dst + 16#64) ∧ storeOk mL i64 (L.arenaPtr + 8#64) ∧
    loadVal mRb i64 ctx = some L.polyPtr ∧
    ∃ FP : PoolState → Mem 64 → Prop,
      (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar1 ⋆
        WithDom (FmpzMpolyRawAt st dst ⟨nvDst, dstTerms⟩) dDst1 ⋆ FP st ⋆ P_rd) mRb ∧
      (∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0) ∧
      ∀ st' ar' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st' ar' ⋆ FP st' ⋆ R') m' →
        (CaCtxCoreAt L ctx st' ar' cs fSkip 0 ⋆ R') m' := by
  dsimp only
  obtain ⟨okLen, hStLen⟩ := store_cell64 (BitVec.ofNat 64 dstTerms.length)
    (by framecalc using hmi : (cell64 (dst + 16#64) 0#64 ⋆ _) mi)
  let mL := storeMem mi i64 (dst + 16#64) (BitVec.ofNat 64 dstTerms.length)
  obtain ⟨FAr, hSpAr, hReAr⟩ := caCtxCoreAt_split_arena (m := mL)
    (by dsimp only [mL]; framecalc using hStLen :
      (CaCtxCoreAt L ctx st (ar1.bump (8 * mapN)) cs fSkip 0 ⋆ _) mL)
  obtain ⟨okTop, hStTop⟩ := arena_rollback_array64 har1 hMapLe hMapEq (by rw [hmapLen])
    (by framecalc using hSpAr :
      (FlintArenaAt L.arenaPtr (ar1.bump (8 * mapN)) ⋆ array64 mapPtr mapWs ⋆ _) mL)
  let mRb := storeMem mL i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar1.top)
  have hCrb := hReAr ar1 _ mRb (by dsimp only [mRb]; framecalc using hStTop)
  have hRaw := fmpzMpolyBuf_to_withDom_raw (st := st) (P := ⟨nvDst, dstTerms⟩) (alloc := alloc)
    (m := mRb) hLenD hU32D hLenAl hAl56 hcsILen hesILen hesFit hDenI hEncI hD1Eq
    (by dsimp only; framecalc using hCrb)
  obtain ⟨FP, hSpP, hMonoP, hReP⟩ := caCtxCoreAt_split_poly (m := mRb)
    (by framecalc using hRaw : (CaCtxCoreAt L ctx st ar1 cs fSkip 0 ⋆ _) mRb)
  exact ⟨okLen, okTop,
    caCtxCoreAt_load_poly (by dsimp only [mRb, mL] at hCrb; framecalc using hCrb),
    FP, by dsimp only [mRb, mL] at hSpP; framecalc using hSpP, hMonoP, hReP⟩

private theorem ca_remap_row_nz_step {mapFn : Nat → Nat} {exp : List Nat}
    {nvDst i u : Nat} {esU : List (BitVec 32)} {evNat : Nat}
    (hposLt : i * nvDst + mapFn u < esU.length) (hevEq : evNat = exp.getD u 0)
    (hRowU : ∀ (r : Nat) (_ : r < nvDst) (h1 : i * nvDst + r < esU.length),
      esU[i * nvDst + r]'h1 = BitVec.ofNat 32
        ((List.range u).foldl (fun acc w => if mapFn w = r then exp.getD w 0 else acc) 0)) :
    ∀ (r : Nat) (_ : r < nvDst)
      (h1 : i * nvDst + r < (esU.set (i * nvDst + mapFn u) (BitVec.ofNat 32 evNat)).length),
      (esU.set (i * nvDst + mapFn u) (BitVec.ofNat 32 evNat))[i * nvDst + r]'h1 =
        BitVec.ofNat 32 ((List.range (u + 1)).foldl
          (fun acc w => if mapFn w = r then exp.getD w 0 else acc) 0) := by
  intro r hr h1
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  by_cases hrm : mapFn u = r
  · subst hrm; rw [List.getElem_set_self (by simp [hposLt]), hevEq]; simp
  · simp only [hrm, ↓reduceIte]
    rw [List.getElem_set_ne (by omega)]
    exact hRowU r hr (by simpa using h1)

private theorem ca_remap_row_z_step {mapFn : Nat → Nat} {exp : List Nat}
    {nvSrc nvDst i u : Nat} {esU : List (BitVec 32)}
    (huLt : u < nvSrc) (hInj : ∀ a b, a < nvSrc → b < nvSrc → mapFn a = mapFn b → a = b)
    (hev0 : exp.getD u 0 = 0)
    (hRowU : ∀ (r : Nat) (_ : r < nvDst) (h1 : i * nvDst + r < esU.length),
      esU[i * nvDst + r]'h1 = BitVec.ofNat 32
        ((List.range u).foldl (fun acc w => if mapFn w = r then exp.getD w 0 else acc) 0)) :
    ∀ (r : Nat) (_ : r < nvDst) (h1 : i * nvDst + r < esU.length),
      esU[i * nvDst + r]'h1 = BitVec.ofNat 32
        ((List.range (u + 1)).foldl
          (fun acc w => if mapFn w = r then exp.getD w 0 else acc) 0) := by
  intro r hr h1
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  by_cases hrm : mapFn u = r
  · subst hrm; simp only [↓reduceIte, hev0]
    have hprev := ca_remap_fold_eq_zero_of_not_mem (mapFn := mapFn) (exp := exp) (j := mapFn u)
      (k := u) fun w hw hEq => by have := hInj w u (by omega) huLt hEq; omega
    have hcur := hRowU (mapFn u) hr h1; rwa [hprev] at hcur
  · simp only [hrm, ↓reduceIte]; exact hRowU r hr h1

private theorem ca_remap_fit_unpack {L : CaCtxLayout} {ctx dst cDst eDst : BitVec 64}
    {st : PoolState} {ar1 : ArenaState} {cs : CaCtxState} {fSkip alloc nvSrc nvDst : Nat}
    {cs0 : List (BitVec 64)} {es0 : List (BitVec 32)} {dDst1 : BitVec 64 → Prop}
    {R0 : Mem 64 → Prop} {m2 : Mem 64}
    (hAl28 : alloc < 2 ^ 28) (hSf24 : nvSrc < 2 ^ 24) (hDf24 : nvDst < 2 ^ 24)
    (hcs0Len : cs0.length = alloc) (hes0Len : es0.length = alloc * nvDst)
    (hCtx2W : (CaCtxCoreAt L ctx st ar1 cs fSkip 0 ⋆
      WithDom (cell64 dst cDst ⋆ cell64 (dst + 8#64) eDst ⋆ cell64 (dst + 16#64) 0#64 ⋆
        cell64 (dst + 24#64) (BitVec.ofNat 64 alloc) ⋆
        cell64 (dst + 32#64) (BitVec.ofNat 64 nvDst) ⋆
        array64 cDst cs0 ⋆ array (t := i32) eDst es0) dDst1 ⋆ R0) m2) :
    4 * (alloc * nvDst) ≤ 2 ^ 64 ∧
    (∀ k, dDst1 k ↔ inRange dst 40 k ∨ inRange cDst (8 * alloc) k ∨
      inRange eDst (4 * (alloc * nvDst)) k) ∧
    loadVal m2 i64 (L.arenaPtr + 8#64) = some (BitVec.ofNat 64 ar1.top) ∧
    (((if (BitVec.ofNat 64 (max nvSrc 1) * (8 : BitVec 64)).toNat = 0 then 8
      else (BitVec.ofNat 64 (max nvSrc 1) * (8 : BitVec 64)).toNat) + 7) / 8) * 8 =
      8 * max nvSrc 1 ∧
    ∃ FA2 : Mem 64 → Prop,
      (FlintArenaAt L.arenaPtr ar1 ⋆ FA2 ⋆
        ((cell64 dst cDst ⋆ cell64 (dst + 8#64) eDst ⋆ cell64 (dst + 16#64) 0#64 ⋆
          cell64 (dst + 24#64) (BitVec.ofNat 64 alloc) ⋆
          cell64 (dst + 32#64) (BitVec.ofNat 64 nvDst) ⋆
          array64 cDst cs0 ⋆ array (t := i32) eDst es0) ⋆ R0)) m2 ∧
      (∀ (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (FlintArenaAt L.arenaPtr ar' ⋆ FA2 ⋆ R') m' →
        (CaCtxCoreAt L ctx st ar' cs fSkip 0 ⋆ R') m') := by
  obtain ⟨mP2, mRest2, huP2, hdP2, ⟨hBuf2, hdDst1⟩, hRest2⟩ := sep_iff.mp
    (by framecalc using hCtx2W : (WithDom _ dDst1 ⋆ _) m2)
  have hesFit : 4 * (alloc * nvDst) ≤ 2 ^ 64 := by
    have : alloc * nvDst < 2 ^ 28 * 2 ^ 24 := Nat.mul_lt_mul_of_lt_of_lt hAl28 hDf24; omega
  have hDomBuf2 := fmpzMpolyBufCells_memDom (by omega) (by rw [hes0Len]; exact hesFit) hBuf2
  rw [hcs0Len, hes0Len] at hDomBuf2
  have hD1Eq : ∀ k, dDst1 k ↔ inRange dst 40 k ∨ inRange cDst (8 * alloc) k ∨
      inRange eDst (4 * (alloc * nvDst)) k := memDom_iff_both_mp hdDst1 hDomBuf2
  have hCtx2Flat : (CaCtxCoreAt L ctx st ar1 cs fSkip 0 ⋆
      ((cell64 dst cDst ⋆ cell64 (dst + 8#64) eDst ⋆ cell64 (dst + 16#64) 0#64 ⋆
        cell64 (dst + 24#64) (BitVec.ofNat 64 alloc) ⋆
        cell64 (dst + 32#64) (BitVec.ofNat 64 nvDst) ⋆
        array64 cDst cs0 ⋆ array (t := i32) eDst es0) ⋆ R0)) m2 := by
    have h0 := sep_iff.mpr ⟨mP2, mRest2, huP2, hdP2, hBuf2, hRest2⟩; framecalc using h0
  obtain ⟨FA2, hSpA2, hReA2⟩ := caCtxCoreAt_split_arena (m := m2) hCtx2Flat
  have hldTop : loadVal m2 i64 (L.arenaPtr + 8#64) = some (BitVec.ofNat 64 ar1.top) := by
    unfold FlintArenaAt at hSpA2; exact loadVal_cell64 (by framecalc using hSpA2)
  have hAlMap : (((if (BitVec.ofNat 64 (max nvSrc 1) * (8 : BitVec 64)).toNat = 0 then 8
      else (BitVec.ofNat 64 (max nvSrc 1) * (8 : BitVec 64)).toNat) + 7) / 8) * 8 =
      8 * max nvSrc 1 := by
    have hmn : (BitVec.ofNat 64 (max nvSrc 1)).toNat = max nvSrc 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hm8 : (BitVec.ofNat 64 (max nvSrc 1) * (8 : BitVec 64)).toNat = 8 * max nvSrc 1 := by
      rw [BitVec.toNat_mul, hmn, show (8 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [hm8]; split <;> omega
  exact ⟨hesFit, hD1Eq, hldTop, hAlMap, FA2, hSpA2, hReA2⟩

private theorem ca_remap_map_reg_to_arr {mapPtr : BitVec 64} {mapN : Nat}
    {R0 : Mem 64 → Prop} {m3 : Mem 64} (hFit : 8 * mapN ≤ 2 ^ 64)
    (hm : (region mapPtr (8 * mapN) ⋆ R0) m3) :
    ∃ mapWs0 : List (BitVec 64), mapWs0.length = mapN ∧ (array64 mapPtr mapWs0 ⋆ R0) m3 := by
  obtain ⟨mMap, mRest3, huM3, hdM3, hMapReg, hRest3⟩ := sep_iff.mp hm
  obtain ⟨mapWs0, hmapLen0, hmapArr0⟩ := region_to_array64 mapN mapPtr hFit hMapReg
  exact ⟨mapWs0, hmapLen0, sep_iff.mpr ⟨mMap, mRest3, huM3, hdM3, hmapArr0, hRest3⟩⟩

private theorem ca_remap_idx_addr {base i j : BitVec 64} {nv alloc : Nat}
    (hi : i.toNat < alloc) (hj : j.toNat < nv) (hAl28 : alloc < 2 ^ 28) (hNv24 : nv < 2 ^ 24) :
    i.toNat * nv + j.toNat < alloc * nv ∧
    base + (i * BitVec.ofNat 64 nv + j) * (4 : BitVec 64) =
      base + BitVec.ofNat 64 (4 * (i.toNat * nv + j.toNat)) := by
  have hposLt : i.toNat * nv + j.toNat < alloc * nv := by
    have : (i.toNat + 1) * nv ≤ alloc * nv := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hNvNat : (BitVec.ofNat 64 nv).toNat = nv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hIdxNat : (i * BitVec.ofNat 64 nv + j).toNat = i.toNat * nv + j.toNat := by
    have hmul : i.toNat * nv < 2 ^ 28 * 2 ^ 24 := Nat.mul_lt_mul_of_lt_of_lt (by omega) hNv24
    have hm : (i * BitVec.ofNat 64 nv).toNat = i.toNat * nv := by
      rw [BitVec.toNat_mul, hNvNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hm, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hposLt, ?_⟩
  rw [show (4 : BitVec 64) = 4#64 from rfl, ← bv64_mul_nat_ofNat 4 _, ← hIdxNat,
    bv64_ofNat_toNat_eq]

private theorem ca_remap_src_exp_load {st : PoolState} {src i u : BitVec 64} {srcP : FmpzMpoly}
    {nvSrc alloc : Nat} {mu : Mem 64}
    (hSrcNv : srcP.nvars = nvSrc) (hU32S : mpolyExpsU32 srcP.terms)
    (hilt : i.toNat < srcP.terms.length) (hult : u.toNat < nvSrc)
    (hLenAl : srcP.terms.length ≤ alloc) (hAl28 : alloc < 2 ^ 28) (hSf24 : nvSrc < 2 ^ 24)
    (hRd : FmpzMpolyReads st mu src srcP) :
    let evNat := (srcP.terms[i.toNat]'hilt).exp.getD u.toNat 0
    evNat < 2 ^ 32 ∧ ∃ eSrcU : BitVec 64,
      loadVal mu i64 (src + 8#64) = some eSrcU ∧
      loadVal mu i32 (eSrcU + (i * BitVec.ofNat 64 nvSrc + u) * (4 : BitVec 64)) =
        some (BitVec.ofNat 32 evNat) := by
  dsimp only
  obtain ⟨_, eSrcU, _, _, _, _, _, _, _, hldESU, _, _, hldEArrU⟩ := fmpzMpolyReads_unpack hRd
  have hevU32 : (srcP.terms[i.toNat]'hilt).exp.getD u.toNat 0 < 2 ^ 32 := by
    by_cases hl : u.toNat < (srcP.terms[i.toNat]'hilt).exp.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
      exact hU32S _ (List.getElem_mem hilt) _ (List.getElem_mem hl)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; decide
  have ⟨_, hAddr⟩ := ca_remap_idx_addr (base := eSrcU) (i := i) (j := u) (nv := nvSrc)
    (alloc := alloc) (by omega) hult hAl28 hSf24
  refine ⟨hevU32, eSrcU, hldESU, ?_⟩
  rw [hAddr, ← hSrcNv]; exact hldEArrU i.toNat u.toNat hilt (by omega)

private theorem ca_remap_dst_exp_store {mapPtr eDst i u : BitVec 64} {mapWs : List (BitVec 64)}
    {esU : List (BitVec 32)} {nvSrc nvDst alloc evNat : Nat} {R0 : Mem 64 → Prop} {mu : Mem 64}
    (_hult : u.toNat < nvSrc) (hi : i.toNat < alloc) (hAl28 : alloc < 2 ^ 28)
    (hDf24 : nvDst < 2 ^ 24) (hmlt : u.toNat < mapWs.length) (hesULen : esU.length = alloc * nvDst)
    (hmpLt : (mapWs[u.toNat]'hmlt).toNat < nvDst)
    (hmu : (array64 mapPtr mapWs ⋆ array (t := i32) eDst esU ⋆ R0) mu) :
    let mp := mapWs[u.toNat]'hmlt
    i.toNat * nvDst + mp.toNat < esU.length ∧
    loadVal mu i64 (mapPtr + u * (8 : BitVec 64)) = some mp ∧
    eDst + (i * BitVec.ofNat 64 nvDst + mp) * (4 : BitVec 64) =
      eDst + BitVec.ofNat 64 (4 * (i.toNat * nvDst + mp.toNat)) ∧
    storeOk mu i32 (eDst + BitVec.ofNat 64 (4 * (i.toNat * nvDst + mp.toNat))) ∧
    (array64 mapPtr mapWs ⋆
      array (t := i32) eDst (esU.set (i.toNat * nvDst + mp.toNat) (BitVec.ofNat 32 evNat)) ⋆
      R0) (storeMem mu i32 (eDst + BitVec.ofNat 64 (4 * (i.toNat * nvDst + mp.toNat)))
        (BitVec.ofNat 32 evNat)) := by
  dsimp only
  have hldMp : loadVal mu i64 (mapPtr + u * (8 : BitVec 64)) = some (mapWs[u.toNat]'hmlt) := by
    have h0 := loadVal_array64 hmlt (by framecalc using hmu : (array64 mapPtr mapWs ⋆ _) mu)
    rw [show (8 : BitVec 64) = 8#64 from rfl]
    rw [← bv64_mul_nat_ofNat 8 u.toNat, bv64_ofNat_toNat_eq] at h0; exact h0
  have ⟨hposLt0, hAddr⟩ := ca_remap_idx_addr (base := eDst) (i := i) (j := mapWs[u.toNat]'hmlt)
    (nv := nvDst) (alloc := alloc) hi hmpLt hAl28 hDf24
  have hposLt : i.toNat * nvDst + (mapWs[u.toNat]'hmlt).toNat < esU.length := by omega
  obtain ⟨okEu, hStEu⟩ := store_array (t := i32) (BitVec.ofNat 32 evNat) (by decide) hposLt
    (by framecalc using hmu : (array (t := i32) eDst esU ⋆ _) mu)
  exact ⟨hposLt, hldMp, hAddr, okEu, by framecalc using hStEu⟩

private theorem ca_remap_var_rollback {L : CaCtxLayout} {ctx dst cDst eDst mapPtr : BitVec 64}
    {src srcF dstF : BitVec 64} {st : PoolState} {ar1 : ArenaState} {cs : CaCtxState}
    {fSkip alloc nvDst mapN : Nat} {srcP : FmpzMpoly} {sf df : CaFieldEntry}
    {cs0 mapWs : List (BitVec 64)} {es0 : List (BitVec 32)} {dDst1 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mv : Mem 64}
    (har1 : ar1.Wf) (hMapLe : 8 * mapN ≤ ar1.cap - ar1.top)
    (hMapEq : mapPtr = ar1.bufPtr + BitVec.ofNat 64 ar1.top) (hmapLen : mapWs.length = mapN)
    (hAl56 : alloc < 2 ^ 56) (hDf24 : nvDst < 2 ^ 24) (hcs0Len : cs0.length = alloc)
    (hes0Len : es0.length = alloc * nvDst) (hesFit : 4 * (alloc * nvDst) ≤ 2 ^ 64)
    (hD1Eq : ∀ k, dDst1 k ↔ inRange dst 40 k ∨ inRange cDst (8 * alloc) k ∨
      inRange eDst (4 * (alloc * nvDst)) k)
    (hmv : (CaCtxCoreAt L ctx st (ar1.bump (8 * mapN)) cs fSkip 0 ⋆ array64 mapPtr mapWs ⋆
      (cell64 dst cDst ⋆ cell64 (dst + 8#64) eDst ⋆ cell64 (dst + 16#64) 0#64 ⋆
       cell64 (dst + 24#64) (BitVec.ofNat 64 alloc) ⋆ cell64 (dst + 32#64) (BitVec.ofNat 64 nvDst) ⋆
       array64 cDst cs0 ⋆ array (t := i32) eDst es0) ⋆
      CaRemapRead L st cs src srcF dstF srcP sf df R) mv) :
    storeOk mv i64 (L.arenaPtr + 8#64) ∧
    (CaCtxCoreAt L ctx st ar1 cs fSkip 0 ⋆ WithDom (FmpzMpolySlot dst) dDst1 ⋆ R)
      (storeMem mv i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar1.top)) := by
  obtain ⟨FAr, hSpAr, hReAr⟩ := caCtxCoreAt_split_arena (m := mv)
    (by framecalc using hmv : (CaCtxCoreAt L ctx st (ar1.bump (8 * mapN)) cs fSkip 0 ⋆ _) mv)
  obtain ⟨okTop, hStTop⟩ := arena_rollback_array64 har1 hMapLe hMapEq (by rw [hmapLen])
    (by framecalc using hSpAr :
      (FlintArenaAt L.arenaPtr (ar1.bump (8 * mapN)) ⋆ array64 mapPtr mapWs ⋆ _) mv)
  let mRb := storeMem mv i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar1.top)
  have hCrb := hReAr ar1 _ mRb (by dsimp only [mRb]; framecalc using hStTop)
  have hSlrb := fmpzMpolyBuf_to_withDom_slot (n := 0) (m := mRb) (by omega) hAl56
    (by omega) hcs0Len hes0Len hesFit hD1Eq (by framecalc using hCrb)
  have hDrp := caRemapRead_drop (m := mRb) (by framecalc using hSlrb)
  exact ⟨okTop, by dsimp only [mRb] at hDrp; framecalc using hDrp⟩

private theorem ca_remap_sort_finish {L : CaCtxLayout} {ctx src srcF dstF : BitVec 64}
    {st stS : PoolState} {arS : ArenaState} {cs : CaCtxState} {fSkip : Nat}
    {srcP : FmpzMpoly} {sf df : CaFieldEntry} {POut R : Mem 64 → Prop}
    {FP : PoolState → Mem 64 → Prop} {mFin : Mem 64}
    (hExt : st.Extends stS)
    (hMonoP : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hReP : ∀ s' ar' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' ar' ⋆ FP s' ⋆ R') m' →
      (CaCtxCoreAt L ctx s' ar' cs fSkip 0 ⋆ R') m')
    (hmFin : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr stS arS ⋆ POut ⋆
      (FP st ⋆ CaRemapRead L st cs src srcF dstF srcP sf df R)) mFin) :
    (CaCtxCoreAt L ctx stS arS cs fSkip 0 ⋆ POut ⋆ R) mFin := by
  have hMF := sep_mono (P' := FP stS) (fun _ h => hMonoP st stS _ hExt h)
    (by framecalc using hmFin : (FP st ⋆ _) mFin)
  have hCF := hReP stS arS (POut ⋆ CaRemapRead L st cs src srcF dstF srcP sf df R) mFin
    (by framecalc using hMF)
  have hDrp := caRemapRead_drop (m := mFin) (by framecalc using hCF)
  framecalc using hDrp

private theorem ca_remap_init_prep {L : CaCtxLayout} {ctx dst src srcF dstF : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fSkip nvDst : Nat}
    {srcP : FmpzMpoly} {sf df : CaFieldEntry} {dDst : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hmP : (CaCtxCoreAt L ctx st ar cs fSkip 0 ⋆ WithDom (FmpzMpolyInitSlot dst) dDst ⋆
      CaRemapRead L st cs src srcF dstF srcP sf df R) m) :
    let m1 := storeMem (storeMem (storeMem (storeMem (storeMem m i64 dst 0#64)
      i64 (dst + 8#64) 0#64) i64 (dst + 16#64) 0#64) i64 (dst + 24#64) 0#64)
      i64 (dst + 32#64) (BitVec.ofNat 64 nvDst)
    storeOk m i64 dst ∧ storeOk (storeMem m i64 dst 0#64) i64 (dst + 8#64) ∧
    storeOk (storeMem (storeMem m i64 dst 0#64) i64 (dst + 8#64) 0#64) i64 (dst + 16#64) ∧
    storeOk (storeMem (storeMem (storeMem m i64 dst 0#64) i64 (dst + 8#64) 0#64)
      i64 (dst + 16#64) 0#64) i64 (dst + 24#64) ∧
    storeOk (storeMem (storeMem (storeMem (storeMem m i64 dst 0#64) i64 (dst + 8#64) 0#64)
      i64 (dst + 16#64) 0#64) i64 (dst + 24#64) 0#64) i64 (dst + 32#64) ∧
    (CaCtxCoreAt L ctx st ar cs fSkip 0 ⋆
      WithDom (cell64 dst 0#64 ⋆ cell64 (dst + 8#64) 0#64 ⋆ cell64 (dst + 16#64) 0#64 ⋆
        cell64 (dst + 24#64) 0#64 ⋆ cell64 (dst + 32#64) (BitVec.ofNat 64 nvDst)) dDst ⋆
      CaRemapRead L st cs src srcF dstF srcP sf df R) m1 := by
  dsimp only
  obtain ⟨w0, w1, w2, w3, w4, hdDst, hm5⟩ := fmpzMpolyInitSlot_withDom_unpack
    (by framecalc using hmP : (WithDom (FmpzMpolyInitSlot dst) dDst ⋆ _) m)
  obtain ⟨ok0, ok1, ok2, ok3, ok4, s4⟩ := ca_store5_flat
    (v0 := 0#64) (v1 := 0#64) (v2 := 0#64) (v3 := 0#64) (v4 := BitVec.ofNat 64 nvDst) hm5
  let m1 := storeMem (storeMem (storeMem (storeMem (storeMem m i64 dst 0#64) i64 (dst + 8#64) 0#64)
    i64 (dst + 16#64) 0#64) i64 (dst + 24#64) 0#64) i64 (dst + 32#64) (BitVec.ofNat 64 nvDst)
  have h0 := fmpzMpolyHdr_withDom_pack hdDst
    (by dsimp only [m1]; framecalc using s4 : (cell64 dst 0#64 ⋆ cell64 (dst + 8#64) 0#64 ⋆
      cell64 (dst + 16#64) 0#64 ⋆ cell64 (dst + 24#64) 0#64 ⋆
      cell64 (dst + 32#64) (BitVec.ofNat 64 nvDst) ⋆ _) m1)
  exact ⟨ok0, ok1, ok2, ok3, ok4, by dsimp only [m1] at h0; framecalc using h0⟩

private theorem ca_remap_fit_pre {L : CaCtxLayout} {ctx dst : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip nvDst : Nat} {dDst : BitVec 64 → Prop}
    {R0 : Mem 64 → Prop} {m1 : Mem 64}
    (hm1W : (CaCtxCoreAt L ctx st ar cs fSkip 0 ⋆
      WithDom (cell64 dst 0#64 ⋆ cell64 (dst + 8#64) 0#64 ⋆ cell64 (dst + 16#64) 0#64 ⋆
        cell64 (dst + 24#64) 0#64 ⋆ cell64 (dst + 32#64) (BitVec.ofNat 64 nvDst)) dDst ⋆
      R0) m1) :
    ∃ FA : Mem 64 → Prop,
      (FlintArenaAt L.arenaPtr ar ⋆
        WithDom (fun m0 => ∃ c e : BitVec 64, (cell64 dst c ⋆ cell64 (dst + 8#64) e ⋆
          cell64 (dst + 16#64) 0#64 ⋆ cell64 (dst + 24#64) 0#64 ⋆
          cell64 (dst + 32#64) (BitVec.ofNat 64 nvDst)) m0) dDst ⋆ (FA ⋆ R0)) m1 ∧
      (∀ (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (FlintArenaAt L.arenaPtr ar' ⋆ FA ⋆ R') m' →
        (CaCtxCoreAt L ctx st ar' cs fSkip 0 ⋆ R') m') := by
  obtain ⟨FA, hSpA, hReA⟩ := caCtxCoreAt_split_arena (m := m1)
    (by framecalc using hm1W : (CaCtxCoreAt L ctx st ar cs fSkip 0 ⋆ _) m1)
  have h0 := withDom_mono_pred
    (P' := fun m0 => ∃ c e : BitVec 64, (cell64 dst c ⋆ cell64 (dst + 8#64) e ⋆
      cell64 (dst + 16#64) 0#64 ⋆ cell64 (dst + 24#64) 0#64 ⋆
      cell64 (dst + 32#64) (BitVec.ofNat 64 nvDst)) m0)
    (fun _ hx => ⟨0#64, 0#64, hx⟩) (by framecalc using hSpA : (WithDom _ dDst ⋆ _) m1)
  exact ⟨FA, by framecalc using h0, hReA⟩

private theorem ca_remap_bv_mul8 (p x : BitVec 64) :
    p + x * (8 : BitVec 64) = p + BitVec.ofNat 64 (8 * x.toNat) := by
  rw [show (8 : BitVec 64) = 8#64 from rfl, ← bv64_mul_nat_ofNat 8 x.toNat, bv64_ofNat_toNat_eq]

theorem ca_mpoly_remap_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hVarPos : Γ.Has "ca_field_var_pos" caFieldVarPosFullSpec)
    (hSort : Γ.Has "fmpz_mpoly_sort_combine" fmpzMpolySortCombineSpec) :
    ∀ xs m Q X, caMpolyRemapFullSpec xs m Q X →
      Func.wp Γ ca_mpoly_remap.body xs m Q X := by
  rintro ⟨ctx, dst, src, srcF, dstF, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, fSkip, srcP, sf, df, dDst, R, hst, har, hSfIn, hDfIn, hSf24, hDf24, hSfNodup,
      hSrcNv, hm, hQ⟩
  have hwf : cs.Wf L := (caCtxCoreAt_unpack (by framecalc using hm :
    (CaCtxCoreAt L ctx st ar cs fSkip 0 ⋆ _) m)).1
  have hEcap64 : cs.exts.length < 2 ^ 64 := by have := hwf.1.2.2.2.2.1; have := hwf.2.1; omega
  let nvSrc := sf.extIdxs.length
  let nvDst := df.extIdxs.length
  have hNvSrcNat : (BitVec.ofNat 64 nvSrc).toNat = nvSrc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hNvDstNat : (BitVec.ofNat 64 nvDst).toNat = nvDst := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmP : (CaCtxCoreAt L ctx st ar cs fSkip 0 ⋆ WithDom (FmpzMpolyInitSlot dst) dDst ⋆
      CaRemapRead L st cs src srcF dstF srcP sf df R) m := hm
  obtain ⟨ok0, ok1, ok2, ok3, ok4, hm1W⟩ := ca_remap_init_prep (nvDst := nvDst) hmP
  let m1 := storeMem (storeMem (storeMem (storeMem (storeMem m i64 dst 0#64) i64 (dst + 8#64) 0#64)
    i64 (dst + 16#64) 0#64) i64 (dst + 24#64) 0#64) i64 (dst + 32#64) (BitVec.ofNat 64 nvDst)
  change (CaCtxCoreAt L ctx st ar cs fSkip 0 ⋆ _ ⋆ _) m1 at hm1W
  obtain ⟨_, _, _, hCanS, hU32S, _, hSLen56, _, _, _, hldSL1, _, _⟩ :=
    fmpzMpolyReads_unpack (caRemapRead_src hm1W)
  have hSlenNat : (BitVec.ofNat 64 srcP.terms.length).toNat = srcP.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, ca_mpoly_remap, ca_mpoly_remap_body]
  rw [wp_load]; dsimp only [Arg.val]
  refine ⟨L.polyPtr, caCtxCoreAt_load_poly (by framecalc using hmP), ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_load]; dsimp only [Arg.val]
  refine ⟨L.arenaPtr, caCtxCoreAt_load_arena (by framecalc using hmP), ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_load]; dsimp only [Arg.val]
  refine ⟨BitVec.ofNat 64 nvSrc, caFieldReads_load_len (caRemapRead_sf hmP), ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_load]; dsimp only [Arg.val]
  refine ⟨BitVec.ofNat 64 nvDst, caFieldReads_load_len (caRemapRead_df hmP), ?_⟩
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok0, ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok1, ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok2, ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok3, ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok4, ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_load]; dsimp only [Arg.val]; refine ⟨BitVec.ofNat 64 srcP.terms.length, hldSL1, ?_⟩
  fbranch hSzero hSnz
  · have hSnil : srcP.terms = [] := by
      have h0 : srcP.terms.length = 0 := by
        have := congrArg BitVec.toNat hSzero
        rw [hSlenNat, show (0 : BitVec 64).toNat = 0 from rfl] at this; exact this
      exact List.eq_nil_of_length_eq_zero h0
    have hAt0 := withDom_mono_pred (fun _ hx => fmpzMpolyEmpty_to_at (st := st) (nv := nvDst) hx)
      (by framecalc using hm1W : (WithDom _ dDst ⋆ _) m1)
    exact (hQ 1#64 st ar dDst ⟨nvDst, []⟩ m1 (Or.inr rfl)
      ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar⟩
      (ArenaState.Conserves.refl ar dDst)).1 rfl rfl (fun hne => absurd hSnil hne)
      (fun _ _ => by simp [evalMpolyC, hSnil])
      (by have h := caRemapRead_drop (m := m1) (by framecalc using hAt0); framecalc using h)
  · rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_load]; dsimp only [Arg.val]; refine ⟨BitVec.ofNat 64 srcP.terms.length, hldSL1, ?_⟩
    obtain ⟨FA, hFitPre, hReA⟩ := ca_remap_fit_pre (m1 := m1) (by framecalc using hm1W)
    refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, nvDst, dDst, FA ⋆ CaRemapRead L st cs src srcF dstF srcP sf df R, har, hDf24,
      hFitPre, fun rcF ar1 dDst1 cDst eDst alloc cs0 es0 m2 hrcF har1 hEA1 hCons1 => ?_⟩
    dsimp only; refine ⟨fun h1f hLenAl hAl28 hcs0Len hes0Len hm2 => ?_, fun h0f hm2 => ?_⟩
    · subst h1f; fbranch hbadf _hf; · exact absurd hbadf (by decide)
      rw [hSlenNat] at hLenAl
      have hCtx2W := hReA ar1 (WithDom (cell64 dst cDst ⋆ cell64 (dst + 8#64) eDst ⋆
          cell64 (dst + 16#64) 0#64 ⋆ cell64 (dst + 24#64) (BitVec.ofNat 64 alloc) ⋆
          cell64 (dst + 32#64) (BitVec.ofNat 64 nvDst) ⋆ array64 cDst cs0 ⋆
          array (t := i32) eDst es0) dDst1 ⋆ CaRemapRead L st cs src srcF dstF srcP sf df R)
        m2 (by framecalc using hm2)
      obtain ⟨hesFit, hD1Eq, hldTop, hAlMap, FA2, hSpA2, hReA2⟩ :=
        ca_remap_fit_unpack (m2 := m2) hAl28 hSf24 hDf24 hcs0Len hes0Len (by framecalc using hCtx2W)
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
      rw [wp_load]; dsimp only [Arg.val]; refine ⟨BitVec.ofNat 64 ar1.top, hldTop, ?_⟩
      let mapN := max nvSrc 1
      refine wp_join_state1 (t := i64) (α := BitVec 64) id
        (fun wN m' => m' = m2 ∧ wN = BitVec.ofNat 64 mapN)
        (fun _ wN m' ⟨hmEq, hwEq⟩ => by
          subst m'; subst wN; simp only [Blocks.get, id]
          rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
          simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
          refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
          refine ⟨ar1, FA2 ⋆ (cell64 dst cDst ⋆ cell64 (dst + 8#64) eDst ⋆
            cell64 (dst + 16#64) 0#64 ⋆ cell64 (dst + 24#64) (BitVec.ofNat 64 alloc) ⋆
            cell64 (dst + 32#64) (BitVec.ofNat 64 nvDst) ⋆ array64 cDst cs0 ⋆
            array (t := i32) eDst es0) ⋆ CaRemapRead L st cs src srcF dstF srcP sf df R,
            har1, by framecalc using hSpA2, fun mapPtr m3 hA3 => ?_⟩
          dsimp only; rw [hAlMap] at hA3
          rcases hA3 with ⟨rfl, hm3⟩ | ⟨hMapEq, hneMap, hMapLe, har2, hEA2, hm3⟩
          · fbranch _h0 hbad0
            · have hC3 := hReA2 ar1 _ m3 (by framecalc using hm3)
              have hSl3 := fmpzMpolyBuf_to_withDom_slot (n := 0) (m := m3) (by omega) (by omega)
                (by omega) hcs0Len hes0Len hesFit hD1Eq (by framecalc using hC3)
              exact (hQ 0#64 st ar1 dDst1 ⟨0, []⟩ m3 (Or.inl rfl)
                ⟨hst, PoolState.Extends.refl st, har1, hEA1⟩ hCons1).2 rfl
                (by have h := caRemapRead_drop (m := m3) (by framecalc using hSl3)
                    framecalc using h)
            · exact absurd rfl hbad0
          · fbranch hbad0 _hne0; · exact absurd hbad0 hneMap
            · let ar2 := ar1.bump (8 * mapN)
              have hCtx3 := hReA2 ar2 (region mapPtr (8 * mapN) ⋆
                (cell64 dst cDst ⋆ cell64 (dst + 8#64) eDst ⋆ cell64 (dst + 16#64) 0#64 ⋆
                 cell64 (dst + 24#64) (BitVec.ofNat 64 alloc) ⋆
                 cell64 (dst + 32#64) (BitVec.ofNat 64 nvDst) ⋆
                 array64 cDst cs0 ⋆ array (t := i32) eDst es0) ⋆
                CaRemapRead L st cs src srcF dstF srcP sf df R) m3 (by framecalc using hm3)
              obtain ⟨mapWs0, hmapLen0, hm3Arr⟩ := ca_remap_map_reg_to_arr (mapN := mapN) (m3 := m3)
                (by dsimp only [mapN]; omega) (by framecalc using hCtx3)
              fwhile_vars (μ := fun v => nvSrc - v.toNat)
                (inv := fun v mv => v.toNat ≤ nvSrc ∧ ∃ mapWs : List (BitVec 64),
                  mapWs.length = mapN ∧
                  (∀ (k : Nat) (_ : k < v.toNat) (h1 : k < mapWs.length) (h2 : k < nvSrc),
                    (mapWs[k]'h1).toNat < nvDst ∧
                    df.extIdxs[(mapWs[k]'h1).toNat]? = some (sf.extIdxs[k]'h2)) ∧
                  (CaCtxCoreAt L ctx st ar2 cs fSkip 0 ⋆ array64 mapPtr mapWs ⋆
                   (cell64 dst cDst ⋆ cell64 (dst + 8#64) eDst ⋆ cell64 (dst + 16#64) 0#64 ⋆
                    cell64 (dst + 24#64) (BitVec.ofNat 64 alloc) ⋆
                    cell64 (dst + 32#64) (BitVec.ofNat 64 nvDst) ⋆
                    array64 cDst cs0 ⋆ array (t := i32) eDst es0) ⋆
                   CaRemapRead L st cs src srcF dstF srcP sf df R) mv)
              · rintro ⟨hvle, mapWs, hmapLen, hmapInv, hmv⟩
                fbranch hvlt hvge
                · rw [hNvSrcNat] at hvlt
                  have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  obtain ⟨extPtr, hldExtP, hldExtV⟩ := caFieldReads_load_extIdx hvlt
                    (caRemapRead_sf (m := mv) (by framecalc using hmv))
                  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                  rw [wp_load]; dsimp only [Arg.val]; refine ⟨extPtr, hldExtP, ?_⟩
                  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                  rw [wp_load]; dsimp only [Arg.val]
                  refine ⟨BitVec.ofNat 64 (sf.extIdxs[v.toNat]'hvlt),
                    by rw [ca_remap_bv_mul8]; exact hldExtV, ?_⟩
                  refine wp_call_spec hVarPos ?_; dsimp only [vals, Arg.val]
                  refine ⟨st, df, hst, fun i hi => Nat.lt_trans (hDfIn i hi) hEcap64,
                    caRemapRead_df (m := mv) (by framecalc using hmv),
                    fun pos hposLe hposHit hposMiss => ?_⟩
                  dsimp only
                  have hposNat : (BitVec.ofNat 64 pos).toNat = pos := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  fbranch hOutRng hInRng
                  · obtain ⟨okTop, hFinRb⟩ := ca_remap_var_rollback har1 hMapLe hMapEq hmapLen
                      (by omega) hDf24 hcs0Len hes0Len hesFit hD1Eq hmv
                    wp_unfold; refine ⟨okTop, ?_⟩
                    exact (hQ 0#64 st ar1 dDst1 ⟨0, []⟩ _ (Or.inl rfl)
                      ⟨hst, PoolState.Extends.refl st, har1, hEA1⟩ hCons1).2 rfl hFinRb
                  · rw [hposNat, hNvDstNat] at hInRng
                    have hExtNat : (BitVec.ofNat 64 (sf.extIdxs[v.toNat]'hvlt)).toNat =
                        sf.extIdxs[v.toNat]'hvlt := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                        (Nat.lt_trans (hSfIn _ (List.getElem_mem hvlt)) hEcap64)]
                    have hHit : df.extIdxs[pos]? = some (sf.extIdxs[v.toNat]'hvlt) := by
                      rw [← hExtNat]; exact hposHit hInRng
                    obtain ⟨okM, hStM⟩ := store_array64 (BitVec.ofNat 64 pos) (i := v.toNat)
                      (by dsimp only [mapN] at hmapLen; omega)
                      (by framecalc using hmv : (array64 mapPtr mapWs ⋆ _) mv)
                    wp_unfold; rw [ca_remap_bv_mul8]; refine ⟨okM, ?_⟩
                    refine hBack (v + 1#64) _ (by rw [hv1]; omega)
                      ⟨by rw [hv1]; omega, mapWs.set v.toNat (BitVec.ofNat 64 pos),
                       by simp [hmapLen], fun k hk h1 h2 => ?_, by framecalc using hStM⟩
                    by_cases hkv : k = v.toNat
                    · subst hkv; rw [List.getElem_set_self (by simpa using h1), hposNat]
                      exact ⟨hInRng, hHit⟩
                    · rw [List.getElem_set_ne (by omega)]
                      exact hmapInv k (by rw [hv1] at hk; omega) (by simpa using h1) h2
                · rw [hNvSrcNat] at hvge
                  have hvEq : v.toNat = nvSrc := by omega
                  let mapFn : Nat → Nat := fun k => (mapWs.getD k 0#64).toNat
                  have hMapAll : ∀ (k : Nat) (hk : k < nvSrc),
                      mapFn k < nvDst ∧ df.extIdxs[mapFn k]? = some (sf.extIdxs[k]'hk) := by
                    intro k hk
                    have hkl : k < mapWs.length := by dsimp only [mapN] at hmapLen; omega
                    have hgd : mapFn k = (mapWs[k]'hkl).toNat := by
                      dsimp only [mapFn]
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]; rfl
                    rw [hgd]; exact hmapInv k (by omega) hkl hk
                  let dstTerms : List MpolyTerm := srcP.terms.map fun t =>
                    ⟨t.coeff, List.ofFn fun idx : Fin nvDst =>
                      (List.range nvSrc).foldl
                        (fun acc r => if mapFn r = idx.1 then t.exp.getD r 0 else acc) 0⟩
                  have ⟨hInj, hLenD, hU32D, hEvalD, hEvalAny⟩ := ca_remap_map_props hSfIn hDfIn
                    hSfNodup hSrcNv hCanS hU32S hMapAll
                  fwhile_vars (μ := fun _v0 i => srcP.terms.length - i.toNat)
                    (inv := fun _v0 i mi => i.toNat ≤ srcP.terms.length ∧
                      ∃ (csI : List (BitVec 64)) (esI : List (BitVec 32)),
                        csI.length = alloc ∧ esI.length = alloc * nvDst ∧
                        BigIntListDenotes st (csI.take i.toNat)
                          ((dstTerms.take i.toNat).map fun t => t.coeff) ∧
                        esI.take (i.toNat * nvDst) = mpolyEncodeExps (dstTerms.take i.toNat) ∧
                        (CaCtxCoreAt L ctx st ar2 cs fSkip 0 ⋆ array64 mapPtr mapWs ⋆
                         (cell64 dst cDst ⋆ cell64 (dst + 8#64) eDst ⋆ cell64 (dst + 16#64) 0#64 ⋆
                          cell64 (dst + 24#64) (BitVec.ofNat 64 alloc) ⋆
                          cell64 (dst + 32#64) (BitVec.ofNat 64 nvDst) ⋆
                          array64 cDst csI ⋆ array (t := i32) eDst esI) ⋆
                         CaRemapRead L st cs src srcF dstF srcP sf df R) mi)
                  · rintro ⟨hile, csI, esI, hcsILen, hesILen, hDenI, hEncI, hmi⟩
                    obtain ⟨cSrc, eSrc, hsSrc, _, _, hhsSLen, _, hSDen, hldCS, hldES, hldLS,
                      hldCArr, hldEArr⟩ :=
                      fmpzMpolyReads_unpack (caRemapRead_src (m := mi) (by framecalc using hmi))
                    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                    rw [wp_load]; dsimp only [Arg.val]
                    refine ⟨BitVec.ofNat 64 srcP.terms.length, hldLS, ?_⟩
                    fbranch hilt hige
                    · rw [hSlenNat] at hilt
                      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      have htiDen : BigInt.Denotes st (hsSrc[i.toNat]'(by omega))
                          (srcP.terms[i.toNat]'hilt).coeff := by
                        have h := (bigIntListDenotes_getElem_mp hSDen (by simp; exact hilt)).2
                        simpa only [List.getElem_map] using h
                      obtain ⟨okCi, hStCi⟩ := store_array64 (hsSrc[i.toNat]'(by omega))
                        (i := i.toNat) (by omega)
                        (by framecalc using hmi : (array64 cDst csI ⋆ _) mi)
                      let cs1 := csI.set i.toNat (hsSrc[i.toNat]'(by omega))
                      let mCi := storeMem mi i64 (cDst + BitVec.ofNat 64 (8 * i.toNat))
                        (hsSrc[i.toNat]'(by omega))
                      rw [wp_load]; dsimp only [Arg.val]
                      refine ⟨cDst, loadVal_cell64 (by framecalc using hmi), ?_⟩
                      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                      rw [wp_load]; dsimp only [Arg.val]; refine ⟨cSrc, hldCS, ?_⟩
                      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                      rw [wp_load]; dsimp only [Arg.val]
                      refine ⟨hsSrc[i.toNat]'(by omega),
                        by rw [ca_remap_bv_mul8]; exact hldCArr i.toNat hilt (by omega), ?_⟩
                      rw [ca_remap_bv_mul8, wp_store]; dsimp only [Arg.val]; refine ⟨okCi, ?_⟩
                      let hBackOuter := hBack
                      fwhile_vars (μ := fun j => nvDst - j.toNat)
                        (inv := fun j mj => j.toNat ≤ nvDst ∧ ∃ esJ : List (BitVec 32),
                          esJ.length = alloc * nvDst ∧
                          esJ.take (i.toNat * nvDst) = mpolyEncodeExps (dstTerms.take i.toNat) ∧
                          (∀ (r : Nat) (_ : r < j.toNat) (h1 : i.toNat * nvDst + r < esJ.length),
                            esJ[i.toNat * nvDst + r]'h1 = 0#32) ∧
                          (CaCtxCoreAt L ctx st ar2 cs fSkip 0 ⋆ array64 mapPtr mapWs ⋆
                           (cell64 dst cDst ⋆ cell64 (dst + 8#64) eDst ⋆
                            cell64 (dst + 16#64) 0#64 ⋆
                            cell64 (dst + 24#64) (BitVec.ofNat 64 alloc) ⋆
                            cell64 (dst + 32#64) (BitVec.ofNat 64 nvDst) ⋆
                            array64 cDst cs1 ⋆ array (t := i32) eDst esJ) ⋆
                           CaRemapRead L st cs src srcF dstF srcP sf df R) mj)
                      · rintro ⟨hjle, esJ, hesJLen, hPreJ, hZeroJ, hmj⟩
                        fbranch hjlt hjge
                        · rw [hNvDstNat] at hjlt
                          have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
                            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                          obtain ⟨hposLt0, heAddr⟩ := ca_remap_idx_addr (base := eDst) (i := i)
                            (j := j) (nv := nvDst) (alloc := alloc) (by omega) hjlt hAl28 hDf24
                          have hposLt : i.toNat * nvDst + j.toNat < esJ.length := by omega
                          obtain ⟨okEj, hStEj⟩ := store_array (t := i32) 0#32 (by decide) hposLt
                            (by framecalc using hmj : (array (t := i32) eDst esJ ⋆ _) mj)
                          wp_unfold
                          refine ⟨eDst, loadVal_cell64 (by framecalc using hmj),
                            by rw [heAddr]; exact okEj, ?_⟩
                          rw [heAddr]
                          refine hBack (j + 1#64) _ (by rw [hj1]; omega)
                            ⟨by rw [hj1]; omega, esJ.set (i.toNat * nvDst + j.toNat) 0#32,
                             by simp [hesJLen], ?_, fun r hr h1 => ?_, by framecalc using hStEj⟩
                          · rw [List.take_set_of_le (by omega), hPreJ]
                          · by_cases hrj : r = j.toNat
                            · subst hrj; rw [List.getElem_set_self (by simp [hposLt])]
                            · rw [List.getElem_set_ne (by omega)]
                              exact hZeroJ r (by rw [hj1] at hr; omega) (by simpa using h1)
                        · rw [hNvDstNat] at hjge
                          fwhile_vars (μ := fun u => nvSrc - u.toNat)
                            (inv := fun u mu => u.toNat ≤ nvSrc ∧ ∃ esU : List (BitVec 32),
                              esU.length = alloc * nvDst ∧
                              esU.take (i.toNat * nvDst) = mpolyEncodeExps (dstTerms.take i.toNat) ∧
                              (∀ (r : Nat) (_ : r < nvDst) (h1 : i.toNat * nvDst + r < esU.length),
                                esU[i.toNat * nvDst + r]'h1 = BitVec.ofNat 32
                                  ((List.range u.toNat).foldl (fun acc w =>
                                    if mapFn w = r then (srcP.terms[i.toNat]'hilt).exp.getD w 0
                                    else acc) 0)) ∧
                              (CaCtxCoreAt L ctx st ar2 cs fSkip 0 ⋆ array64 mapPtr mapWs ⋆
                               (cell64 dst cDst ⋆ cell64 (dst + 8#64) eDst ⋆
                                cell64 (dst + 16#64) 0#64 ⋆
                                cell64 (dst + 24#64) (BitVec.ofNat 64 alloc) ⋆
                                cell64 (dst + 32#64) (BitVec.ofNat 64 nvDst) ⋆
                                array64 cDst cs1 ⋆ array (t := i32) eDst esU) ⋆
                               CaRemapRead L st cs src srcF dstF srcP sf df R) mu)
                          · rintro ⟨hule, esU, hesULen, hPreU, hRowU, hmu⟩
                            fbranch hult huge
                            · rw [hNvSrcNat] at hult
                              have hu1 : (u + 1#64).toNat = u.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              obtain ⟨hevU32, eSrcU, hldESU, hldEv⟩ := ca_remap_src_exp_load hSrcNv
                                hU32S hilt hult hLenAl hAl28 hSf24
                                (caRemapRead_src (m := mu) (by framecalc using hmu))
                              rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                              rw [wp_load]; dsimp only [Arg.val]; refine ⟨eSrcU, hldESU, ?_⟩
                              rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                              rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                              rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                              rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                              rw [wp_load]; dsimp only [Arg.val]
                              refine ⟨BitVec.ofNat 32 _, hldEv, ?_⟩
                              refine wp_join0
                                (fun m' => ∃ esU' : List (BitVec 32), esU'.length = alloc * nvDst ∧
                                  esU'.take (i.toNat * nvDst) =
                                    mpolyEncodeExps (dstTerms.take i.toNat) ∧
                                  (∀ (r : Nat) (_ : r < nvDst)
                                    (h1 : i.toNat * nvDst + r < esU'.length),
                                    esU'[i.toNat * nvDst + r]'h1 = BitVec.ofNat 32
                                      ((List.range (u.toNat + 1)).foldl (fun acc w =>
                                        if mapFn w = r then (srcP.terms[i.toNat]'hilt).exp.getD w 0
                                        else acc) 0)) ∧
                                  (CaCtxCoreAt L ctx st ar2 cs fSkip 0 ⋆ array64 mapPtr mapWs ⋆
                                   (cell64 dst cDst ⋆ cell64 (dst + 8#64) eDst ⋆
                                    cell64 (dst + 16#64) 0#64 ⋆
                                    cell64 (dst + 24#64) (BitVec.ofNat 64 alloc) ⋆
                                    cell64 (dst + 32#64) (BitVec.ofNat 64 nvDst) ⋆
                                    array64 cDst cs1 ⋆ array (t := i32) eDst esU') ⋆
                                   CaRemapRead L st cs src srcF dstF srcP sf df R) m')
                                (fun _ m' ⟨esU', h1, h2, h3, h4⟩ => by
                                  wp_unfold; exact hBack (u + 1#64) m' (by rw [hu1]; omega)
                                    ⟨by rw [hu1]; omega, esU', h1, h2,
                                     by rw [hu1]; exact h3, h4⟩)
                                (fun Jev hJev => ?_)
                              wp_unfold; fbranch hevNz hevZ
                              · have hmlt : u.toNat < mapWs.length := by
                                  dsimp only [mapN] at hmapLen; omega
                                have hmpEq : (mapWs[u.toNat]'hmlt).toNat = mapFn u.toNat := by
                                  dsimp only [mapFn]
                                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmlt]
                                  rfl
                                obtain ⟨hposLt, hldMp, heDstAddr, okEu, hStEu⟩ :=
                                  ca_remap_dst_exp_store (i := i) (mu := mu) (evNat :=
                                    (srcP.terms[i.toNat]'hilt).exp.getD u.toNat 0) hult (by omega)
                                    hAl28 hDf24 hmlt hesULen
                                    (by rw [hmpEq]; exact (hMapAll _ hult).1)
                                    (by framecalc using hmu)
                                refine ⟨eDst, loadVal_cell64 (by framecalc using hmu),
                                  mapWs[u.toNat]'hmlt, hldMp, by rw [heDstAddr]; exact okEu, ?_⟩
                                rw [heDstAddr]
                                exact hJev _
                                  ⟨esU.set (i.toNat * nvDst + (mapWs[u.toNat]'hmlt).toNat)
                                    (BitVec.ofNat 32 _), by simp [hesULen],
                                  by rw [List.take_set_of_le (by omega), hPreU],
                                  (by rw [hmpEq]
                                      exact ca_remap_row_nz_step
                                        (by rw [← hmpEq]; exact hposLt) rfl hRowU),
                                  by framecalc using hStEu⟩
                              · have hev0 : (srcP.terms[i.toNat]'hilt).exp.getD u.toNat 0 = 0 := by
                                  have h := congrArg BitVec.toNat hevZ
                                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hevU32,
                                    show (0 : BitVec 32).toNat = 0 from rfl] at h; exact h
                                exact hJev mu ⟨esU, hesULen, hPreU,
                                  ca_remap_row_z_step hult hInj hev0 hRowU, hmu⟩
                            · rw [hNvSrcNat] at huge
                              have huEq : u.toNat = nvSrc := by omega
                              obtain ⟨hDenN, hEncN⟩ := ca_remap_outer_step hilt hLenAl
                                (by simp [hcsILen]) hesULen htiDen dstTerms rfl hDenI hPreU
                                (fun r hr h1 => by rw [← huEq]; exact hRowU r hr h1)
                              wp_unfold
                              exact hBackOuter u (i + 1#64) mu (by rw [hi1]; omega)
                                ⟨by rw [hi1]; omega, cs1, esU, by simp [cs1, hcsILen], hesULen,
                                 by rw [hi1]; exact hDenN, by rw [hi1]; exact hEncN, hmu⟩
                          · wp_unfold
                            exact hJ 0#64 mj ⟨Nat.zero_le _, esJ, hesJLen, hPreJ,
                              fun r hr h1 => by simp [hZeroJ r (by omega) h1], hmj⟩
                      · wp_unfold
                        exact hJ 0#64 mCi ⟨Nat.zero_le _, esI, hesILen, hEncI,
                          fun _ hr _ => by simp at hr,
                          by dsimp only [mCi, cs1]; framecalc using hStCi⟩
                    · rw [hSlenNat] at hige
                      have hiEq : i.toNat = srcP.terms.length := by omega
                      have hDstLen : dstTerms.length = srcP.terms.length := by simp [dstTerms]
                      have hTkAll : dstTerms.take i.toNat = dstTerms := by
                        rw [hiEq]; exact List.take_of_length_le (by omega)
                      rw [hTkAll] at hDenI hEncI
                      obtain ⟨okLen, okTop, hldPoly, FP, hSpP, hMonoP, hReP⟩ :=
                        ca_remap_finalize_prep (dstTerms := dstTerms) har1 hMapLe hMapEq hmapLen
                          hLenD hU32D (by omega) (by omega) hcsILen hesILen hesFit
                          (by rw [hDstLen, ← hiEq]; exact hDenI)
                          (by rw [hDstLen, ← hiEq]; exact hEncI) hD1Eq hmi
                      wp_unfold
                      refine ⟨BitVec.ofNat 64 srcP.terms.length, hldLS, okLen,
                        by rw [hDstLen] at okTop; exact okTop,
                        L.polyPtr, by rw [hDstLen] at hldPoly; exact hldPoly, ?_⟩
                      rw [hDstLen] at hSpP
                      refine wp_call_spec hSort ?_; dsimp only [vals, Arg.val]
                      refine ⟨L.poolPtr, L.arenaPtr, st, ar1, ⟨nvDst, dstTerms⟩, dDst1,
                        FP st ⋆ CaRemapRead L st cs src srcF dstF srcP sf df R, hst, har1,
                        by framecalc using hSpP,
                        fun rcS stS arS dDstS Pc mFin hrcS hStepS hConsS => ?_⟩
                      dsimp only; refine ⟨fun h1s hPcNv hPcEv hmFin => ?_, fun h0s hmFin => ?_⟩
                      · subst h1s
                        exact (hQ 1#64 stS arS dDstS Pc mFin (Or.inr rfl)
                          ⟨hStepS.1, hStepS.2.1, hStepS.2.2.1,
                           ArenaState.Extends.trans hEA1 hStepS.2.2.2⟩
                          (ArenaState.Conserves.trans hEA1 hStepS.2.2.2 hStepS.2.2.1
                            hCons1 hConsS)).1
                          rfl hPcNv
                          (fun hne hPcNil => by
                            obtain ⟨vSrc, hvNe⟩ :=
                              caFieldMpoly_evalMpolyC_ne_zero_of_canonical hCanS hne
                            obtain ⟨vDst, hvEq⟩ := hEvalAny vSrc
                            have h0 := hPcEv vDst
                            simp only [evalMpolyC, hPcNil, List.foldl_nil] at h0
                            exact hvNe (hvEq.symm.trans h0.symm))
                          (fun hSfSc hDfSc => by
                            rw [hPcEv (df.toRef cs.exts).env]; exact hEvalD hSfSc hDfSc)
                          (ca_remap_sort_finish hStepS.2.1 hMonoP hReP hmFin)
                      · subst h0s
                        exact (hQ 0#64 stS arS dDstS ⟨0, []⟩ mFin (Or.inl rfl)
                          ⟨hStepS.1, hStepS.2.1, hStepS.2.2.1,
                           ArenaState.Extends.trans hEA1 hStepS.2.2.2⟩
                          (ArenaState.Conserves.trans hEA1 hStepS.2.2.2 hStepS.2.2.1
                            hCons1 hConsS)).2
                          rfl (ca_remap_sort_finish hStepS.2.1 hMonoP hReP hmFin)
                  · wp_unfold
                    exact hJ v 0#64 mv ⟨Nat.zero_le _, cs0, es0, hcs0Len, hes0Len,
                      by simp [BigIntListDenotes], by simp [mpolyEncodeExps], hmv⟩
              · wp_unfold
                exact hJ 0#64 m3 ⟨Nat.zero_le _, mapWs0, hmapLen0,
                  fun _ hk _ _ => by simp at hk, by framecalc using hm3Arr⟩)
        (fun Jn hJn => by
          wp_unfold; fbranch hNpos hNzero
          · rw [hNvSrcNat, show (0 : BitVec 64).toNat = 0 from rfl] at hNpos
            exact hJn (BitVec.ofNat 64 nvSrc) m2 ⟨rfl, by dsimp only [mapN]; congr 1; omega⟩
          · rw [hNvSrcNat, show (0 : BitVec 64).toNat = 0 from rfl] at hNzero
            exact hJn 1#64 m2 ⟨rfl, by dsimp only [mapN]; rw [show nvSrc = 0 by omega]; rfl⟩)
    · subst h0f; fbranch _hf hbadf
      · have hCtx2 := hReA ar1 (WithDom (FmpzMpolySlot dst) dDst1 ⋆
          CaRemapRead L st cs src srcF dstF srcP sf df R) m2 (by framecalc using hm2)
        exact (hQ 0#64 st ar1 dDst1 ⟨0, []⟩ m2 (Or.inl rfl)
          ⟨hst, PoolState.Extends.refl st, har1, hEA1⟩ hCons1).2 rfl
          (by have h := caRemapRead_drop (m := m2) (by framecalc using hCtx2); framecalc using h)
      · exact absurd rfl hbadf

end

end LeanQbe.T.Examples.Flint.Proofs
