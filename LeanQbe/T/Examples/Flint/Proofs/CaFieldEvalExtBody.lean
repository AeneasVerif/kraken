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
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldEval
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Full-Evaluation Helpers & `ca_eval_mpoly_from_cached_wp`
(`Flint/Proofs/CaFieldEvalExtBody.lean`)

Shared `FmpzMpoly`/`CaExtEntry`/`CaCtxFullAt` evaluation helpers and
`ca_eval_mpoly_from_cached_wp` (Fn 26), factored out of `CaFieldEvalExt.lean` and re-exported
publicly by `CaFieldEvalExt.lean`.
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

public section

/-! ## Shared Helpers for `FmpzMpoly`, `CaExtEntry`, & `CaCtxFullAt` Evaluation -/


private theorem evalMonomialCAux_append (v : Nat → CComplex) :
    ∀ (idx : Nat) (xs ys : List Nat),
      evalMonomialCAux v idx (xs ++ ys) =
        CComplex.cMul (evalMonomialCAux v idx xs) (evalMonomialCAux v (idx + xs.length) ys)
  | idx, [], ys => by simp [evalMonomialCAux, one_cMul_pair]
  | idx, e :: xs, ys => by
    simp only [List.cons_append, evalMonomialCAux, List.length_cons]
    rw [evalMonomialCAux_append v (idx + 1) xs ys, CComplex.cMul_assoc,
        show idx + 1 + xs.length = idx + (xs.length + 1) by omega]

private theorem evalMonomialCAux_take_succ (v : Nat → CComplex) (es : List Nat) (k : Nat)
    (hk : k < es.length) :
    evalMonomialCAux v 0 (es.take (k + 1)) =
      CComplex.cMul (evalMonomialCAux v 0 (es.take k)) (caComplexPow (v k) (es[k]'hk)) := by
  have htake : es.take (k + 1) = es.take k ++ [es[k]'hk] := List.take_succ_eq_append_getElem hk
  rw [htake, evalMonomialCAux_append]
  have hlen : (es.take k).length = k := by simp; omega
  rw [hlen, Nat.zero_add]
  simp only [evalMonomialCAux, cMul_one_pair]

private theorem array32_loadVal_idx : ∀ (ws : List (BitVec 32)) (p : BitVec 64)
    (F : Mem 64 → Prop) (m : Mem 64), (array (t := i32) p ws ⋆ F) m →
    ∀ (i : Nat) (hi : i < ws.length),
      loadVal m i32 (p + BitVec.ofNat 64 (4 * i)) = some (ws[i]'hi)
  | [], _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | w :: ws, p, F, m, hm, 0, _ => by
    dsimp only [array] at hm
    simpa using loadVal_cell (t := i32) (by decide)
      (by framecalc using hm : (cell (t := i32) p w ⋆ _) m)
  | w :: ws, p, F, m, hm, i + 1, hi => by
    dsimp only [array] at hm
    have hrec := array32_loadVal_idx ws (p + 4#64) (cell (t := i32) p w ⋆ F) m
      (by framecalc using hm) i (Nat.lt_of_succ_lt_succ hi)
    have haddr : p + 4#64 + BitVec.ofNat 64 (4 * i) = p + BitVec.ofNat 64 (4 * (i + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    simpa [haddr] using hrec

private theorem mpolyEncodeExps_length_of_wf {nv : Nat} :
    ∀ (ts : List MpolyTerm), (∀ t ∈ ts, t.exp.length = nv) →
      (mpolyEncodeExps ts).length = ts.length * nv
  | [], _ => by simp [mpolyEncodeExps]
  | t :: ts, hwf => by
    simp only [mpolyEncodeExps, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons]
    have h1 : t.exp.length = nv := hwf t (List.mem_cons_self ..)
    have h2 := mpolyEncodeExps_length_of_wf ts (fun u hu => hwf u (List.mem_cons_of_mem _ hu))
    unfold mpolyEncodeExps at h2
    rw [h1, h2]; rw [Nat.succ_mul, Nat.add_comm]

private theorem mpolyEncodeExps_getElem {nv : Nat} :
    ∀ (ts : List MpolyTerm) (_hwf : ∀ t ∈ ts, t.exp.length = nv)
      (i : Nat) (hi : i < ts.length) (v : Nat) (hv : v < nv),
      let idx := i * nv + v
      have hidx : idx < (mpolyEncodeExps ts).length := by
        rw [mpolyEncodeExps_length_of_wf ts _hwf]
        calc i * nv + v < i * nv + nv := Nat.add_lt_add_left hv _
          _ = (i + 1) * nv := by rw [Nat.succ_mul]
          _ ≤ ts.length * nv := Nat.mul_le_mul_right nv hi
      (mpolyEncodeExps ts)[idx]'hidx =
        BitVec.ofNat 32 ((ts[i]'hi).exp[v]'(by rw [_hwf _ (List.getElem_mem hi)]; exact hv))
  | [], _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | t :: ts, hwf, 0, _, v, hv => by
    dsimp only
    have ht : t.exp.length = nv := hwf t (List.mem_cons_self ..)
    have hlt : v < (t.exp.map (BitVec.ofNat 32)).length := by simp [ht, hv]
    simp only [mpolyEncodeExps, List.flatMap_cons, Nat.zero_mul, Nat.zero_add,
      List.getElem_append_left hlt, List.getElem_map, List.getElem_cons_zero]
  | t :: ts, hwf, i + 1, hi, v, hv => by
    dsimp only
    have ht : t.exp.length = nv := hwf t (List.mem_cons_self ..)
    have hge : (t.exp.map (BitVec.ofNat 32)).length ≤ (i + 1) * nv + v := by
      simp only [List.length_map, ht, Nat.succ_mul]; omega
    simp only [mpolyEncodeExps, List.flatMap_cons, List.getElem_append_right hge]
    have hsub : (i + 1) * nv + v - t.exp.length = i * nv + v := by
      rw [ht, Nat.succ_mul]; omega
    have hrec := mpolyEncodeExps_getElem ts (fun u hu => hwf u (List.mem_cons_of_mem _ hu))
      i (Nat.lt_of_succ_lt_succ hi) v hv
    unfold mpolyEncodeExps at hrec
    simpa [List.length_map, hsub] using hrec

private theorem mpolyExpsU32_getElem {ts : List MpolyTerm} (h : mpolyExpsU32 ts)
    {i : Nat} (hi : i < ts.length) {v : Nat} (hv : v < (ts[i]'hi).exp.length) :
    (ts[i]'hi).exp[v]'hv < 2 ^ 32 :=
  h (ts[i]'hi) (List.getElem_mem hi) ((ts[i]'hi).exp[v]'hv) (List.getElem_mem hv)

private def caFieldVietaFlag (f : CaFieldEntry) : BitVec 64 :=
  match f with | .mpoly _ _ true _ _ => 1#64 | _ => 0#64

private theorem caFieldFullAt_load_vieta {st : PoolState} {p : BitVec 64} {f : CaFieldEntry}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (CaFieldFullAt st p f ⋆ F) m) :
    loadVal m i64 (p + 80#64) = some (caFieldVietaFlag f) ∧
    (∀ es ideal s vp, f = .mpoly es ideal true s vp →
      ∃ hScale : BitVec 64, loadVal m i64 (p + 88#64) = some hScale ∧
        BigInt.Denotes st hScale s) := by
  cases f with
  | qq =>
    dsimp only [CaFieldFullAt, caFieldVietaFlag] at hm ⊢
    exact ⟨loadVal_cell64 (by framecalc using hm), fun _ _ _ _ h => by cases h⟩
  | nf e nfMod =>
    obtain ⟨m1, m2, rfl, hd, ⟨extPtr, h1⟩, h2⟩ := sep_iff.mp hm
    have hm' : (cell64 (p + 80#64) 0#64 ⋆
        (cell64 p 1#64 ⋆ cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) extPtr ⋆
         array64 extPtr [BitVec.ofNat 64 e] ⋆ FmpqPolyAt st (p + 24#64) nfMod ⋆
         cell64 (p + 56#64) 0#64 ⋆ cell64 (p + 64#64) 0#64 ⋆ cell64 (p + 72#64) 0#64 ⋆
         cell64 (p + 88#64) 3#64 ⋆ F)) (m1.union m2) := by
      have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩; framecalc using h0
    exact ⟨loadVal_cell64 hm', fun _ _ _ _ h => by cases h⟩
  | mpoly es ideal isVieta scale vp =>
    obtain ⟨m1, m2, rfl, hd, ⟨extPtr, idealPtr, hScale, idealCap, _, _, hDen, h1⟩, h2⟩ :=
      sep_iff.mp hm
    have hm' : (cell64 (p + 80#64) (if isVieta then 1#64 else 0#64) ⋆
        cell64 (p + 88#64) hScale ⋆
        (cell64 p 2#64 ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 es.length) ⋆
         cell64 (p + 16#64) extPtr ⋆ array64 extPtr (es.map (BitVec.ofNat 64)) ⋆
         FmpqPolyEmptySlot (p + 24#64) ⋆ cell64 (p + 56#64) idealPtr ⋆
         cell64 (p + 64#64) (BitVec.ofNat 64 ideal.length) ⋆
         cell64 (p + 72#64) (BitVec.ofNat 64 idealCap) ⋆
         FmpzMpolyArrayAt st idealPtr ideal ⋆
         region (idealPtr + BitVec.ofNat 64 (40 * ideal.length))
           (40 * (idealCap - ideal.length)) ⋆ F)) (m1.union m2) := by
      have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩; framecalc using h0
    cases isVieta with
    | false =>
      dsimp only [caFieldVietaFlag] at *
      simp only [Bool.false_eq_true, ↓reduceIte] at hm'
      exact ⟨loadVal_cell64 (by framecalc using hm'), fun _ _ _ _ h => by cases h⟩
    | true =>
      dsimp only [caFieldVietaFlag] at *
      simp only [↓reduceIte] at hm'
      refine ⟨loadVal_cell64 (by framecalc using hm'), fun _ _ _ _ h => ?_⟩
      cases h
      exact ⟨hScale, loadVal_cell64 (by framecalc using hm'), hDen⟩

theorem caExtArrayAt_getElem_encReads {st : PoolState} {p : BitVec 64}
    {es : List CaExtEntry} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaExtArrayAt st p es ⋆ F) m) (i : Nat) (hi : i < es.length) :
    AcbReads st m (p + BitVec.ofNat 64 (224 * i) + 136#64) (es[i]'hi).enc := by
  obtain ⟨_, hsp, _, _⟩ := caExtArrayAt_split_idx hi hm
  obtain ⟨mE, mR, rfl, hd, ⟨hash, aux, hE⟩, _⟩ := sep_iff.mp
    (by framecalc using hsp : (CaExtFullAt st (p + BitVec.ofNat 64 (224 * i)) (es[i]'hi) ⋆ _) m)
  have hAcb : AcbReads st mE (p + BitVec.ofNat 64 (224 * i) + 136#64) (es[i]'hi).enc :=
    acbAt_to_acbReads (by framecalc using hE :
      (AcbAt st (p + BitVec.ofNat 64 (224 * i) + 136#64) (es[i]'hi).enc ⋆ _) mE)
  exact AcbReads.mono_mem (memSub_union_left hd) hAcb

private noncomputable def caFieldEnvVal (f : CaFieldEntry) (z : CComplex) : CComplex :=
  match f with
  | .mpoly _ _ true s _ => CComplex.cMul (CReal.ofRat (s : Rat), 0) z
  | _ => z

private theorem caField_vieta_of_flag_ne {f : CaFieldEntry} (h : caFieldVietaFlag f ≠ 0#64) :
    ∃ es ideal s vp, f = .mpoly es ideal true s vp := by
  cases f with
  | qq | nf _ _ => exact absurd rfl h
  | mpoly es ideal iv s vp =>
    cases iv with
    | false => exact absurd rfl h
    | true => exact ⟨es, ideal, s, vp, rfl⟩

private theorem caFieldEntry_env_eq {exts : List CaExtEntry} {f : CaFieldEntry}
    (hf : f.Wf exts) {v : Nat} (hv : v < f.extIdxs.length) :
    ∃ (e : CaExtEntry) (_he : exts[f.extIdxs[v]'hv]? = some e),
      (f.toRef exts).env v = caFieldEnvVal f e.kind.denote := by
  cases f with
  | qq => simp [CaFieldEntry.extIdxs] at hv
  | nf eidx nfMod =>
    obtain ⟨_, P, z, ent, hent, _, _, _⟩ := hf
    have hv0 : v = 0 := by simp [CaFieldEntry.extIdxs] at hv; omega
    subst hv0
    refine ⟨ent, hent, ?_⟩
    simp [CaFieldEntry.toRef, CaFieldRef.env, caFieldEnvVal, hent]
  | mpoly es ideal isVieta s vp =>
    obtain ⟨_, hlt, _, _, _, _, _, _⟩ := hf
    have hv' : v < es.length := hv
    have heLt : es[v]'hv' < exts.length := hlt _ (List.getElem_mem hv')
    refine ⟨exts[es[v]'hv']'heLt, List.getElem?_eq_getElem heLt, ?_⟩
    cases isVieta with
    | false =>
      simp only [CaFieldEntry.toRef, CaFieldRef.env, caFieldEnvVal, Bool.false_eq_true, ↓reduceIte,
        List.getElem?_map, List.getElem?_eq_getElem hv', Option.map_some,
        List.getElem?_eq_getElem heLt]
    | true =>
      simp only [CaFieldEntry.toRef, CaFieldRef.env, caFieldEnvVal, ↓reduceIte,
        List.getElem?_map, List.getElem?_eq_getElem hv', Option.map_some,
        List.getElem?_eq_getElem heLt, CaExtKind.denote]

theorem caCtxFullAt_release_region {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {k : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hk : k ≤ ar.cap - ar.top) (hk8 : k % 8 = 0)
    (hm : (CaCtxFullAt L ctxPtr st (ar.clearRetired.bump k) cs ⋆
           region (ar.bufPtr + BitVec.ofNat 64 ar.top) k ⋆ MemDom ar.retired ⋆ R) m) :
    storeOk m i64 (L.arenaPtr + 8#64) ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ R)
      (storeMem m i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena
    (by framecalc using hm : (CaCtxFullAt L ctxPtr st (ar.clearRetired.bump k) cs ⋆ _) m)
  obtain ⟨hok, hm1⟩ := arena_release_region har hk hk8
    (by framecalc using hSpA : (FlintArenaAt L.arenaPtr (ar.clearRetired.bump k) ⋆
      region (ar.bufPtr + BitVec.ofNat 64 ar.top) k ⋆ MemDom ar.retired ⋆ (FA ⋆ R)) m)
  exact ⟨hok, hReA ar R _ (by framecalc using hm1)⟩

private theorem caCtxFullAt_load_field_vieta {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi : Nat} {f : CaFieldEntry}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hfi : cs.fields[fi]? = some f)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 80#64) =
      some (caFieldVietaFlag f) ∧
    (∀ es ideal s vp, f = .mpoly es ideal true s vp →
      ∃ hScale : BitVec 64,
        loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 88#64) = some hScale ∧
        BigInt.Denotes st hScale s) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  have hlt : fi < cs.fields.length := by
    cases h : decide (fi < cs.fields.length)
    · rw [List.getElem?_eq_none (by simp at h; omega)] at hfi; cases hfi
    · simpa using h
  have hfeq : cs.fields[fi]'hlt = f :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hfi)
  obtain ⟨_, hsp, _, _⟩ := caFieldArrayAt_split_idx hlt
    (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  rw [hfeq] at hsp
  exact caFieldFullAt_load_vieta (by framecalc using hsp)

theorem caCtxFullAt_load_field_extIdx {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi : Nat} {f : CaFieldEntry}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hfi : cs.fields[fi]? = some f)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ extPtr : BitVec 64,
      loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 16#64) = some extPtr ∧
      f.extIdxs.length ≤ 2 ^ 61 ∧
      ∀ (k : Nat) (hk : k < f.extIdxs.length),
        loadVal m i64 (extPtr + BitVec.ofNat 64 k * 8#64) =
          some (BitVec.ofNat 64 (f.extIdxs[k]'hk)) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  have hlt : fi < cs.fields.length := by
    cases h : decide (fi < cs.fields.length)
    · rw [List.getElem?_eq_none (by simp at h; omega)] at hfi; cases hfi
    · simpa using h
  have hfeq : cs.fields[fi]'hlt = f :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hfi)
  obtain ⟨_, hsp, _, _⟩ := caFieldArrayAt_split_idx hlt
    (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  rw [hfeq] at hsp
  exact caFieldFullAt_load_extIdx (m := m) (by framecalc using hsp)

private theorem caCtxFullAt_ext_encReads {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < cs.exts.length)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    AcbReads st m (L.extsPtr + BitVec.ofNat 64 (224 * i) + 136#64) (cs.exts[i]'hi).enc := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  exact caExtArrayAt_getElem_encReads (by framecalc using hu) i hi

theorem caArgArrayAt_readable_to_reads {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {xPtr : BitVec 64} {x : CaElemRef} {G R0 : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆ G ⋆ CaReadPre L st cs xPtr x R0) m) :
    CaReads st m xPtr x := by
  have hsp : ((CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆ G) ⋆
      CaReadPre L st cs xPtr x R0) m := by framecalc using hm
  obtain ⟨m1, mR, rfl, hd1, h1, hRead, _⟩ := sep_iff.mp hsp
  rcases hRead with hr | ⟨aidx, hlt, hp, ha⟩ |
    ⟨fi, aidx, Nx, Dx, P, hlt, ha, _hP, rfl, h0, h8, hq, hcan, hden, hnum⟩
  · exact CaReads.mono_mem memSub_union_right hr
  · have harg := caArgArrayAt_getElem_reads (i := aidx) hlt h1
    have hxeq : cs.args[aidx]'hlt = x :=
      Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans ha)
    rw [hp, ← hxeq]
    exact CaReads.mono_mem (memSub_union_left hd1) harg
  · obtain ⟨hsubA, _⟩ := caArgArrayAt_extract_snap (i := aidx) hlt h1
    have hdAR : (cs.argSnap aidx).inter mR = ∅ := by
      rw [inter_eq]; ext k; simp only [getElem?_inter]
      by_cases hmR : k ∈ mR
      · have hna : (cs.argSnap aidx)[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmA => by
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
            (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmA)
          have hc : m1[k]? = some v := hsubA k v hv
          exact (eq_empty_iff_forall_not_mem.mp hd1 k) (by
            rw [inter_eq, mem_inter_iff]
            exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hc]; rfl), hmR⟩)
        simp only [hmR, ↓reduceIte, hna, getElem?_empty]
      · simp only [hmR, ↓reduceIte, getElem?_empty]
    have hsubAR : memSub ((cs.argSnap aidx).union mR) (m1.union mR) := by
      intro k v hk; simp only [union_eq, getElem?_union] at hk ⊢
      cases hr : mR[k]? with
      | some w => rw [hr] at hk; exact hk
      | none => rw [hr] at hk; dsimp only [Option.or] at hk ⊢; exact hsubA k v hk
    have ha104 : xPtr + 64#64 + 40#64 = xPtr + 104#64 := by rw [BitVec.add_assoc]; rfl
    obtain ⟨qn, qd, hqn, hqd⟩ := hq
    exact ⟨loadVal_of_memSub memSub_union_right h0, loadVal_of_memSub memSub_union_right h8,
      ⟨qn, qd, loadVal_of_memSub memSub_union_right hqn, loadVal_of_memSub memSub_union_right hqd⟩,
      hcan, FmpzMpolyReads.mono_mem hsubAR (hnum hdAR),
      by rw [ha104]; exact FmpzMpolyReads.mono_mem memSub_union_right hden⟩

theorem caCtxFullAt_split_arb_ext {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st ⋆ F st ⋆ R) m ∧
      (∀ (st1 st2 : PoolState) (m0 : Mem 64), st1.Extends st2 → F st1 m0 → F st2 m0) ∧
      (∀ (st' : PoolState) (i : Nat) (hi : i < cs.exts.length) (G : Mem 64 → Prop) (m0 : Mem 64),
        (F st' ⋆ G) m0 →
        AcbReads st' m0 (L.extsPtr + BitVec.ofNat 64 (224 * i) + 136#64) (cs.exts[i]'hi).enc) ∧
      (∀ (st' : PoolState) (xPtr : BitVec 64) (x : CaElemRef) (G R0 : Mem 64 → Prop) (m0 : Mem 64),
        (F st' ⋆ G ⋆ CaReadPre L st' cs xPtr x R0) m0 → CaReads st' m0 xPtr x) ∧
      ∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆ F st' ⋆ R') m' →
        (CaCtxFullAt L ctxPtr st' ar cs ⋆ R') m' := by
  obtain ⟨hwf, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨h1, h2, h3, hQ⟩ := caQqbarCtxPtrs_unpack
    (by framecalc using hu :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆ _)
        m)
  let F : PoolState → Mem 64 → Prop := fun s =>
    cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
    FlintArenaAt L.arenaPtr ar ⋆
    cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
    cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
    cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
    cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
    cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
    cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
    cell64 (ctxPtr + 112#64) cs.trigForm ⋆
    CaExtArrayAt s L.extsPtr cs.exts ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆
    CaFieldArrayAt s L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)) ⋆
    CaArgArrayAt s L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
      (144 * (L.argCap - cs.args.length))
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · have hsp : ((cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
        cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
        BiPool.At L.poolPtr st ⋆ region L.scrPtr L.scrCap) ⋆ (F st ⋆ R)) m := by
      dsimp only [F]; framecalc using hQ
    obtain ⟨mA, mB, rfl, hd, hA, hB⟩ := sep_iff.mp hsp
    have hArb : CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st mA := ⟨h1, h2, h3, hA⟩
    have hAll := sep_iff.mpr ⟨mA, mB, rfl, hd, hArb, hB⟩
    framecalc using hAll
  · intro st1 st2 m0 hExt hF
    dsimp only [F] at hF ⊢
    have a1 := sep_mono (P := CaExtArrayAt st1 L.extsPtr cs.exts)
      (P' := CaExtArrayAt st2 L.extsPtr cs.exts) (fun _ h => CaExtArrayAt.mono hExt h)
      (by framecalc using hF : (CaExtArrayAt st1 L.extsPtr cs.exts ⋆ _) m0)
    have a2 := sep_mono (P := CaFieldArrayAt st1 L.fieldsPtr cs.fields)
      (P' := CaFieldArrayAt st2 L.fieldsPtr cs.fields) (fun _ h => CaFieldArrayAt.mono hExt h)
      (by framecalc using a1 : (CaFieldArrayAt st1 L.fieldsPtr cs.fields ⋆ _) m0)
    have a3 := sep_mono (P := CaArgArrayAt st1 L.argsPtr cs.args cs.argSnap 0)
      (P' := CaArgArrayAt st2 L.argsPtr cs.args cs.argSnap 0)
      (fun _ h => CaArgArrayAt.mono hExt h)
      (by framecalc using a2 : (CaArgArrayAt st1 L.argsPtr cs.args cs.argSnap 0 ⋆ _) m0)
    framecalc using a3
  · intro st' i hi G m0 hFG
    dsimp only [F] at hFG
    exact caExtArrayAt_getElem_encReads (by framecalc using hFG) i hi
  · intro st' xPtr x G R0 m0 hFG
    dsimp only [F] at hFG
    exact caArgArrayAt_readable_to_reads (by framecalc using hFG)
  · intro st' R' m' hm'
    have hsp : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆ (F st' ⋆ R')) m' := by
      framecalc using hm'
    obtain ⟨mA, mB, rfl, hd, ⟨_, _, _, hA⟩, hB⟩ := sep_iff.mp hsp
    have h0 : ((cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
        cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
        BiPool.At L.poolPtr st' ⋆ region L.scrPtr L.scrCap) ⋆ (F st' ⋆ R')) (mA.union mB) :=
      sep_iff.mpr ⟨mA, mB, rfl, hd, hA, hB⟩
    dsimp only [F] at h0
    have hq := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
      (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap)
      (st := st') (ar := ar) (m := mA.union mB) h1 h2 h3 (by framecalc using h0)
    exact caCtxFullAt_pack hwf (by framecalc using hq)

private def CaEvalMpolyFrame (L : CaCtxLayout) (st : PoolState) (cs : CaCtxState)
    (pPtr : BitVec 64) (P : FmpzMpoly) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  fun mR => (FmpzMpolyReads st mR pPtr P ∨
    ∃ xPtr fi' Nx Dx, CaReadable L st cs mR xPtr (.mpolyQ fi' Nx Dx) ∧
      ((pPtr = xPtr + 64#64 ∧ P = Nx) ∨ (pPtr = xPtr + 104#64 ∧ P = Dx))) ∧ R mR

private theorem caEvalMpolyFrame_to_reads {L : CaCtxLayout} {ctxPtr pPtr : BitVec 64}
    {st st' : PoolState} {ar : ArenaState} {cs : CaCtxState} {P : FmpzMpoly}
    {F R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (CaCtxFullAt L ctxPtr st' ar cs ⋆ F ⋆ CaEvalMpolyFrame L st cs pPtr P R) m) :
    FmpzMpolyReads st' m pPtr P := by
  have hsp : (CaCtxFullAt L ctxPtr st' ar cs ⋆ (F ⋆ CaEvalMpolyFrame L st cs pPtr P R)) m := by
    framecalc using hm
  obtain ⟨mCtx, mRest, rfl, hdC, hCtx, hRest⟩ := sep_iff.mp hsp
  obtain ⟨mF, m2, rfl, hdF, hF, hPR | ⟨xPtr, fi', Nx, Dx, hRd, hCase⟩, _⟩ := sep_iff.mp hRest
  · exact FmpzMpolyReads.mono hExt
      (FmpzMpolyReads.mono_mem (memSub_trans memSub_union_right memSub_union_right) hPR)
  · have hRd' : CaReadable L st' cs (mF.union m2) xPtr (.mpolyQ fi' Nx Dx) :=
      CaReadable.mono_mem memSub_union_right (CaReadable.mono hExt (CaCtxState.Extends.refl cs) hRd)
    have hCaR : CaReads st' (mCtx.union (mF.union m2)) xPtr (.mpolyQ fi' Nx Dx) :=
      caReadable_to_caReads_full (L := L) (ctxPtr := ctxPtr) (ar := ar) (R := fun _ => True)
        (sep_iff.mpr ⟨mCtx, mF.union m2, rfl, hdC, hCtx, ⟨hRd', trivial⟩⟩)
    rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hCaR.2.2.2.2.1
    · have hden := hCaR.2.2.2.2.2
      rw [show xPtr + 64#64 + 40#64 = xPtr + 104#64 by rw [BitVec.add_assoc]; rfl] at hden
      exact hden

private def ScaleAt (st : PoolState) (f : CaFieldEntry) (p : BitVec 64) : Mem 64 → Prop :=
  match f with
  | .mpoly _ _ true s _ => ArbAt st p (.ball (RatBall.point (s : Rat)))
  | _ => ArbSlot p

private theorem ScaleAt.mono {st st' : PoolState} {f : CaFieldEntry} {p : BitVec 64} {m : Mem 64}
    (hExt : st.Extends st') (hm : ScaleAt st f p m) : ScaleAt st' f p m := by
  cases f with
  | qq | nf _ _ => exact hm
  | mpoly _ _ iv _ _ =>
    cases iv with
    | false => exact hm
    | true => dsimp only [ScaleAt] at hm ⊢; exact ArbAt.mono hExt hm

private theorem ScaleAt.toSlot {st : PoolState} {f : CaFieldEntry} {p : BitVec 64} {m : Mem 64}
    (hm : ScaleAt st f p m) : ArbSlot p m := by
  cases f with
  | qq | nf _ _ => exact hm
  | mpoly _ _ iv _ _ =>
    cases iv with
    | false => exact hm
    | true => dsimp only [ScaleAt] at hm; exact arbAt_to_arbSlot hm

private theorem array64_loadVal_idx' : ∀ (ws : List (BitVec 64)) (p : BitVec 64)
    (F : Mem 64 → Prop) (m : Mem 64), (array64 p ws ⋆ F) m →
    ∀ (i : Nat) (hi : i < ws.length), loadVal m i64 (p + BitVec.ofNat 64 (8 * i)) = some (ws[i]'hi)
  | [], _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | w :: ws, p, F, m, hm, 0, _ => by
    dsimp only [array64, array] at hm
    simpa using loadVal_cell64 (by framecalc using hm : (cell64 p w ⋆ _) m)
  | w :: ws, p, F, m, hm, i + 1, hi => by
    dsimp only [array64, array] at hm
    have hrec := array64_loadVal_idx' ws (p + 8#64) (cell64 p w ⋆ F) m
      (by framecalc using hm) i (Nat.lt_of_succ_lt_succ hi)
    have haddr : p + 8#64 + BitVec.ofNat 64 (8 * i) = p + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    simpa [haddr] using hrec

private theorem fmpzMpolyReads_unpack {st : PoolState} {m : Mem 64} {p : BitVec 64}
    {P : FmpzMpoly} (h : FmpzMpolyReads st m p P) :
    ∃ (cPtr ePtr : BitVec 64) (hs : List (BitVec 64)),
      mpolyIsCanonical P ∧ mpolyExpsU32 P.terms ∧ hs.length = P.terms.length ∧
      P.terms.length < 2 ^ 56 ∧ BigIntListDenotes st hs (P.terms.map fun t => t.coeff) ∧
      loadVal m i64 p = some cPtr ∧
      loadVal m i64 (p + 8#64) = some ePtr ∧
      loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) ∧
      loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 P.nvars) ∧
      (∀ (i : Nat) (hi : i < hs.length),
        loadVal m i64 (cPtr + BitVec.ofNat 64 (8 * i)) = some (hs[i]'hi)) ∧
      (∀ (i : Nat) (hi : i < P.terms.length) (v : Nat) (_hv : v < P.nvars)
          (hve : v < (P.terms[i]'hi).exp.length),
        loadVal m i32 (ePtr + BitVec.ofNat 64 (4 * (i * P.nvars + v))) =
          some (BitVec.ofNat 32 ((P.terms[i]'hi).exp[v]'hve))) := by
  obtain
    ⟨mSub, hsub, cPtr, ePtr, hs, cTail, eTail, hCan, hU32, hLen, hAllocLt, _heTail, hDen, hMem⟩ := h
  have hExpLen : ∀ t ∈ P.terms, t.exp.length = P.nvars := fun t ht => (hCan.1 t ht).2
  refine ⟨cPtr, ePtr, hs, hCan, hU32, hLen, by omega, hDen,
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hMem)),
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hMem)),
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hMem)),
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hMem)),
    fun i hi => ?_, fun i hi v hv hve => ?_⟩
  · have harr : (array64 cPtr (hs ++ cTail) ⋆
        (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
         cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
         cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
         cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
         array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail))) mSub := by framecalc using hMem
    have hld := array64_loadVal_idx' (hs ++ cTail) cPtr _ mSub harr i (by simp; omega)
    rw [List.getElem_append_left hi] at hld
    exact loadVal_of_memSub hsub hld
  · have harr : (array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆
        (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
         cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
         cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
         cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
         array64 cPtr (hs ++ cTail))) mSub := by framecalc using hMem
    have hidx : i * P.nvars + v < (mpolyEncodeExps P.terms).length := by
      rw [mpolyEncodeExps_length_of_wf P.terms hExpLen]
      calc i * P.nvars + v < i * P.nvars + P.nvars := Nat.add_lt_add_left hv _
        _ = (i + 1) * P.nvars := by rw [Nat.succ_mul]
        _ ≤ P.terms.length * P.nvars := Nat.mul_le_mul_right P.nvars hi
    have hld := array32_loadVal_idx (mpolyEncodeExps P.terms ++ eTail) ePtr _ mSub harr
      (i * P.nvars + v) (by simp; omega)
    rw [List.getElem_append_left hidx, mpolyEncodeExps_getElem P.terms hExpLen i hi v hv] at hld
    exact loadVal_of_memSub hsub hld

private theorem bigIntListDenotes_getElem' {st : PoolState} :
    ∀ {hs : List (BitVec 64)} {zs : List Int} (_ : BigIntListDenotes st hs zs)
      (i : Nat) (hi : i < hs.length) (hz : i < zs.length),
      BigInt.Denotes st (hs[i]'hi) (zs[i]'hz)
  | [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], h, _, _, _ => False.elim h
  | _ :: _, _ :: _, ⟨hd, _⟩, 0, _, _ => hd
  | _ :: _, _ :: _, ⟨_, tl⟩, i + 1, hi, hz =>
    bigIntListDenotes_getElem' tl i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hz)

private theorem release_360 {L : CaCtxLayout} {ctx : BitVec 64} {st' : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {acc term vp gball scale : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hCap : 360 ≤ ar.cap - ar.top)
    (hAcc : acc = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hTerm : term = acc + 80#64) (hVp : vp = term + 80#64)
    (hGball : gball = vp + 80#64) (hScale : scale = gball + 80#64)
    (hm : (CaCtxFullAt L ctx st' (ar.clearRetired.bump 360) cs ⋆
           AcbSlot acc ⋆ AcbSlot term ⋆ AcbSlot vp ⋆ AcbSlot gball ⋆ ArbSlot scale ⋆
           MemDom ar.retired ⋆ F) m) :
    storeOk m i64 (L.arenaPtr + 8#64) ∧
    (CaCtxFullAt L ctx st' ar cs ⋆ F)
      (storeMem m i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have a1 := sep_mono (P := AcbSlot acc) (P' := region acc 80) (fun _ h => acbSlot_to_region80C h)
    (by framecalc using hm : (AcbSlot acc ⋆ _) m)
  have a2 := sep_mono (P := AcbSlot term) (P' := region term 80) (fun _ h => acbSlot_to_region80C h)
    (by framecalc using a1 : (AcbSlot term ⋆ _) m)
  have a3 := sep_mono (P := AcbSlot vp) (P' := region vp 80) (fun _ h => acbSlot_to_region80C h)
    (by framecalc using a2 : (AcbSlot vp ⋆ _) m)
  have a4 :=
    sep_mono (P := AcbSlot gball) (P' := region gball 80) (fun _ h => acbSlot_to_region80C h)
    (by framecalc using a3 : (AcbSlot gball ⋆ _) m)
  have a5 :=
    sep_mono (P := ArbSlot scale) (P' := region scale 40) (fun _ h => arbSlot_to_region40C h)
    (by framecalc using a4 : (ArbSlot scale ⋆ _) m)
  rw [hScale, hGball, hVp, hTerm] at a5
  have m1 := sep_mono (P := region acc 80 ⋆ region (acc + 80#64) 80) (P' := region acc 160)
    (fun _ h => region_merge (a := acc) (n1 := 80) (n2 := 80) (by omega) h)
    (by framecalc using a5 : ((region acc 80 ⋆ region (acc + 80#64) 80) ⋆ _) m)
  have m2 := sep_mono (P := region acc 160 ⋆ region (acc + 160#64) 80) (P' := region acc 240)
    (fun _ h => region_merge (a := acc) (n1 := 160) (n2 := 80) (by omega) h)
    (by rw [show acc + 80#64 + 80#64 = acc + 160#64 by rw [BitVec.add_assoc]; rfl] at m1
        framecalc using m1 : ((region acc 160 ⋆ region (acc + 160#64) 80) ⋆ _) m)
  have m3 := sep_mono (P := region acc 240 ⋆ region (acc + 240#64) 80) (P' := region acc 320)
    (fun _ h => region_merge (a := acc) (n1 := 240) (n2 := 80) (by omega) h)
    (by rw [show acc + 160#64 + 80#64 = acc + 240#64 by rw [BitVec.add_assoc]; rfl] at m2
        framecalc using m2 : ((region acc 240 ⋆ region (acc + 240#64) 80) ⋆ _) m)
  have m4 := sep_mono (P := region acc 320 ⋆ region (acc + 320#64) 40) (P' := region acc 360)
    (fun _ h => region_merge (a := acc) (n1 := 320) (n2 := 40) (by omega) h)
    (by rw [show acc + 240#64 + 80#64 = acc + 320#64 by rw [BitVec.add_assoc]; rfl] at m3
        framecalc using m3 : ((region acc 320 ⋆ region (acc + 320#64) 40) ⋆ _) m)
  exact caCtxFullAt_release_region har hCap rfl (by rw [← hAcc]; framecalc using m4)

theorem acbSlot_ne_acbAt_ext {st : PoolState} {p q : BitVec 64} {v : AcbVal}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (AcbSlot p ⋆ AcbAt st q v ⋆ F) m) : p ≠ q := by
  intro heq; subst heq
  have hsp : (AcbSlot p ⋆ (AcbAt st p v ⋆ F)) m := by framecalc using hm
  obtain ⟨m1, m2, rfl, hd, hA, hB⟩ := sep_iff.mp hsp
  obtain ⟨mAcb, _, rfl, hdB, hAcb, _⟩ := sep_iff.mp hB
  obtain ⟨mArb, _, hSubEq, _, ⟨mv, rv, _, hAM⟩, _⟩ := sep_iff.mp hAcb
  obtain ⟨mArf, _, hArbEq, _, ⟨mant, _, _, _, hC⟩, _⟩ := sep_iff.mp hAM
  obtain ⟨mCell, _, hArfEq, _, hCell, _⟩ := sep_iff.mp
    (by framecalc using hC : (cell64 p mant ⋆ _) mArf)
  obtain ⟨mAS1, _, hAEq, _, hAS1, _⟩ := sep_iff.mp hA
  obtain ⟨mASf, _, hAS1Eq, _, ⟨w, _, _, hSC⟩, _⟩ := sep_iff.mp hAS1
  obtain ⟨mSCell, _, hASfEq, _, hSCell, _⟩ := sep_iff.mp
    (by framecalc using hSC : (cell64 p w ⋆ _) mASf)
  have hp1 : p ∈ mSCell := by
    rw [← hSCell, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hp2 : p ∈ mCell := by
    rw [← hCell, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hmemA : p ∈ m1 := by
    rw [← hAEq, ← hAS1Eq, ← hASfEq]; simp only [union_eq, mem_union_iff]
    exact Or.inl (Or.inl (Or.inl hp1))
  have hmemAcb : p ∈ mAcb := by
    rw [← hSubEq, ← hArbEq, ← hArfEq]; simp only [union_eq, mem_union_iff]
    exact Or.inl (Or.inl (Or.inl hp2))
  exact (eq_empty_iff_forall_not_mem.mp hd p)
    (by rw [inter_eq, mem_inter_iff]; exact
      ⟨hmemA, by simp only [union_eq, mem_union_iff]; exact Or.inl hmemAcb⟩)



private theorem ca_eval_mpoly_split_360 {L : CaCtxLayout}
  {ctx acc term vp gball scale res pPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {P : FmpzMpoly}
    {FA R : Mem 64 → Prop} {m5 : Mem 64}
    (hAccPtr' : acc = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hTerm' : term = acc + 80#64) (hVp' : vp = term + 80#64)
    (hGball' : gball = vp + 80#64) (hScale' : scale = gball + 80#64)
    (hReA : ∀ ar' F m',
      (FlintArenaAt L.arenaPtr ar' ⋆ FA ⋆ F) m' → (CaCtxFullAt L ctx st ar' cs ⋆ F) m')
    (hm5 : (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 360) ⋆
      region (ar.bufPtr + BitVec.ofNat 64 ar.top) 360 ⋆ MemDom ar.retired ⋆
      (FA ⋆ AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R)) m5) :
    (CaCtxFullAt L ctx st (ar.clearRetired.bump 360) cs ⋆
      AcbSlot acc ⋆ AcbSlot term ⋆ AcbSlot vp ⋆ AcbSlot gball ⋆ ArbSlot scale ⋆
      MemDom ar.retired ⋆ AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R) m5 := by
  have hmCtx := hReA (ar.clearRetired.bump 360)
    (region (ar.bufPtr + BitVec.ofNat 64 ar.top) 360 ⋆ MemDom ar.retired ⋆
     AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R) m5 (by framecalc using hm5)
  have s0 : (region acc 360 ⋆ (CaCtxFullAt L ctx st (ar.clearRetired.bump 360) cs ⋆
      MemDom ar.retired ⋆ AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R)) m5 := by
    rw [hAccPtr']; framecalc using hmCtx
  have s1 := region_split_left (a := acc) (n1 := 80) (n2 := 280) (by omega) s0
  rw [← hTerm'] at s1
  have s2 := region_split_left (a := term) (n1 := 80) (n2 := 200) (by omega)
    (by framecalc using s1 : (region term 280 ⋆ _) m5)
  rw [← hVp'] at s2
  have s3 := region_split_left (a := vp) (n1 := 80) (n2 := 120) (by omega)
    (by framecalc using s2 : (region vp 200 ⋆ _) m5)
  rw [← hGball'] at s3
  have s4 := region_split_left (a := gball) (n1 := 80) (n2 := 40) (by omega)
    (by framecalc using s3 : (region gball 120 ⋆ _) m5)
  rw [← hScale'] at s4
  have c1 := sep_mono (P := region acc 80) (P' := AcbSlot acc) (fun _ h => region80_to_acbSlotC h)
    (by framecalc using s4 : (region acc 80 ⋆ _) m5)
  have c2 := sep_mono (P := region term 80) (P' := AcbSlot term) (fun _ h => region80_to_acbSlotC h)
    (by framecalc using c1 : (region term 80 ⋆ _) m5)
  have c3 := sep_mono (P := region vp 80) (P' := AcbSlot vp) (fun _ h => region80_to_acbSlotC h)
    (by framecalc using c2 : (region vp 80 ⋆ _) m5)
  have c4 :=
    sep_mono (P := region gball 80) (P' := AcbSlot gball) (fun _ h => region80_to_acbSlotC h)
    (by framecalc using c3 : (region gball 80 ⋆ _) m5)
  have c5 :=
    sep_mono (P := region scale 40) (P' := ArbSlot scale) (fun _ h => region40_to_arbSlotC h)
    (by framecalc using c4 : (region scale 40 ⋆ _) m5)
  framecalc using c5

private theorem ca_eval_mpoly_release_oom {L : CaCtxLayout}
    {ctx acc term vp gball scale res pPtr : BitVec 64}
    {st st' : PoolState} {ar : ArenaState} {cs : CaCtxState} {P : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hk : 360 ≤ ar.cap - ar.top)
    (hAccPtr' : acc = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hTerm' : term = acc + 80#64) (hVp' : vp = term + 80#64)
    (hGball' : gball = vp + 80#64) (hScale' : scale = gball + 80#64)
    (hm : (CaCtxFullAt L ctx st' (ar.clearRetired.bump 360) cs ⋆
      AcbSlot acc ⋆ AcbSlot term ⋆ AcbSlot vp ⋆ AcbSlot gball ⋆ ArbSlot scale ⋆
      MemDom ar.retired ⋆ AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R) m) :
    storeOk m i64 (L.arenaPtr + 8#64) ∧
    (CaCtxFullAt L ctx st' ar cs ⋆ AcbSlot res ⋆ R)
      (storeMem m i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  obtain ⟨hok, hmEnd⟩ := release_360 (m := m) har hk hAccPtr' hTerm' hVp' hGball' hScale'
    (by framecalc using hm)
  have hRR : (R ⋆ (CaCtxFullAt L ctx st' ar cs ⋆ AcbSlot res))
      (storeMem m i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
    sep_mono (P := CaEvalMpolyFrame L st cs pPtr P R) (P' := R) (fun _ h => h.2)
      (by framecalc using hmEnd)
  exact ⟨hok, by framecalc using hRR⟩

private theorem ca_eval_mpoly_pre_acb_read {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {P1 P2 : Mem 64 → Prop} {m : Mem 64}
    (hsp : (P1 ⋆ (AcbAt st p v ⋆ P2)) m) :
    (P1 ⋆ fun mR => AcbReads st mR p v ∧ (AcbAt st p v ⋆ P2) mR) m := by
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hsp
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ⟨acbAt_to_acbReads h2, h2⟩⟩

private theorem ca_eval_mpoly_repack_arb {L : CaCtxLayout} {ctx : BitVec 64}
    {st1 st2 : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {FArb : PoolState → Mem 64 → Prop} {F : Mem 64 → Prop} {m : Mem 64}
    (hExt : st1.Extends st2)
    (hMono : ∀ s1 s2 ml, s1.Extends s2 → FArb s1 ml → FArb s2 ml)
    (hRe : ∀ st' F' ml, (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆ FArb st' ⋆ F') ml →
      (CaCtxFullAt L ctx st' ar cs ⋆ F') ml)
    (hm : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st2 ⋆ FArb st1 ⋆ F) m) :
    (CaCtxFullAt L ctx st2 ar cs ⋆ F) m := by
  have hF2 := sep_mono (P := FArb st1) (P' := FArb st2)
    (fun _ h => hMono st1 st2 _ hExt h) (by framecalc using hm : (FArb st1 ⋆ _) m)
  exact hRe st2 F m (by framecalc using hF2)

private theorem ca_eval_mpoly_pre_ext_read {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {idx : Nat} {eEnt : CaExtEntry} {addr : BitVec 64} {FArb : PoolState → Mem 64 → Prop}
    {P1 P2 : Mem 64 → Prop} {m : Mem 64}
    (hIdxLt : idx < cs.exts.length) (hEntEq : cs.exts[idx]'hIdxLt = eEnt)
    (hAddr : addr = L.extsPtr + BitVec.ofNat 64 (224 * idx) + 136#64)
    (hExtArb : ∀ st' j (hj : j < cs.exts.length) F' ml, (FArb st' ⋆ F') ml →
      AcbReads st' ml (L.extsPtr + BitVec.ofNat 64 (224 * j) + 136#64) (cs.exts[j]'hj).enc)
    (hsp : (P1 ⋆ (FArb st ⋆ P2)) m) :
    (P1 ⋆ fun mR => AcbReads st mR addr eEnt.enc ∧ (FArb st ⋆ P2) mR) m := by
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hsp
  have hRawR : AcbReads st m2 addr eEnt.enc := by
    rw [hAddr, ← hEntEq]; exact hExtArb st idx hIdxLt P2 m2 h2
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ⟨hRawR, h2⟩⟩

private theorem ca_eval_mpoly_fail_3acb_scale {L : CaCtxLayout}
    {ctx acc term vp gball scale res pPtr : BitVec 64}
    {st st0 st1 : PoolState} {ar : ArenaState} {cs : CaCtxState} {f : CaFieldEntry}
    {P : FmpzMpoly} {v1 v2 : AcbVal} {p1 p2 p3 p4 : BitVec 64}
    {FArb : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hk : 360 ≤ ar.cap - ar.top)
    (hAccPtr' : acc = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hTerm' : term = acc + 80#64) (hVp' : vp = term + 80#64)
    (hGball' : gball = vp + 80#64) (hScale' : scale = gball + 80#64)
    (hExt : st0.Extends st1)
    (hMono : ∀ s1 s2 ml, s1.Extends s2 → FArb s1 ml → FArb s2 ml)
    (hRe : ∀ st' F' ml, (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆ FArb st' ⋆ F') ml →
      (CaCtxFullAt L ctx st' (ar.clearRetired.bump 360) cs ⋆ F') ml)
    (hPerm : ∀ m', (AcbSlot p1 ⋆ AcbSlot p2 ⋆ AcbSlot p3 ⋆ AcbSlot p4) m' →
      (AcbSlot acc ⋆ AcbSlot term ⋆ AcbSlot vp ⋆ AcbSlot gball) m')
    (hm : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆ FArb st0 ⋆
      AcbAt st0 p1 v1 ⋆ AcbAt st0 p2 v2 ⋆ AcbSlot p3 ⋆ AcbSlot p4 ⋆
      ScaleAt st0 f scale ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
      CaEvalMpolyFrame L st cs pPtr P R) m) :
    storeOk m i64 (L.arenaPtr + 8#64) ∧
    (CaCtxFullAt L ctx st1 ar cs ⋆ AcbSlot res ⋆ R)
      (storeMem m i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hmC :=
    ca_eval_mpoly_repack_arb (m := m) (FArb := FArb) hExt hMono hRe (by framecalc using hm)
  have h1 := sep_mono (P := AcbAt st0 p1 v1) (P' := AcbSlot p1) (fun _ h => acbAt_to_acbSlot h)
    (by framecalc using hmC : (AcbAt st0 p1 v1 ⋆ _) m)
  have h2 := sep_mono (P := AcbAt st0 p2 v2) (P' := AcbSlot p2) (fun _ h => acbAt_to_acbSlot h)
    (by framecalc using h1 : (AcbAt st0 p2 v2 ⋆ _) m)
  have h3 := sep_mono (P := ScaleAt st0 f scale) (P' := ArbSlot scale) (fun _ h => ScaleAt.toSlot h)
    (by framecalc using h2 : (ScaleAt st0 f scale ⋆ _) m)
  have h4 := sep_mono (P := AcbSlot p1 ⋆ AcbSlot p2 ⋆ AcbSlot p3 ⋆ AcbSlot p4)
    (P' := AcbSlot acc ⋆ AcbSlot term ⋆ AcbSlot vp ⋆ AcbSlot gball) hPerm
    (by framecalc using h3 : ((AcbSlot p1 ⋆ AcbSlot p2 ⋆ AcbSlot p3 ⋆ AcbSlot p4) ⋆ _) m)
  exact ca_eval_mpoly_release_oom har hk hAccPtr' hTerm' hVp' hGball' hScale'
    (by framecalc using h4)

private theorem ca_eval_mpoly_fail_vieta {L : CaCtxLayout}
    {ctx acc term vp gball scale res pPtr : BitVec 64}
    {st stv st0 st1 stSc : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {P : FmpzMpoly} {vterm vacc : AcbVal} {vsc : ArbVal}
    {FArb : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hk : 360 ≤ ar.cap - ar.top)
    (hAccPtr' : acc = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hTerm' : term = acc + 80#64) (hVp' : vp = term + 80#64)
    (hGball' : gball = vp + 80#64) (hScale' : scale = gball + 80#64)
    (hExt : st0.Extends st1)
    (hMono : ∀ s1 s2 ml, s1.Extends s2 → FArb s1 ml → FArb s2 ml)
    (hRe : ∀ st' F' ml, (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆ FArb st' ⋆ F') ml →
      (CaCtxFullAt L ctx st' (ar.clearRetired.bump 360) cs ⋆ F') ml)
    (hm : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆ FArb st0 ⋆
      AcbAt stv term vterm ⋆ AcbAt stv acc vacc ⋆ AcbSlot vp ⋆ AcbSlot gball ⋆
      ArbAt stSc scale vsc ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
      CaEvalMpolyFrame L st cs pPtr P R) m) :
    storeOk m i64 (L.arenaPtr + 8#64) ∧
    (CaCtxFullAt L ctx st1 ar cs ⋆ AcbSlot res ⋆ R)
      (storeMem m i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hmC :=
    ca_eval_mpoly_repack_arb (m := m) (FArb := FArb) hExt hMono hRe (by framecalc using hm)
  have h1 := sep_mono (P := AcbAt stv term vterm) (P' := AcbSlot term)
    (fun _ h => acbAt_to_acbSlot h) (by framecalc using hmC : (AcbAt stv term vterm ⋆ _) m)
  have h2 := sep_mono (P := AcbAt stv acc vacc) (P' := AcbSlot acc)
    (fun _ h => acbAt_to_acbSlot h) (by framecalc using h1 : (AcbAt stv acc vacc ⋆ _) m)
  have h3 := sep_mono (P := ArbAt stSc scale vsc) (P' := ArbSlot scale)
    (fun _ h => arbAt_to_arbSlot h) (by framecalc using h2 : (ArbAt stSc scale vsc ⋆ _) m)
  exact ca_eval_mpoly_release_oom har hk hAccPtr' hTerm' hVp' hGball' hScale'
    (by framecalc using h3)

private theorem ca_eval_mpoly_enter_frame {L : CaCtxLayout} {ctx res pPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {P : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R) m) :
    ∃ FA : Mem 64 → Prop,
      loadVal m i64 ctx = some L.polyPtr ∧
      loadVal m i64 (L.polyPtr + 8#64) = some L.arenaPtr ∧
      loadVal m i64 (L.arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) ∧
      (∀ ar' R' m', (FlintArenaAt L.arenaPtr ar' ⋆ FA ⋆ R') m' →
        (CaCtxFullAt L ctx st ar' cs ⋆ R') m') ∧
      (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 0) ⋆
        region (ar.bufPtr + BitVec.ofNat 64 ar.top) 0 ⋆ MemDom ar.retired ⋆
        (FA ⋆ AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R)) m := by
  have hldPoly := caCtxFullAt_load_poly (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  have hldArena :=
    caCtxFullAt_load_arena (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  have hldTop : loadVal m i64 (L.arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    unfold FlintArenaAt at hSpA; exact loadVal_cell64 (by framecalc using hSpA)
  have h1 := arena_enter_frame (by framecalc using hSpA : (FlintArenaAt L.arenaPtr ar ⋆ _) m)
  have hb0 : ar.clearRetired.bump 0 = ar.clearRetired := by
    simp [ArenaState.bump, ArenaState.clearRetired]
  exact ⟨FA, hldPoly, hldArena, hldTop, hReA, by rw [hb0, region_zero]; framecalc using h1⟩

private theorem ca_eval_mpoly_term_pack {L : CaCtxLayout}
    {ctx acc term vp gball scale res pPtr : BitVec 64}
    {st stl : PoolState} {ar : ArenaState} {cs : CaCtxState} {P : FmpzMpoly}
    {fi : Nat} {f : CaFieldEntry} {c : Int} {vacc : AcbVal} {R : Mem 64 → Prop} {mT2 : Mem 64}
    (hfi : cs.fields[fi]? = some f) (hNvars : P.nvars = f.extIdxs.length)
    (hmT2 : (ArbAt stl (term + 40#64) (.ball (RatBall.point 0)) ⋆
      ArbAt stl term (.ball (RatBall.point (c : Rat))) ⋆
      CaCtxFullAt L ctx stl (ar.clearRetired.bump 360) cs ⋆
      AcbAt stl acc vacc ⋆ AcbSlot vp ⋆ AcbSlot gball ⋆ ScaleAt stl f scale ⋆
      MemDom ar.retired ⋆ AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R) mT2) :
    P.nvars < 2 ^ 64 ∧ (BitVec.ofNat 64 P.nvars).toNat = P.nvars ∧
    (CaCtxFullAt L ctx stl (ar.clearRetired.bump 360) cs ⋆
      AcbAt stl term (.ball (RatBall.point (c : Rat)), .ball (RatBall.point 0)) ⋆
      AcbAt stl acc vacc ⋆ AcbSlot vp ⋆ AcbSlot gball ⋆ ScaleAt stl f scale ⋆
      MemDom ar.retired ⋆ AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R) mT2 := by
  have h := acbAt_packC (st := stl) (p := term) (vr := .ball (RatBall.point (c : Rat)))
    (vi := .ball (RatBall.point 0)) (m := mT2)
    (F := CaCtxFullAt L ctx stl (ar.clearRetired.bump 360) cs ⋆
      AcbAt stl acc vacc ⋆ AcbSlot vp ⋆ AcbSlot gball ⋆ ScaleAt stl f scale ⋆
      MemDom ar.retired ⋆ AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R)
    (by framecalc using hmT2)
  obtain ⟨_, hlt61, _⟩ := caCtxFullAt_load_field_extIdx (m := mT2) hfi (by framecalc using h)
  have hNvLt64 : P.nvars < 2 ^ 64 := by omega
  exact ⟨hNvLt64, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNvLt64], by framecalc using h⟩

private theorem ca_eval_mpoly_load_exp {L : CaCtxLayout} {ctx pPtr iv vv : BitVec 64}
    {st stv : PoolState} {ar : ArenaState} {cs : CaCtxState} {P : FmpzMpoly}
    {F R : Mem 64 → Prop} {mv : Mem 64}
    (hCan0 : mpolyIsCanonical P) (hU320 : mpolyExpsU32 P.terms)
    (hStep0V : st.Extends stv) (hivLt : iv.toNat < P.terms.length) (hvvLt : vv.toNat < P.nvars)
    (hNvLt64 : P.nvars < 2 ^ 64)
    (hmv : (CaCtxFullAt L ctx stv ar cs ⋆ CaEvalMpolyFrame L st cs pPtr P R ⋆ F) mv) :
    ∃ (ePtrV : BitVec 64) (hexpLen : (P.terms[iv.toNat]'hivLt).exp.length = P.nvars),
      (P.terms[iv.toNat]'hivLt).exp[vv.toNat]'(by omega) < 2 ^ 32 ∧
      (vv + 1#64).toNat = vv.toNat + 1 ∧
      loadVal mv i64 (pPtr + 8#64) = some ePtrV ∧
      loadVal mv i32 (ePtrV + (iv * BitVec.ofNat 64 P.nvars + vv) * 4#64) =
        some (BitVec.ofNat 32 ((P.terms[iv.toNat]'hivLt).exp[vv.toNat]'(by omega))) := by
  have hPRV := caEvalMpolyFrame_to_reads (m := mv) hStep0V (by framecalc using hmv)
  obtain ⟨_, ePtrV, _, _, _, _, _, _, _, hldEV, _, _, _, hldExpV⟩ := fmpzMpolyReads_unpack hPRV
  have hexpLen : (P.terms[iv.toNat]'hivLt).exp.length = P.nvars :=
    (hCan0.1 _ (List.getElem_mem hivLt)).2
  have hexpNat : (P.terms[iv.toNat]'hivLt).exp[vv.toNat]'(by omega) < 2 ^ 32 :=
    mpolyExpsU32_getElem hU320 hivLt (by omega)
  have hldExp : loadVal mv i32 (ePtrV + (iv * BitVec.ofNat 64 P.nvars + vv) * 4#64) =
      some (BitVec.ofNat 32 ((P.terms[iv.toNat]'hivLt).exp[vv.toNat]'(by omega))) := by
    have hbv : BitVec.ofNat 64 (4 * (iv.toNat * P.nvars + vv.toNat)) =
        (iv * BitVec.ofNat 64 P.nvars + vv) * 4#64 := by
      rw [Nat.mul_comm, ← bv64_mul_nat_ofNat, BitVec.ofNat_add,
          BitVec.ofNat_mul, bv64_ofNat_toNat_eq, bv64_ofNat_toNat_eq, BitVec.mul_comm]
    rw [← hbv]; exact hldExpV iv.toNat hivLt vv.toNat hvvLt (by omega)
  have hvv1 : (vv + 1#64).toNat = vv.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
  exact ⟨ePtrV, hexpLen, hexpNat, hvv1, hldEV, hldExp⟩

private theorem ca_eval_mpoly_ext_info {L : CaCtxLayout} {ctx fPtr vv : BitVec 64}
    {stv : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi eVal : Nat} {f : CaFieldEntry}
    {F : Mem 64 → Prop} {mv : Mem 64}
    (hctxWf : cs.Wf L) (hfWf : f.Wf cs.exts) (hfi : cs.fields[fi]? = some f)
    (hfPtr : fPtr = L.fieldsPtr + BitVec.ofNat 64 (96 * fi))
    (hExtV : vv.toNat < f.extIdxs.length) (hexpNat : eVal < 2 ^ 32)
    (hmv : (CaCtxFullAt L ctx stv ar cs ⋆ F) mv) :
    ∃ (eEnt : CaExtEntry) (extPtrV : BitVec 64)
      (heIdxLt : f.extIdxs[vv.toNat]'hExtV < cs.exts.length),
      cs.exts[f.extIdxs[vv.toNat]'hExtV]'heIdxLt = eEnt ∧
      (f.toRef cs.exts).env vv.toNat = caFieldEnvVal f eEnt.kind.denote ∧
      eEnt.enc.contains eEnt.kind.denote ∧
      loadVal mv i64 (ctx + 24#64) = some L.extsPtr ∧
      loadVal mv i64 (fPtr + 16#64) = some extPtrV ∧
      loadVal mv i64 (extPtrV + vv * 8#64) = some (BitVec.ofNat 64 (f.extIdxs[vv.toNat]'hExtV)) ∧
      loadVal mv i64 (fPtr + 80#64) = some (caFieldVietaFlag f) ∧
      L.extsPtr + BitVec.ofNat 64 (f.extIdxs[vv.toNat]'hExtV) * 224#64 + 136#64 =
        L.extsPtr + BitVec.ofNat 64 (224 * f.extIdxs[vv.toNat]'hExtV) + 136#64 ∧
      (BitVec.zeroExtend 64 (BitVec.ofNat 32 eVal)).toNat = eVal := by
  obtain ⟨eEnt, heEnt, hEnvEq⟩ := caFieldEntry_env_eq hfWf hExtV
  have heIdxLt : f.extIdxs[vv.toNat]'hExtV < cs.exts.length :=
    (List.getElem?_eq_some_iff.mp heEnt).1
  have heEntEq : cs.exts[f.extIdxs[vv.toNat]'hExtV]'heIdxLt = eEnt :=
    Option.some.inj ((List.getElem?_eq_getElem heIdxLt).symm.trans heEnt)
  have hEntCont : eEnt.enc.contains eEnt.kind.denote := by
    have h := hctxWf.2.2.2.2.2.1 (f.extIdxs[vv.toNat]'hExtV) heIdxLt; rw [heEntEq] at h; exact h.2.1
  have hldExts := caCtxFullAt_load_exts (m := mv) hmv
  obtain ⟨extPtrV, hldExtPtrV, _, hldExtIdxV⟩ := caCtxFullAt_load_field_extIdx (m := mv) hfi hmv
  have hldExtK : loadVal mv i64 (extPtrV + vv * 8#64) =
      some (BitVec.ofNat 64 (f.extIdxs[vv.toNat]'hExtV)) := by
    simpa [bv64_ofNat_toNat_eq] using hldExtIdxV vv.toNat hExtV
  obtain ⟨hldVietaV, _⟩ := caCtxFullAt_load_field_vieta (m := mv) hfi hmv
  have hRawAddr : L.extsPtr + BitVec.ofNat 64 (f.extIdxs[vv.toNat]'hExtV) * 224#64 + 136#64 =
      L.extsPtr + BitVec.ofNat 64 (224 * f.extIdxs[vv.toNat]'hExtV) + 136#64 := by
    rw [Nat.mul_comm, ← bv64_mul_nat_ofNat, BitVec.mul_comm]
  have hExpToNat : (BitVec.zeroExtend 64 (BitVec.ofNat 32 eVal)).toNat = eVal := by
    change (BitVec.setWidth 64 _).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hexpNat,
        Nat.mod_eq_of_lt (by omega)]
  exact ⟨eEnt, extPtrV, heIdxLt, heEntEq, hEnvEq, hEntCont, hldExts,
    by rw [hfPtr]; exact hldExtPtrV, hldExtK, by rw [hfPtr]; exact hldVietaV, hRawAddr, hExpToNat⟩

private theorem ca_eval_mpoly_ok_repack {L : CaCtxLayout}
    {ctx acc term vp gball scale res pPtr : BitVec 64}
    {st st0 st1 : PoolState} {ar : ArenaState} {cs : CaCtxState} {f : CaFieldEntry}
    {P : FmpzMpoly} {vterm vacc : AcbVal} {FArb : PoolState → Mem 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st0.Extends st1)
    (hMono : ∀ s1 s2 ml, s1.Extends s2 → FArb s1 ml → FArb s2 ml)
    (hRe : ∀ st' F' ml, (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆ FArb st' ⋆ F') ml →
      (CaCtxFullAt L ctx st' (ar.clearRetired.bump 360) cs ⋆ F') ml)
    {vvp : AcbVal}
    (hm : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆ AcbAt st1 vp vvp ⋆
      FArb st0 ⋆ AcbAt st0 term vterm ⋆ AcbAt st0 acc vacc ⋆ AcbSlot gball ⋆
      ScaleAt st0 f scale ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
      CaEvalMpolyFrame L st cs pPtr P R) m) :
    (CaCtxFullAt L ctx st1 (ar.clearRetired.bump 360) cs ⋆
      AcbAt st1 vp vvp ⋆ AcbAt st1 term vterm ⋆ AcbAt st1 acc vacc ⋆ AcbSlot gball ⋆
      ScaleAt st1 f scale ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
      CaEvalMpolyFrame L st cs pPtr P R) m := by
  have hmC :=
    ca_eval_mpoly_repack_arb (m := m) (FArb := FArb) hExt hMono hRe (by framecalc using hm)
  have h1 := sep_mono (P := AcbAt st0 term vterm) (P' := AcbAt st1 term vterm)
    (fun _ h => AcbAt.mono hExt h) (by framecalc using hmC : (AcbAt st0 term vterm ⋆ _) m)
  have h2 := sep_mono (P := AcbAt st0 acc vacc) (P' := AcbAt st1 acc vacc)
    (fun _ h => AcbAt.mono hExt h) (by framecalc using h1 : (AcbAt st0 acc vacc ⋆ _) m)
  have h3 := sep_mono (P := ScaleAt st0 f scale) (P' := ScaleAt st1 f scale)
    (fun _ h => ScaleAt.mono hExt h) (by framecalc using h2 : (ScaleAt st0 f scale ⋆ _) m)
  framecalc using h3

private theorem ca_eval_mpoly_mul_ok_repack {L : CaCtxLayout}
    {ctx acc term vp gball scale res pPtr : BitVec 64}
    {st stP stM : PoolState} {ar : ArenaState} {cs : CaCtxState} {f : CaFieldEntry}
    {P : FmpzMpoly} {vvp vacc vterm' : AcbVal} {FArb : PoolState → Mem 64 → Prop}
    {R : Mem 64 → Prop} {mM : Mem 64}
    (hExt : stP.Extends stM)
    (hMono : ∀ s1 s2 ml, s1.Extends s2 → FArb s1 ml → FArb s2 ml)
    (hRe : ∀ st' F' ml, (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆ FArb st' ⋆ F') ml →
      (CaCtxFullAt L ctx st' (ar.clearRetired.bump 360) cs ⋆ F') ml)
    (hmM : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap stM ⋆ AcbAt stM term vterm' ⋆
      FArb stP ⋆ AcbAt stP vp vvp ⋆ AcbAt stP acc vacc ⋆ AcbSlot gball ⋆
      ScaleAt stP f scale ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
      CaEvalMpolyFrame L st cs pPtr P R) mM) :
    (CaCtxFullAt L ctx stM (ar.clearRetired.bump 360) cs ⋆
      AcbAt stM term vterm' ⋆ AcbAt stM acc vacc ⋆ AcbSlot vp ⋆ AcbSlot gball ⋆
      ScaleAt stM f scale ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
      CaEvalMpolyFrame L st cs pPtr P R) mM := by
  have hmMC :=
    ca_eval_mpoly_repack_arb (m := mM) (FArb := FArb) hExt hMono hRe (by framecalc using hmM)
  have h1 := sep_mono (P := AcbAt stP vp vvp) (P' := AcbSlot vp) (fun _ h => acbAt_to_acbSlot h)
    (by framecalc using hmMC : (AcbAt stP vp vvp ⋆ _) mM)
  have h2 := sep_mono (P := AcbAt stP acc vacc) (P' := AcbAt stM acc vacc)
    (fun _ h => AcbAt.mono hExt h) (by framecalc using h1 : (AcbAt stP acc vacc ⋆ _) mM)
  have h3 := sep_mono (P := ScaleAt stP f scale) (P' := ScaleAt stM f scale)
    (fun _ h => ScaleAt.mono hExt h) (by framecalc using h2 : (ScaleAt stP f scale ⋆ _) mM)
  framecalc using h3

private theorem ca_eval_mpoly_vieta_ok_repack {L : CaCtxLayout}
    {ctx acc term vp gball scale res pPtr : BitVec 64}
    {st stv stMA stP : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {es : List Nat} {ideal : List FmpzMpoly} {s : Int} {vp0 : FmpzPoly} {f : CaFieldEntry}
    {P : FmpzMpoly} {vgb vvp vterm vacc : AcbVal} {FArb2 : PoolState → Mem 64 → Prop}
    {R : Mem 64 → Prop} {mP : Mem 64}
    (hfEq : f = .mpoly es ideal true s vp0)
    (hExtMA : stv.Extends stMA) (hExtP : stMA.Extends stP)
    (hMono : ∀ s1 s2 ml, s1.Extends s2 → FArb2 s1 ml → FArb2 s2 ml)
    (hRe : ∀ st' F' ml,
      (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆ FArb2 st' ⋆ F') ml →
      (CaCtxFullAt L ctx st' (ar.clearRetired.bump 360) cs ⋆ F') ml)
    (hmP : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap stP ⋆ AcbAt stP vp vvp ⋆
      FArb2 stMA ⋆ AcbAt stMA gball vgb ⋆ ArbAt stMA scale (.ball (RatBall.point (s : Rat))) ⋆
      AcbAt stv term vterm ⋆ AcbAt stv acc vacc ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
      CaEvalMpolyFrame L st cs pPtr P R) mP) :
    (CaCtxFullAt L ctx stP (ar.clearRetired.bump 360) cs ⋆
      AcbAt stP vp vvp ⋆ AcbAt stP term vterm ⋆ AcbAt stP acc vacc ⋆ AcbSlot gball ⋆
      ScaleAt stP f scale ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
      CaEvalMpolyFrame L st cs pPtr P R) mP := by
  have hmPC :=
    ca_eval_mpoly_repack_arb (m := mP) (FArb := FArb2) hExtP hMono hRe (by framecalc using hmP)
  have h1 := sep_mono (P := AcbAt stMA gball vgb) (P' := AcbSlot gball)
    (fun _ h => acbAt_to_acbSlot h) (by framecalc using hmPC : (AcbAt stMA gball vgb ⋆ _) mP)
  have h2 := sep_mono (P := AcbAt stv term vterm) (P' := AcbAt stP term vterm)
    (fun _ h => AcbAt.mono (PoolState.Extends.trans hExtMA hExtP) h)
    (by framecalc using h1 : (AcbAt stv term vterm ⋆ _) mP)
  have h3 := sep_mono (P := AcbAt stv acc vacc) (P' := AcbAt stP acc vacc)
    (fun _ h => AcbAt.mono (PoolState.Extends.trans hExtMA hExtP) h)
    (by framecalc using h2 : (AcbAt stv acc vacc ⋆ _) mP)
  have h4 := sep_mono (P := ArbAt stMA scale (.ball (RatBall.point (s : Rat))))
    (P' := ScaleAt stP f scale) (fun _ h => by rw [hfEq]; exact ArbAt.mono hExtP h)
    (by framecalc using h3 : (ArbAt stMA scale _ ⋆ _) mP)
  framecalc using h4

private theorem ca_eval_mpoly_add_ok_repack {L : CaCtxLayout}
    {ctx acc term vp gball scale res pPtr : BitVec 64}
    {st stv stA : PoolState} {ar : ArenaState} {cs : CaCtxState} {f : CaFieldEntry}
    {P : FmpzMpoly} {vterm vacc' : AcbVal} {FArb : PoolState → Mem 64 → Prop}
    {R : Mem 64 → Prop} {mA : Mem 64}
    (hExt : stv.Extends stA)
    (hMono : ∀ s1 s2 ml, s1.Extends s2 → FArb s1 ml → FArb s2 ml)
    (hRe : ∀ st' F' ml, (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆ FArb st' ⋆ F') ml →
      (CaCtxFullAt L ctx st' (ar.clearRetired.bump 360) cs ⋆ F') ml)
    (hmA : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap stA ⋆ AcbAt stA acc vacc' ⋆
      FArb stv ⋆ AcbAt stv term vterm ⋆ AcbSlot vp ⋆ AcbSlot gball ⋆
      ScaleAt stv f scale ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
      CaEvalMpolyFrame L st cs pPtr P R) mA) :
    (CaCtxFullAt L ctx stA (ar.clearRetired.bump 360) cs ⋆
      AcbAt stA acc vacc' ⋆ AcbSlot term ⋆ AcbSlot vp ⋆ AcbSlot gball ⋆
      ScaleAt stA f scale ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
      CaEvalMpolyFrame L st cs pPtr P R) mA := by
  have hmAC :=
    ca_eval_mpoly_repack_arb (m := mA) (FArb := FArb) hExt hMono hRe (by framecalc using hmA)
  have h1 := sep_mono (P := AcbAt stv term vterm) (P' := AcbSlot term)
    (fun _ h => acbAt_to_acbSlot h) (by framecalc using hmAC : (AcbAt stv term vterm ⋆ _) mA)
  have h2 := sep_mono (P := ScaleAt stv f scale) (P' := ScaleAt stA f scale)
    (fun _ h => ScaleAt.mono hExt h) (by framecalc using h1 : (ScaleAt stv f scale ⋆ _) mA)
  framecalc using h2

private theorem ca_eval_mpoly_nonv_env {cs : CaCtxState} {f : CaFieldEntry}
    {k : Nat} {z : CComplex}
    (hEnvEq : (f.toRef cs.exts).env k = caFieldEnvVal f z) (hNotV : caFieldVietaFlag f = 0#64) :
    (f.toRef cs.exts).env k = z := by
  rw [hEnvEq]
  cases hfEq : f with
  | qq | nf _ _ => rfl
  | mpoly _ _ iv _ _ =>
    cases iv with
    | false => rfl
    | true =>
      rw [hfEq] at hNotV; dsimp only [caFieldVietaFlag] at hNotV; exact absurd hNotV (by decide)

private theorem ca_eval_mpoly_scale_nonv {st : PoolState} {f : CaFieldEntry} {scale : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64} (hVietaZ : caFieldVietaFlag f = 0#64)
    (hm : (ArbSlot scale ⋆ F) m) : (ScaleAt st f scale ⋆ F) m := by
  cases hfEq : f with
  | qq => dsimp only [ScaleAt]; exact hm
  | nf _ _ => dsimp only [ScaleAt]; exact hm
  | mpoly _ _ iv _ _ =>
    cases iv with
    | false => dsimp only [ScaleAt]; exact hm
    | true =>
      rw [hfEq] at hVietaZ
      dsimp only [caFieldVietaFlag] at hVietaZ
      exact absurd hVietaZ (by decide)

private theorem ca_eval_mpoly_exit_finish {L : CaCtxLayout}
    {ctx acc term vp gball scale res pPtr : BitVec 64}
    {st stl : PoolState} {ar : ArenaState} {cs : CaCtxState} {f : CaFieldEntry}
    {P : FmpzMpoly} {vacc : AcbVal} {R : Mem 64 → Prop} {mEnd : Mem 64}
    (har : ar.Wf) (hk : 360 ≤ ar.cap - ar.top)
    (hAccPtr' : acc = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hTerm' : term = acc + 80#64) (hVp' : vp = term + 80#64)
    (hGball' : gball = vp + 80#64) (hScale' : scale = gball + 80#64)
    (hmEnd : (AcbAt stl res vacc ⋆ AcbAt stl acc vacc ⋆
      CaCtxFullAt L ctx stl (ar.clearRetired.bump 360) cs ⋆ AcbSlot term ⋆ AcbSlot vp ⋆
      AcbSlot gball ⋆ ScaleAt stl f scale ⋆ MemDom ar.retired ⋆
      CaEvalMpolyFrame L st cs pPtr P R) mEnd) :
    storeOk mEnd i64 (L.arenaPtr + 8#64) ∧
    (CaCtxFullAt L ctx stl ar cs ⋆ AcbAt stl res vacc ⋆ R)
      (storeMem mEnd i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have h1 := sep_mono (P := AcbAt stl acc vacc) (P' := AcbSlot acc)
    (fun _ h => acbAt_to_acbSlot h) (by framecalc using hmEnd : (AcbAt stl acc vacc ⋆ _) mEnd)
  have h2 := sep_mono (P := ScaleAt stl f scale) (P' := ArbSlot scale)
    (fun _ h => ScaleAt.toSlot h) (by framecalc using h1 : (ScaleAt stl f scale ⋆ _) mEnd)
  obtain ⟨hok, hmFin⟩ := release_360 (m := mEnd) har hk hAccPtr' hTerm' hVp' hGball' hScale'
    (by framecalc using h2)
  have hRR := sep_mono (P := CaEvalMpolyFrame L st cs pPtr P R) (P' := R) (fun _ h => h.2)
    (by framecalc using hmFin : (CaEvalMpolyFrame L st cs pPtr P R ⋆ _)
      (storeMem mEnd i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)))
  exact ⟨hok, by framecalc using hRR⟩

private theorem ca_eval_mpoly_alloc_oom {L : CaCtxLayout} {ctx res pPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {P : FmpzMpoly}
    {FA R : Mem 64 → Prop} {ml : Mem 64} {k : Nat}
    (har : ar.Wf) (hk : k ≤ ar.cap - ar.top) (hk8 : k % 8 = 0)
    (hReA : ∀ ar' R' m', (FlintArenaAt L.arenaPtr ar' ⋆ FA ⋆ R') m' →
      (CaCtxFullAt L ctx st ar' cs ⋆ R') m')
    (hJ : (FlintArenaAt L.arenaPtr (ar.clearRetired.bump k) ⋆
      region (ar.bufPtr + BitVec.ofNat 64 ar.top) k ⋆ MemDom ar.retired ⋆
      (FA ⋆ AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R)) ml) :
    storeOk ml i64 (L.arenaPtr + 8#64) ∧
    (CaCtxFullAt L ctx st ar cs ⋆ AcbSlot res ⋆ R)
      (storeMem ml i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  obtain ⟨hok, hmR⟩ := arena_release_region har hk hk8 hJ
  have hmC := hReA ar (AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R)
    (storeMem ml i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) (by framecalc using hmR)
  have hRR := sep_mono (P := CaEvalMpolyFrame L st cs pPtr P R) (P' := R) (fun _ h => h.2)
    (by framecalc using hmC : (CaEvalMpolyFrame L st cs pPtr P R ⋆ _)
      (storeMem ml i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)))
  exact ⟨hok, by framecalc using hRR⟩

private theorem ca_eval_mpoly_add_fail_rel {L : CaCtxLayout}
    {ctx acc term vp gball scale res pPtr : BitVec 64}
    {st stv stA : PoolState} {ar : ArenaState} {cs : CaCtxState} {f : CaFieldEntry}
    {P : FmpzMpoly} {vterm : AcbVal} {FArb : PoolState → Mem 64 → Prop}
    {R : Mem 64 → Prop} {mA : Mem 64}
    (har : ar.Wf) (hk : 360 ≤ ar.cap - ar.top)
    (hAccPtr' : acc = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hTerm' : term = acc + 80#64) (hVp' : vp = term + 80#64)
    (hGball' : gball = vp + 80#64) (hScale' : scale = gball + 80#64)
    (hExt : stv.Extends stA)
    (hMono : ∀ s1 s2 ml, s1.Extends s2 → FArb s1 ml → FArb s2 ml)
    (hRe : ∀ st' F' ml, (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆ FArb st' ⋆ F') ml →
      (CaCtxFullAt L ctx st' (ar.clearRetired.bump 360) cs ⋆ F') ml)
    (hmA : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap stA ⋆ AcbSlot acc ⋆
      FArb stv ⋆ AcbAt stv term vterm ⋆ AcbSlot vp ⋆ AcbSlot gball ⋆
      ScaleAt stv f scale ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
      CaEvalMpolyFrame L st cs pPtr P R) mA) :
    storeOk mA i64 (L.arenaPtr + 8#64) ∧
    (CaCtxFullAt L ctx stA ar cs ⋆ AcbSlot res ⋆ R)
      (storeMem mA i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hmAC := ca_eval_mpoly_repack_arb (m := mA) (FArb := FArb) hExt hMono hRe
    (by framecalc using hmA)
  have h1 := sep_mono (P := AcbAt stv term vterm) (P' := AcbSlot term)
    (fun _ h => acbAt_to_acbSlot h) (by framecalc using hmAC : (AcbAt stv term vterm ⋆ _) mA)
  have h2 := sep_mono (P := ScaleAt stv f scale) (P' := ArbSlot scale)
    (fun _ h => ScaleAt.toSlot h) (by framecalc using h1 : (ScaleAt stv f scale ⋆ _) mA)
  exact ca_eval_mpoly_release_oom har hk hAccPtr' hTerm' hVp' hGball' hScale'
    (by framecalc using h2)

private theorem ca_eval_mpoly_coeff_info {stl : PoolState} {cPtrL iv : BitVec 64}
    {hsL : List (BitVec 64)} {P : FmpzMpoly} {ml : Mem 64}
    (hivLt : iv.toNat < P.terms.length) (hHsLenL : hsL.length = P.terms.length)
    (hDenL : BigIntListDenotes stl hsL (P.terms.map MpolyTerm.coeff))
    (hldCoeffL : ∀ i (hi : i < hsL.length), loadVal ml i64 (cPtrL + BitVec.ofNat 64 (8 * i)) =
      some (hsL[i]'hi)) :
    loadVal ml i64 (cPtrL + iv * 8#64) = some (hsL[iv.toNat]'(by omega)) ∧
    BigInt.Denotes stl (hsL[iv.toNat]'(by omega)) (P.terms[iv.toNat]'hivLt).coeff := by
  have hbv : BitVec.ofNat 64 (8 * iv.toNat) = iv * 8#64 := by
    rw [Nat.mul_comm, ← bv64_mul_nat_ofNat, bv64_ofNat_toNat_eq, BitVec.mul_comm]
  refine ⟨by rw [← hbv]; exact hldCoeffL iv.toNat (by omega), ?_⟩
  have h := bigIntListDenotes_getElem' hDenL iv.toNat (by omega) (by simp; exact hivLt)
  simpa using h


/-! ## 26. `ca_eval_mpoly_from_cached_wp` (Fn 26) -/

theorem ca_eval_mpoly_from_cached_wp (Γ : Env)
    (hAcbZero : Γ.Has "acb_zero" CaDeps.acbZeroSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hArbSetZ : Γ.Has "arb_set_fmpz" CaDeps.arbSetFmpzSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hAcbMulArb : Γ.Has "acb_mul_arb" CaDeps.acbMulArbCtxSpec)
    (hAcbPowUi : Γ.Has "acb_pow_ui" CaDeps.acbPowUiCtxSpec)
    (hAcbMul : Γ.Has "acb_mul" CaDeps.acbMulSpec)
    (hAcbAdd : Γ.Has "acb_add" CaDeps.acbAddSpec)
    (hAcbSet : Γ.Has "acb_set" CaDeps.acbSetReadsSpec) :
    ∀ xs m Q X, caEvalMpolyFromCachedFullSpec xs m Q X →
      Func.wp Γ ca_eval_mpoly_from_cached.body xs m Q X := by
  rintro ⟨ctx, res, pPtr, fPtr, prec, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, P, fi, f, R, hst, har, hfi, hfPtr, hNvars, hm0, hQ⟩
  have hm : (CaCtxFullAt L ctx st ar cs ⋆ AcbSlot res ⋆
      CaEvalMpolyFrame L st cs pPtr P R) m := hm0
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆
      (AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R)) m)).1
  have hfWf : f.Wf cs.exts := hctxWf.2.2.2.2.2.2.1 f (List.mem_of_getElem? hfi)
  have hPR0 :=
    caEvalMpolyFrame_to_reads (m := m) (PoolState.Extends.refl st) (by framecalc using hm)
  obtain ⟨cPtr0, ePtr0, hs0, hCan0, hU320, hHsLen0, hLenLt56, hDen0,
    _, _, hldLen0, hldNv0, _, _⟩ := fmpzMpolyReads_unpack hPR0
  have hLenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, ca_eval_mpoly_from_cached, ca_eval_mpoly_from_cached_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 P.terms.length, hldLen0, ?_⟩
  fbranch hLenZ hLenNz
  · -- P.terms = []
    have hPnil : P.terms = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat hLenZ; simpa [hLenNat] using this)
    refine wp_call_spec hAcbZero ?_; dsimp only [vals, Arg.val]
    have hPre : (AcbSlot res ⋆ (CaCtxFullAt L ctx st ar cs ⋆ R)) m := by
      have h1 := sep_mono (P := CaEvalMpolyFrame L st cs pPtr P R) (P' := R)
        (fun _ h => h.2) (by framecalc using hm : (CaEvalMpolyFrame L st cs pPtr P R ⋆ _) m)
      framecalc using h1
    refine ⟨st, CaCtxFullAt L ctx st ar cs ⋆ R, hst, hPre, fun m' hm' => ?_⟩
    wp_unfold
    refine (hQ 1#64 st (.ball (RatBall.point 0), .ball (RatBall.point 0)) m'
      (Or.inr rfl) (CaPoolStep.refl hst)).1 rfl ?_ (by framecalc using hm')
    simp only [evalMpolyC, hPnil, List.foldl_nil]; exact acbVal_int_contains 0
  · -- P.terms ≠ []: enter mark/release frame, allocate 5 buffers (80+80+80+80+40 = 360B)
    obtain ⟨FA, hldPoly, hldArena, hldTop, hReA, hmEnter⟩ := ca_eval_mpoly_enter_frame hm
    refine ⟨L.polyPtr, hldPoly, L.arenaPtr, hldArena, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
    refine arena_alloc_step_used (sz := 80) hAlloc har (Nat.zero_le _) rfl (by omega) rfl (by omega)
      hmEnter ?_
    intro acc k1 m1 hk1 hk18 hAcc hm1
    refine arena_alloc_step_used (sz := 80) hAlloc har hk1 hk18 (by omega) rfl (by omega) hm1 ?_
    intro term k2 m2 hk2 hk28 hTerm hm2
    refine arena_alloc_step_used (sz := 80) hAlloc har hk2 hk28 (by omega) rfl (by omega) hm2 ?_
    intro vp k3 m3 hk3 hk38 hVp hm3
    refine arena_alloc_step_used (sz := 80) hAlloc har hk3 hk38 (by omega) rfl (by omega) hm3 ?_
    intro gball k4 m4 hk4 hk48 hGball hm4
    refine arena_alloc_step_used (sz := 40) hAlloc har hk4 hk48 (by omega) rfl (by omega) hm4 ?_
    intro scale k5 m5 hk5 hk58 hScale hm5
    refine wp_join_group
      (fun _ ml => ∃ k : Nat, k ≤ ar.cap - ar.top ∧ k % 8 = 0 ∧
        (FlintArenaAt L.arenaPtr (ar.clearRetired.bump k) ⋆
         region (ar.bufPtr + BitVec.ofNat 64 ar.top) k ⋆ MemDom ar.retired ⋆
         (FA ⋆ AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R)) ml)
      (fun _ _ ml ⟨k, hk, hk8, hJ⟩ => by
        obtain ⟨hok, hmFin⟩ := ca_eval_mpoly_alloc_oom har hk hk8 hReA hJ
        wp_unfold; exact ⟨hok, (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl)
          (CaPoolStep.refl hst)).2 rfl hmFin⟩)
      (fun J hJ => ?_)
    wp_unfold
    fbranch hZ1 hNe1; · exact hJ () m5 ⟨k5, hk5, hk58, hm5⟩
    fbranch hZ2 hNe2; · exact hJ () m5 ⟨k5, hk5, hk58, hm5⟩
    fbranch hZ3 hNe3; · exact hJ () m5 ⟨k5, hk5, hk58, hm5⟩
    fbranch hZ4 hNe4; · exact hJ () m5 ⟨k5, hk5, hk58, hm5⟩
    fbranch hZ5 hNe5; · exact hJ () m5 ⟨k5, hk5, hk58, hm5⟩
    rcases hAcc with ⟨h0, _⟩ | ⟨hAccPtr, _, rfl⟩; · exact absurd h0 hNe1
    rcases hTerm with ⟨h0, _⟩ | ⟨hTermPtr, _, rfl⟩; · exact absurd h0 hNe2
    rcases hVp with ⟨h0, _⟩ | ⟨hVpPtr, _, rfl⟩; · exact absurd h0 hNe3
    rcases hGball with ⟨h0, _⟩ | ⟨hGballPtr, _, rfl⟩; · exact absurd h0 hNe4
    rcases hScale with ⟨h0, _⟩ | ⟨hScalePtr, _, rfl⟩; · exact absurd h0 hNe5
    have hAccPtr' : acc = ar.bufPtr + BitVec.ofNat 64 ar.top := by simpa using hAccPtr
    have hTerm' : term = acc + 80#64 := by
      rw [hTermPtr, hAccPtr', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hVp' : vp = term + 80#64 := by rw [hVpPtr, hTermPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hGball' : gball = vp + 80#64 := by
      rw [hGballPtr, hVpPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hScale' : scale = gball + 80#64 := by
      rw [hScalePtr, hGballPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hm5c := ca_eval_mpoly_split_360 hAccPtr' hTerm' hVp' hGball' hScale' hReA hm5
    -- acb_zero(acc)
    refine wp_call_spec hAcbZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, _, hst, (by framecalc using hm5c : (AcbSlot acc ⋆ _) m5), fun m6 hm6 => ?_⟩
    -- Load nv = p->nvars and check if (f->is_vieta != 0) arb_set_fmpz(scale, f->vieta_scale)
    have hPR6 :=
      caEvalMpolyFrame_to_reads (m := m6) (PoolState.Extends.refl st) (by framecalc using hm6)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hldNv6, _, _⟩ := fmpzMpolyReads_unpack hPR6
    obtain ⟨hldVieta6, hVietaDen6⟩ := caCtxFullAt_load_field_vieta (m := m6) hfi
      (by framecalc using hm6)
    wp_unfold
    refine ⟨BitVec.ofNat 64 P.nvars, hldNv6, ?_⟩
    refine wp_join_group
      (fun _ mS => (CaCtxFullAt L ctx st (ar.clearRetired.bump 360) cs ⋆
        AcbAt st acc (.ball (RatBall.point 0), .ball (RatBall.point 0)) ⋆
        AcbSlot term ⋆ AcbSlot vp ⋆ AcbSlot gball ⋆ ScaleAt st f scale ⋆
        MemDom ar.retired ⋆ AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R) mS)
      (fun _ _ mS hmS => ?_)
      (fun JSc hSc => ?_)
    · -- Main outer loop: while (i < p->length)
      fwhile_vars (μ := fun iv => P.terms.length - iv.toNat)
        (inv := fun iv ml => ∃ (stl : PoolState) (vacc : AcbVal),
          CaPoolStep st stl ∧ iv.toNat ≤ P.terms.length ∧
          vacc.contains ((P.terms.take iv.toNat).foldl (fun a t =>
            CComplex.cAdd a (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
              (evalMonomialCAux (f.toRef cs.exts).env 0 t.exp))) (0, 0)) ∧
          (CaCtxFullAt L ctx stl (ar.clearRetired.bump 360) cs ⋆
           AcbAt stl acc vacc ⋆ AcbSlot term ⋆ AcbSlot vp ⋆ AcbSlot gball ⋆ ScaleAt stl f scale ⋆
           MemDom ar.retired ⋆ AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R) ml)
      · rintro ⟨stl, vacc, hStepL, hivLe, hAccCont, hml⟩
        have hPRL := caEvalMpolyFrame_to_reads (m := ml) hStepL.2 (by framecalc using hml)
        obtain ⟨cPtrL, ePtrL, hsL, hCanL, hU32L, hHsLenL, _, hDenL,
          hldCL, hldEL, hldLenL, _, hldCoeffL, hldExpL⟩ := fmpzMpolyReads_unpack hPRL
        wp_unfold
        refine ⟨BitVec.ofNat 64 P.terms.length, hldLenL, ?_⟩
        fbranch hivLt hivGe
        · -- i < P.terms.length
          rw [hLenNat] at hivLt
          obtain ⟨hldCi, hDenI⟩ := ca_eval_mpoly_coeff_info hivLt hHsLenL hDenL hldCoeffL
          refine ⟨cPtrL, hldCL, hsL[iv.toNat]'(by omega), hldCi, ?_⟩
          refine wp_call_spec hArbSetZ ?_; dsimp only [vals, Arg.val]
          have hmlT := acbSlot_unpackC (by framecalc using hml : (AcbSlot term ⋆ _) ml)
          refine ⟨stl, (P.terms[iv.toNat]'hivLt).coeff, _, hStepL.1, hDenI,
            by framecalc using hmlT, fun mT1 hmT1 => ?_⟩
          wp_unfold
          refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
          refine ⟨stl, _, hStepL.1, by framecalc using hmT1, fun mT2 hmT2 => ?_⟩
          obtain ⟨hNvLt64, hNvNat, hmT2a⟩ :=
            ca_eval_mpoly_term_pack (mT2 := mT2) hfi hNvars (by framecalc using hmT2)
          have hBackOuter := hBack
          fwhile_vars (μ := fun vv => P.nvars - vv.toNat)
            (inv := fun vv mv => ∃ (stv : PoolState) (vterm : AcbVal),
              CaPoolStep stl stv ∧ vv.toNat ≤ P.nvars ∧
              vterm.contains (CComplex.cMul
                (CReal.ofRat ((P.terms[iv.toNat]'hivLt).coeff : Rat), 0)
                (evalMonomialCAux (f.toRef cs.exts).env 0
                  ((P.terms[iv.toNat]'hivLt).exp.take vv.toNat))) ∧
              (CaCtxFullAt L ctx stv (ar.clearRetired.bump 360) cs ⋆
               AcbAt stv term vterm ⋆ AcbAt stv acc vacc ⋆ AcbSlot vp ⋆ AcbSlot gball ⋆
               ScaleAt stv f scale ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
               CaEvalMpolyFrame L st cs pPtr P R) mv)
          · rintro ⟨stv, vterm, hStepV, hvvLe, hTermCont, hmv⟩
            have hStep0V := CaPoolStep.trans hStepL hStepV
            wp_unfold
            fbranch hvvLt hvvGe
            · -- v < nv
              rw [hNvNat] at hvvLt
              obtain ⟨ePtrV, hexpLen, hexpNat, hvv1, hldEV, hldExp⟩ :=
                ca_eval_mpoly_load_exp (mv := mv) hCan0 hU320 hStep0V.2 hivLt hvvLt hNvLt64
                  (by framecalc using hmv)
              refine ⟨ePtrV, hldEV,
                BitVec.ofNat 32 ((P.terms[iv.toNat]'hivLt).exp[vv.toNat]'(by omega)), hldExp, ?_⟩
              refine wp_join_group
                (fun _ mJ => ∃ (stJ : PoolState) (vterm' : AcbVal),
                  CaPoolStep stl stJ ∧
                  vterm'.contains (CComplex.cMul
                    (CReal.ofRat ((P.terms[iv.toNat]'hivLt).coeff : Rat), 0)
                    (evalMonomialCAux (f.toRef cs.exts).env 0
                      ((P.terms[iv.toNat]'hivLt).exp.take (vv.toNat + 1)))) ∧
                  (CaCtxFullAt L ctx stJ (ar.clearRetired.bump 360) cs ⋆
                   AcbAt stJ term vterm' ⋆ AcbAt stJ acc vacc ⋆ AcbSlot vp ⋆ AcbSlot gball ⋆
                   ScaleAt stJ f scale ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
                   CaEvalMpolyFrame L st cs pPtr P R) mJ)
                (fun _ _ mJ ⟨stJ, vterm', hSJ, hTJ, hmJ⟩ => by
                  wp_unfold
                  exact hBack (vv + 1#64) mJ (by omega)
                    ⟨stJ, vterm', hSJ, by omega, by rw [hvv1]; exact hTJ, hmJ⟩)
                (fun JStep hStep => ?_)
              wp_unfold
              fbranch heNz heZ
              · -- e != 0u
                have hExtV : vv.toNat < f.extIdxs.length := by omega
                obtain ⟨eEnt, extPtrV, heIdxLt, heEntEq, hEnvEq, hEntCont, hldExts, hldExtPtrV,
                  hldExtK, hldVietaV, hRawAddr, hExpToNat⟩ :=
                  ca_eval_mpoly_ext_info (mv := mv) hctxWf hfWf hfi hfPtr hExtV hexpNat
                    (by framecalc using hmv)
                refine ⟨L.extsPtr, hldExts, extPtrV, hldExtPtrV,
                  BitVec.ofNat 64 (f.extIdxs[vv.toNat]'hExtV), hldExtK, ?_⟩
                -- Join after if (f->is_vieta != 0) { mul_arb; pow_ui } else { pow_ui }
                refine wp_join_group
                  (fun _ mP => ∃ (stP : PoolState) (vvp : AcbVal),
                    CaPoolStep stl stP ∧
                    vvp.contains (caComplexPow ((f.toRef cs.exts).env vv.toNat)
                      ((P.terms[iv.toNat]'hivLt).exp[vv.toNat]'(by omega))) ∧
                    (CaCtxFullAt L ctx stP (ar.clearRetired.bump 360) cs ⋆
                     AcbAt stP vp vvp ⋆ AcbAt stP term vterm ⋆ AcbAt stP acc vacc ⋆
                     AcbSlot gball ⋆ ScaleAt stP f scale ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
                     CaEvalMpolyFrame L st cs pPtr P R) mP)
                  (fun _ _ mP ⟨stP, vvp, hSP, hVpCont, hmP⟩ => by
                    -- acb_mul(ctx->arb, term, term, vp, prec)
                    have hldArbP := caCtxFullAt_load_arb (m := mP) (by framecalc using hmP)
                    wp_unfold; refine ⟨L.arbPtr, hldArbP, ?_⟩
                    obtain ⟨FArb, hSpArb, hMonoArb, hReArb⟩ :=
                      caCtxFullAt_split_arb (by framecalc using hmP :
                        (CaCtxFullAt L ctx stP (ar.clearRetired.bump 360) cs ⋆ _) mP)
                    refine wp_call_spec hAcbMul ?_; dsimp only [vals, Arg.val, CaDeps.acbMulSpec,
                      CaDeps.acbBinCtxSpec]
                    have hPreMul := ca_eval_mpoly_pre_acb_read (m := mP) (st := stP) (p := vp)
                      (v := vvp)
                      (P1 :=
                        CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap stP ⋆
                          AcbAt stP term vterm)
                      (P2 := FArb stP ⋆ AcbAt stP acc vacc ⋆ AcbSlot gball ⋆ ScaleAt stP f scale ⋆
                        MemDom ar.retired ⋆ AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R)
                      (by framecalc using hSpArb)
                    refine ⟨L.poolPtr, L.scrPtr, L.scrCap, stP, vterm, vvp, _, hSP.1,
                      by simpa using hPreMul, fun rcM stM vterm' mM _ hStepM =>
                        ⟨fun _ hMulC _ hmM => ?_, fun _ hmM => ?_⟩⟩
                    · wp_unfold; fbranch hbadM _hM; · exact absurd hbadM (by decide)
                      have h3 := ca_eval_mpoly_mul_ok_repack (mM := mM) (FArb := FArb) hStepM.2
                        hMonoArb hReArb (by framecalc using hmM)
                      refine hStep () mM ⟨stM, vterm', CaPoolStep.trans hSP hStepM, ?_, h3⟩
                      rw [evalMonomialCAux_take_succ (f.toRef cs.exts).env _ vv.toNat (by omega),
                          ← CComplex.cMul_assoc]
                      exact hMulC _ _ hTermCont hVpCont trivial
                    · wp_unfold; fbranch _hM hbadM
                      · obtain ⟨hok, hmFin⟩ :=
                          ca_eval_mpoly_fail_3acb_scale (m := mM) (FArb := FArb) (p1 := vp)
                          (p2 := acc) (p3 := term) (p4 := gball) har (by omega) hAccPtr' hTerm'
                          hVp' hGball' hScale' hStepM.2 hMonoArb hReArb
                          (fun _ h => by framecalc using h) (by framecalc using hmM)
                        exact ⟨hok, (hQ 0#64 stM (.indet, .indet) _ (Or.inl rfl)
                          (CaPoolStep.trans hStepL (CaPoolStep.trans hSP hStepM))).2 rfl hmFin⟩
                      · exact absurd rfl hbadM)
                  (fun JVp hVpJ => ?_)
                wp_unfold
                refine ⟨caFieldVietaFlag f, hldVietaV, ?_⟩
                fbranch hIsV hNotV
                · -- Vieta branch: f = .mpoly es ideal true s vp0
                  obtain ⟨es, ideal, s, vp0, hfEq⟩ := caField_vieta_of_flag_ne hIsV
                  have hEnvV : (f.toRef cs.exts).env vv.toNat =
                      CComplex.cMul (CReal.ofRat (s : Rat), 0) eEnt.kind.denote := by
                    rw [hEnvEq, hfEq]; rfl
                  have hScaleAtV : (CaCtxFullAt L ctx stv (ar.clearRetired.bump 360) cs ⋆
                      AcbAt stv term vterm ⋆ AcbAt stv acc vacc ⋆ AcbSlot vp ⋆ AcbSlot gball ⋆
                      ArbAt stv scale (.ball (RatBall.point (s : Rat))) ⋆ MemDom ar.retired ⋆
                      AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R) mv := by
                    rw [hfEq] at hmv; exact hmv
                  have hldArbV := caCtxFullAt_load_arb (m := mv) (by framecalc using hScaleAtV)
                  refine ⟨L.arbPtr, hldArbV, ?_⟩
                  obtain ⟨FArb, hSpArb, hMonoArb, hExtArb, _, hReArb⟩ :=
                    caCtxFullAt_split_arb_ext (by framecalc using hScaleAtV :
                      (CaCtxFullAt L ctx stv (ar.clearRetired.bump 360) cs ⋆ _) mv)
                  refine wp_call_spec hAcbMulArb ?_; dsimp only [vals, Arg.val]
                  have hPreMA := ca_eval_mpoly_pre_ext_read (m := mv) (FArb := FArb) heIdxLt heEntEq
                    hRawAddr hExtArb
                    (P1 := CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap stv ⋆
                      AcbSlot gball ⋆ ArbAt stv scale (.ball (RatBall.point (s : Rat))))
                    (P2 := AcbAt stv term vterm ⋆ AcbAt stv acc vacc ⋆ AcbSlot vp ⋆
                      MemDom ar.retired ⋆ AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R)
                    (by framecalc using hSpArb)
                  refine ⟨L.poolPtr, L.scrPtr, L.scrCap, stv, eEnt.enc,
                    .ball (RatBall.point (s : Rat)), _, hStepV.1, hPreMA,
                    fun rcMA stMA vgb mMA _ hStepMA => ⟨fun _ hGbC hmMA => ?_, fun _ hmMA => ?_⟩⟩
                  · have hF2 := sep_mono (P := FArb stv) (P' := FArb stMA)
                      (fun _ h => hMonoArb stv stMA _ hStepMA.2 h)
                      (by framecalc using hmMA : (FArb stv ⋆ _) mMA)
                    have hmMAC := hReArb stMA _ mMA (by framecalc using hF2)
                    wp_unfold; fbranch hbadMA _hMA; · exact absurd hbadMA (by decide)
                    have hldArbMA := caCtxFullAt_load_arb (m := mMA) (by framecalc using hmMAC)
                    refine ⟨L.arbPtr, hldArbMA, ?_⟩
                    obtain ⟨FArb2, hSpArb2, hMonoArb2, hReArb2⟩ :=
                      caCtxFullAt_split_arb (by framecalc using hmMAC :
                        (CaCtxFullAt L ctx stMA (ar.clearRetired.bump 360) cs ⋆ _) mMA)
                    refine wp_call_spec hAcbPowUi ?_; dsimp only [vals, Arg.val]
                    have hPrePow := ca_eval_mpoly_pre_acb_read (m := mMA) (st := stMA) (p := gball)
                      (v := vgb)
                      (P1 := CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap stMA ⋆ AcbSlot vp)
                      (P2 := FArb2 stMA ⋆ ArbAt stMA scale (.ball (RatBall.point (s : Rat))) ⋆
                        AcbAt stv term vterm ⋆ AcbAt stv acc vacc ⋆ MemDom ar.retired ⋆
                        AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R)
                      (by framecalc using hSpArb2)
                    refine ⟨L.poolPtr, L.scrPtr, L.scrCap, stMA, vgb, _, hStepMA.1, hPrePow,
                      fun rcP stP vvp mP _ hStepP => ⟨fun _ hPowC hmP => ?_, fun _ hmP => ?_⟩⟩
                    · wp_unfold; fbranch hbadP _hP; · exact absurd hbadP (by decide)
                      have h4 := ca_eval_mpoly_vieta_ok_repack (mP := mP) (FArb2 := FArb2) hfEq
                        hStepMA.2 hStepP.2 hMonoArb2 hReArb2 (by framecalc using hmP)
                      refine hVpJ () mP ⟨stP, vvp,
                        CaPoolStep.trans hStepV (CaPoolStep.trans hStepMA hStepP), ?_, h4⟩
                      rw [hEnvV, ← hExpToNat]
                      exact hPowC _ (hGbC _ _ hEntCont (arbVal_point_contains_rat _))
                    · wp_unfold; fbranch _hP hbadP
                      · have hGbSl := sep_mono (P := AcbAt stMA gball vgb) (P' := AcbSlot gball)
                          (fun _ h => acbAt_to_acbSlot h)
                            (by framecalc using hmP : (AcbAt stMA gball vgb ⋆ _) mP)
                        obtain ⟨hok, hmFin⟩ := ca_eval_mpoly_fail_vieta (m := mP) (FArb := FArb2)
                          (res := res) (st := st) (stv := stv) (stSc := stMA) (pPtr := pPtr)
                          (P := P) (R := R) har (by omega) hAccPtr' hTerm' hVp' hGball' hScale'
                          hStepP.2 hMonoArb2 hReArb2 (by framecalc using hGbSl)
                        exact ⟨hok, (hQ 0#64 stP (.indet, .indet) _ (Or.inl rfl)
                          (CaPoolStep.trans hStep0V (CaPoolStep.trans hStepMA hStepP))).2 rfl hmFin⟩
                      · exact absurd rfl hbadP
                  · wp_unfold; fbranch _hMA hbadMA
                    · obtain ⟨hok, hmFin⟩ := ca_eval_mpoly_fail_vieta (m := mMA) (FArb := FArb)
                        (res := res) (st := st) (stv := stv) (stSc := stMA) (pPtr := pPtr) (P := P)
                        (R := R) har (by omega) hAccPtr' hTerm' hVp' hGball' hScale' hStepMA.2
                        hMonoArb hReArb (by framecalc using hmMA)
                      exact ⟨hok, (hQ 0#64 stMA (.indet, .indet) _ (Or.inl rfl)
                        (CaPoolStep.trans hStep0V hStepMA)).2 rfl hmFin⟩
                    · exact absurd rfl hbadMA
                · -- Non-Vieta branch: acb_pow_ui(ctx->arb, vp, raw, (ulong)e, prec)
                  have hEnvNonV := ca_eval_mpoly_nonv_env hEnvEq hNotV
                  have hldArbV := caCtxFullAt_load_arb (m := mv) (by framecalc using hmv)
                  refine ⟨L.arbPtr, hldArbV, ?_⟩
                  obtain ⟨FArb, hSpArb, hMonoArb, hExtArb, _, hReArb⟩ :=
                    caCtxFullAt_split_arb_ext (by framecalc using hmv :
                      (CaCtxFullAt L ctx stv (ar.clearRetired.bump 360) cs ⋆ _) mv)
                  refine wp_call_spec hAcbPowUi ?_; dsimp only [vals, Arg.val]
                  have hPrePow :=
                    ca_eval_mpoly_pre_ext_read (m := mv) (FArb := FArb) heIdxLt heEntEq
                    hRawAddr hExtArb
                    (P1 := CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap stv ⋆ AcbSlot vp)
                    (P2 := AcbAt stv term vterm ⋆ AcbAt stv acc vacc ⋆ AcbSlot gball ⋆
                      ScaleAt stv f scale ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
                      CaEvalMpolyFrame L st cs pPtr P R)
                    (by framecalc using hSpArb)
                  refine ⟨L.poolPtr, L.scrPtr, L.scrCap, stv, eEnt.enc, _, hStepV.1, hPrePow,
                    fun rcP stP vvp mP _ hStepP => ⟨fun _ hPowC hmP => ?_, fun _ hmP => ?_⟩⟩
                  · wp_unfold; fbranch hbadP _hP; · exact absurd hbadP (by decide)
                    have h3 := ca_eval_mpoly_ok_repack (m := mP) (FArb := FArb) hStepP.2
                      hMonoArb hReArb (by framecalc using hmP)
                    refine hVpJ () mP ⟨stP, vvp, CaPoolStep.trans hStepV hStepP, ?_, h3⟩
                    rw [hEnvNonV, ← hExpToNat]; exact hPowC _ hEntCont
                  · wp_unfold; fbranch _hP hbadP
                    · obtain ⟨hok, hmFin⟩ := ca_eval_mpoly_fail_3acb_scale (m := mP) (FArb := FArb)
                        (p1 := term) (p2 := acc) (p3 := vp) (p4 := gball) har (by omega) hAccPtr'
                        hTerm' hVp' hGball' hScale' hStepP.2 hMonoArb hReArb
                        (fun _ h => by framecalc using h) (by framecalc using hmP)
                      exact ⟨hok, (hQ 0#64 stP (.indet, .indet) _ (Or.inl rfl)
                        (CaPoolStep.trans hStep0V hStepP)).2 rfl hmFin⟩
                    · exact absurd rfl hbadP
              · -- e == 0u: exponent is 0, so term is unchanged!
                have hexp0 : (P.terms[iv.toNat]'hivLt).exp[vv.toNat]'(by omega) = 0 := by
                  have h := congrArg BitVec.toNat heZ
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hexpNat] at h
                  exact h
                refine hStep () mv ⟨stv, vterm, hStepV, ?_, hmv⟩
                rw [evalMonomialCAux_take_succ (f.toRef cs.exts).env _ vv.toNat (by omega),
                    hexp0, caComplexPow, cMul_one_pair]
                exact hTermCont
            · -- v >= nv: inner loop finished! acb_add(ctx->arb, acc, acc, term, prec)
              rw [hNvNat] at hvvGe
              have hvvEq : vv.toNat = P.nvars := by omega
              have hldArbV := caCtxFullAt_load_arb (by framecalc using hmv :
                (CaCtxFullAt L ctx stv (ar.clearRetired.bump 360) cs ⋆ _) mv)
              obtain ⟨FArb, hSpArb, hMonoArb, hReArb⟩ :=
                caCtxFullAt_split_arb (by framecalc using hmv :
                  (CaCtxFullAt L ctx stv (ar.clearRetired.bump 360) cs ⋆ _) mv)
              refine ⟨L.arbPtr, hldArbV, ?_⟩
              refine wp_call_spec hAcbAdd ?_; dsimp only [vals, Arg.val, CaDeps.acbAddSpec,
                CaDeps.acbBinCtxSpec]
              have hPreAdd := ca_eval_mpoly_pre_acb_read (m := mv) (st := stv) (p := term)
                (v := vterm)
                (P1 := CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap stv ⋆ AcbAt stv acc vacc)
                (P2 := FArb stv ⋆ AcbSlot vp ⋆ AcbSlot gball ⋆ ScaleAt stv f scale ⋆
                  MemDom ar.retired ⋆ AcbSlot res ⋆ CaEvalMpolyFrame L st cs pPtr P R)
                (by framecalc using hSpArb)
              refine ⟨L.poolPtr, L.scrPtr, L.scrCap, stv, vacc, vterm, _, hStepV.1,
                by simpa using hPreAdd, fun rcA stA vacc' mA _ hStepA =>
                  ⟨fun _ hAddC _ hmA => ?_, fun _ hmA => ?_⟩⟩
              · wp_unfold; fbranch hbadA _hA; · exact absurd hbadA (by decide)
                have h2 := ca_eval_mpoly_add_ok_repack (mA := mA) (FArb := FArb) hStepA.2
                  hMonoArb hReArb (by framecalc using hmA)
                have hiv1 : (iv + 1#64).toNat = iv.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                refine hBackOuter (iv + 1#64) mA (by omega)
                  ⟨stA, vacc', CaPoolStep.trans hStep0V hStepA, by omega, ?_, h2⟩
                rw [hiv1, List.take_succ_eq_append_getElem hivLt, List.foldl_append,
                  List.foldl_cons,
                    List.foldl_nil]
                have hexpLen : (P.terms[iv.toNat]'hivLt).exp.length = P.nvars :=
                  (hCan0.1 _ (List.getElem_mem hivLt)).2
                rw [hvvEq, ← hexpLen, List.take_length] at hTermCont
                exact hAddC _ _ hAccCont hTermCont trivial
              · wp_unfold; fbranch _hA hbadA
                · obtain ⟨hok, hmFin⟩ := ca_eval_mpoly_add_fail_rel (mA := mA) (FArb := FArb)
                    har (by omega) hAccPtr' hTerm' hVp' hGball' hScale' hStepA.2 hMonoArb hReArb
                    (by framecalc using hmA)
                  exact ⟨hok, (hQ 0#64 stA (.indet, .indet) _ (Or.inl rfl)
                    (CaPoolStep.trans hStep0V hStepA)).2 rfl hmFin⟩
                · exact absurd rfl hbadA
          · -- Inner loop entry (v = 0)
            refine hJ 0#64 mT2 ⟨stl, _, CaPoolStep.refl hStepL.1, Nat.zero_le _, ?_, hmT2a⟩
            simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, evalMonomialCAux,
              cMul_one_pair]
            exact acbVal_int_contains _
        -- i >= P.terms.length: outer loop finished! acb_set(res, acc); arena->top = saved_top;
        -- return 1
        ·
          rw [hLenNat] at hivGe
          have hivEq : iv.toNat = P.terms.length := by omega
          refine wp_call_spec hAcbSet ?_; dsimp only [vals, Arg.val]
          have hResNeAcc : res ≠ acc := acbSlot_ne_acbAt_ext (by framecalc using hml :
            (AcbSlot res ⋆ AcbAt stl acc vacc ⋆
             (CaCtxFullAt L ctx stl (ar.clearRetired.bump 360) cs ⋆ AcbSlot term ⋆ AcbSlot vp ⋆
              AcbSlot gball ⋆ ScaleAt stl f scale ⋆ MemDom ar.retired ⋆
              CaEvalMpolyFrame L st cs pPtr P R)) ml)
          have hPreSet := ca_eval_mpoly_pre_acb_read (m := ml) (st := stl) (p := acc) (v := vacc)
            (P1 := AcbSlot res)
            (P2 := CaCtxFullAt L ctx stl (ar.clearRetired.bump 360) cs ⋆ AcbSlot term ⋆
              AcbSlot vp ⋆ AcbSlot gball ⋆ ScaleAt stl f scale ⋆ MemDom ar.retired ⋆
              CaEvalMpolyFrame L st cs pPtr P R)
            (by framecalc using hml)
          refine ⟨stl, vacc, _, hStepL.1, by simpa [hResNeAcc] using hPreSet, fun mEnd hmEnd => ?_⟩
          wp_unfold
          obtain ⟨hok, hmFin⟩ := ca_eval_mpoly_exit_finish (mEnd := mEnd) har (by omega) hAccPtr'
            hTerm' hVp' hGball' hScale' (by framecalc using hmEnd)
          refine ⟨hok, (hQ 1#64 stl vacc _ (Or.inr rfl) hStepL).1 rfl ?_ hmFin⟩
          rw [hivEq, List.take_length] at hAccCont; exact hAccCont
      · -- Outer loop entry (i = 0)
        refine hJ 0#64 mS ⟨st, (.ball (RatBall.point 0), .ball (RatBall.point 0)),
          CaPoolStep.refl hst, Nat.zero_le _, ?_, hmS⟩
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, List.foldl_nil]
        exact acbVal_int_contains 0
    · -- Pre-loop scale initialization: if (f->is_vieta != 0) arb_set_fmpz(scale, f->vieta_scale)
      wp_unfold
      refine ⟨caFieldVietaFlag f, by rw [hfPtr]; exact hldVieta6, ?_⟩
      fbranch hVietaNz hVietaZ
      · cases hfEq : f with
        | qq => rw [hfEq] at hVietaNz; exact absurd rfl hVietaNz
        | nf _ _ => rw [hfEq] at hVietaNz; exact absurd rfl hVietaNz
        | mpoly es ideal iv s vp0 =>
          cases iv with
          | false => rw [hfEq] at hVietaNz; exact absurd rfl hVietaNz
          | true =>
            obtain ⟨hScaleH, hldSc, hDenSc⟩ := hVietaDen6 es ideal s vp0 hfEq
            refine ⟨hScaleH, by rw [hfPtr]; exact hldSc, ?_⟩
            refine wp_call_spec hArbSetZ ?_; dsimp only [vals, Arg.val]
            refine ⟨st, s, _, hst, hDenSc, (by framecalc using hm6 : (ArbSlot scale ⋆ _) m6),
              fun m7 hm7 => ?_⟩
            exact hSc () m7 (by rw [hfEq]; dsimp only [ScaleAt]; framecalc using hm7)
      · exact hSc () m6 (by
          have h := ca_eval_mpoly_scale_nonv (st := st) hVietaZ
            (by framecalc using hm6 : (ArbSlot scale ⋆ _) m6)
          framecalc using h)

#assert_std3 ca_eval_mpoly_from_cached_wp

end

end LeanQbe.T.Examples.Flint.Proofs
