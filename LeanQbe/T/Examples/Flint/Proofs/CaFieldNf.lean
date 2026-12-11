/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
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

/-!
# FrameCalc WP Proof for `ca_ctx_field_nf_from_ext` (Fn 12)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `ca_ctx_field_nf_from_ext` in `Flint/Src/CaField.lean`. Re-exported by `Proofs/CaFieldReg.lean`.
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

/-! ## Field-Appending, Tail-Region, & Store Helpers -/

private theorem caCtxState_extends_append_field (cs : CaCtxState) (fNew : CaFieldEntry) :
    cs.Extends { cs with fields := cs.fields ++ [fNew] } := by
  refine ⟨Nat.le_refl _, by simp, Nat.le_refl _, fun i hi => ?_, fun i hi => ?_,
    fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  · exact ⟨cs.exts[i]'hi, cs.exts[i]'hi, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi,
      rfl, rfl, rfl, fun _ _ _ => id⟩
  · exact List.getElem?_append_left hi

private theorem caExtEntry_wfAt_mono_field {L : CaCtxLayout} {cs cs' : CaCtxState} {i : Nat}
    {e : CaExtEntry} (hwf : cs.Wf L) (hExt : cs.Extends cs')
    (hfields : ∀ j, j < cs.fields.length → cs'.fields[j]? = cs.fields[j]?)
    (he : e.WfAt cs i) : e.WfAt cs' i := by
  unfold CaExtEntry.WfAt at he ⊢
  refine ⟨he.1, he.2.1, ?_⟩
  cases hk : e.kind with
  | qqbar poly val => rw [hk] at he; exact he.2.2
  | constPi | constLog2 | atanOf _ | atanhOf _ => rw [hk] at he; exact he.2.2
  | expOf arg | logOf arg | sqrtOf arg =>
    rw [hk] at he
    obtain ⟨aidx, argElem, hargIdx, hgetA, hwfA, hscA, hdenA, hltA⟩ := he.2.2
    have halt : aidx < cs.args.length := by
      apply Classical.byContradiction; intro h
      rw [List.getElem?_eq_none (by omega)] at hgetA; cases hgetA
    have hfiLt := (caElemWf_field_lt hwf hwfA).1
    refine ⟨aidx, argElem, hargIdx, (hExt.2.2.2.2.2.1 aidx halt).trans hgetA,
      caElemWf_mono_ctx hExt hwfA, ?_, caDen_mono_ctx hwf hExt hdenA, fun f hf k hk' => ?_⟩
    · rw [caFieldScale_mono_ctx hExt hfiLt]; exact hscA
    · rw [hfields _ hfiLt] at hf; exact hltA f hf k hk'

private theorem caCtxState_wf_append_field {L : CaCtxLayout} {cs : CaCtxState}
    {fNew : CaFieldEntry} (hwf : cs.Wf L) (hcap : cs.fields.length < L.fieldCap)
    (hfWf : fNew.Wf cs.exts) (hfNeQ : fNew ≠ .qq) :
    ({ cs with fields := cs.fields ++ [fNew] } : CaCtxState).Wf L := by
  let cs' : CaCtxState := { cs with fields := cs.fields ++ [fNew] }
  have hExt := caCtxState_extends_append_field cs fNew
  have h0lt : 0 < cs.fields.length := by
    cases h : cs.fields with
    | nil => have := hwf.2.2.2.2.1; rw [h] at this; cases this
    | cons _ _ => exact Nat.zero_lt_succ _
  refine ⟨hwf.1, hwf.2.1, by simp only [List.length_append, List.length_singleton]; omega,
    hwf.2.2.2.1,
    by rw [show cs'.fields[0]? = cs.fields[0]? from List.getElem?_append_left h0lt]
       exact hwf.2.2.2.2.1,
    fun i hi => caExtEntry_wfAt_mono_field hwf hExt (fun j hj => List.getElem?_append_left hj)
      (hwf.2.2.2.2.2.1 i hi),
    fun f hf => by
      simp only [List.mem_append, List.mem_singleton] at hf
      rcases hf with hf | rfl
      · exact hwf.2.2.2.2.2.2.1 f hf
      · exact hfWf,
    fun a ha => caElemWf_mono_ctx hExt (hwf.2.2.2.2.2.2.2.1 a ha),
    fun i hi => by
      by_cases hlt : i < cs.fields.length
      · rw [show cs'.fields[i]? = cs.fields[i]? from List.getElem?_append_left hlt] at hi
        exact hwf.2.2.2.2.2.2.2.2 i hi
      · by_cases heq : i = cs.fields.length
        · subst heq
          have hget : cs'.fields[cs.fields.length]? = some fNew := by simp [cs']
          rw [hget] at hi; exact absurd (Option.some.inj hi) hfNeQ
        · rw [List.getElem?_eq_none (by
            simp only [List.length_append, List.length_singleton]; omega)] at hi
          cases hi⟩

private theorem bv64_stride_add (p : BitVec 64) (s len : Nat) (h1 : s * (len + 1) < 2 ^ 64) :
    p + BitVec.ofNat 64 (s * len) + BitVec.ofNat 64 s = p + BitVec.ofNat 64 (s * (len + 1)) := by
  have hmul : s * (len + 1) = s * len + s := by rw [Nat.mul_add, Nat.mul_one]
  rw [hmul] at h1 ⊢
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : s * len < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s < 2 ^ 64),
      Nat.mod_eq_of_lt h1]

private theorem region_field_tail_split {p : BitVec 64} {len cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hlt : len < cap) (hcap : cap < 2 ^ 24)
    (hm : (region (p + BitVec.ofNat 64 (96 * len)) (96 * (cap - len)) ⋆ R) m) :
    (region (p + BitVec.ofNat 64 (96 * len)) 96 ⋆
      region (p + BitVec.ofNat 64 (96 * (len + 1))) (96 * (cap - (len + 1))) ⋆ R) m := by
  have hsum : 96 * (cap - len) = 96 + 96 * (cap - (len + 1)) := by omega
  have hle : 96 + 96 * (cap - (len + 1)) ≤ 2 ^ 64 := by omega
  have haddr := bv64_stride_add p 96 len (by omega)
  have h1 := sep_mono (P' := region (p + BitVec.ofNat 64 (96 * len)) 96 ⋆
      region (p + BitVec.ofNat 64 (96 * len) + BitVec.ofNat 64 96) (96 * (cap - (len + 1))))
    (fun _ h => by rw [hsum, region_split hle] at h; exact h) hm
  rw [haddr] at h1; framecalc using h1

private theorem region_field_tail_merge {p : BitVec 64} {len cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hlt : len < cap) (hcap : cap < 2 ^ 24)
    (hm : (region (p + BitVec.ofNat 64 (96 * len)) 96 ⋆
      region (p + BitVec.ofNat 64 (96 * (len + 1))) (96 * (cap - (len + 1))) ⋆ R) m) :
    (region (p + BitVec.ofNat 64 (96 * len)) (96 * (cap - len)) ⋆ R) m := by
  have hsum : 96 + 96 * (cap - (len + 1)) = 96 * (cap - len) := by omega
  have hle : 96 + 96 * (cap - (len + 1)) ≤ 2 ^ 64 := by omega
  have haddr := bv64_stride_add p 96 len (by omega)
  rw [← haddr] at hm
  have h1 := region_merge_step (p := p + BitVec.ofNat 64 (96 * len)) (a := 96)
    (b := 96 * (cap - (len + 1))) (R := R) (m := m) hle (by framecalc using hm)
  rw [hsum] at h1; exact h1

private theorem region96_split_field {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 96 ⋆ R) m) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
       cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ cell64 (p + 48#64) w6 ⋆
       cell64 (p + 56#64) w7 ⋆ cell64 (p + 64#64) w8 ⋆ cell64 (p + 72#64) w9 ⋆
       cell64 (p + 80#64) w10 ⋆ cell64 (p + 88#64) w11 ⋆ R) m := by
  obtain ⟨m96, mR, rfl, hd, h96, hR⟩ := sep_iff.mp hm
  obtain ⟨ws, hlen, harr⟩ := region_to_array64 12 p (by decide) h96
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ |
    ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | simp at hlen | skip
  simp only [array64] at harr
  have h0 := sep_iff.mpr ⟨m96, mR, rfl, hd, harr, hR⟩
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, by framecalc using h0⟩

private theorem field_nf_oom_to_region96 {p w0 w1 w2 w7 w8 w9 w10 w11 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      FmpqPolySlot (p + 24#64) ⋆ cell64 (p + 56#64) w7 ⋆ cell64 (p + 64#64) w8 ⋆
      cell64 (p + 72#64) w9 ⋆ cell64 (p + 80#64) w10 ⋆ cell64 (p + 88#64) w11 ⋆ R) m) :
    ∃ D : BitVec 64 → Prop, (region p 96 ⋆ MemDom D ⋆ R) m := by
  have h24 : (region p 24 ⋆ (FmpqPolySlot (p + 24#64) ⋆ cell64 (p + 56#64) w7 ⋆
      cell64 (p + 64#64) w8 ⋆ cell64 (p + 72#64) w9 ⋆ cell64 (p + 80#64) w10 ⋆
      cell64 (p + 88#64) w11 ⋆ R)) m := by
    have ha : (array64 p [w0, w1, w2] ⋆ (FmpqPolySlot (p + 24#64) ⋆ cell64 (p + 56#64) w7 ⋆
        cell64 (p + 64#64) w8 ⋆ cell64 (p + 72#64) w9 ⋆ cell64 (p + 80#64) w10 ⋆
        cell64 (p + 88#64) w11 ⋆ R)) m := by simp only [array64]; framecalc using hm
    exact sep_mono (P' := region p 24) (fun _ hx => array64_to_region (by simp) hx) ha
  have h40 : (region (p + 56#64) 40 ⋆ (region p 24 ⋆ FmpqPolySlot (p + 24#64) ⋆ R)) m := by
    have ha : (array64 (p + 56#64) [w7, w8, w9, w10, w11] ⋆
        (region p 24 ⋆ FmpqPolySlot (p + 24#64) ⋆ R)) m := by
      simp only [array64]
      have ha1 : p + 56#64 + 8 = p + 64#64 := by rw [BitVec.add_assoc]; rfl
      have ha2 : p + 56#64 + 8 + 8 = p + 72#64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
      have ha3 : p + 56#64 + 8 + 8 + 8 = p + 80#64 := by
        rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
      have ha4 : p + 56#64 + 8 + 8 + 8 + 8 = p + 88#64 := by
        rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [ha4, ha3, ha2, ha1]; framecalc using h24
    exact sep_mono (P' := region (p + 56#64) 40) (fun _ hx => array64_to_region (by simp) hx) ha
  obtain ⟨mQp, mRest, rfl, hd, ⟨alloc, cPtr, hdW, n, ws, _, _, _, hQp⟩, hRest⟩ := sep_iff.mp
    (by framecalc using h40 : (FmpqPolySlot (p + 24#64) ⋆ _) m)
  obtain ⟨mArr, mHdr, huQ, hdQ, hArr, hHdr⟩ := sep_iff.mp
    (by framecalc using hQp : (array64 cPtr ws ⋆ (cell64 (p + 24#64) cPtr ⋆
      cell64 (p + 24#64 + 8#64) hdW ⋆ cell64 (p + 24#64 + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64 + 24#64) (BitVec.ofNat 64 alloc))) mQp)
  have hHdrReg : region (p + 24#64) 32 mHdr := by
    have ha : array64 (p + 24#64) [cPtr, hdW, BitVec.ofNat 64 n, BitVec.ofNat 64 alloc] mHdr := by
      simp only [array64]; framecalc using hHdr
    exact array64_to_region (by simp) ha
  have hDom : MemDom (fun k => k ∈ mArr) mArr := fun _ => Iff.rfl
  have htot := sep_iff.mpr ⟨mQp, mRest, rfl, hd,
    sep_iff.mpr ⟨mArr, mHdr, huQ, hdQ, hDom, hHdrReg⟩, hRest⟩
  have hm1 := region_merge_step (p := p) (a := 24) (b := 32) (m := mQp.union mRest) (by decide)
    (by framecalc using htot : (region p 24 ⋆ region (p + 24#64) 32 ⋆ _) (mQp.union mRest))
  have hm2 := region_merge_step (p := p) (a := 56) (b := 40) (m := mQp.union mRest) (by decide)
    (by framecalc using hm1 : (region p 56 ⋆ region (p + 56#64) 40 ⋆ _) (mQp.union mRest))
  exact ⟨fun k => k ∈ mArr, by framecalc using hm2⟩

private theorem fmpzPolyAt_to_reads_nf {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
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

private theorem caExtArrayAt_load_qqbar_reads {st : PoolState} {p : BitVec 64}
    {exts : List CaExtEntry} {i : Nat} {P : FmpzPoly} {z : CComplex}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < exts.length)
    (hk : (exts[i]'hi).kind = .qqbar P z) (hm : (CaExtArrayAt st p exts ⋆ R) m) :
    FmpzPolyReads st m (p + BitVec.ofNat 64 (224 * i) + 32#64) P := by
  obtain ⟨_, hs, _, _⟩ := caExtArrayAt_split_idx hi hm
  obtain ⟨mE, _, rfl, hd, ⟨_, _, hE⟩, _⟩ := sep_iff.mp hs
  rw [hk] at hE; dsimp only at hE
  obtain ⟨c, hs0, al, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    fmpzPolyAt_to_reads_nf (by framecalc using hE : (FmpzPolyAt st _ P ⋆ _) mE)
  exact ⟨c, hs0, al, a1, a2, a3, a4, a5, loadVal_of_memSub (memSub_union_left hd) a6,
    loadVal_of_memSub (memSub_union_left hd) a7, loadVal_of_memSub (memSub_union_left hd) a8,
    fun k hk' => loadVal_of_memSub (memSub_union_left hd) (a9 k hk')⟩

private theorem caCtxFullAt_load_ext_kind_nf {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {i : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < cs.exts.length) (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * i)) =
      some (caExtTag (cs.exts[i]'hi).kind) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨_, hs, _, _⟩ := caExtArrayAt_split_idx hi
    (by framecalc using hu : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m)
  obtain ⟨mE, _, rfl, hd, ⟨_, _, hE⟩, _⟩ := sep_iff.mp hs
  cases harg : (cs.exts[i]'hi).argIdx <;> rw [harg] at hE <;>
    exact loadVal_of_memSub (memSub_union_left hd) (loadVal_cell64 (by framecalc using hE))

private theorem caCtxFullAt_load_field_nf_ext {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {i e0 : Nat} {nfMod : FmpqPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < cs.fields.length)
    (hf : cs.fields[i]'hi = .nf e0 nfMod) (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ extPtr : BitVec 64,
      loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * i) + 8#64) = some 1#64 ∧
      loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * i) + 16#64) = some extPtr ∧
      loadVal m i64 extPtr = some (BitVec.ofNat 64 e0) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨_, hs, _, _⟩ := caFieldArrayAt_split_idx hi
    (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  rw [hf] at hs
  obtain ⟨mF, _, rfl, hd, ⟨extPtr, hF⟩, _⟩ := sep_iff.mp hs
  have hsub := memSub_union_left hd
  refine ⟨extPtr, loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hF)),
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hF)), ?_⟩
  simp only [array64] at hF
  exact loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hF))

private theorem bigIntListDenotes_getElem {st : PoolState} {hs : List (BitVec 64)} {zs : List Int}
    (h : BigIntListDenotes st hs zs) {k : Nat} (hk : k < zs.length) :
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

private theorem bigIntListDenotes_of_getElem {st : PoolState} {hs : List (BitVec 64)}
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

private theorem ca_store7_nf {p w0 w1 w2 w3 w4 w5 w6 v0 v1 v2 v3 v4 v5 v6 : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
      cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ cell64 (p + 48#64) w6 ⋆ F) m) :
    let m1 := storeMem m i64 p v0
    let m2 := storeMem m1 i64 (p + 8#64) v1
    let m3 := storeMem m2 i64 (p + 16#64) v2
    let m4 := storeMem m3 i64 (p + 24#64) v3
    let m5 := storeMem m4 i64 (p + 32#64) v4
    let m6 := storeMem m5 i64 (p + 40#64) v5
    let m7 := storeMem m6 i64 (p + 48#64) v6
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧
    (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆ cell64 (p + 24#64) v3 ⋆
     cell64 (p + 32#64) v4 ⋆ cell64 (p + 40#64) w5 ⋆ cell64 (p + 48#64) w6 ⋆ F) m5 ∧
    (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆ cell64 (p + 24#64) v3 ⋆
     cell64 (p + 32#64) v4 ⋆ cell64 (p + 40#64) v5 ⋆ cell64 (p + 48#64) w6 ⋆ F) m6 ∧
    (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆ cell64 (p + 24#64) v3 ⋆
     cell64 (p + 32#64) v4 ⋆ cell64 (p + 40#64) v5 ⋆ cell64 (p + 48#64) v6 ⋆ F) m7 := by
  dsimp only
  obtain ⟨ok0, s0⟩ := store_cell64 v0 (by framecalc using hm : (cell64 p w0 ⋆ _) m)
  obtain ⟨ok1, s1⟩ := store_cell64 v1 (by framecalc using s0 : (cell64 (p + 8#64) w1 ⋆ _)
    (storeMem m i64 p v0))
  obtain ⟨ok2, s2⟩ := store_cell64 v2 (by framecalc using s1 : (cell64 (p + 16#64) w2 ⋆ _)
    (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1))
  obtain ⟨ok3, s3⟩ := store_cell64 v3 (by framecalc using s2 : (cell64 (p + 24#64) w3 ⋆ _)
    (storeMem (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1) i64 (p + 16#64) v2))
  obtain ⟨ok4, s4⟩ := store_cell64 v4 (by framecalc using s3 : (cell64 (p + 32#64) w4 ⋆ _)
    (storeMem (storeMem (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1) i64 (p + 16#64) v2)
      i64 (p + 24#64) v3))
  obtain ⟨ok5, s5⟩ := store_cell64 v5 (by framecalc using s4 : (cell64 (p + 40#64) w5 ⋆ _)
    (storeMem (storeMem (storeMem (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1)
      i64 (p + 16#64) v2) i64 (p + 24#64) v3) i64 (p + 32#64) v4))
  obtain ⟨ok6, s6⟩ := store_cell64 v6 (by framecalc using s5 : (cell64 (p + 48#64) w6 ⋆ _)
    (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1)
      i64 (p + 16#64) v2) i64 (p + 24#64) v3) i64 (p + 32#64) v4) i64 (p + 40#64) v5))
  exact ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, by framecalc using s4, by framecalc using s5,
    by framecalc using s6⟩

private theorem ca_store5_nf {p w0 w1 w2 w3 w4 v0 v1 v2 v3 v4 : BitVec 64}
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

private theorem ca_nf_retire_eidxs {L : CaCtxLayout} {ctx eidxs w : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hm : (CaCtxFullAt L ctx st ar cs ⋆ cell64 eidxs w ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ R) m := by
  obtain ⟨F, hSp, hRe⟩ := caCtxFullAt_split_arena
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (cell64 eidxs w ⋆ R)) m)
  obtain ⟨mE, mRest, rfl, hd, hE, hRest⟩ := sep_iff.mp
    (by framecalc using hSp : (cell64 eidxs w ⋆ (FlintArenaAt L.arenaPtr ar ⋆ F ⋆ R)) m)
  let D : BitVec 64 → Prop := fun k => k ∈ mE
  have hDom : MemDom D mE := fun _ => Iff.rfl
  have hD : (FlintArenaAt L.arenaPtr ar ⋆ MemDom D ⋆ F ⋆ R) (mE.union mRest) := by
    have h0 := sep_iff.mpr ⟨mE, mRest, rfl, hd, hDom, hRest⟩
    framecalc using h0
  have hAr := arena_absorb_memDom (by framecalc using hD :
    (FlintArenaAt L.arenaPtr ar ⋆ MemDom D ⋆ (F ⋆ R)) (mE.union mRest))
  exact ⟨ar.retire D, ArenaState.Wf.retire har, ArenaState.Extends.retire ar D,
    hRe (ar.retire D) R (mE.union mRest) (by framecalc using hAr)⟩

/-- Helper frame for the context/field-tail state around `fmpq_poly_make_monic`. -/
private def CaNfMonicRest (L : CaCtxLayout) (ctx fidxOut eidxs extIdx wOld
    w7 w8 w9 w10 w11 : BitVec 64) (st : PoolState) (cs : CaCtxState) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  let fPtr := L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)
  cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
  cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
  cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆ region L.scrPtr L.scrCap ⋆
  cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆ cell64 (ctx + 16#64) L.qctxPtr ⋆
  cell64 (ctx + 24#64) L.extsPtr ⋆ cell64 (ctx + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
  cell64 (ctx + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctx + 48#64) L.fieldsPtr ⋆
  cell64 (ctx + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
  cell64 (ctx + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆ cell64 (ctx + 72#64) L.argsPtr ⋆
  cell64 (ctx + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
  cell64 (ctx + 88#64) (BitVec.ofNat 64 L.argCap) ⋆ cell64 (ctx + 96#64) cs.precLim ⋆
  cell64 (ctx + 104#64) cs.vietaLim ⋆ cell64 (ctx + 112#64) cs.trigForm ⋆
  CaExtArrayAt st L.extsPtr cs.exts ⋆
  region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length)) (224 * (L.extCap - cs.exts.length)) ⋆
  CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
  region (L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + 1)))
    (96 * (L.fieldCap - (cs.fields.length + 1))) ⋆
  CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆
  region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length)) (144 * (L.argCap - cs.args.length)) ⋆
  cell64 fPtr 1#64 ⋆ cell64 (fPtr + 8#64) 1#64 ⋆ cell64 (fPtr + 16#64) eidxs ⋆
  cell64 (fPtr + 56#64) w7 ⋆ cell64 (fPtr + 64#64) w8 ⋆ cell64 (fPtr + 72#64) w9 ⋆
  cell64 (fPtr + 80#64) w10 ⋆ cell64 (fPtr + 88#64) w11 ⋆
  cell64 eidxs extIdx ⋆ cell64 fidxOut wOld ⋆ R

private theorem ca_nf_monic_ok_pack {L : CaCtxLayout} {ctx fidxOut eidxs extIdx wOld
    w7 w8 w9 w10 w11 : BitVec 64} {st stM : PoolState} {arM : ArenaState} {cs : CaCtxState}
    {P : FmpzPoly} {z : CComplex} {M : FmpqPoly} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hwf : cs.Wf L) (hElt : extIdx.toNat < cs.exts.length)
    (hkE : (cs.exts[extIdx.toNat]'hElt).kind = .qqbar P z)
    (hFltCap : cs.fields.length < L.fieldCap) (hExtSt : st.Extends stM)
    (hq1 : L.scrCap < 2 ^ 58) (hq2 : 0 < L.scrPtr.toNat) (hq3 : L.scrPtr.toNat + L.scrCap < 2 ^ 64)
    (hMonM : qPolyIsMonic M) (hLenM : 2 ≤ M.length) (hEvM : evalQPolyC M z = (0, 0))
    (hm3 : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr stM arM ⋆
      FmpqPolyAt stM (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length) + 24#64) M ⋆
      CaNfMonicRest L ctx fidxOut eidxs extIdx wOld w7 w8 w9 w10 w11 st cs R) m3) :
    let fPtr := L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)
    let m3a := storeMem (storeMem (storeMem (storeMem (storeMem m3 i64 (fPtr + 56#64) 0#64)
      i64 (fPtr + 64#64) 0#64) i64 (fPtr + 72#64) 0#64) i64 (fPtr + 80#64) 0#64)
      i64 (fPtr + 88#64) 3#64
    let m3b := storeMem m3a i64 (ctx + 56#64) (BitVec.ofNat 64 cs.fields.length + 1#64)
    let mFin := storeMem m3b i64 fidxOut (BitVec.ofNat 64 cs.fields.length)
    let fNew : CaFieldEntry := .nf extIdx.toNat M
    let cs' : CaCtxState := { cs with fields := cs.fields ++ [fNew] }
    storeOk m3 i64 (fPtr + 56#64) ∧
    storeOk (storeMem m3 i64 (fPtr + 56#64) 0#64) i64 (fPtr + 64#64) ∧
    storeOk (storeMem (storeMem m3 i64 (fPtr + 56#64) 0#64) i64 (fPtr + 64#64) 0#64)
      i64 (fPtr + 72#64) ∧
    storeOk (storeMem (storeMem (storeMem m3 i64 (fPtr + 56#64) 0#64) i64 (fPtr + 64#64) 0#64)
      i64 (fPtr + 72#64) 0#64) i64 (fPtr + 80#64) ∧
    storeOk (storeMem (storeMem (storeMem (storeMem m3 i64 (fPtr + 56#64) 0#64)
      i64 (fPtr + 64#64) 0#64) i64 (fPtr + 72#64) 0#64) i64 (fPtr + 80#64) 0#64)
      i64 (fPtr + 88#64) ∧
    storeOk m3a i64 (ctx + 56#64) ∧ storeOk m3b i64 fidxOut ∧
    (CaCtxFullAt L ctx stM arM cs' ⋆
      cell64 fidxOut (BitVec.ofNat 64 cs.fields.length) ⋆ R) mFin := by
  dsimp only [CaNfMonicRest] at hm3 ⊢
  let fPtr := L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)
  have hflenLt : cs.fields.length < 2 ^ 64 := by
    have := hwf.1.2.2.2.2.2.2.1; have := hwf.2.2.1; omega
  have ha1 : fPtr + 56#64 + 8#64 = fPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : fPtr + 56#64 + 16#64 = fPtr + 72#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : fPtr + 56#64 + 24#64 = fPtr + 80#64 := by rw [BitVec.add_assoc]; rfl
  have ha4 : fPtr + 56#64 + 32#64 = fPtr + 88#64 := by rw [BitVec.add_assoc]; rfl
  obtain ⟨ok7, ok8, ok9, ok10, ok11, s11⟩ := ca_store5_nf (p := fPtr + 56#64) (m := m3)
    (v0 := 0#64) (v1 := 0#64) (v2 := 0#64) (v3 := 0#64) (v4 := 3#64)
    (by rw [ha1, ha2, ha3, ha4]; framecalc using hm3)
  simp only [ha1, ha2, ha3, ha4] at ok8 ok9 ok10 ok11 s11
  let m3a := storeMem (storeMem (storeMem (storeMem (storeMem m3 i64 (fPtr + 56#64) 0#64)
    i64 (fPtr + 64#64) 0#64) i64 (fPtr + 72#64) 0#64) i64 (fPtr + 80#64) 0#64)
    i64 (fPtr + 88#64) 3#64
  obtain ⟨okFL, sFL⟩ := store_cell64 (BitVec.ofNat 64 cs.fields.length + 1#64)
    (by dsimp only [m3a]; framecalc using s11 :
      (cell64 (ctx + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆ _) m3a)
  let m3b := storeMem m3a i64 (ctx + 56#64) (BitVec.ofNat 64 cs.fields.length + 1#64)
  obtain ⟨okFO, sFO⟩ := store_cell64 (BitVec.ofNat 64 cs.fields.length)
    (by dsimp only [m3b]; framecalc using sFL : (cell64 fidxOut wOld ⋆ _) m3b)
  let mFin := storeMem m3b i64 fidxOut (BitVec.ofNat 64 cs.fields.length)
  refine ⟨ok7, ok8, ok9, ok10, ok11, okFL, okFO, ?_⟩
  let fNew : CaFieldEntry := .nf extIdx.toNat M
  let cs' : CaCtxState := { cs with fields := cs.fields ++ [fNew] }
  have hWe := hwf.2.2.2.2.2.1 extIdx.toNat hElt
  have hfWf : fNew.Wf cs.exts := by
    refine ⟨⟨fun e he => ?_, fun _ hg => by
      simp [fNew, CaFieldEntry.toRef, List.getElem?_eq_getElem hElt] at hg⟩,
      P, z, cs.exts[extIdx.toNat]'hElt, List.getElem?_eq_getElem hElt, hkE, hMonM, hLenM, hEvM⟩
    simp only [fNew, CaFieldEntry.toRef, List.getElem?_eq_getElem hElt, List.mem_singleton] at he
    subst he; exact hWe.1
  have hwf' := caCtxState_wf_append_field hwf hFltCap hfWf (by dsimp only [fNew]; intro h; cases h)
  have hFldOne := sep_mono (P' := CaFieldFullAt stM fPtr fNew)
    (fun _ hx => ⟨eidxs, by
      simp only [array64]; rw [bv64_ofNat_toNat_eq]; framecalc using hx⟩)
    (by dsimp only [mFin]; framecalc using sFO :
      ((cell64 fPtr 1#64 ⋆ cell64 (fPtr + 8#64) 1#64 ⋆ cell64 (fPtr + 16#64) eidxs ⋆
        cell64 eidxs extIdx ⋆ FmpqPolyAt stM (fPtr + 24#64) M ⋆ cell64 (fPtr + 56#64) 0#64 ⋆
        cell64 (fPtr + 64#64) 0#64 ⋆ cell64 (fPtr + 72#64) 0#64 ⋆
        cell64 (fPtr + 80#64) 0#64 ⋆ cell64 (fPtr + 88#64) 3#64) ⋆ _) mFin)
  have hMonoE := sep_mono (P' := CaExtArrayAt stM L.extsPtr cs.exts)
    (fun _ hx => CaExtArrayAt.mono hExtSt hx)
    (by framecalc using hFldOne : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) mFin)
  have hMonoF := sep_mono (P' := CaFieldArrayAt stM L.fieldsPtr cs.fields)
    (fun _ hx => CaFieldArrayAt.mono hExtSt hx)
    (by framecalc using hMonoE : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) mFin)
  have hMonoA := sep_mono (P' := CaArgArrayAt stM L.argsPtr cs.args cs.argSnap 0)
    (fun _ hx => CaArgArrayAt.mono hExtSt hx)
    (by framecalc using hMonoF : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mFin)
  have hFArr := sep_mono (P' := CaFieldArrayAt stM L.fieldsPtr cs'.fields)
    (fun m0 hx => caFieldArrayAt_append.mpr (by
      have h1 : (CaFieldArrayAt stM L.fieldsPtr cs.fields ⋆ CaFieldArrayAt stM fPtr [fNew]) m0 := by
        simp only [CaFieldArrayAt]; framecalc using hx
      exact h1))
    (by framecalc using hMonoA :
      ((CaFieldArrayAt stM L.fieldsPtr cs.fields ⋆ CaFieldFullAt stM fPtr fNew) ⋆ _) mFin)
  have hFlenEq : BitVec.ofNat 64 cs.fields.length + 1#64 = BitVec.ofNat 64 cs'.fields.length := by
    dsimp only [cs']; simp only [List.length_append, List.length_singleton]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
    have := hwf.1.2.2.2.2.2.2.1
    rw [Nat.mod_eq_of_lt hflenLt, Nat.mod_eq_of_lt (by omega)]
  rw [hFlenEq] at hFArr
  have hQpack := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
    (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap) (m := mFin)
    hq1 hq2 hq3 (by
      have huP := sep_mono (P' := cell64 L.polyPtr L.poolPtr ⋆
        cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ BiPool.At L.poolPtr stM ⋆
        FlintArenaAt L.arenaPtr arM) (fun _ hx => hx)
        (by framecalc using hFArr : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr stM arM ⋆ _) mFin)
      framecalc using huP)
  have hCtx' := caCtxFullAt_pack (L := L) (ctxPtr := ctx) (st := stM) (ar := arM) (cs := cs')
    (R := cell64 fidxOut (BitVec.ofNat 64 cs.fields.length) ⋆ R) (m := mFin) hwf' (by
      dsimp only [cs'] at hQpack ⊢
      simp only [List.length_append, List.length_singleton] at hQpack ⊢
      framecalc using hQpack)
  dsimp only [mFin, m3b, m3a, fPtr] at hCtx' ⊢; framecalc using hCtx'

private theorem ca_nf_monic_oom_pack {L : CaCtxLayout} {ctx fidxOut eidxs extIdx wOld
    w7 w8 w9 w10 w11 : BitVec 64} {st stM : PoolState} {arM : ArenaState} {cs : CaCtxState}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hwf : cs.Wf L) (hFltCap : cs.fields.length < L.fieldCap) (hExtSt : st.Extends stM)
    (harM : arM.Wf) (hq1 : L.scrCap < 2 ^ 58) (hq2 : 0 < L.scrPtr.toNat)
    (hq3 : L.scrPtr.toNat + L.scrCap < 2 ^ 64)
    (hm3 : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr stM arM ⋆
      FmpqPolySlot (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length) + 24#64) ⋆
      CaNfMonicRest L ctx fidxOut eidxs extIdx wOld w7 w8 w9 w10 w11 st cs R) m3) :
    ∃ arR : ArenaState, arR.Wf ∧ arM.Extends arR ∧
      (CaCtxFullAt L ctx stM arR cs ⋆ cell64 fidxOut wOld ⋆ R) m3 := by
  dsimp only [CaNfMonicRest] at hm3
  let fPtr := L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)
  obtain ⟨D, hReg⟩ := field_nf_oom_to_region96 (by framecalc using hm3 :
    (cell64 fPtr 1#64 ⋆ cell64 (fPtr + 8#64) 1#64 ⋆ cell64 (fPtr + 16#64) eidxs ⋆
     FmpqPolySlot (fPtr + 24#64) ⋆ cell64 (fPtr + 56#64) w7 ⋆ cell64 (fPtr + 64#64) w8 ⋆
     cell64 (fPtr + 72#64) w9 ⋆ cell64 (fPtr + 80#64) w10 ⋆ cell64 (fPtr + 88#64) w11 ⋆ _) m3)
  have hTail := region_field_tail_merge hFltCap hwf.1.2.2.2.2.2.2.1 (by framecalc using hReg :
    (region fPtr 96 ⋆ region (L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + 1)))
      (96 * (L.fieldCap - (cs.fields.length + 1))) ⋆ _) m3)
  have hU := sep_mono (P' := cell64 L.polyPtr L.poolPtr ⋆
      cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ BiPool.At L.poolPtr stM ⋆
      FlintArenaAt L.arenaPtr arM) (fun _ hx => hx)
    (by framecalc using hTail : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr stM arM ⋆ _) m3)
  have hAr1 := arena_absorb_memDom (by framecalc using hU :
    (FlintArenaAt L.arenaPtr arM ⋆ MemDom D ⋆ _) m3)
  have hMonoE := sep_mono (P' := CaExtArrayAt stM L.extsPtr cs.exts)
    (fun _ hx => CaExtArrayAt.mono hExtSt hx)
    (by framecalc using hAr1 : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m3)
  have hMonoF := sep_mono (P' := CaFieldArrayAt stM L.fieldsPtr cs.fields)
    (fun _ hx => CaFieldArrayAt.mono hExtSt hx)
    (by framecalc using hMonoE : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m3)
  have hMonoA := sep_mono (P' := CaArgArrayAt stM L.argsPtr cs.args cs.argSnap 0)
    (fun _ hx => CaArgArrayAt.mono hExtSt hx)
    (by framecalc using hMonoF : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) m3)
  have hQpack := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
    (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap) (m := m3)
    hq1 hq2 hq3 (by framecalc using hMonoA)
  have hCtx0 := caCtxFullAt_pack (L := L) (ctxPtr := ctx) (st := stM) (ar := arM.retire D)
    (cs := cs) (R := cell64 eidxs extIdx ⋆ cell64 fidxOut wOld ⋆ R) (m := m3) hwf
    (by framecalc using hQpack)
  obtain ⟨arR, harR, hEAR, hCR⟩ := ca_nf_retire_eidxs (ArenaState.Wf.retire harM)
    (by framecalc using hCtx0 :
      (CaCtxFullAt L ctx stM (arM.retire D) cs ⋆ cell64 eidxs extIdx ⋆
        (cell64 fidxOut wOld ⋆ R)) m3)
  exact ⟨arR, harR, ArenaState.Extends.trans (ArenaState.Extends.retire arM D) hEAR,
    by framecalc using hCR⟩

public section

/-! ## 12. `ca_ctx_field_nf_from_ext_wp` -/

theorem ca_ctx_field_nf_from_ext_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hMonic : Γ.Has "fmpq_poly_make_monic" fmpqPolyMakeMonicRawSpec) :
    ∀ xs m Q X, caCtxFieldNfFromExtFullSpec xs m Q X →
      Func.wp Γ ca_ctx_field_nf_from_ext.body xs m Q X := by
  rintro ⟨ctx, fidxOut, extIdx, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, wOld, R, hst, har, hm, hQ⟩
  have hwf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have helenLt : cs.exts.length < 2 ^ 64 := by have := hwf.1.2.2.2.2.1; have := hwf.2.1; omega
  have hflenLt : cs.fields.length < 2 ^ 64 := by
    have := hwf.1.2.2.2.2.2.2.1; have := hwf.2.2.1; omega
  have hfcapLt : L.fieldCap < 2 ^ 64 := by have := hwf.1.2.2.2.2.2.2.1; omega
  have helenNat : (BitVec.ofNat 64 cs.exts.length).toNat = cs.exts.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt helenLt]
  have hflenNat : (BitVec.ofNat 64 cs.fields.length).toNat = cs.fields.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hflenLt]
  have hfcapNat : (BitVec.ofNat 64 L.fieldCap).toNat = L.fieldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfcapLt]
  have hRet0 : ∀ (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (CaCtxFullAt L ctx st' ar' cs ⋆ cell64 fidxOut wOld ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' m' hst' hESt har' hEAr hm' =>
      (hQ 0#64 st' ar' cs 0 m' (Or.inl rfl)
        ⟨hst', hESt, har', hEAr, CaCtxState.Extends.refl cs, id, id⟩ rfl).2 rfl hm'
  dsimp only [Func.wp, ca_ctx_field_nf_from_ext, ca_ctx_field_nf_from_ext_body]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_load]; dsimp only [Arg.val]
  refine ⟨BitVec.ofNat 64 cs.exts.length, caCtxFullAt_load_extLen (by framecalc using hm), ?_⟩
  fbranch hEge hElt
  · exact hRet0 st ar m hst (PoolState.Extends.refl st) har (ArenaState.Extends.refl ar) hm
  · rw [helenNat] at hElt
    have hldK : loadVal m i64 (L.extsPtr + extIdx * 224#64) =
        some (caExtTag (cs.exts[extIdx.toNat]'hElt).kind) := by
      have h0 := caCtxFullAt_load_ext_kind_nf (m := m) hElt (by framecalc using hm)
      rw [← bv64_mul_nat_ofNat 224 extIdx.toNat, bv64_ofNat_toNat_eq] at h0; exact h0
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_load]; dsimp only [Arg.val]
    refine ⟨L.extsPtr, caCtxFullAt_load_exts (by framecalc using hm), ?_⟩
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_load]; dsimp only [Arg.val]
    refine ⟨caExtTag (cs.exts[extIdx.toNat]'hElt).kind, hldK, ?_⟩
    fbranch hNotQq hIsQq
    · exact hRet0 st ar m hst (PoolState.Extends.refl st) har (ArenaState.Extends.refl ar) hm
    · cases hkE : (cs.exts[extIdx.toNat]'hElt).kind with
      | constPi | constLog2 | expOf _ | logOf _ | sqrtOf _ | atanOf _ | atanhOf _ =>
        rw [hkE] at hIsQq; simp [caExtTag] at hIsQq
      | qqbar P z =>
        have hWe := hwf.2.2.2.2.2.1 extIdx.toNat hElt
        have hPev : evalZPolyC P z = (0, 0) := by have := hWe.1; rw [hkE] at this; exact this.2
        have hPnorm : zPolyIsNormal P := by have := hWe.2.2; rw [hkE] at this; exact this.2.1
        have hPlen2 : 2 ≤ P.length := by have := hWe.2.2; rw [hkE] at this; exact this.2.2.1
        fwhile_vars (μ := fun i => cs.fields.length - i.toNat)
          (inv := fun i ml => ml = m ∧ i.toNat ≤ cs.fields.length)
        · rintro ⟨hml, hile⟩; subst ml
          rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
          rw [wp_load]; dsimp only [Arg.val]
          refine ⟨BitVec.ofNat 64 cs.fields.length,
            caCtxFullAt_load_fieldLen (by framecalc using hm), ?_⟩
          fbranch hilt hige
          · rw [hflenNat] at hilt
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hldFK : loadVal m i64 (L.fieldsPtr + i * 96#64) =
                some (caFieldKindBv (cs.fields[i.toNat]'hilt)) := by
              have h0 := caCtxFullAt_load_field_kind (m := m) hilt (by framecalc using hm)
              rw [← bv64_mul_nat_ofNat 96 i.toNat, bv64_ofNat_toNat_eq] at h0; exact h0
            rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
            rw [wp_load]; dsimp only [Arg.val]
            refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (by framecalc using hm), ?_⟩
            rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
            rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
            refine wp_join0 (fun m' => m' = m)
              (fun _ (m' : Mem 64) (hm' : m' = m) => by
                subst m'; wp_unfold; exact hBack (i + 1#64) m (by rw [hi1]; omega)
                  ⟨rfl, by rw [hi1]; omega⟩)
              (fun J hJ => ?_)
            wp_unfold; refine ⟨caFieldKindBv (cs.fields[i.toNat]'hilt), hldFK, ?_⟩
            fbranch hNf hNotNf
            · cases hfI : cs.fields[i.toNat]'hilt with
              | qq | mpoly _ _ _ _ _ => rw [hfI] at hNf; simp [caFieldKindBv] at hNf
              | nf e0 nfMod =>
                obtain ⟨extPtr, hldLen, hldExtP, hldE0⟩ :=
                  caCtxFullAt_load_field_nf_ext (m := m) hilt hfI (by framecalc using hm)
                rw [← bv64_mul_nat_ofNat 96 i.toNat, bv64_ofNat_toNat_eq] at hldLen hldExtP
                refine ⟨1#64, hldLen, ?_⟩
                fbranch _h1 hbad1
                · refine ⟨extPtr, hldExtP, BitVec.ofNat 64 e0, by simpa using hldE0, ?_⟩
                  fbranch hEqE hNeE
                  · have he0Lt : e0 < cs.exts.length := by
                      have hfw := hwf.2.2.2.2.2.2.1 (.nf e0 nfMod) (hfI ▸ List.getElem_mem hilt)
                      obtain ⟨_, _, _, hget, _⟩ := hfw.2
                      apply Classical.byContradiction; intro h
                      rw [List.getElem?_eq_none (by omega)] at hget; cases hget
                    have he0Eq : e0 = extIdx.toNat := by
                      have h := congrArg BitVec.toNat hEqE
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; exact h
                    obtain ⟨hok, hstOut⟩ := store_cell64 i
                      (by framecalc using hm : (cell64 fidxOut wOld ⋆ _) m)
                    refine ⟨hok, ?_⟩
                    rw [← bv64_ofNat_toNat_eq i] at hstOut
                    exact (hQ 1#64 st ar cs i.toNat _ (Or.inr rfl)
                      ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar,
                       CaCtxState.Extends.refl cs, id, id⟩ rfl).1 rfl
                      ⟨nfMod, by rw [List.getElem?_eq_getElem hilt, hfI, he0Eq]⟩
                      (by framecalc using hstOut)
                  · exact hJ m rfl
                · exact absurd rfl hbad1
            · exact hJ m rfl
          · rw [hflenNat] at hige
            rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
            rw [wp_load]; dsimp only [Arg.val]
            refine ⟨BitVec.ofNat 64 cs.fields.length,
              caCtxFullAt_load_fieldLen (by framecalc using hm), ?_⟩
            rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
            rw [wp_load]; dsimp only [Arg.val]
            refine ⟨BitVec.ofNat 64 L.fieldCap,
              caCtxFullAt_load_fieldCap (by framecalc using hm), ?_⟩
            fbranch hFfull hFroom
            · exact hRet0 st ar m hst (PoolState.Extends.refl st) har
                (ArenaState.Extends.refl ar) hm
            · rw [hflenNat, hfcapNat] at hFroom
              have hFltCap : cs.fields.length < L.fieldCap := by omega
              rw [wp_load]; dsimp only [Arg.val]
              refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm), ?_⟩
              rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
              rw [wp_load]; dsimp only [Arg.val]
              refine ⟨L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
              obtain ⟨FA1, hSpA1, hReA1⟩ := caCtxFullAt_split_arena
                (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (cell64 fidxOut wOld ⋆ R)) m)
              refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
              refine ⟨ar, FA1 ⋆ cell64 fidxOut wOld ⋆ R, har, by framecalc using hSpA1,
                fun eidxs m1 hA1 => ?_⟩
              dsimp only; rcases hA1 with ⟨rfl, hm1⟩ | ⟨_, hneE, _, har1, hEA1, hm1⟩
              · fbranch _h0 hbad0
                · exact hRet0 st ar m1 hst (PoolState.Extends.refl st) har
                    (ArenaState.Extends.refl ar) (by
                      have h := hReA1 ar (cell64 fidxOut wOld ⋆ R) m1 (by framecalc using hm1)
                      framecalc using h)
                · exact absurd rfl hbad0
              · fbranch hbad0 _hne0
                · exact absurd hbad0 hneE
                · have hCtx1 := hReA1 (ar.bump 8) (region eidxs 8 ⋆ cell64 fidxOut wOld ⋆ R) m1
                    (by framecalc using hm1)
                  obtain ⟨mE0, mRestE, huE0, hdE0, hE0, hRestE⟩ := sep_iff.mp
                    (by framecalc using hCtx1 : (region eidxs 8 ⋆ _) m1)
                  obtain ⟨wE0, hwE0⟩ := region8_to_cell64 hE0
                  have hm1C := sep_iff.mpr ⟨mE0, mRestE, huE0, hdE0, hwE0, hRestE⟩
                  obtain ⟨okE, sE⟩ := store_cell64 extIdx
                    (by framecalc using hm1C : (cell64 eidxs wE0 ⋆ _) m1)
                  let m1a := storeMem m1 i64 eidxs extIdx
                  have hCtx1a : (CaCtxFullAt L ctx st (ar.bump 8) cs ⋆ cell64 eidxs extIdx ⋆
                      cell64 fidxOut wOld ⋆ R) m1a := by dsimp only [m1a]; framecalc using sE
                  obtain ⟨_, hu1a⟩ := caCtxFullAt_unpack
                    (by framecalc using hCtx1a : (CaCtxFullAt L ctx st (ar.bump 8) cs ⋆ _) m1a)
                  obtain ⟨_, _, alP, _, hlenP, hleP, hlt58P, _, _, hldPlen, _, _⟩ :=
                    caExtArrayAt_load_qqbar_reads hElt hkE
                      (by framecalc using hu1a : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m1a)
                  have hPlt58 : P.length < 2 ^ 58 := by omega
                  have hPnat : (BitVec.ofNat 64 P.length).toNat = P.length := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hzpEq : L.extsPtr + extIdx * 224 + 32 =
                      L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 32#64 := by
                    rw [show (224 : BitVec 64) = 224#64 from rfl,
                        show (32 : BitVec 64) = 32#64 from rfl,
                        ← bv64_mul_nat_ofNat 224 extIdx.toNat, bv64_ofNat_toNat_eq]
                  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                  simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
                  rw [show eidxs + (0 : BitVec 64) * 8 = eidxs by simp]
                  rw [wp_store]; dsimp only [Arg.val]; refine ⟨okE, ?_⟩
                  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                  rw [wp_load]; dsimp only [Arg.val]
                  refine ⟨L.extsPtr,
                    caCtxFullAt_load_exts (by dsimp only [m1a] at hCtx1a; framecalc using hCtx1a),
                    ?_⟩
                  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                  rw [wp_load]; dsimp only [Arg.val]
                  refine ⟨BitVec.ofNat 64 P.length, by rw [hzpEq]; exact hldPlen, ?_⟩
                  fbranch hbad2 _hge2
                  · rw [hPnat, show (2 : BitVec 64).toNat = 2 from rfl] at hbad2; omega
                  · rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                    rw [wp_load]; dsimp only [Arg.val]
                    refine ⟨BitVec.ofNat 64 P.length, by rw [hzpEq]; exact hldPlen, ?_⟩
                    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                    obtain ⟨FA2, hSpA2, hReA2⟩ := caCtxFullAt_split_arena
                      (by framecalc using hCtx1a :
                        (CaCtxFullAt L ctx st (ar.bump 8) cs ⋆
                          (cell64 eidxs extIdx ⋆ cell64 fidxOut wOld ⋆ R)) m1a)
                    have hAlEq : (((if (BitVec.ofNat 64 P.length * (8 : BitVec 64)).toNat = 0 then 8
                        else (BitVec.ofNat 64 P.length * (8 : BitVec 64)).toNat) + 7) / 8) * 8 =
                        8 * P.length := by
                      have hm8 : (BitVec.ofNat 64 P.length * (8 : BitVec 64)).toNat =
                          8 * P.length := by
                        rw [BitVec.toNat_mul, hPnat, show (8 : BitVec 64).toNat = 8 from rfl,
                          Nat.mod_eq_of_lt (by omega)]; omega
                      rw [hm8]; split <;> omega
                    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
                    refine ⟨ar.bump 8, FA2 ⋆ cell64 eidxs extIdx ⋆ cell64 fidxOut wOld ⋆ R, har1,
                      by dsimp only [m1a] at hSpA2; framecalc using hSpA2, fun nc m2 hA2 => ?_⟩
                    dsimp only; rw [hAlEq] at hA2
                    rcases hA2 with ⟨rfl, hm2⟩ | ⟨_, hneNc, _, har2, hEA2, hm2⟩
                    · fbranch _h0 hbad0
                      · have hC2 := hReA2 (ar.bump 8)
                          (cell64 eidxs extIdx ⋆ cell64 fidxOut wOld ⋆ R) m2
                          (by framecalc using hm2)
                        obtain ⟨arR, harR, hEAR, hCR⟩ := ca_nf_retire_eidxs har1
                          (by framecalc using hC2 : (CaCtxFullAt L ctx st (ar.bump 8) cs ⋆
                            cell64 eidxs extIdx ⋆ (cell64 fidxOut wOld ⋆ R)) m2)
                        exact hRet0 st arR m2 hst (PoolState.Extends.refl st) harR
                          (ArenaState.Extends.trans hEA1 hEAR) (by framecalc using hCR)
                      · exact absurd rfl hbad0
                    · fbranch hbad0 _hne0
                      · exact absurd hbad0 hneNc
                      · let ar2 := (ar.bump 8).bump (8 * P.length)
                        have hEA12 : ar.Extends ar2 := ArenaState.Extends.trans hEA1 hEA2
                        have hCtx2 := hReA2 ar2 (region nc (8 * P.length) ⋆ cell64 eidxs extIdx ⋆
                          cell64 fidxOut wOld ⋆ R) m2 (by framecalc using hm2)
                        obtain ⟨mNc, mRestN, huNc, hdNc, hNcReg, hRestN⟩ := sep_iff.mp
                          (by framecalc using hCtx2 : (region nc (8 * P.length) ⋆ _) m2)
                        obtain ⟨ws0, hws0Len, hws0Arr⟩ :=
                          region_to_array64 P.length nc (by omega) hNcReg
                        have hm2Arr : (CaCtxFullAt L ctx st ar2 cs ⋆ array64 nc ws0 ⋆
                            cell64 eidxs extIdx ⋆ cell64 fidxOut wOld ⋆ R) m2 := by
                          have h0 := sep_iff.mpr ⟨mNc, mRestN, huNc, hdNc, hws0Arr, hRestN⟩
                          framecalc using h0
                        fwhile_vars (μ := fun j => P.length - j.toNat)
                          (inv := fun j ml => j.toNat ≤ P.length ∧ ∃ ws : List (BitVec 64),
                            ws.length = P.length ∧
                            (∀ (k : Nat) (_ : k < j.toNat) (h1 : k < ws.length) (h2 : k < P.length),
                              BigInt.Denotes st (ws[k]'h1) (P[k]'h2)) ∧
                            (CaCtxFullAt L ctx st ar2 cs ⋆ array64 nc ws ⋆
                              cell64 eidxs extIdx ⋆ cell64 fidxOut wOld ⋆ R) ml)
                        · rintro ⟨hjle, ws, hwsLen, hwsDen, hml⟩
                          obtain ⟨_, huL⟩ := caCtxFullAt_unpack
                            (by framecalc using hml : (CaCtxFullAt L ctx st ar2 cs ⋆ _) ml)
                          obtain ⟨cP, hsI, _, _, hlenI, _, _, hdenI, hldCI, hldLI, _, hldArrI⟩ :=
                            caExtArrayAt_load_qqbar_reads hElt hkE
                              (by framecalc using huL : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) ml)
                          rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                          rw [wp_load]; dsimp only [Arg.val]
                          refine ⟨BitVec.ofNat 64 P.length, by rw [hzpEq]; exact hldLI, ?_⟩
                          fbranch hjlt hjge
                          · rw [hPnat] at hjlt
                            have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
                              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            have hltHs : j.toNat < hsI.length := by omega
                            have hldEl : loadVal ml i64 (cP + j * 8#64) =
                                some (hsI[j.toNat]'hltHs) := by
                              have h0 := hldArrI j.toNat hltHs
                              rw [← bv64_mul_nat_ofNat 8 j.toNat, bv64_ofNat_toNat_eq] at h0
                              exact h0
                            obtain ⟨okSt, hSt⟩ := store_array64 (hsI[j.toNat]'hltHs) (i := j.toNat)
                              (by omega) (by framecalc using hml : (array64 nc ws ⋆ _) ml)
                            have hncEq : nc + j * (8 : BitVec 64) =
                                nc + BitVec.ofNat 64 (8 * j.toNat) := by
                              rw [show (8 : BitVec 64) = 8#64 from rfl,
                                ← bv64_mul_nat_ofNat 8 j.toNat, bv64_ofNat_toNat_eq]
                            wp_unfold
                            refine ⟨cP, by rw [hzpEq]; exact hldCI,
                              hsI[j.toNat]'hltHs, hldEl, by rw [hncEq]; exact okSt, ?_⟩
                            rw [hncEq]
                            refine hBack (j + 1#64) _ (by rw [hj1]; omega)
                              ⟨by rw [hj1]; omega, ws.set j.toNat (hsI[j.toNat]'hltHs),
                               by simp [hwsLen], fun k hk h1 h2 => ?_, by framecalc using hSt⟩
                            by_cases hkj : k = j.toNat
                            · subst hkj; rw [List.getElem_set_self (by omega)]
                              exact (bigIntListDenotes_getElem hdenI hjlt).2
                            · rw [List.getElem_set_ne (by omega)]
                              exact hwsDen k (by rw [hj1] at hk; omega) (by omega) h2
                          · rw [hPnat] at hjge
                            have hDenAll : BigIntListDenotes st ws P :=
                              bigIntListDenotes_of_getElem hwsLen fun k hk =>
                                hwsDen k (by omega) (by omega) hk
                            have hSpF := region_field_tail_split hFltCap hwf.1.2.2.2.2.2.2.1
                              (by framecalc using huL :
                                (region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
                                  (96 * (L.fieldCap - cs.fields.length)) ⋆ _) ml)
                            obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hFCells⟩ :=
                              region96_split_field (by framecalc using hSpF :
                                (region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
                                  96 ⋆ _) ml)
                            let fPtr := L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)
                            have hfPtrEq : L.fieldsPtr + BitVec.ofNat 64 cs.fields.length * 96 =
                                fPtr := by
                              dsimp only [fPtr]
                              exact congrArg (L.fieldsPtr + ·)
                                (bv64_mul_nat_ofNat 96 cs.fields.length)
                            obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, s4, s5, s6⟩ := ca_store7_nf
                              (v0 := 1#64) (v1 := 1#64) (v2 := eidxs) (v3 := nc) (v4 := 3#64)
                              (v5 := BitVec.ofNat 64 P.length) (v6 := BitVec.ofNat 64 P.length)
                              (by framecalc using hFCells :
                                (cell64 fPtr w0 ⋆ cell64 (fPtr + 8#64) w1 ⋆
                                 cell64 (fPtr + 16#64) w2 ⋆ cell64 (fPtr + 24#64) w3 ⋆
                                 cell64 (fPtr + 32#64) w4 ⋆ cell64 (fPtr + 40#64) w5 ⋆
                                 cell64 (fPtr + 48#64) w6 ⋆ _) ml)
                            let mS4 := storeMem (storeMem (storeMem (storeMem (storeMem ml i64
                              fPtr 1#64) i64 (fPtr + 8#64) 1#64) i64 (fPtr + 16#64) eidxs)
                              i64 (fPtr + 24#64) nc) i64 (fPtr + 32#64) 3#64
                            let mS5 := storeMem mS4 i64 (fPtr + 40#64) (BitVec.ofNat 64 P.length)
                            let mS6 := storeMem mS5 i64 (fPtr + 48#64) (BitVec.ofNat 64 P.length)
                            have hldL5 : loadVal mS4 i64 (L.extsPtr + extIdx * 224 + 32 + 8) =
                                some (BitVec.ofNat 64 P.length) := by
                              obtain ⟨_, _, _, _, _, _, _, _, _, hL, _, _⟩ :=
                                caExtArrayAt_load_qqbar_reads hElt hkE
                                  (by dsimp only [mS4]; framecalc using s4 :
                                    (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) mS4)
                              rw [hzpEq]; exact hL
                            have hldL6 : loadVal mS5 i64 (L.extsPtr + extIdx * 224 + 32 + 8) =
                                some (BitVec.ofNat 64 P.length) := by
                              obtain ⟨_, _, _, _, _, _, _, _, _, hL, _, _⟩ :=
                                caExtArrayAt_load_qqbar_reads hElt hkE
                                  (by dsimp only [mS5, mS4]; framecalc using s5 :
                                    (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) mS5)
                              rw [hzpEq]; exact hL
                            obtain ⟨hq1, hq2, hq3, hQ6⟩ := caQqbarCtxPtrs_unpack (m := mS6)
                              (by dsimp only [mS6, mS5, mS4]; framecalc using s6 :
                                (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr
                                  L.scrPtr L.scrCap st ar2 ⋆ _) mS6)
                            have hPolyP6 : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar2 ⋆
                                FmpqPolyRawAt st (fPtr + 24#64) P 1 ⋆
                                CaNfMonicRest L ctx fidxOut eidxs extIdx wOld
                                  w7 w8 w9 w10 w11 st cs R) mS6 := by
                              have hOneDen : BigInt.Denotes st 3#64 1 :=
                                Or.inl ⟨by unfold isInlineInt; omega,
                                  by unfold encodeInline; decide⟩
                              have hRaw := sep_mono (P' := FmpqPolyRawAt st (fPtr + 24#64) P 1)
                                (fun _ hx => ⟨nc, 3#64, ws, [], by decide, hwsLen,
                                  by simp [hwsLen]; omega, hDenAll, hOneDen, by
                                    rw [show fPtr + 24#64 + 8#64 = fPtr + 32#64 by
                                      rw [BitVec.add_assoc]; rfl,
                                      show fPtr + 24#64 + 16#64 = fPtr + 40#64 by
                                      rw [BitVec.add_assoc]; rfl,
                                      show fPtr + 24#64 + 24#64 = fPtr + 48#64 by
                                      rw [BitVec.add_assoc]; rfl]
                                    simp only [List.append_nil]; framecalc using hx⟩)
                                (by framecalc using hQ6 : ((cell64 (fPtr + 24#64) nc ⋆
                                  cell64 (fPtr + 32#64) 3#64 ⋆
                                  cell64 (fPtr + 40#64) (BitVec.ofNat 64 P.length) ⋆
                                  cell64 (fPtr + 48#64) (BitVec.ofNat 64 P.length) ⋆
                                  array64 nc ws) ⋆ _) mS6)
                              have hPC := sep_mono
                                (P' := CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar2)
                                (fun _ hx => by unfold CaPolyCtxPtrs; framecalc using hx)
                                (by framecalc using hRaw : ((cell64 L.polyPtr L.poolPtr ⋆
                                  cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ BiPool.At L.poolPtr st ⋆
                                  FlintArenaAt L.arenaPtr ar2) ⋆ _) mS6)
                              dsimp only [CaNfMonicRest]; framecalc using hPC
                            wp_unfold
                            refine ⟨BitVec.ofNat 64 cs.fields.length,
                              loadVal_cell64 (by framecalc using huL),
                              L.fieldsPtr, loadVal_cell64 (by framecalc using huL), ?_⟩
                            rw [hfPtrEq]
                            refine ⟨ok0, ok1, ok2, ok3, ok4,
                              BitVec.ofNat 64 P.length, hldL5, ok5,
                              BitVec.ofNat 64 P.length, hldL6, ok6,
                              L.polyPtr, loadVal_cell64
                                (by dsimp only [mS6, mS5, mS4] at hQ6; framecalc using hQ6), ?_⟩
                            refine wp_call_spec hMonic ?_; dsimp only [vals, Arg.val]
                            refine ⟨L.poolPtr, L.arenaPtr, st, ar2, P, 1,
                              CaNfMonicRest L ctx fidxOut eidxs extIdx wOld
                                w7 w8 w9 w10 w11 st cs R,
                              rfl, hst, har2, hPnorm, hPlen2, by decide, hPolyP6,
                              fun rcM stM arM M m3 hrcM hStepM => ?_⟩
                            dsimp only; refine ⟨fun h1m hMonM hLenM hEvM hm3 => ?_,
                              fun h0m hm3 => ?_⟩
                            · subst h1m; fbranch hbadm _hm; · exact absurd hbadm (by decide)
                              obtain ⟨ok7, ok8, ok9, ok10, ok11, okFL, okFO, hCtx'⟩ :=
                                ca_nf_monic_ok_pack hwf hElt hkE hFltCap hStepM.2.1 hq1 hq2 hq3
                                  hMonM (by omega) (hEvM z hPev) hm3
                              wp_unfold; refine ⟨ok7, ok8, ok9, ok10, ok11, okFL, okFO, ?_⟩
                              exact (hQ 1#64 stM arM
                                { cs with fields := cs.fields ++ [.nf extIdx.toNat M] }
                                cs.fields.length _ (Or.inr rfl)
                                ⟨hStepM.1, hStepM.2.1, hStepM.2.2.1,
                                 ArenaState.Extends.trans hEA12 hStepM.2.2.2,
                                 caCtxState_extends_append_field cs (.nf extIdx.toNat M),
                                 id, id⟩ rfl).1 rfl ⟨M, by simp⟩ hCtx'
                            · subst h0m; fbranch _hm hbadm
                              · obtain ⟨arR, harR, hEAR, hCR⟩ :=
                                  ca_nf_monic_oom_pack hwf hFltCap hStepM.2.1 hStepM.2.2.1
                                    hq1 hq2 hq3 hm3
                                exact hRet0 stM arR m3 hStepM.1 hStepM.2.1 harR
                                  (ArenaState.Extends.trans hEA12
                                    (ArenaState.Extends.trans hStepM.2.2.2 hEAR)) hCR
                              · exact absurd rfl hbadm
                        · wp_unfold; exact hJ 0#64 m2 ⟨Nat.zero_le _, ws0, hws0Len,
                            fun _ hk _ _ => by simp at hk, hm2Arr⟩
        · wp_unfold; exact hJ 0#64 m ⟨rfl, Nat.zero_le _⟩

end

end LeanQbe.T.Examples.Flint.Proofs
